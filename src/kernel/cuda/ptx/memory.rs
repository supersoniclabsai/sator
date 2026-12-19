//! Every address is derived from a validated view and checked index.
use super::compact::{Packing, Width};
use super::{fields, Emitter, Expr, Node, Result, Ty, Value, View, PRIVATE_WORDS};

impl Emitter<'_> {
    // Only a worker that owns external scratch can swap a view between
    // state spaces. All its private borrows then use generic addresses.
    pub(super) fn local_only(&self) -> bool {
        self.plan.storage[self.id].external.is_empty()
    }

    fn private_load(&self) -> &'static str {
        if self.local_only() {
            "ld.local.u32"
        } else {
            "ld.u32"
        }
    }

    pub(super) fn capture(&mut self, item: &Ty) -> Result<View> {
        let ptr = self.parameter(true)?;
        let len = self.parameter(false)?;
        let width = self.parameter(false)?;
        let mode = self.parameter(false)?;
        let columns = match item {
            Ty::Array(inner) if **inner == Ty::U32 => Some(width.clone()),
            _ => {
                let w = fields(item)?;
                let bad = self.pred("ne.u32", format_args!("{width}, {w}"))?;
                self.line(format_args!("@{bad} bra INVALID_INDEX;"))?;
                None
            }
        };
        let (step, field) = if columns.is_none() && fields(item)? == 1 {
            ("1".into(), "1".into())
        } else {
            let planes = self.pred("ne.u32", format_args!("{mode}, 0"))?;
            (
                self.word("selp.b32", format_args!("1, {width}, {planes}"))?,
                self.word("selp.b32", format_args!("{len}, 1, {planes}"))?,
            )
        };
        Ok(View {
            ptr,
            len,
            step,
            field,
            columns,
            private: false,
            packing: Packing::Word,
        })
    }

    // Strides are counts of words. Widen the product before scaling to bytes.
    pub(super) fn address(&mut self, base: &str, index: &str, step: &str) -> Result<String> {
        if let Ok(step) = step.parse::<u32>() {
            return self.wide(
                "mad.wide.u32",
                format_args!("{index}, {}, {base}", step * 4),
            );
        }
        let scaled = self.wide("mul.wide.u32", format_args!("{index}, {step}"))?;
        let bytes = self.wide("shl.b64", format_args!("{scaled}, 2"))?;
        self.wide("add.u64", format_args!("{base}, {bytes}"))
    }

    fn indexed(&mut self, base: &Expr, index: &Expr) -> Result<(View, String)> {
        let view = self.expr(base)?.slice()?;
        let i = self.expr(index)?.scalar()?;
        let invalid = self.pred("ge.u32", format_args!("{i}, {}", view.len))?;
        self.line(format_args!("@{invalid} bra INVALID_INDEX;"))?;
        Ok((view, i))
    }

    pub(super) fn read_index(&mut self, base: &Expr, index: &Expr, ty: &Ty) -> Result<Value> {
        let (v, i) = self.indexed(base, index)?;
        let ptr = match v.packing {
            Packing::Bits(_) => return Ok(Value::Data(vec![self.bit_load(&v.ptr, &i)?])),
            Packing::Half => {
                let p = self.wide("mad.wide.u32", format_args!("{i}, 2, {}", v.ptr))?;
                return Ok(Value::Data(vec![
                    self.word("ld.local.u16", format_args!("[{p}]"))?
                ]));
            }
            _ => self.address(&v.ptr, &i, &v.step)?,
        };
        if let Some(len) = v.columns {
            return Ok(Value::Slice(View {
                ptr,
                len,
                step: v.field,
                field: "1".into(),
                columns: None,
                private: false,
                packing: Packing::Word,
            }));
        }
        let ld = if v.private {
            self.private_load()
        } else {
            "ld.global.u32"
        };
        let mut values = Vec::new();
        for i in 0..fields(ty)? {
            let word = if i == 0 || v.field == "1" {
                self.word(ld, format_args!("[{ptr}+{}]", i * 4))?
            } else {
                let p = self.address(&ptr, &v.field, &i.to_string())?;
                self.word(ld, format_args!("[{p}]"))?
            };
            values.push(word);
        }
        Ok(Value::Data(values))
    }

    fn store(&mut self, ptr: &str, values: &[String]) -> Result<()> {
        let st = if self.local_only() {
            "st.local.u32"
        } else {
            "st.u32"
        };
        for (j, v) in values.iter().enumerate() {
            self.line(format_args!("{st} [{ptr}+{}], {v};", j * 4))?;
        }
        Ok(())
    }

    pub(super) fn write_index(
        &mut self,
        base: &Expr,
        index: &Expr,
        values: &[String],
        width: Width,
    ) -> Result<()> {
        let (v, i) = self.indexed(base, index)?;
        if !v.private || v.columns.is_some() || v.step != values.len().to_string() {
            return Err("GPU assignment requires an exclusive private slice".into());
        }
        self.compaction.record(v.packing, width)?;
        match v.packing {
            Packing::Bits(_) => self.bit_store(&v.ptr, &i, &values[0]),
            Packing::Half => {
                let p = self.wide("mad.wide.u32", format_args!("{i}, 2, {}", v.ptr))?;
                self.line(format_args!("st.local.u16 [{p}], {};", values[0]))
            }
            _ => {
                let ptr = self.address(&v.ptr, &i, &v.step)?;
                self.store(&ptr, values)
            }
        }
    }

    fn local_ptr(&mut self, element: &Ty, n: usize, words: usize) -> Result<String> {
        if super::super::storage_words(element)?.saturating_mul(n) > PRIVATE_WORDS {
            let storage = &self.plan.storage[self.id];
            let Some((t, len)) = storage.external.get(self.pool) else {
                return Err("missing GPU external buffer".into());
            };
            if self.frame.depth != 1 || self.depth != 1 || t != element || *len != n {
                return Err("invalid external GPU buffer scope".into());
            }
            self.pool += 1;
            let base = self.parameter(true)?;
            return self.address(&base, "%lane", &words.to_string());
        }
        let offset = self.top;
        self.top = self
            .top
            .checked_add(words)
            .filter(|n| *n <= PRIVATE_WORDS)
            .ok_or("GPU private frame exceeds limit")?;
        self.peak = self.peak.max(self.top);
        // Convert the local symbol to a generic address before adding the
        // byte offset. External workspace pointers are already generic.
        let local = self.wide("mov.u64", "private_memory")?;
        let base = if self.local_only() {
            local
        } else {
            self.wide("cvta.local.u64", local)?
        };
        self.wide("add.u64", format_args!("{base}, {}", offset * 4))
    }

    pub(super) fn buffer(&mut self, args: &[Expr]) -> Result<Value> {
        let Node::Word(n) = args[0].kind else {
            return Err("literal GPU buffer size required".into());
        };
        let mut values = self.expr(&args[1])?.data()?;
        let width = values.len();
        let step = width.to_string();
        let packing = if (256..=PRIVATE_WORDS).contains(&(n as usize))
            && self.local_only()
            && self.plan.storage[self.id].row.is_none()
            && matches!(args[1].ty, Ty::U32 | Ty::Bool)
        {
            self.compaction
                .track(n as usize, Width::of(&args[1], None))?
        } else {
            Packing::Word
        };
        let logical_len = n;
        let n = match packing {
            Packing::Bits(base) => {
                return self
                    .bits_buffer(base, n as usize, &values[0])
                    .map(Value::Slice)
            }
            Packing::Half => {
                values[0] = self.word("mul.lo.u32", format_args!("{}, 65537", values[0]))?;
                n.div_ceil(2)
            }
            _ => n,
        };
        let words = width
            .checked_mul(n.max(1) as usize)
            .ok_or("GPU buffer size overflow")?;
        let aligned = self.top.is_multiple_of(4);
        let ptr = self.local_ptr(&args[1].ty, n as usize, words)?;
        let len = self.word("mov.u32", n)?;
        if width == 1 && self.local_only() && aligned {
            let x = &values[0];
            if n <= 128 {
                for group in 0..n / 4 {
                    self.line(format_args!(
                        "st.local.v4.u32 [{ptr}+{}], {{{x}, {x}, {x}, {x}}};",
                        group * 16
                    ))?;
                }
            } else {
                let group = self.word("mov.u32", 0)?;
                let start = self.registers.label();
                self.line(format_args!("L{start}:"))?;
                let at = self.address(&ptr, &group, "4")?;
                self.line(format_args!(
                    "st.local.v4.u32 [{at}], {{{x}, {x}, {x}, {x}}};"
                ))?;
                self.line(format_args!("add.u32 {group}, {group}, 1;"))?;
                let more = self.pred("lt.u32", format_args!("{group}, {}", n / 4))?;
                self.line(".pragma \"nounroll\";")?;
                self.line(format_args!("@{more} bra L{start};"))?;
            }
            for i in n / 4 * 4..n {
                self.line(format_args!("st.local.u32 [{ptr}+{}], {x};", i * 4))?;
            }
        } else if n != 0 {
            let cursor = self.word("mov.u32", 0)?;
            let start = self.registers.label();
            self.line(format_args!("L{start}:"))?;
            let at = self.address(&ptr, &cursor, &step)?;
            self.store(&at, &values)?;
            self.line(format_args!("add.u32 {cursor}, {cursor}, 1;"))?;
            let more = self.pred("lt.u32", format_args!("{cursor}, {len}"))?;
            self.line(format_args!("@{more} bra L{start};"))?;
        }
        Ok(Value::Slice(View {
            ptr,
            len: if logical_len == n {
                len
            } else {
                self.word("mov.u32", logical_len)?
            },
            step,
            field: "1".into(),
            columns: None,
            private: true,
            packing,
        }))
    }

    pub(super) fn write_row(&mut self, row: View, n: usize) -> Result<()> {
        self.compaction.record(row.packing, Width::Word)?;
        if !row.private || row.step != "1" || row.columns.is_some() {
            return Err("invalid GPU row output".into());
        }
        let bad = self.pred("ne.u32", format_args!("{}, {n}", row.len))?;
        self.line(format_args!("@{bad} bra INVALID_INDEX;"))?;
        let base = self.address("%out", "%lane", "1")?;
        let index = self.word("mov.u32", 0)?;
        let start = self.registers.label();
        self.line(format_args!("L{start}:"))?;
        let src = self.address(&row.ptr, &index, "1")?;
        let word = self.word(self.private_load(), format_args!("[{src}]"))?;
        let dst = self.address(&base, &index, "%n")?;
        self.line(format_args!("st.global.u32 [{dst}], {word};"))?;
        self.line(format_args!("add.u32 {index}, {index}, 1;"))?;
        let more = self.pred("lt.u32", format_args!("{index}, {n}"))?;
        self.line(format_args!("@{more} bra L{start};"))
    }

    pub(super) fn write_outputs(&mut self, result: &[String], ret: &Ty) -> Result<()> {
        let mut words = result.to_vec();
        self.output_words(ret, &mut words)?;
        let base = self.address("%out", "%lane", "1")?;
        for (j, bits) in words.iter().enumerate() {
            let ptr = if j == 0 {
                base.clone()
            } else {
                self.address(&base, "%n", &j.to_string())?
            };
            self.line(format_args!("st.global.u32 [{ptr}], {bits};"))?;
        }
        Ok(())
    }
}
