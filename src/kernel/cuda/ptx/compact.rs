//! Per-allocation value bounds and storage layouts. See proof/CompactBuffers.lean.
use super::{Emitter, Expr, Node, Result, View};

const MAX_GROUPS: usize = 32;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Width {
    Bit,
    Half,
    Word,
}

impl Width {
    pub(super) fn of(e: &Expr, previous_index: Option<&str>) -> Self {
        match &e.kind {
            Node::Word(0 | 1) | Node::Bool(_) => Self::Bit,
            Node::Word(2..=65535) => Self::Half,
            Node::Builtin(name, a) if name == "select" => {
                Self::of(&a[1], previous_index).max(Self::of(&a[2], previous_index))
            }
            // The previous statement checked this exact word as an index into
            // a private array. No scalar assignment or control edge intervenes.
            Node::Var(k) if Some(k.as_str()) == previous_index => Self::Half,
            _ => Self::Word,
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum Packing {
    Word,
    Observe(usize),
    Bits(usize),
    Half,
}

#[derive(Default)]
pub(super) struct Analysis {
    observed: Vec<(usize, Width)>,
    layout: Option<Layout>,
    cursor: usize,
}

pub(super) struct Layout {
    choices: Vec<(usize, Packing)>,
    groups: usize,
}

impl Analysis {
    pub(super) fn using(layout: Layout) -> Self {
        Self {
            layout: Some(layout),
            ..Self::default()
        }
    }

    pub(super) fn shared_groups(&self) -> usize {
        self.layout.as_ref().map_or(0, |m| m.groups)
    }

    pub(super) fn track(&mut self, n: usize, initial: Width) -> Result<Packing> {
        if let Some(layout) = &self.layout {
            let &(expected, selected) = layout
                .choices
                .get(self.cursor)
                .ok_or("unexpected private allocation")?;
            if n != expected {
                return Err("changed private allocation size".into());
            }
            self.cursor += 1;
            self.record(selected, initial)?;
            Ok(selected)
        } else {
            let id = self.observed.len();
            self.observed.push((n, initial));
            Ok(Packing::Observe(id))
        }
    }

    // Every inlined borrow retains the original allocation's observation ID.
    // An unbounded write or swap permanently disables the narrower layout.
    pub(super) fn record(&mut self, packing: Packing, value: Width) -> Result<()> {
        match packing {
            Packing::Observe(id) => {
                let (_, width) = &mut self.observed[id];
                *width = (*width).max(value);
            }
            Packing::Bits(_) if value > Width::Bit => return Err("expected a bit store".into()),
            Packing::Half if value > Width::Half => return Err("expected a halfword store".into()),
            _ => {}
        }
        Ok(())
    }

    pub(super) fn finish(self) -> Result<Option<Layout>> {
        if let Some(layout) = self.layout {
            if layout.choices.len() != self.cursor {
                return Err("missing private allocation".into());
            }
            return Ok(None);
        }
        let mut groups = 0;
        let mut changed = false;
        let mut choices = Vec::with_capacity(self.observed.len());
        for (n, width) in self.observed {
            let need = n.div_ceil(32);
            let packing = match width {
                Width::Bit if groups + need <= MAX_GROUPS => {
                    groups += need;
                    changed = true;
                    Packing::Bits(groups - need)
                }
                Width::Bit | Width::Half => {
                    changed = true;
                    Packing::Half
                }
                Width::Word => Packing::Word,
            };
            choices.push((n, packing));
        }
        Ok(changed.then_some(Layout { choices, groups }))
    }
}

impl Emitter<'_> {
    // Interleave the 128 lanes. Each lane owns one word per group, even
    // when other lanes diverge or have returned before initialization.
    pub(super) fn bits_buffer(&mut self, base: usize, n: usize, x: &str) -> Result<View> {
        let symbol = self.word("mov.u32", "packed_bits")?;
        let first = self.word("mad.lo.u32", format_args!("%thread_id, 4, {symbol}"))?;
        let ptr = if base == 0 {
            first
        } else {
            self.word("add.u32", format_args!("{first}, {}", base * 512))?
        };
        let value = self.word("neg.s32", x)?;
        for i in 0..n.div_ceil(32) {
            self.line(format_args!("st.shared.u32 [{ptr}+{}], {value};", i * 512))?;
        }
        Ok(View {
            ptr,
            len: self.word("mov.u32", n)?,
            step: "1".into(),
            field: "1".into(),
            columns: None,
            private: true,
            packing: Packing::Bits(base),
        })
    }

    // The caller checks the logical index before either a read or a write.
    fn group_word(&mut self, base: &str, i: &str) -> Result<(String, String, String)> {
        let group = self.word("shr.u32", format_args!("{i}, 5"))?;
        let bit = self.word("and.b32", format_args!("{i}, 31"))?;
        let ptr = self.word("mad.lo.u32", format_args!("{group}, 512, {base}"))?;
        let old = self.word("ld.shared.u32", format_args!("[{ptr}]"))?;
        Ok((ptr, bit, old))
    }

    pub(super) fn bit_load(&mut self, base: &str, i: &str) -> Result<String> {
        let (_, bit, old) = self.group_word(base, i)?;
        self.word("bfe.u32", format_args!("{old}, {bit}, 1"))
    }

    pub(super) fn bit_store(&mut self, base: &str, i: &str, v: &str) -> Result<()> {
        let (ptr, bit, old) = self.group_word(base, i)?;
        let new = self.word("bfi.b32", format_args!("{v}, {old}, {bit}, 1"))?;
        self.line(format_args!("st.shared.u32 [{ptr}], {new};"))
    }
}
