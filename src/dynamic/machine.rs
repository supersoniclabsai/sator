//! The only positive principal ports belong to values. All other
//! principals consume a value. A staged gate promotes one auxiliary
//! input at a time. No frame on the Rust stack represents a net call.

use super::storage::Bins;
use super::{
    Definition, Id, Input, Limits, Module, PortKind as Kind, Result, Rule, Stats, Ty, MAX_CAPTURES,
    WORD,
};
use crate::arena::{Arena, ArenaError, Handle, Pending};

#[derive(Clone, Copy, Debug)]
enum Atom {
    Scalar(Ty, u32),
    // The target signature determines the length and types of this prefix.
    Closure(Id, [u32; MAX_CAPTURES]),
    Tick,
}

impl Atom {
    fn kind(self) -> Kind {
        match self {
            Self::Scalar(ty, _) => Kind::Scalar(ty),
            Self::Closure(_, _) => Kind::Fn,
            Self::Tick => Kind::Tick,
        }
    }

    fn scalar(self) -> Result<(Ty, u32)> {
        match self {
            Self::Scalar(ty, v) if ty.accepts(v) => Ok((ty, v)),
            _ => Err("invalid scalar on a net port".into()),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct End {
    node: Handle,
    pin: usize,
}

#[derive(Clone, Copy, Debug)]
struct Port {
    kind: Kind,
    peer: Option<End>,
}

impl Port {
    fn open(kind: Kind) -> Self {
        Self { kind, peer: None }
    }
}

#[derive(Debug)]
enum Agent {
    Value(Atom),
    Gate(Rule, Vec<Atom>),
}

#[derive(Debug)]
struct Node {
    agent: Agent,
    // Pins below this offset are inputs. The remaining pins are outputs.
    inputs: usize,
    principal: usize,
    ports: Vec<Port>,
}

impl Node {
    fn gate(rule: Rule, ports: Vec<Port>, inputs: usize) -> Self {
        Self {
            agent: Agent::Gate(rule, Vec::new()),
            inputs,
            principal: 0,
            ports,
        }
    }

    fn pin(&self, pin: usize) -> Result<&Port> {
        self.ports.get(pin).ok_or_else(|| "missing net port".into())
    }
}

#[derive(Clone, Copy)]
struct Pair {
    data: End,
    gate: End,
}

pub(super) struct Machine {
    nodes: Arena<Node>,
    ready: Pending<Pair>,
    ports: Bins<Port>,
    operands: Bins<Atom>,
    wires: Vec<End>,
    answer: Option<u32>,
    stats: Stats,
}

fn arena(error: ArenaError) -> String {
    format!("net arena: {error}")
}

fn parameter(ty: Kind, x: u32) -> Result<Atom> {
    match ty {
        Kind::Scalar(t) if t.accepts(x) => Ok(Atom::Scalar(t, x)),
        Kind::Scalar(_) => Err("expected Bool encoded as 0 or 1".into()),
        _ => Err("only scalar arguments can enter a net".into()),
    }
}

pub(super) fn run(module: &Module, id: Id, args: &[u32], limits: Limits) -> Result<(u32, Stats)> {
    let entry = &module.definitions[id];
    if args.len() != entry.params.len() {
        return Err(format!("entry expects {} arguments", entry.params.len()));
    }
    if !matches!(entry.ret, Kind::Scalar(_)) {
        return Err("net entry must return a scalar".into());
    }
    let inputs = entry
        .params
        .iter()
        .zip(args)
        .map(|(&ty, &v)| parameter(ty, v))
        .collect::<Result<Vec<_>>>()?;
    if entry.nodes >= limits.nodes {
        return Err("net node limit exhausted at entry".into());
    }
    let mut graph = Machine {
        nodes: Arena::with_capacity(limits.nodes).map_err(arena)?,
        ready: Pending::with_capacity(limits.nodes).map_err(arena)?,
        ports: Bins::new(),
        operands: Bins::new(),
        wires: Vec::new(),
        answer: None,
        stats: Stats::default(),
    };
    let root = graph.sink(Rule::Output, entry.ret)?;
    graph.install(entry, &inputs, root)?;
    while let Some(pair) = graph.ready.pop() {
        if graph.stats.interactions == limits.steps {
            return Err("net interaction limit exhausted".into());
        }
        graph.stats.interactions += 1;
        graph.interact(module, pair)?;
    }
    if !graph.nodes.is_empty() {
        return Err("stuck net has residual nodes".into());
    }
    let answer = graph.answer.ok_or("net failed to return a scalar")?;
    Ok((answer, graph.stats))
}

impl Machine {
    fn insert(&mut self, node: Node) -> Result<Handle> {
        let h = self
            .nodes
            .try_insert(node)
            .map_err(|(error, _)| arena(error))?;
        self.stats.peak_nodes = self.stats.peak_nodes.max(self.nodes.len());
        Ok(h)
    }

    fn data(&mut self, value: Atom) -> Result<End> {
        let mut ports = self.ports.take(1)?;
        ports.push(Port::open(value.kind()));
        let node = self.insert(Node {
            agent: Agent::Value(value),
            inputs: 0,
            principal: 0,
            ports,
        })?;
        Ok(End { node, pin: 0 })
    }

    fn sink(&mut self, rule: Rule, kind: Kind) -> Result<End> {
        let mut ports = self.ports.take(1)?;
        ports.push(Port::open(kind));
        let node = self.insert(Node::gate(rule, ports, 1))?;
        Ok(End { node, pin: 0 })
    }

    fn emit(&mut self, value: Atom, target: End) -> Result<()> {
        let data = self.data(value)?;
        self.connect(data, target)
    }

    fn connect(&mut self, out: End, input: End) -> Result<()> {
        let (a, b) = self
            .nodes
            .get_pair_mut(out.node, input.node)
            .map_err(arena)?;
        let left = a.pin(out.pin)?;
        let right = b.pin(input.pin)?;
        if out.pin < a.inputs
            || input.pin >= b.inputs
            || left.kind != right.kind
            || left.peer.is_some()
            || right.peer.is_some()
        {
            return Err("incompatible or occupied net ports".into());
        }
        a.ports[out.pin].peer = Some(input);
        b.ports[input.pin].peer = Some(out);
        self.schedule(out, input)
    }

    // Called only when a wire is new or an auxiliary input was promoted.
    fn schedule(&mut self, data: End, gate: End) -> Result<()> {
        let a = self.nodes.get(data.node).map_err(arena)?;
        let b = self.nodes.get(gate.node).map_err(arena)?;
        if data.pin == a.principal && gate.pin == b.principal {
            self.ready
                .try_push(Pair { data, gate })
                .map_err(|(error, _)| arena(error))?;
        }
        Ok(())
    }

    fn cut(&mut self, end: End) -> Result<End> {
        let other = self
            .nodes
            .get(end.node)
            .map_err(arena)?
            .pin(end.pin)?
            .peer
            .ok_or("disconnected net port")?;
        let (a, b) = self
            .nodes
            .get_pair_mut(end.node, other.node)
            .map_err(arena)?;
        if b.pin(other.pin)?.peer != Some(end) {
            return Err("non-reciprocal net wire".into());
        }
        a.ports[end.pin].peer = None;
        b.ports[other.pin].peer = None;
        Ok(other)
    }

    // A call installs an entirely fresh graph under the caller's output
    // consumer. This method only builds edges. Dispatch stays in the driver.
    fn install(&mut self, def: &Definition, args: &[Atom], target: End) -> Result<()> {
        if def.nodes > self.nodes.remaining() {
            return Err("net node limit exhausted during call".into());
        }
        if !args.iter().map(|a| a.kind()).eq(def.params.iter().copied()) {
            return Err("invalid net call arguments".into());
        }
        self.stats.calls += 1;
        // Installation can enqueue work but never dispatch it recursively.
        // A copy contributes two endpoints, any other node contributes at most one.
        let mut wires = std::mem::take(&mut self.wires);
        wires
            .try_reserve_exact(2 * def.nodes)
            .map_err(|_| "unable to reserve net endpoints")?;
        for &arg in args {
            wires.push(self.data(arg)?);
        }
        def.expand(self, &mut wires)?;
        let result = wires[def.result];
        wires.clear();
        self.wires = wires;
        self.connect(result, target)
    }

    pub(super) fn action(
        &mut self,
        wires: &mut Vec<End>,
        rule: Rule,
        inputs: &[Input],
        output: Option<Kind>,
    ) -> Result<()> {
        match rule {
            Rule::Literal(ty, x) => {
                wires.push(self.data(Atom::Scalar(ty, x))?);
                return Ok(());
            }
            Rule::Bind(id) if inputs.is_empty() => {
                wires.push(self.data(Atom::Closure(id, [0; MAX_CAPTURES]))?);
                return Ok(());
            }
            _ => {}
        }
        let tick = inputs.is_empty() && matches!(rule, Rule::Call(_));
        let count = inputs.len() + usize::from(tick);
        let outputs = usize::from(output.is_some()) + usize::from(matches!(rule, Rule::Copy));
        let mut ports = self.ports.take(count + outputs)?;
        ports.extend(inputs.iter().map(|i| Port::open(i.kind)));
        if tick {
            ports.push(Port::open(Kind::Tick));
        }
        if let Some(ty) = output {
            ports.resize(count + outputs, Port::open(ty));
        }
        let node = self.insert(Node::gate(rule, ports, count))?;
        if tick {
            self.emit(Atom::Tick, End { node, pin: 0 })?;
        }
        for (pin, input) in inputs.iter().enumerate() {
            self.connect(wires[input.wire], End { node, pin })?;
        }
        wires.extend((count..count + outputs).map(|pin| End { node, pin }));
        Ok(())
    }

    fn interact(&mut self, module: &Module, pair: Pair) -> Result<()> {
        let Pair { data, gate } = pair;
        let (left, right) = self
            .nodes
            .get_pair_mut(data.node, gate.node)
            .map_err(arena)?;
        let (Agent::Value(atom), Agent::Gate(rule, _)) = (&left.agent, &right.agent) else {
            return Err("bad active agent pair".into());
        };
        let atom = *atom;
        if data.pin != left.principal
            || gate.pin != right.principal
            || left.pin(data.pin)?.peer != Some(gate)
            || right.pin(gate.pin)?.peer != Some(data)
            || atom.kind() != right.pin(gate.pin)?.kind
        {
            return Err("stale or mistyped active pair".into());
        }
        let end = right.ports.len();
        let next = gate.pin + 1;
        let promote = next < right.inputs && !matches!(rule, Rule::Select);
        self.cut(data)?;
        if promote {
            let consumed = self.nodes.remove(data.node).map_err(arena)?;
            self.ports.give(consumed.ports);
            let consumer = self.nodes.get_mut(gate.node).map_err(arena)?;
            let Agent::Gate(_, args) = &mut consumer.agent else {
                return Err("invalid continuation".into());
            };
            if args.is_empty() {
                *args = self.operands.take(consumer.inputs)?;
            }
            args.push(atom);
            consumer.principal = next;
            let peer = consumer
                .pin(next)?
                .peer
                .ok_or("disconnected continuation")?;
            return self.schedule(
                peer,
                End {
                    node: gate.node,
                    pin: next,
                },
            );
        }

        // At completion only select retains auxiliary inputs. No such input
        // or outgoing port can already belong to a queued active pair.
        let mut free = [None; 3];
        if end - next > free.len() {
            return Err("invalid net boundary".into());
        }
        for (slot, pin) in free.iter_mut().zip(next..end) {
            *slot = Some(self.cut(End {
                node: gate.node,
                pin,
            })?);
        }
        let (value, node) = self
            .nodes
            .remove_pair(data.node, gate.node)
            .map_err(arena)?;
        let Agent::Gate(rule, mut args) = node.agent else {
            return Err("invalid completed gate".into());
        };
        let discarded_kind = node.ports.get(1).map(|port| port.kind);
        self.ports.give(value.ports);
        self.ports.give(node.ports);
        let result = match (rule, free) {
            (Rule::Output, [None, None, None]) => {
                if self.answer.replace(atom.scalar()?.1).is_some() {
                    return Err("duplicate net answer".into());
                }
                Ok(())
            }
            (Rule::Erase, [None, None, None]) => {
                self.stats.erasures += 1;
                Ok(())
            }
            (Rule::Copy, [Some(a), Some(b), None]) => {
                self.stats.copies += 1;
                self.emit(atom, a)?;
                self.emit(atom, b)
            }
            (Rule::Select, [Some(a), Some(b), Some(out)]) => {
                let (win, lose) = match atom {
                    Atom::Scalar(Ty::Bool, 1) => (a, b),
                    Atom::Scalar(Ty::Bool, 0) => (b, a),
                    _ => return Err("invalid selector guard".into()),
                };
                self.connect(win, out)?;
                let kind = discarded_kind.ok_or("missing selector port")?;
                let discard = self.sink(Rule::Erase, kind)?;
                self.connect(lose, discard)
            }
            (Rule::Binary(op), [Some(out), None, None]) => {
                let (left, a) = args[0].scalar()?;
                let (right, b) = atom.scalar()?;
                let ty = op.result(left, right)?;
                self.emit(Atom::Scalar(ty, op.eval(a, b)), out)
            }
            (Rule::Call(id), [Some(out), None, None]) => {
                let actual = if matches!(atom, Atom::Tick) {
                    &[][..]
                } else if args.is_empty() {
                    std::slice::from_ref(&atom)
                } else {
                    args.push(atom);
                    &args[..]
                };
                self.install(&module.definitions[id], actual, out)
            }
            (Rule::Branch(yes, no), [Some(out), None, None]) => {
                let actual = if args.is_empty() {
                    std::slice::from_ref(&atom)
                } else {
                    args.push(atom);
                    &args[..]
                };
                let selected = match actual[0] {
                    Atom::Scalar(Ty::Bool, 1) => yes,
                    Atom::Scalar(Ty::Bool, 0) => no,
                    _ => return Err("invalid branch guard".into()),
                };
                self.install(&module.definitions[selected], &actual[1..], out)
            }
            (Rule::Bind(id), [Some(out), None, None]) => {
                let mut values = [0; MAX_CAPTURES];
                for (i, v) in args.iter().copied().chain([atom]).enumerate() {
                    values[i] = v.scalar()?.1;
                }
                self.emit(Atom::Closure(id, values), out)
            }
            (Rule::Apply, [Some(out), None, None]) => {
                let [Atom::Closure(id, values)] = &args[..] else {
                    return Err("invalid function value".into());
                };
                let def = &module.definitions[*id];
                let Some((&WORD, prefix)) = def.params.split_last() else {
                    return Err("invalid closure target".into());
                };
                if def.ret != WORD || prefix.len() > MAX_CAPTURES || atom.kind() != WORD {
                    return Err("invalid closure signature".into());
                }
                let mut actual = [Atom::Tick; MAX_CAPTURES + 1];
                for (slot, (&ty, &v)) in actual.iter_mut().zip(prefix.iter().zip(values)) {
                    *slot = parameter(ty, v)?;
                }
                actual[prefix.len()] = atom;
                self.install(def, &actual[..=prefix.len()], out)
            }
            _ => Err("inconsistent net rule boundary".into()),
        };
        self.operands.give(args);
        result
    }
}
