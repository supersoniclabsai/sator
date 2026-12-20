"""Test interpreter for the printed PTX integer kernel dialect, without CUDA."""
import operator
import re

MASK = (1 << 32) - 1
INPUT = 1 << 32
OUTPUT = 2 << 32
POOL = 3 << 32
PREDICATES = {"eq": operator.eq, "ne": operator.ne, "lt": operator.lt,
              "ge": operator.ge, "gt": operator.gt, "le": operator.le}
BINARY = {"add.u32": operator.add, "sub.u32": operator.sub, "mul.lo.u32": operator.mul,
          "div.u32": operator.floordiv, "rem.u32": operator.mod, "and.b32": operator.and_,
          "or.b32": operator.or_, "xor.b32": operator.xor}


class Trap(Exception):
    pass


def compute(op, a, b=None, c=None):
    if op.startswith("setp."):
        return int(PREDICATES[op.split(".")[1]](a, b))
    if op in BINARY:
        return BINARY[op](a, b) & MASK
    if op in ("mov.b32", "mov.u32", "cvt.u32.u64"):
        return a & MASK
    if op in ("mov.u64", "cvt.u64.u32", "cvta.local.u64"):
        return a
    if op == "add.u64":
        return a + b
    if op == "mad.wide.u32":
        return a*b + c
    if op == "selp.b32":
        return a if c else b
    if op in ("shl.b32", "shr.u32"):
        if b >= 32:
            return 0
        return (a << b) & MASK if op == "shl.b32" else a >> b
    raise AssertionError(op)


def parse(text):
    functions = {}
    for source in text.splitlines():
        line = source.partition("//")[0].strip()
        if line.startswith(".func ") and line.endswith("{"):
            name = re.search(r" (k[0-9]+)\(", line)[1]
            params = re.findall(r"%\w+", line)[1:]
            code, labels = [], {}
            functions[name] = params, code, labels
        elif line.startswith(".visible .entry "):
            code, labels = [], {}
            functions[line.split()[2][:-1]] = [], code, labels
        elif line and not line.startswith((".", "}", ")")):
            if ":" in line:
                label, line = line.split(":", 1)
                labels[label] = len(code)
                line = line.strip()
            if line:
                if not line.endswith(";"):
                    raise AssertionError(line)
                code.append(line[:-1].replace(",", " ").replace("(", " ").replace(")", " ").split())
    return functions


def check_ptx(path, entry, rows):
    functions = parse(path.read_text())
    n = len(rows)
    inputs = {INPUT+4*(j*n+i): x for i, (row, _) in enumerate(rows) for j, x in enumerate(row)}

    def invoke(name, args):
        nonlocal fuel
        params, code, labels = functions[name]
        if len(params) != len(args):
            raise AssertionError((name, args))
        regs = dict(zip(params, args))
        regs.update(builtins)

        def value(token):
            return int(token) if token.isdigit() else regs[token.strip("[]")]

        pc = 0
        while fuel:
            fuel -= 1
            instruction = code[pc]
            pc += 1
            if instruction[0] == "@%p":
                if not regs["%p"]:
                    continue
                instruction = instruction[1:]
            op, *operands = instruction
            if op == "ret":
                return regs.get("%r")
            if op == "trap":
                raise Trap
            if op == "bra":
                pc = labels[operands[0]]
                continue
            dst, *rest = operands
            if op == "call":
                regs[dst] = invoke(rest[0], [value(x) for x in rest[1:]])
            elif op.startswith("ld.param."):
                regs[dst] = value(rest[0])
            elif op.startswith("ld."):
                regs[dst] = memory[value(rest[0])]
            elif op.startswith("st."):
                address = value(dst)
                if op == "st.u32":
                    if not POOL <= address < POOL + 16384 or address % 4:
                        raise AssertionError(("bad arena write", address))
                elif op != "st.global.u32" or address != OUTPUT+4*i or i >= n or address in memory:
                    raise AssertionError(("bad grid write", address))
                memory[address] = value(rest[0])
            else:
                regs[dst] = compute(op, *map(value, rest))
        raise AssertionError("PTX step limit")

    for i in range(n+3):
        builtins = {"inputs": INPUT, "outputs": OUTPUT, "count": n, "pool": POOL,
                    "%tid.x": i % 3, "%ctaid.x": i // 3, "%ntid.x": 3}
        memory = inputs.copy()
        fuel = 1_000_000
        try:
            invoke("st_" + entry, [])
        except Trap:
            if i >= n or rows[i][1] is not None or OUTPUT+4*i in memory:
                raise AssertionError((entry, i, "unexpected trap"))
            continue
        if i < n and memory[OUTPUT+4*i] != rows[i][1]:
            raise AssertionError((entry, i, memory[OUTPUT+4*i], rows[i]))
