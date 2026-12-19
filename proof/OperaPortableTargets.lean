import OperaPortableScalar
import OperaPortableFloat

/-! Join reviews of the four artifacts from one portable compiler. Each
    device is a separate execution of the same module, with the intermediate
    observed at the actual writer call. The independent device verdicts
    establish the result, while the traces establish provenance. -/
