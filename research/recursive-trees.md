# Ordered recursive evaluation

A binary call tree has a value at each leaf and an ordered, eager operation at each fork. The sequential result is obtained by combining the left value with the right value, in that order, at every node. No associativity or commutativity is assumed. For floating point the operation must already have the same semantics in both environments.

ROTAS may split a CPU worker allowance between two recursive children. A nested map or reduction must remain local. Once the allowance is one, evaluate both children sequentially. Arguments must be free of mutable borrows and effects, and short-circuit operations cannot be evaluated eagerly. The resource bound counts simultaneous workers per tree, including the caller.

For GPU execution, take a subtree with a proven height bound of at most 16. One worker per path reads the bits of its lane number from most significant to least significant and follows the corresponding branch until reaching a leaf. Record the result together with the depth of that leaf. A short path can occur multiple times. On the way up, parent lane `i` reads lanes `2*i` and `2*i+1`. If the left record is already at or above the parent, propagate it unchanged. Otherwise combine both values and tag the result with the parent depth. This avoids arithmetic on padding, which could otherwise cause a trap or change the grouping.

The tree theorem concerns successful finite executions, under the same scalar semantics. It does not establish machine instruction conformance or the success of resource allocation. Out-of-bounds access, zero divisors, unavailable workers and device failures must never produce a reported successful partial result.
