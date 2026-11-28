# Lean Mathlib Proofs

A collection of mathematical proofs written in **Lean 4**, using the [Mathlib](https://github.com/leanprover-community/mathlib4) library.

Here, I aim to prove anything and everything that I find interesting and am able to formalise. I've started my journey by following the [Lean Game Server](https://adam.math.hhu.de/). I cannot guarantee that my proofs are the most elegant or efficient solutions, but I do try to optimise my code wherever possible.

## Proofs on the Natural Numbers

My journey through mathematics with Lean begins with the natural numbers (`ℕ`).

### Definitions and Axioms

Every natural number is defined as the successor of another natural number; with the sole exception of zero, hence the axiom:

- `zero_ne_succ`: `0 ≠ succ(n)`

And the inverse of a successor is a predecessor:

- `pred`: `pred(succ(n)) = n`

Addition is defined recursively using two fundamental axioms:

- `add_zero`: `n + 0 = n`
- `add_succ`: `n + succ(m) = succ(n + m)`

Multiplication is defined simmiliarly:

- `mul_zero`: `n * 0 = 0`
- `mul_succ`: `n * succ(m) = (n * m) + n`

And so is exponentiation:

- `pow_zero`: `n ^ 0 = 1`
- `pow_succ`: `n ^ succ(m) = (n ^ m) * n`

### Proved Theorems

So far, I have proved the following theorems:

- `succ_eq_add_one`: `succ(n) = n + 1`
- `zero_add`: `0 + n = n`
- `succ_add`: `succ(a) + b = succ(a + b)`
- `add_comm`: `a + b = b + a` commutativity of addition
- `add_assoc`: `(a + b) + c = a + (b + c)` associativity of addition
- `add_right_comm`: `(a + b) + c = (a + c) + b`
#
- `mul_one`: `n * 1 = n`
- `zero_mul`: `0 * n = 0`
- `succ_mul`: `succ(a) * b = a * b + b`
- `mul_comm`: `a * b = b * a` commutativity of multiplication
- `one_mul`: `1 * n = n`
- `two_mul`: `2 * n = n + n`
- `mul_add`: `a * (b + c) = a * b + a * c` distributivity of multiplication
- `add_mul`: `(a + b) * c = a * c + b * c`
- `mul_assoc`: `(a * b) * c = a * (b * c)` associativity of multiplication
#
- `zero_pow_zero`: `0 ^ 0 = 1` controversial
- `zero_pow_succ`: `0 ^ succ(n) = 0`
- `pow_one`: `n ^ 1 = n`
- `one_pow`: `1 ^ n = 1`
- `pow_two`: `n ^ 2 = n * n`
- `pow_add`: `n ^ (a + b) = (n ^ a) * (n ^ b)` additivity of exponents
- `mul_pow`: `(a * b) ^ n = (a ^ n) * (b ^ n)` distributivity of exponentiation
- `pow_pow`: `(a ^ m) ^ n = (a ^ (m * n))` multiplicativity of exponents
- `add_sq`: `(a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2`
#
- `zero_ne_one`: `0 ≠ 1`
- `one_ne_zero`: `1 ≠ 0`
- `succ_ne_zero`: `succ(n) ≠ 0`
- `succ_inj`: `succ(a) = succ(b) ⇒ a = b`
- `succ_ne_succ`: `a ≠ b ⇒ succ(a) ≠ succ(b)`
#
- `add_right_cancel`: `a + n = b + n ⇒ a = b`
- `add_left_cancel`: `n + a = n + b ⇒ a = b`
- `add_left_eq_self`: `a + b = b ⇒ a = 0`
- `add_right_eq_self`: `a + b = a ⇒ b = 0`
- `add_right_eq_zero`: `a + b = 0 ⇒ a = 0`
- `add_left_eq_zero`: `a + b = 0 ⇒ b = 0`
#
- `le_refl`: `x ≤ x` reflexivity of ≤
- `zero_le`: `0 ≤ x`
- `le_succ_self`: `x ≤ succ(x)`
- `le_trans`: `x ≤ y ∧ y ≤ z ⇒ x ≤ z` transitivity of ≤
- `le_zero`: `x ≤ 0 ⇒ x = 0`
- `le_antisymm`: `x ≤ y ∧ y ≤ x ⇒ x = y` antisymmetry of ≤
- `le_total`: `x ≤ y ∨ y ≤ x` totality of ≤
- `succ_le_succ`: `succ(x) ≤ succ(y) ⇒ x ≤ y`
- `le_one`: `x ≤ 1 ⇒ x = 0 ∨ x = 1`
- `le_two`: `x ≤ 2 ⇒ x = 0 ∨ x = 1 ∨ x = 2`

More proofs will be added in the future.
