# Lean Mathlib Proofs

A collection of mathematical proofs written in **Lean 4**, using the [Mathlib](https://github.com/leanprover-community/mathlib4) library.

Here, I aim to prove anything and everything that I find interesting and am able to formalise. I've started my journey by following the [Lean Game Server](https://adam.math.hhu.de/). I cannot guarantee that my proofs are the most elegant or efficient solutions, but I do try to optimise my code wherever possible.

## Proofs on the Natural Numbers

My journey through mathematics with Lean begins with the natural numbers (`ℕ`).

### Definitions and Axioms

Every natural number is defined as the successor of another natural number; with the sole exception of zero, hence the axiom:

- `zero_ne_succ`: `0 ≠ succ(n)`

And the inverse of a successor is a predecessor:

- `pred_succ`: `pred(succ(n)) = n`

Addition is defined recursively using two fundamental axioms:

- `add_zero`: `n + 0 = n`
- `add_succ`: `n + succ(m) = succ(n + m)`

Multiplication is defined simmiliarly:

- `mul_zero`: `n * 0 = 0`
- `mul_succ`: `n * succ(m) = (n * m) + n`

And so is exponentiation:

- `pow_zero`: `n ^ 0 = 1`
- `pow_succ`: `n ^ succ(m) = (n ^ m) * n`

'A prime number is a natural number greater than 1 that is not the product of two other natural numbers' so:

- `p.is_prime` when `[2 ≤ p] ∧ [∀ a b : ℕ, a ≠ 1 ∧ b ≠ 1 ⇒ a * b ≠ p]`

### Proved Theorems

So far, I have proved the following theorems:

- `succ(n) = n + 1`, `0 + n = n`, `succ(a) + b = succ(a + b)`
- commutativity of addition: `a + b = b + a` 
- associativity of addition: `(a + b) + c = a + (b + c)`, `(a + b) + c = (a + c) + b`
###
- `n * 1 = n`, `0 * n = 0`, `succ(a) * b = a * b + b`, `1 * n = n`, `2 * n = n + n`
- commutativity of multiplication: `a * b = b * a` 
- distributivity of multiplication: `a * (b + c) = a * b + a * c`, `(a + b) * c = a * c + b * c`
- associativity of multiplication: `(a * b) * c = a * (b * c)`
###
- controversially: `0 ^ 0 = 1`
- `0 ^ succ(n) = 0`, `n ^ 1 = n`, `1 ^ n = 1`, `n ^ 2 = n * n`, `(a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2`
- additivity of exponentiation: `n ^ (a + b) = (n ^ a) * (n ^ b)`
- distributivity of exponentiation: `(a * b) ^ n = (a ^ n) * (b ^ n)`
- multiplicativity of exponentiation: `(a ^ m) ^ n = a ^ (m * n)`
###
- `0 ≠ 1`, `1 ≠ 0`, `succ(n) ≠ 0`, `succ(a) = succ(b) ⇒ a = b`, `a ≠ b ⇒ succ(a) ≠ succ(b)`
###
- `a + n = b + n ⇒ a = b`, `n + a = n + b ⇒ a = b`, `a + b = b ⇒ a = 0`, `a + b = a ⇒ b = 0`, `a + b = 0 ⇒ a = 0`, `a + b = 0 ⇒ b = 0`
###
- reflexivity of ≤: `x ≤ x`
- `0 ≤ x`, `x ≤ succ(x)`
- transitivity of ≤: `x ≤ y ∧ y ≤ z ⇒ x ≤ z`
- antisymmetry of ≤: `x ≤ y ∧ y ≤ x ⇒ x = y` 
- totality of ≤: `x ≤ y ∨ y ≤ x`
- `succ(x) ≤ succ(y) ⇒ x ≤ y`, `x ≤ 0 ⇒ x = 0`, `x ≤ 1 ⇒ x = 0 ∨ x = 1`, `x ≤ 2 ⇒ x = 0 ∨ x = 1 ∨ x = 2`
###
- `a ≤ b ⇒ a * n ≤ b * n`, `a * b ≠ 0 ⇒ b ≠ 0`, `a ≠ 0 ⇒ ∃ b, a = succ(b)`, `a ≠ 0 ⇒ 1 ≤ a`, `a * b ≠ 0 ⇒ a ≤ a * b`, `a * b = 1 ⇒ a = 1`, `a ≠ 0 ∧ b ≠ 0 ⇒ a * b ≠ 0`, `a * b = 0 ⇒ a = 0 ∨ b = 0`, `a ≠ 0 ∧ a * b = a * c ⇒ b = c`, `a ≠ 0 ∧ a * b = a ⇒ b = 1`
###
- primality of 2 `2.is_prime`


More proofs will be added in the future.
