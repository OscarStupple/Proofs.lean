# Lean Mathlib Proofs

Here I prove anything and everything I find interesting and am able to. I've begun by following the [Lean Game Server](https://adam.math.hhu.de). I cannot garuntee that my proofs are the 'best' or most efficent but I do attempt to 'optimise' the code where I can.

## Proofs on the Natural Numbers

My journey through mathematics with Lean begins in the natural numbers, using the following definitions and axioms: 

With the sole exception of zero, each natural number is defined to be the successor of some other giving axioms:
1 = succ(0)
2 = succ(1)

We define addition recusivley based on two axioms:
add_zero - n + 0 = n
add_succ - n + succ(m) = succ(n + m)

I have proved the following theorems:

succ_eq_add_one - succ(n) = n + 1
