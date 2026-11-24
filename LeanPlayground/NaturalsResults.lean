import Mathlib
import LeanPlayground.NaturalsDefinitions

namespace Natural

-- basic addition

theorem succ_add_one (a : Natural) : succ a = a + one := by
  rw [one_eq_succ_zero]
  rw [add_succ]
  rw [add_zero]

theorem zero_add (n : Natural) : zero + n = n := by
  induction n with
  | zero =>
    rw [add_zero]
  | succ n' ih =>
    rw [add_succ]
    rw [ih]

theorem succ_add (a b : Natural) : succ a + b = succ (a + b) := by
  induction b with
  | zero =>
    repeat rw [add_zero]
  | succ b' ih =>
    repeat rw [add_succ]
    rw [ih]

theorem add_comm (a b : Natural) : a + b = b + a := by
  induction b with
  | zero =>
    rw [add_zero]
    rw [zero_add]
  | succ b' ih =>
    rw [add_succ]
    rw [succ_add]
    rw [ih]

theorem add_assoc (a b c : Natural) : a + b + c = a + (b + c) := by
  induction a with
  | zero =>
    repeat rw [zero_add]
  | succ a' ih =>
    repeat rw [succ_add]
    rw [ih]

theorem add_right_comm (a b c : Natural) : a + b + c = a + c + b := by
  rw [add_assoc]
  rw [add_comm b c]
  rw [← add_assoc]

-- basic multiplication

theorem mul_one (n : Natural) : n * one = n := by
  rw [one_eq_succ_zero]
  rw [mul_succ]
  rw [mul_zero]
  rw [zero_add]

theorem zero_mul (n : Natural) : zero * n = zero := by
  induction n with
  | zero =>
    rw [mul_zero]
  | succ n' ih =>
    rw [mul_succ]
    rw [ih]
    rw [add_zero]

theorem succ_mul (a b : Natural) : succ a * b =  a * b + b := by
  induction b with
  | zero =>
    repeat rw [mul_zero]
    rw [add_zero]
  | succ b' ih =>
    repeat rw [mul_succ]
    repeat rw [ih]
    repeat rw [add_succ]
    rw [add_right_comm (a*b') b' a]

theorem mul_comm (a b : Natural) : a * b = b * a := by
  induction b with
  | zero =>
    rw [mul_zero]
    rw [zero_mul]
  | succ b' ih =>
    rw [mul_succ]
    rw [succ_mul]
    rw [ih]

theorem one_mul (n : Natural) : one * n = n := by
  rw [one_eq_succ_zero]
  rw [succ_mul]
  rw [zero_mul]
  rw [zero_add]

theorem two_mul (n : Natural) : two * n = n + n := by
  rw [two_eq_succ_one]
  rw [succ_mul]
  rw [one_mul]

theorem mul_add (a b c : Natural) : a * (b + c) = a * b + a * c := by
  induction a with
  | zero =>
    repeat rw [zero_mul]
    rw [add_zero]
  | succ a' ih =>
    repeat rw [succ_mul]
    rw [ih]
    repeat rw [← add_assoc]
    rw [add_right_comm (a'*b) b (a'*c)]

theorem add_mul (a b c : Natural) : (a + b) * c = a * c + b * c := by
  rw [mul_comm]
  rw [mul_add]
  rw [mul_comm]
  rw [mul_comm c b]

theorem mul_assoc (a b c : Natural) : a * b * c = a * (b * c) := by
  induction b with
  | zero =>
    repeat rw [mul_zero]
    repeat rw [zero_mul]
    rw [mul_zero]
  | succ b' ih =>
    rw [mul_succ]
    rw [succ_mul]
    rw [mul_add]
    rw [add_mul]
    rw [ih]

-- powers/exponents

theorem zero_pow_zero : zero ^ zero = one := by
  rw [pow_zero]

theorem zero_pow_succ (n : Natural) : zero ^ succ n = zero := by
  rw [pow_succ]
  rw [mul_zero]

theorem pow_one (n : Natural) : n ^ one = n := by
  rw [one_eq_succ_zero]
  rw [pow_succ]
  rw [pow_zero]
  rw [one_mul]

end Natural
