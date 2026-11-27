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

theorem add_left_comm (a b c : Natural) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc]
  rw [add_comm a b]
  rw [add_assoc]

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

theorem one_pow (n : Natural) : one ^ n = one := by
  induction n with
  | zero =>
    rw [pow_zero]
  | succ n' ih =>
    rw [pow_succ]
    rw [mul_one]
    rw [ih]

theorem pow_two (n : Natural) : n ^ two = n * n := by
  rw [two_eq_succ_one]
  rw [pow_succ]
  rw [pow_one]

theorem pow_add (a m n : Natural) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero =>
    rw [add_zero]
    rw [pow_zero]
    rw [mul_one]
  | succ n' ih =>
    rw [add_succ]
    repeat rw [pow_succ]
    rw [ih]
    rw [mul_assoc]

theorem mul_pow (a b n : Natural) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero =>
    repeat rw [pow_zero]
    rw [mul_one]
  | succ n' ih =>
    repeat rw [pow_succ]
    rw [ih]
    rw [← mul_assoc]
    rw [mul_assoc (a^n') (b^n') a]
    rw [mul_comm (b^n') a]
    repeat rw [← mul_assoc]

theorem pow_pow (a m n : Natural) : (a ^ m) ^ n = a ^ (m * n) := by
  induction n with
  | zero =>
    rw [mul_zero]
    repeat rw [pow_zero]
  | succ n' ih =>
    rw [pow_succ]
    rw [mul_succ]
    rw [pow_add]
    rw [ih]

theorem add_sq (a b : Natural) : (a + b) ^ two = a ^ two + two * a * b + b ^ two := by
  nth_rw 1 [two_eq_succ_one]
  rw [pow_succ]
  rw [pow_one]
  rw [mul_add]
  repeat rw [add_mul]
  repeat rw [← pow_two]
  rw [mul_comm b a]
  rw [← add_assoc]
  rw [add_assoc (a^two) (a*b) (a*b)]
  rw [← two_mul]
  rw [mul_assoc]

-- implications

theorem zero_ne_one : zero ≠ one := by
  rw [one_eq_succ_zero]
  apply zero_ne_succ

theorem one_ne_zero : one ≠ zero := by
  symm
  apply zero_ne_one

theorem succ_ne_zero (n : Natural) : succ n ≠ zero := by
  symm
  apply zero_ne_succ

theorem succ_inj (a b : Natural) (h : succ a = succ b) : a = b := by
  rw [← pred_succ a]
  rw [h]
  rw [pred_succ]

theorem succ_ne_succ (m n : Natural) (h : m ≠ n) : succ m ≠ succ n := by
  contrapose! h
  apply succ_inj
  apply h

end Natural
