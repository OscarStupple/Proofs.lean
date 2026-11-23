import Mathlib
import LeanPlayground.NaturalsDefinitions

namespace Natural

theorem succ_add_one (a : Natural) : succ a = a + one := by
  rw [one_eq_succ_zero]
  rw [add_succ]
  rw [add_zero]

theorem zero_add (n : Natural) : zero + n = n := by
  induction n with
  | zero =>
    rw [add_zero]
  | succ a ih =>
    rw [add_succ]
    rw [ih]

theorem succ_add (a b : Natural) : succ a + b = succ (a + b) := by
  induction b with
  | zero =>
    repeat rw [add_zero]
  | succ n ih =>
    repeat rw [add_succ]
    rw [ih]

theorem add_comm (a b : Natural) : a + b = b + a := by
  induction b with
  | zero =>
    rw [add_zero]
    rw [zero_add]
  | succ n ih =>
    rw [add_succ]
    rw [succ_add]
    rw [ih]

theorem add_assoc (a b c : Natural) : a + b + c = a + (b + c) := by
  induction a with
  | zero =>
    repeat rw [zero_add]
  | succ n ih =>
    repeat rw [succ_add]
    rw [ih]

theorem add_right_comm (a b c : Natural) : a + b + c = a + c + b := by
  rw [add_assoc]
  rw [add_comm b c]
  rw [← add_assoc]

end Natural
