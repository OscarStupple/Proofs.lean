import Mathlib
import LeanPlayground.NaturalsDefinitions

namespace Natural

theorem succ_add_one (a : Natural) : succ a = a + one := by
  rw [one_eq_succ_zero]
  rw [add_succ]
  rw [add_zero]

end Natural
