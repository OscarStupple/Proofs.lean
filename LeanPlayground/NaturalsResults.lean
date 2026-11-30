import Mathlib
import LeanPlayground.NaturalsDefinitions

namespace Natural

-- basic addition

theorem succ_eq_add_one (a : Natural) : succ a = a + one := by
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

-- advanced addition

theorem add_right_cancel (a b n : Natural) : a + n = b + n → a = b := by
  intro h
  induction n with
  | zero =>
    repeat rw [add_zero] at h
    apply h
  | succ n' ih =>
    repeat rw [add_succ] at h
    apply succ_inj at h
    apply ih at h
    apply h

theorem add_left_cancel (a b n : Natural) : n + a = n + b → a = b := by
  rw [add_comm]
  rw [add_comm n b]
  apply add_right_cancel

theorem add_left_eq_self (x y : Natural) : x + y = y → x = zero := by
  nth_rw 2 [← zero_add y]
  apply add_right_cancel

theorem add_right_eq_self (x y : Natural) : x + y = x → y = zero := by
  rw [add_comm]
  apply add_left_eq_self

theorem add_right_eq_zero (a b : Natural) : a + b = zero → a = zero := by
  intro h
  cases b with
  | zero =>
    rw [add_zero] at h
    exact h
  | succ b' =>
    rw [add_succ] at h
    apply succ_ne_zero at h
    contradiction

theorem add_left_eq_zero (a b : Natural) : a + b = zero → b = zero := by
  rw [add_comm]
  apply add_right_eq_zero

-- less than or equal to

theorem le_refl (x : Natural) : x ≤ x := by
  use zero
  rw [add_zero]

theorem zero_le (x : Natural) : zero ≤ x := by
  use x
  rw [zero_add]

theorem le_succ_self (x : Natural) : x ≤ succ x := by
  use one
  rw [succ_eq_add_one]

theorem le_trans (x y z : Natural) (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  cases hxy with
  | intro n hn =>
    cases hyz with
    | intro m hm =>
      rw [hn] at hm
      rw [add_assoc] at hm
      use (n + m)

theorem le_zero (x : Natural) (h : x ≤ zero) : x = zero := by
  cases h with
  | intro n hn =>
    symm at hn
    apply add_right_eq_zero at hn
    apply hn

theorem le_antisymm (x y : Natural) (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  cases hxy with
  | intro n hn =>
    cases hyx with
    | intro m hm =>
      rw [hn] at hm
      rw [add_assoc] at hm
      symm at hm
      apply add_right_eq_self at hm
      apply add_right_eq_zero at hm
      rw [hm] at hn
      rw [add_zero] at hn
      symm
      apply hn

theorem le_total (x y : Natural) : x ≤ y ∨ y ≤ x := by
  induction x with
  | zero =>
    left
    apply zero_le
  | succ x' ih =>
    cases ih with
    | inr hr =>
      right
      cases hr with
      | intro a ha =>
        use succ a
        rw [ha]
        rw [add_succ]
    | inl hl =>
      cases hl with
      | intro a ha =>
        cases a with
        | zero =>
          rw [add_zero] at ha
          right
          rw [ha]
          apply le_succ_self
        | succ a' =>
          left
          rw [ha]
          use a'
          rw [add_succ]
          rw [succ_add]

theorem succ_le_succ (x y : Natural) (h : succ x ≤ succ y) : x ≤ y := by
  cases h with
  | intro n h =>
    rw [succ_add] at h
    apply succ_inj at h
    rw [h]
    use n

theorem le_one (x : Natural) (h : x ≤ one) : x = zero ∨ x = one := by
  cases x with
  | zero =>
    left
    rfl
  | succ n =>
    rw [one_eq_succ_zero] at h
    apply succ_le_succ at h
    apply le_zero at h
    rw [h]
    right
    rw [← one_eq_succ_zero]

theorem le_two (x : Natural) (h : x ≤ two) : x = zero ∨ x = one ∨ x = two := by
  cases x with
  | zero =>
    left
    rfl
  | succ n =>
    rw [two_eq_succ_one] at h
    apply succ_le_succ at h
    apply le_one at h
    cases h with
    | inl h =>
      right
      left
      rw [h]
      rw [← one_eq_succ_zero]
    | inr h =>
      right
      right
      rw [h]
      rw [← two_eq_succ_one]

-- advanced multiplication

theorem mul_le_mul_right (a b n : Natural) (h : a ≤ b) : a * n ≤ b * n := by
  cases h with
  | intro x h =>
    rw [h]
    rw [add_mul]
    use x * n

theorem mul_left_ne_zero (a b : Natural) (h : a * b ≠ zero) : b ≠ zero := by
  contrapose! h
  rw [h]
  rw [mul_zero]

theorem eq_succ_of_ne_zero (a : Natural) (h : a ≠ zero) : ∃ b, a = succ b := by
  cases a with
  | zero =>
    tauto
  | succ a' =>
    use a'

theorem one_le_of_ne_zero (a : Natural) (h : a ≠ zero) : one ≤ a := by
  apply eq_succ_of_ne_zero at h
  cases h with
  | intro b h =>
    rw [h]
    use b
    rw [add_comm]
    rw [succ_eq_add_one]

theorem le_mul_right (a b : Natural) (h : a * b ≠ zero) : a ≤ a * b := by
  apply mul_left_ne_zero at h
  apply one_le_of_ne_zero at h
  apply mul_le_mul_right one b a at h
  rw [one_mul] at h
  rw [mul_comm]
  apply h

theorem mul_right_eq_one (a b : Natural) (h : a * b = one) : a = one := by
  have h2 : a * b ≠ zero := by
    rw [h]
    tauto
  apply le_mul_right at h2
  rw [h] at h2
  apply le_one at h2
  cases h2 with
  | inl hl =>
    rw [hl] at h
    rw [zero_mul] at h
    tauto
  | inr hr =>
    apply hr

theorem mul_ne_zero (a b : Natural) (ha : a ≠ zero) (hb : b ≠ zero) : a * b ≠ zero := by
  contrapose! ha
  apply eq_succ_of_ne_zero at hb
  cases hb with
  | intro b' hb =>
    rw [hb] at ha
    rw [mul_succ] at ha
    apply add_left_eq_zero at ha
    apply ha

theorem mul_eq_zero (a b : Natural) (h : a * b = zero) : a = zero ∨ b = zero := by
  have h2 := mul_ne_zero a b
  tauto

theorem mul_left_cancel (a b c : Natural) (ha : a ≠ zero) (h : a * b = a * c) : b = c := by
  induction b generalizing c with
  | zero =>
    rw [mul_zero] at h
    have h2 := mul_eq_zero a c
    tauto
  | succ b' ih =>
    cases c with
    | zero =>
      rw [mul_zero] at h
      have h2 := mul_eq_zero a (succ b')
      tauto
    | succ c' =>
      repeat rw [mul_succ] at h
      apply add_right_cancel at h
      apply ih at h
      rw [h]

theorem mul_right_eq_self (a b : Natural) (ha : a ≠ zero) (h : a * b = a) : b = one := by
  nth_rw 2 [← mul_one a] at h
  apply mul_left_cancel a b one ha h

-- prime 2

/-
theorem prime_two : two.is_prime := by
  unfold is_prime -- 2 ≤ 2 ∧ ∀ (a b : Natural), a ≠ one ∧ b ≠ one → a * b ≠ two
  constructor
  · tauto
  intro a b h
  cases h with
  | intro ha hb =>
    contrapose! ha -- perfect up to here
    have h : a ≤ a * b := by
      apply le_mul_right
      rw [ha]
      tauto
    rw [ha] at h
    apply le_two at h
    cases h with
    | inl hz =>
      rw [hz] at ha
      rw [zero_mul] at ha
      tauto
    | inr h =>
      cases h with
      | inl ho =>
        rw [ho]
      | inr ht =>
        rw [ht] at ha
        apply mul_right_eq_self at ha
        · tauto
        tauto
-/

theorem prime_two : two.is_prime := by
  unfold is_prime -- 2 ≤ 2 ∧ ∀ (a b : Natural), a ≠ one ∧ b ≠ one → a * b ≠ two
  constructor
  case left =>
    apply le_refl
  intro a b h
  cases h with
  | intro ha hb =>
    contrapose! ha
    have h : one.succ ≠ zero := succ_ne_zero one
    rw [← two_eq_succ_one, ← ha] at h
    apply le_mul_right at h
    rw [ha] at h
    apply le_two at h
    cases h with
    | inl hz =>
      rw [hz, zero_mul] at ha
      tauto
    | inr h =>
      cases h with
      | inl ho =>
        rw [ho]
      | inr ht =>
        rw [ht] at ha
        apply mul_right_eq_self at ha
        case ha =>
          tauto
        tauto

end Natural
