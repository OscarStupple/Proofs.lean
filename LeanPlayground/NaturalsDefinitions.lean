-- # Definitions

inductive Natural where
| zero : Natural
| succ : Natural → Natural
deriving Nonempty

def zero  : Natural := Natural.zero
def one   : Natural := Natural.succ zero
def two   : Natural := Natural.succ one
def three : Natural := Natural.succ two
def four  : Natural := Natural.succ three
def five  : Natural := Natural.succ four

namespace Natural

-- predecessors
def pred : Natural -> Natural
| zero => zero -- sorry
| succ n => n

-- addition
def add : Natural → Natural → Natural := fun n m =>
  match m with
  |  zero => n
  |  succ m' => succ (add n m')

instance instAdd : Add Natural where
  add := Natural.add

-- multiplication
def mul : Natural → Natural → Natural := fun n m =>
  match m with
  |  zero => zero
  |  succ m' => add (mul n m') n

instance instMul : Mul Natural where
  mul := Natural.mul

-- powers
def pow : Natural → Natural → Natural := fun n m =>
  match m with
  |  zero => one
  |  succ m' => mul (pow n m') n

instance instPow : HPow Natural Natural Natural where
  hPow := Natural.pow

-- ≤
def le (a b : Natural) : Prop :=
  ∃ c : Natural, b = a + c

instance instLE : LE Natural where
  le := Natural.le

-- prime

def is_prime (p : Natural) : Prop :=
  two ≤ p ∧                            -- 'a prime number is a natural number greater than 1 ...'
  ∀ a b : Natural, a ≠ one ∧ b ≠ one → a * b ≠ p  -- '... that is not the product of two smaller natural numbers'

-- # Axioms:

-- successors

theorem one_eq_succ_zero   : one   = Natural.succ zero  := rfl
theorem two_eq_succ_one    : two   = Natural.succ one   := rfl
theorem three_eq_succ_two  : three = Natural.succ two   := rfl
theorem four_eq_succ_three : four  = Natural.succ three := rfl
theorem five_eq_succ_four  : five  = Natural.succ four  := rfl

theorem zero_ne_succ (n : Natural) : zero ≠ succ n := by
  intro h
  cases h

-- predecessors

theorem pred_succ (n : Natural)   : pred (succ n) = n         := rfl

-- addition

theorem add_zero (a : Natural)    : a + zero = a              := rfl

theorem add_succ (a b : Natural)  : a + succ b = succ (a + b) := rfl

-- multiplication

theorem mul_zero (a : Natural)    : a * zero = zero           := rfl

theorem mul_succ (a b : Natural)  : a * succ b = a * b + a    := rfl

-- powers

theorem pow_zero (a : Natural)    : a ^ zero = one            := rfl

theorem pow_succ (a b : Natural)  : a ^ succ b = a ^ b * a    := rfl


end Natural
