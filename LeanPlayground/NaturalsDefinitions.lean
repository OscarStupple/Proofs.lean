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

theorem one_eq_succ_zero   : one   = Natural.succ zero  := rfl
theorem two_eq_succ_one    : two   = Natural.succ one   := rfl
theorem three_eq_succ_two  : three = Natural.succ two   := rfl
theorem four_eq_succ_three : four  = Natural.succ three := rfl
theorem five_eq_succ_four  : five  = Natural.succ four  := rfl

def add : Natural → Natural → Natural := fun n m =>
  match n with
  |  Natural.zero => m
  |  Natural.succ n' => Natural.succ (add n' m)

instance instAdd : Add Natural where
  add := Natural.add

axiom add_zero (a : Natural) : a + zero = a

axiom add_succ (a b : Natural) :
  a + succ b = succ (a + b)

end Natural
