import Conjectures.Goldbach.TmShiftedTrialCore.Descent
namespace ShiftTrial
variable {T : Table} {w : Bool}

def first (n : ℕ) : C := (9,[false],O n [false])

theorem Rules.route (h : Rules T w) (n : ℕ) (hn : 1 ≤ n) :
    P T (first n) (result w n) (16*(n+1)^3-1) := by
  match n with
  | 0 => omega
  | 1 =>
    rw [result,if_pos rfl]
    exact (h.R9T [false] [false]).pad (by decide)
  | 2 =>
    rw [result,if_neg (by decide : (2:ℕ) ≠ 1),if_pos Nat.prime_two]
    exact (((h.R9T [false] [true,false]).join (h.R4T _ _)).join (h.R3F _ _)).pad (by decide)
  | a+3 =>
    obtain ⟨_,hu,_⟩ := factors (show 3 ≤ a+3 by omega)
    have p := (h.R9T [false] (O (a+2) [false])).join
      (h.R4T [true,false] (O (a+1) [false]))
    have p := p.join (h.next0 0 a)
    have g := h.descent (a+3) (by omega) (a+1) (by omega) (by omega)
    unfold start at g
    rw [show a+3-(a+1)-2=0 by omega,show a+1-1=a by omega] at g
    refine (p.join g).pad ?_
    apply Nat.le_sub_of_add_le
    unfold cost cap
    nlinarith [Nat.zero_le a, Nat.zero_le (a^2),Nat.zero_le (a^3)]

end ShiftTrial
