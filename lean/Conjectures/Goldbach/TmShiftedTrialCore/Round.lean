import Conjectures.Goldbach.TmShiftedTrialCore.Steps
namespace ShiftTrial
variable {T : Table} {w : Bool}

def check (z b a : ℕ) : C := (10,home (z+1),tailB b a)
def enter (z d : ℕ) : C := (3,home (z+2),O d [false])
def cap (n : ℕ) := 6*(n+1)
def start (n d : ℕ) := pass (n-d-2) 1 (d-1) 0

namespace Rules
variable (h : Rules T w)
include h

theorem cycleP (n d t z b a : ℕ) (hd : d = b+a+1) (hn : t+z+d+1 = n) :
    ∃ i j : ℕ, d = i+j+1 ∧ (d ∣ t+a+2 ↔ d ∣ j+2) ∧
      P T (pass t z b a) (pass 0 (t+z) i j) (t*cap n) := by
  induction t generalizing z b a with
  | zero =>
    rw [zero_add,zero_add,zero_mul]
    exact ⟨b,a,hd,Iff.rfl,P.refl _⟩
  | succ t ih =>
    cases b with
    | zero =>
      obtain ⟨i,j,he,hm,p⟩ := ih (z+1) a 0 (by omega) (by omega)
      refine ⟨i,j,he,?_,?_⟩
      · rw [show t+1+a+2 = d+(t+0+2) by omega,Nat.dvd_add_right (dvd_refl _)]
        exact hm
      · rw [show t.succ + z = t+(z+1) by omega]
        exact ((h.wrap t z a).join p).pad (by rw [Nat.succ_mul t (cap n)]; unfold cap; omega)
    | succ b =>
      obtain ⟨i,j,he,hm,p⟩ := ih (z+1) b (a+1) (by omega) (by omega)
      refine ⟨i,j,he,?_,?_⟩
      · rwa [show t+1+a+2 = t+(a+1)+2 by omega]
      · rw [show t.succ + z = t+(z+1) by omega]
        exact ((h.advance t z b a).join p).pad (by rw [Nat.succ_mul t (cap n)]; unfold cap; omega)

theorem finish (z b a : ℕ) : P T (pass 0 z b a) (check z b a) (z+2) := by
  have p := (h.R8F [] (Z z (true::tailB b a))).join
    (rightScan h.r0f (by decide) (by decide) z [false] (true::tailB b a))
  exact (p.join (h.R0T _ _)).pad (by omega)

theorem next0 (z a : ℕ) : P T (enter z (a+1)) (pass z 1 a 0) (2*a+5) := by
  have p := (h.R3T (mid z 0) (O a [false])).join
    (rightScan h.r1t (by decide) (by decide) a (false::mid z 0) [false])
  rw [show seg false a (false :: mid z 0) = Z (a+1) (mid z 0) from push false a _] at p
  exact (p.join (h.atEnd z 0 a)).pad (by omega)

theorem nextLong (z b a : ℕ) :
    P T (check z (b+2) a) (pass z 1 (a+b+1) 0) (2*(a+b)+8) := by
  have p := (h.R10F (home (z+1)) (tailB (b+1) a)).join (h.R2F _ (tailB b a))
  have p := p.join (rightScan h.r13f (by decide) (by decide) b
    (false::mid z 0) (O (a+1) [false]))
  have p := p.join (h.R13T _ (O a [false]))
  have p := p.join (rightScan h.r1t (by decide) (by decide) a
    (false::Z b (false::mid z 0)) [false])
  have hz : seg false a (false::Z b (false::mid z 0)) = Z (a+b+1+1) (mid z 0) := by
    rw [show Z b (false :: mid z 0) = Z (b+1) (mid z 0) from push false b _]
    exact (seg_add false a (b+1+1) _).trans (by rw [show a+(b+1+1)=a+b+1+1 by omega])
  rw [hz] at p
  exact (p.join (h.atEnd z 0 (a+b+1))).pad (by omega)

theorem trial (n d : ℕ) (hd : 1 ≤ d) (hn : d+2 ≤ n) :
    ∃ b a : ℕ, d = b+a+1 ∧ (d ∣ n ↔ d ∣ a+2) ∧
      P T (start n d) (check (n-d-1) b a) ((n+1)*cap n) := by
  obtain ⟨b,a,he,hm,p⟩ := h.cycleP n d (n-d-2) 1 (d-1) 0 (by omega) (by omega)
  refine ⟨b,a,he,?_,?_⟩
  · rw [← hm]
    exact (show d ∣ n ↔ d ∣ d+(n-d-2+0+2) by rw [show d+(n-d-2+0+2) = n by omega]).trans
      (Nat.dvd_add_right (dvd_refl _))
  · rw [show n-d-2+1=n-d-1 by omega] at p
    exact (p.join (h.finish _ _ _)).pad (by
      rw [Nat.succ_mul]
      have hle := Nat.mul_le_mul_right (cap n) (show n-d-2 ≤ n by omega)
      unfold cap at *
      omega)

end Rules
end ShiftTrial
