import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.RailSound

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

open HamOdd.Thin
variable {Q A : Type} {w : ℕ} [NeZero w] {v r : Perm A}
  {L : List Q} {paint : Q → ℤ}

namespace Track
lemma build (pos : 0 < L.length) (m : ℕ) (m₂ : 2 ≤ m) (me : Even m)
    (b : Bool) (fits : m + b.toNat < w)
    (stop : ∀ j (hj : j<L.length), j+1=L.length →
      (b=true → paint L[j]=paint L[0]) ∧ (b=false → paint L[0]=paint L[j]+1))
    (step : ∀ j (hj : j+1 < L.length), paint L[j+1]=paint L[j]+1 ∨ paint L[j]=paint L[j+1]+1) :
    ∃ T : Strip w, Track L T paint ∧ T.n=m+b.toNat ∧ T.more=b := by
  let s := (paint L[0] : Fin w) - (m : Fin w)
  let T : Strip w := ⟨s,m,m,m₂,me,le_rfl,b,fits,fun _ => rfl,0⟩
  refine ⟨T,⟨rfl,rfl,pos,?_,stop,step⟩,rfl,rfl⟩
  change (paint L[0] : Fin w) = s + m
  exact (sub_add_cancel _ _).symm

lemma big (B : Bands v r w) (even : Even B.t)
    (len : 2 ≤ L.length) (odd : Odd L.length)
    {F : ℕ → Prop} (s : Colors.spread (Colors.slots True L.length) F)
    (painted : ∀ j (hj : j < L.length), paint L[j] = Colors.walk True L.length F j) :
    ∃ T : Strip w, Track L T paint ∧ T.n+1=B.t ∧ T.more=true := by
  have large := B.large
  have e := Nat.even_iff.mp even
  have bd := Nat.le_of_dvd (NeZero.pos w) B.divides
  have stop (j) (hj : j<L.length) (hj' : j+1=L.length) :
      (true=true → paint L[j]=paint L[0]) ∧ (true=false → paint L[0]=paint L[j]+1) := by
    rw [painted,painted,Colors.walk_last len hj' F]
    simp
  have steps (j) (hj : j+1<L.length) : paint L[j+1]=paint L[j]+1 ∨ paint L[j]=paint L[j+1]+1 := by
    rw [painted,painted]
    exact Colors.walk_step s (fun _ => odd) hj
  obtain ⟨T,t,h,u⟩ := build (w:=w) (by omega) (B.t-2) (by omega) (by rw [Nat.even_iff]; omega)
    true (by simp; omega) stop steps
  exact ⟨T,t,by simp at h; omega,u⟩

lemma small [DecidableEq Q] (B : Bands v r w) (hw : Even w) (odd : Odd B.t)
    (len : 0 < L.length) (nd : L.Nodup) :
    ∃ (T : Strip w) (f : Q → ℤ), Track L T f ∧ (T.n+1=B.t ∨ T.n=B.t ∧ Odd B.t) ∧
      ∀ x, f x=0 ∨ f x=1 := by
  let f (x : Q) : ℤ := if Even (L.idxOf x) then 1 else 0
  have eq (j) (hj : j<L.length) : f L[j] = if Even j then 1 else 0 := by
    unfold f
    rw [nd.idxOf_getElem]
  let b := decide (Odd L.length)
  have stop (j) (hj : j<L.length) (hj' : j+1=L.length) :
      (b=true → f L[j]=f L[0]) ∧ (b=false → f L[0]=f L[j]+1) := by
    rw [eq,eq]
    simp only [b,decide_eq_true_eq,decide_eq_false_iff_not,Nat.odd_iff,Nat.even_iff]
    split_ifs <;> omega
  have steps (j) (hj : j+1<L.length) : f L[j+1]=f L[j]+1 ∨ f L[j]=f L[j+1]+1 := by
    rw [eq,eq]
    simp only [Nat.even_add_one]
    split_ifs <;> omega
  have large := B.large
  have e := Nat.odd_iff.mp odd
  have htw := odd_room odd B.divides hw
  obtain ⟨T,t,h,_⟩ := build (w:=w) len (B.t-1) (by omega) (by rw [Nat.even_iff]; omega)
    b (by cases b <;> simp <;> omega) stop steps
  refine ⟨T,f,t,?_,?_⟩
  · cases hb : b
    · left; simp [hb] at h; omega
    right; exact ⟨by simp [hb] at h; omega,odd⟩
  intro y
  unfold f
  split <;> simp

end Track

end EvenLift
