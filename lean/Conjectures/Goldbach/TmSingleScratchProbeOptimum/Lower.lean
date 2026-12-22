import Conjectures.Goldbach.TmSingleScratchProbeOptimum.Plan

namespace Scratch
variable {r k : ℕ} (P : Plan r k)

def L (s : Fin k) := ∃ t, read P.M s false = some (false,false,t)

theorem distinct (i : ℕ) (hi : i < r) : P.Y false i ≠ P.Y true i := by
  induction i with
  | zero => exact P.final
  | succ i ih =>
    intro e
    have f := P.back false (i+1) (by omega) hi
    rw [e,P.back true _ (by omega) hi] at f
    exact ih (by omega) ((congrArg (fun u => u.2.2) (Option.some.inj f)).symm)

theorem cover {u v : Fin k} {Y : Bool → Fin k} (hne : Y false ≠ Y true)
    (h : ∀ b, Y b = u ∨ Y b = v) {s : Fin k} (hs : s = u ∨ s = v) :
    ∃ b, Y b = s := by
  rcases h false with f|f <;> rcases h true with t|t <;> rcases hs with e|e <;>
    first | exact ⟨false,f.trans e.symm⟩ | exact ⟨true,t.trans e.symm⟩ |
      exact (hne (f.trans t.symm)).elim

set_option maxHeartbeats 900000 in
theorem three (hr : 5 ≤ r) :
    ∃ u v w, L P u ∧ L P v ∧ L P w ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  obtain ⟨x,hx⟩ := P.scratch
  have existsPair : ∃ j, 0 < j ∧ j+1 < r ∧ P.mark j = false ∧ P.mark (j+1) = false := by
    by_cases h : x ≤ 2
    · exact ⟨3,by omega,by omega,hx _ (by omega) (by omega),hx _ (by omega) (by omega)⟩
    · exact ⟨1,by omega,by omega,hx _ (by omega) (by omega),hx _ (by omega) (by omega)⟩
  obtain ⟨j,hj,hu,ej,ej'⟩ := existsPair
  have blank (b) (i) (hi : 0 < i) (hh : i < r) (e : P.mark i = false) :
      read P.M (P.Y b i) false = some (false,false,P.Y b (i-1)) := by
    have a := P.back b i hi hh; rw [e] at a; exact a
  let u := P.Y false j
  let v := P.Y true j
  have hu' : L P u := ⟨_,blank false j hj (by omega) ej⟩
  have hv' : L P v := ⟨_,blank true j hj (by omega) ej⟩
  have ne : u ≠ v := distinct P j (by omega)
  apply Classical.byContradiction
  intro bad
  let inS := fun s => s = u ∨ s = v
  have all (s) (hs : L P s) : inS s := by
    by_cases h : s = u
    · exact .inl h
    by_cases e : s = v
    · exact .inr e
    exact (bad ⟨u,v,s,hu',hv',hs,ne,Ne.symm h,Ne.symm e⟩).elim
  have inside (s) (h : inS s) : L P s := by
    rcases h with e|e
    · exact e.symm ▸ hu'
    · exact e.symm ▸ hv'
  have closed (s t) (eq : read P.M s false = some (false,false,t)) : inS t := by
    have u' (b) : read P.M (P.Y b (j+1)) false = some (false,false,P.Y b j) := by
      simpa using blank b (j+1) (by omega) hu ej'
    obtain ⟨b,rfl⟩ := cover (Y := fun b => P.Y b (j+1)) (distinct P _ hu)
      (fun b => all _ ⟨_,u' b⟩) (all _ ⟨t,eq⟩)
    rw [u' b] at eq
    have et : P.Y b j = t := congrArg (fun p => p.2.2) (Option.some.inj eq)
    rw [← et]; cases b
    · exact .inl rfl
    · exact .inr rfl
  cases h1 : P.mark 1 with
  | false =>
    have c := closed _ _ (blank false 1 (by omega) (by omega) h1)
    obtain ⟨t,ht⟩ := inside _ c
    change read P.M (P.Y false 0) false = _ at ht
    rw [P.halt] at ht; contradiction
  | true =>
    have h2 : P.mark 2 = false := by
      have : (1 : ℤ) = x := by
        apply Classical.byContradiction; intro n
        have e := hx 1 (by omega) (by exact_mod_cast n)
        rw [h1] at e; contradiction
      exact hx _ (by omega) (by omega)
    have mem (b) : inS (P.Y b 1) := closed _ _ (blank b 2 (by omega) (by omega) h2)
    obtain ⟨b,e⟩ := cover (Y := fun b => P.Y b 1) (distinct P 1 (by omega)) mem
      (all _ ⟨_,P.turn false⟩)
    have a := P.back b 1 (by omega) (by omega)
    rw [e,h1,P.turn] at a; simp at a

theorem fi {i j : ℕ} (hi : i ≤ r) (hj : j ≤ r) (e : P.F i = P.F j) : i = j := by
  induction hi using Nat.decreasingInduction generalizing j with
  | self =>
    rcases hj.eq_or_lt with eq|lt
    · exact eq.symm
    obtain ⟨w,h⟩ := P.go _ lt
    rw [← e,P.turn] at h; simp at h
  | of_succ i hi ih =>
    obtain ⟨w,h⟩ := P.go _ hi
    rw [e] at h
    rcases hj.eq_or_lt with eq|lt
    · rw [eq,P.turn] at h; simp at h
    obtain ⟨v,a⟩ := P.go _ lt
    rw [a] at h
    have u := ih lt ((congrArg (fun u => u.2.2) (Option.some.inj h)).symm)
    omega

theorem lower (hr : 5 ≤ r) (hp : Single r k) : r+5 ≤ k := by
  obtain ⟨D⟩ := extract hr hp
  obtain ⟨u,v,w,a,b,c,hab,hac,hbc⟩ := three D hr
  let Z := fun i : Bool ⊕ Unit => Sum.elim (fun t => if t then u else v) (fun _ => w) i
  have zi : Function.Injective Z := by
    rintro ((⟨⟩|⟨⟩)|⟨⟩) ((⟨⟩|⟨⟩)|⟨⟩) eq <;>
      simp [Z,hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc] at eq ⊢
  have zl (i) : L D (Z i) := by
    rcases i with (⟨⟩|⟨⟩)|⟨⟩
    · exact b
    · exact a
    · exact c
  let A := fun i : Bool => D.Y i 0
  have ai : Function.Injective A := by
    intro x y e; cases x <;> cases y <;> first | rfl | exact (D.final e).elim | exact (D.final e.symm).elim
  have fa (i : Fin r) (j) : D.F i.val ≠ A j := by
    intro e; obtain ⟨_,l⟩ := D.go _ i.isLt
    unfold A at e; rw [e,D.halt] at l; contradiction
  have fz (i : Fin r) (j) : D.F i.val ≠ Z j := by
    intro e; obtain ⟨_,l⟩ := D.go _ i.isLt; obtain ⟨_,q⟩ := zl j
    rw [e,q] at l; simp at l
  have az (i j) : A i ≠ Z j := by
    intro e; obtain ⟨_,q⟩ := zl j; unfold A at e
    rw [← e,D.halt] at q; contradiction
  let enc : (Fin r ⊕ Bool ⊕ Bool ⊕ Unit) → Fin k := Sum.elim (fun i => D.F i.val) (Sum.elim A Z)
  have inj : Function.Injective enc := by
    rintro (i|i|i) (j|j|j) e
    · exact congrArg Sum.inl (Fin.ext (fi D i.isLt.le j.isLt.le e))
    · exact (fa i j e).elim
    · exact (fz i j e).elim
    · exact (fa j i e.symm).elim
    · rw [ai e]
    · exact (az i j e).elim
    · exact (fz j i e.symm).elim
    · exact (az j i e.symm).elim
    · rw [zi e]
  simpa using Fintype.card_le_of_injective enc inj

end Scratch
