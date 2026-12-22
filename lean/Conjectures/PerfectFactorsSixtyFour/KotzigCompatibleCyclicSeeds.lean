import Conjectures.PerfectFactorsSixtyFour.K70PerfectOneFactorization
import Conjectures.PerfectFactorsSixtyFour.K78PerfectOneFactorization

namespace CycRows
open PackedTour70

private lemma sameWalk (n r s v : ℕ) :
    walk n r s v = PackedTour78.walk n r s v := by
  induction n generalizing r s v with
  | zero => rfl
  | succ n ih => rw [walk, PackedTour78.walk, ih]; rfl

private lemma sameStep (n : ℕ) (rs : List ℕ) :
    step n rs = PackedTour78.step n rs := by
  funext i
  simp only [step,PackedTour78.step,sameWalk]
  rfl

private def rot (d v : ℕ) :=
  if v < d then (v+1) % d else if v < 2*d then d+(v+1) % d else v

private def back (d v : ℕ) :=
  if v < d then (v+d-1) % d else if v < 2*d then d+(v+d-1) % d else v

private def test (d : ℕ) (rs : List ℕ) : Bool :=
  let edge := fun r v => atV (rs.getD r 0) v
  (List.range (2*d+2)).all fun v =>
    decide (rot d v < 2*d+2) && (back d (rot d v) == v) &&
    (rot d (edge 0 v) == edge 0 (rot d v)) &&
    (List.range d).all fun j =>
      (rot d (edge (1+j) v) == edge (1+((j+1) % d)) (rot d v)) &&
      (rot d (edge (1+d+j) v) == edge (1+d+((j+1) % d)) (rot d v))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private lemma small : test 34 PackedTour70.rows = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private lemma large : test 38 PackedTour78.rows = true := by decide +kernel

private def idx {d : ℕ} (i : Option (Bool × Fin d)) : Fin (2*d+1) :=
  match i with
  | none => ⟨0, by omega⟩
  | some (false,j) => ⟨1+j.val,by omega⟩
  | some (true,j) => ⟨1+d+j.val,by omega⟩

private theorem idxBij (d : ℕ) : Function.Bijective (@idx d) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [Fintype.card_prod]⟩
  rintro (_|⟨_|_,i⟩) (_|⟨_|_,j⟩) h <;> simp [idx,Fin.ext_iff] at * <;> omega

private def Seeds (d : ℕ) (hd : 2 ≤ d) : Prop :=
  let V := Fin (2*d+2)
  let I := Option (Bool × Fin d)
  let good := fun (m : I → V → V) =>
    (∀ i x, m i (m i x) = x ∧ m i x ≠ x) ∧
    (∀ x y : V, x ≠ y → ∃ i, m i x = y ∧ ∀ j, m j x = y → i = j) ∧
    (∀ i j, i ≠ j → ∀ c : V → Bool, (∀ x, c (m i x) = c x) → (∀ x, c (m j x) = c x) → ∀ x y, c x = c y)
  ∃ (m : I → V → V) (t : V → V), good m ∧
  (∀ x y, t x = t y → x = y) ∧ (∀ y, ∃ x, t x = y) ∧
  (∀ x, t (m none x) = m none (t x)) ∧
  (∀ b (i : Fin d) x, t (m (some (b,i)) x) = m (some (b, ⟨(i.val+1) % d, Nat.mod_lt _ (by omega)⟩)) (t x))

private theorem buildSeed (d : ℕ) (hd : 2 ≤ d) (rs : List ℕ)
    (ok : (List.range (2*d+1)).all (step (2*d+2) rs) = true) (sym : test d rs = true) :
    Seeds d hd := by
  let V := Fin (2*d+2)
  let L := Fin (2*d+1)
  let row (i : L) := rs.getD i.val 0
  have ck (i : L) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp ok i.val (List.mem_range.mpr i.isLt))
  have hv (i : L) (x : V) :
      atV (row i) x.val < 2*d+2 ∧ x.val ≠ atV (row i) x.val ∧
      atV (row i) (atV (row i) x.val) = x.val := by
    have h := List.all_eq_true.mp (ck i).1 x.val (List.mem_range.mpr x.isLt)
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq] at h
    exact ⟨h.1.1,h.1.2,h.2⟩
  let F : L → V → V := fun i x => ⟨_,(hv i x).1⟩
  have hm (i : L) : Function.Involutive (F i) ∧ ∀ x, F i x ≠ x :=
    ⟨fun x => Fin.ext (hv i x).2.2,
      fun x h => (hv i x).2.1 (congrArg Fin.val h.symm)⟩
  have reach (i j : L) (hij : j < i) (c : V → Bool)
      (hi : ∀ x, c (F i x) = c x) (hj : ∀ x, c (F j x) = c x) :
      ∀ x, c x = c ⟨0,by omega⟩ := by
    have he : walk (2*d+2) (row i) (row j) 0 = 2^(2*d+2)-1 :=
      beq_iff_eq.mp (List.all_eq_true.mp (ck i).2 j.val (List.mem_range.mpr hij))
    intro x
    apply walk_inv c (2*d+2) (row i) (row j)
      (fun y => ⟨F i y,rfl,hi y⟩) (fun y => ⟨F j y,rfl,hj y⟩)
    change (walk (2*d+2) (row i) (row j) 0).testBit x.val = true
    rw [he,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true x.isLt
  have con (i j : L) (h : i ≠ j) (c : V → Bool)
      (hi : ∀ x, c (F i x) = c x) (hj : ∀ x, c (F j x) = c x) (x y : V) : c x = c y := by
    rcases lt_or_gt_of_ne h with h|h
    · exact (reach j i h c hj hi x).trans (reach j i h c hj hi y).symm
    · exact (reach i j h c hi hj x).trans (reach i j h c hi hj y).symm
  have st (x : V) := List.all_eq_true.mp sym x.val (List.mem_range.mpr x.isLt)
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at st
  let t : V → V := fun x => ⟨rot d x.val,(st x).1.1.1⟩
  have ti : Function.Injective t := by
    intro x y h
    apply Fin.ext
    exact (st x).1.1.2.symm.trans ((congrArg (back d) (congrArg Fin.val h)).trans (st y).1.1.2)
  refine ⟨fun i => F (idx i),t,⟨fun i x => ⟨(hm _).1 x,(hm _).2 x⟩,?_,?_⟩,fun _ _ h => ti h,
    Finite.surjective_of_injective ti,fun x => Fin.ext (st x).1.2,?_⟩
  · intro x y hxy
    obtain ⟨i,hi,huni⟩ := cover_all (by omega : 3 ≤ 2*d+2) rfl F hm con x y hxy
    obtain ⟨i,rfl⟩ := (idxBij d).2 i
    exact ⟨i,hi,fun j hj => (idxBij d).1 (huni (idx j) hj).symm⟩
  · exact fun i j h => con _ _ (fun e => h ((idxBij d).1 e))
  · intro b i x
    have hs := (st x).2 i.val (List.mem_range.mpr i.isLt)
    cases b
    · exact Fin.ext hs.1
    · exact Fin.ext hs.2

end CycRows

theorem Conjectures.PerfectFactorsSixtyFour.KotzigCompatibleCyclicSeeds : (by
  classical
  exact (
  ∀ (d : Nat) (hd : 2 ≤ d),
  let V := Fin (2*d+2)
  let I := Option (Bool × Fin d)
  let good := fun (m : I → V → V) =>
    (∀ i x, m i (m i x) = x ∧ m i x ≠ x) ∧
    (∀ x y : V, x ≠ y → ∃ i, m i x = y ∧ ∀ j, m j x = y → i = j) ∧
    (∀ i j, i ≠ j → ∀ c : V → Bool, (∀ x, c (m i x) = c x) → (∀ x, c (m j x) = c x) → ∀ x y, c x = c y)
  (d = 34 ∨ d = 38) → ∃ (m : I → V → V) (t : V → V), good m ∧
  (∀ x y, t x = t y → x = y) ∧ (∀ y, ∃ x, t x = y) ∧
  (∀ x, t (m none x) = m none (t x)) ∧
  (∀ b (i : Fin d) x, t (m (some (b,i)) x) = m (some (b, ⟨(i.val+1) % d, Nat.mod_lt _ (by omega)⟩)) (t x)))) := by
  classical
  intro d hd V I good h
  rcases h with rfl|rfl
  · exact CycRows.buildSeed 34 hd PackedTour70.rows PackedTour70.verified CycRows.small
  · refine CycRows.buildSeed 38 hd PackedTour78.rows ?_ CycRows.large
    rw [CycRows.sameStep]
    exact PackedTour78.verified
