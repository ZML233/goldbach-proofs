import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.Bounded
import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.MiddleBase
import Mathlib.Data.Nat.ModEq

namespace Drift.Middle
open Finset GN06.Translate.Bounded
open scoped Classical
noncomputable section

variable {P A : Finset ℕ} {T : ℕ → Finset ℕ} {a y W q : ℕ}

def sheet (P : Finset ℕ) (T : ℕ → Finset ℕ) : Sheet ℕ :=
  ⟨P,fun p q v => ∀ z ∈ T p, (v + z) % q ≠ 0⟩

theorem factor_loss {p : ℕ} (hT : (T p).card ≤ 7) :
    q ≤ ((sheet P T).factor range p q).card + 7 := by
  let R (z : ℕ) := (range q).filter (fun v => (v+z) % q = 0)
  have hc (z : ℕ) : (R z).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨hu,he⟩ := mem_filter.mp hu
    obtain ⟨hv,he'⟩ := mem_filter.mp hv
    have hh : u+z ≡ v+z [MOD q] := he.trans he'.symm
    exact (Nat.ModEq.add_right_cancel (Nat.ModEq.refl z) hh).eq_of_lt_of_lt
      (mem_range.mp hu) (mem_range.mp hv)
  have hs : range q ⊆ (sheet P T).factor range p q ∪ (T p).biUnion R := by
    intro v hv
    by_cases h : ∀ z ∈ T p, (v+z) % q ≠ 0
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,h⟩)
    push Not at h
    obtain ⟨z,hz,h⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hv,h⟩⟩)
  have hc' : ((T p).biUnion R).card ≤ 7 := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (fun z _ => hc z)).trans
    simpa using hT
  exact (card_range q).symm.le.trans ((card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add le_rfl hc')))

theorem progression (hA : A ⊆ Ioc a (a+W))
    (hh : ∀ p ∈ A, ∀ r ∈ A, p ≡ r [MOD q]) : A.card ≤ W / q + 1 := by
  suffices A.card ≤ (range (W/q+1)).card by simpa using this
  refine card_le_card_of_injOn (fun p => (p-a)/q) ?_ ?_
  · intro p hp
    obtain ⟨_,hw⟩ := mem_Ioc.mp (hA hp)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  intro p hp r hr he
  obtain ⟨hp',_⟩ := mem_Ioc.mp (hA hp)
  obtain ⟨hr',_⟩ := mem_Ioc.mp (hA hr)
  have hm : (p-a) % q = (r-a) % q :=
    Nat.ModEq.sub hp'.le hr'.le (hh p hp r hr) (Nat.ModEq.refl a)
  change (p-a)/q = (r-a)/q at he
  have hu := Nat.mod_add_div (p-a) q
  rw [hm,he,Nat.mod_add_div] at hu
  omega

/-- For each of nineteen offsets there are at most two residue classes
    of labels which hit a given forbidden residue. -/
theorem affected (hP : P ⊆ Ioc a (a+W))
    (hy : ∀ p ∈ P, p + 20 ≤ y)
    (hT : ∀ p ∈ P, ∀ z ∈ T p, ∃ u ∈ Icc 2 20,
      z = y + p - 11 + u ∨ z = y - p - 11 + u) (q v : ℕ) :
    ((sheet P T).bad q v).card ≤ 38 * (W/q + 1) := by
  let R (u : ℕ) := P.filter (fun p => v+y+u+p ≡ 11 [MOD q])
  let L (u : ℕ) := P.filter (fun p => p+11 ≡ v+y+u [MOD q])
  have hs : (sheet P T).bad q v ⊆ (Icc 2 20).biUnion (fun u => R u ∪ L u) := by
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    change p ∈ P at hp
    change ¬∀ z ∈ T p, (v+z) % q ≠ 0 at h
    push Not at h
    obtain ⟨z,hz,h⟩ := h
    have he : v+z ≡ 0 [MOD q] := h.trans (Nat.zero_mod q).symm
    obtain ⟨u,hu,hr⟩ := hT _ hp _ hz
    have ha := hy p hp
    refine mem_biUnion.mpr ⟨u,hu,?_⟩
    rcases hr with hr | hr
    · refine mem_union_left _ (mem_filter.mpr ⟨hp,?_⟩)
      rw [show v+y+u+p = v+z+11 by omega]
      simpa using he.add_right 11
    · refine mem_union_right _ (mem_filter.mpr ⟨hp,?_⟩)
      rw [show v+y+u = v+z+(p+11) by omega]
      simpa using he.symm.add_right (p+11)
  have hc (u : ℕ) : (R u ∪ L u).card ≤ (W/q+1)+(W/q+1) := by
    apply (card_union_le _ _).trans
    apply Nat.add_le_add
    · refine progression (Subset.trans (filter_subset _ _) hP) ?_
      intro p hp r hr
      exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl (v+y+u))
        ((mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm)
    · refine progression (Subset.trans (filter_subset _ _) hP) ?_
      intro p hp r hr
      exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 11)
        ((mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm)
  apply (card_le_card hs).trans (card_biUnion_le.trans ?_)
  apply (sum_le_sum (fun u _ => hc u)).trans
  rw [sum_const,smul_eq_mul,Nat.card_Icc]
  omega

end
end Drift.Middle
