import Conjectures.Erdos.P114.M0472
import Mathlib.Analysis.Polynomial.Basic
noncomputable section
open MeasureTheory Set Polynomial
open scoped ENNReal
namespace EHP
theorem positive_samples_measure_lower (F : ℝ → ℝ) (hF : Continuous F)
    (a w : ℝ) (hw : 0 < w) (m : ℕ) (s : Finset ℕ)
    (hs : s ⊆ Finset.range m) (Z : Finset ℝ)
    (hZ : ∀ x ∈ Ioc a (a+(m:ℝ)*w), F x=0 → x∈Z)
    (hpos : ∀ k∈s, 0<F (a+(k:ℝ)*w)) :
    ENNReal.ofReal (((s.card-Z.card:ℕ):ℝ)*w) ≤
      volume ({x : ℝ | 0<F x} ∩ Ioc a (a+(m:ℝ)*w)) := by
  classical
  let left (k : ℕ) := a+(k:ℝ)*w
  let cell (k : ℕ) := Ioc (left k) (left k+w)
  have hsep {k j : ℕ} (hk : k<j) : left k+w ≤ left j := by
    have hh : (k:ℝ)+1≤j := by exact_mod_cast hk
    dsimp [left]
    linarith only [mul_le_mul_of_nonneg_right hh hw.le]
  have hd {k j : ℕ} (hk : k≠j) : Disjoint (cell k) (cell j) := by
    rcases lt_or_gt_of_ne hk with h|h
    · exact Ioc_disjoint_Ioc_of_le (hsep h)
    · exact (Ioc_disjoint_Ioc_of_le (hsep h)).symm
  have hsub {k : ℕ} (hk : k∈s) : cell k ⊆ Ioc a (a+(m:ℝ)*w) := by
    intro x hx
    have hl : a≤left k := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hw.le)
    exact ⟨hl.trans_lt hx.1,hx.2.trans (hsep (Finset.mem_range.mp (hs hk)))⟩
  let good := s.filter fun k => ∀ x ∈ cell k, 0<F x
  have hgood : good ⊆ s := Finset.filter_subset _ _
  let bad := s \ good
  have hasZero {k : ℕ} (hk : k∈bad) : ∃ r ∈ cell k, r∈Z := by
    obtain ⟨hks,hkg⟩ := Finset.mem_sdiff.mp hk
    have hbad : ¬∀ x ∈ cell k, 0<F x := fun H => hkg (Finset.mem_filter.mpr ⟨hks,H⟩)
    push Not at hbad
    obtain ⟨y,hy,hFy⟩ := hbad
    obtain ⟨r,hr,hr0⟩ := intermediate_value_Icc' hy.1.le hF.continuousOn
      (show 0∈Icc (F y) (F (left k)) from ⟨hFy,(hpos k hks).le⟩)
    have hlr : left k < r := lt_of_le_of_ne hr.1 (by
      rintro he
      exact (hpos k hks).ne' (by change F (left k)=0; rw [he,hr0]))
    have hrc : r ∈ cell k := ⟨hlr,hr.2.trans hy.2⟩
    exact ⟨r,hrc,hZ r (hsub hks hrc) hr0⟩
  let pick (k : ℕ) : ℝ := if hk : k∈bad then (hasZero hk).choose else 0
  have hpick {k : ℕ} (hk : k∈bad) : pick k∈cell k ∧ pick k∈Z := by
    simpa only [pick,dite_eq_left hk] using (hasZero hk).choose_spec
  have hb : bad.card ≤ Z.card := Finset.card_le_card_of_injOn pick
    (fun _ hk => (hpick hk).2) (by
      intro k hk j hj he
      by_contra hn
      exact Set.disjoint_left.mp (hd hn) (hpick hk).1 (he ▸ (hpick hj).1))
  have hcard := Finset.card_sdiff_add_card_eq_card hgood
  change bad.card+good.card=s.card at hcard
  have hg : s.card-Z.card ≤ good.card := by omega
  have hmu : volume (⋃ k∈good, cell k) = ENNReal.ofReal ((good.card:ℝ)*w) := by
    rw [measure_biUnion_finset (fun _ _ _ _ h => hd h) (fun _ _ => measurableSet_Ioc)]
    simp only [cell,Real.volume_Ioc,add_sub_cancel_left,Finset.sum_const,nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    simp
  have inc : (⋃ k∈good, cell k) ⊆ {x : ℝ | 0<F x} ∩ Ioc a (a+(m:ℝ)*w) := by
    intro x hx
    obtain ⟨k,hk,hx⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨(Finset.mem_filter.mp hk).2 x hx,hsub (hgood hk) hx⟩
  calc
    _ ≤ ENNReal.ofReal ((good.card:ℝ)*w) := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hw.le)
    _ = _ := hmu.symm
    _ ≤ _ := measure_mono inc
theorem polynomial_positive_samples_lower (P : ℝ[X]) (a w : ℝ) (hw : 0<w)
    (m : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.range m)
    (hp : ∀ k∈s, 0<P.eval (a+(k:ℝ)*w)) :
    ENNReal.ofReal (((s.card-P.natDegree:ℕ):ℝ)*w) ≤
      volume ({x : ℝ | 0<P.eval x} ∩ Ioc a (a+(m:ℝ)*w)) := by
  classical
  by_cases hP : P=0
  · subst P
    have he : s=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun k hk => by simpa using hp k hk)
    simp [he]
  have hb := positive_samples_measure_lower P.eval P.continuous a w hw m s hs P.roots.toFinset
    (fun _ _ h => Multiset.mem_toFinset.mpr ((mem_roots hP).mpr h)) hp
  have hd := P.roots.toFinset_card_le.trans (card_roots' P)
  refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hw.le)) hb
  exact_mod_cast (show s.card-P.natDegree ≤ s.card-P.roots.toFinset.card by omega)
end EHP
