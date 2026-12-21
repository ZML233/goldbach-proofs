import Conjectures.TwinPrimes.OddtwinBoxSingleAuxiliary.Weight

namespace BoxSingle
open EightSecondProof Finset
open scoped Classical
noncomputable section

def piece (l e dY R : ℝ) (lam : ℕ → ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  let mass := fun U : Finset ↥(mLabels m) => ∑ x ∈ U, mWt n m x
  let valid := fun U : Finset ↥(mLabels m) =>
    (∀ x ∈ U, dY < mWt n m x) ∧ mass U ∈ Set.Ico l e
  let Vsum := fun U : Finset ↥(mLabels m) =>
    ∑ V : Finset ↥(mLabels m),
      if V.Nonempty ∧ Disjoint V U ∧ mass V ≤ R/2 then
        (-1:ℝ)^V.card * lam (∑ x ∈ V, x.1.1) else 0
  ∑ U : Finset ↥(mLabels m), if valid U then
    (mass U-425/1000) * (-1:ℝ)^Uᶜ.card * (2 * Vsum U) else 0

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- At most one pair in each union can contribute.
private lemma sum_by_union (P : ι → Prop) [DecidablePred P]
    (f : Finset ι → Finset ι → ℝ)
    (hf : ∀ U V, f U V ≠ 0 → Disjoint V U ∧ (∀ x ∈ U, P x) ∧ (∀ x ∈ V, ¬ P x)) :
    (∑ U, ∑ V, f U V) = ∑ S : Finset ι, f (S.filter P) (S \ S.filter P) := by
  rw [← Finset.sum_product' univ univ f,
    ← Finset.sum_fiberwise _ (fun p : Finset ι × Finset ι => p.1 ∪ p.2)]
  refine sum_congr rfl fun S _ => ?_
  have hS : S.filter P ∪ (S \ S.filter P) = S := union_sdiff_of_subset (filter_subset _ _)
  have hmem : (S.filter P, S \ S.filter P) ∈
      (univ ×ˢ univ).filter (fun p : Finset ι × Finset ι => p.1 ∪ p.2 = S) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hS⟩
  rw [sum_eq_single_of_mem _ hmem]
  rintro ⟨U,V⟩ hUV hne
  have h : U ∪ V = S := (mem_filter.mp hUV).2
  by_contra hn
  obtain ⟨hd,hu,hv⟩ := hf U V hn
  have he : S.filter P = U := by
    ext x
    rw [← h, mem_filter, mem_union]
    exact ⟨fun hx => hx.1.resolve_right (fun ht => hv x ht hx.2),
      fun hx => ⟨Or.inl hx, hu x hx⟩⟩
  have he' : S \ S.filter P = V := by
    rw [he, ← h]
    ext x
    rw [mem_sdiff, mem_union]
    exact ⟨fun hx => hx.1.resolve_left hx.2,
      fun hx => ⟨Or.inr hx, Finset.disjoint_left.mp hd hx⟩⟩
  exact hne (Prod.ext he.symm he'.symm)

private lemma split_sign {U S : Finset ι} (h : U ⊆ S) :
    (-1:ℝ)^Uᶜ.card * (-1:ℝ)^(S \ U).card = (-1:ℝ)^Sᶜ.card := by
  have hc : Uᶜ.card = Sᶜ.card + (S \ U).card := by
    rw [card_compl, card_compl, card_sdiff_of_subset h]
    have := card_le_card h
    have := card_le_univ S
    omega
  rw [hc, pow_add, mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one]
end

lemma piece_eq (l e dY R : ℝ) (lam : ℕ → ℝ) (n : ℕ) (m : Multiset ℕ)
    (hRd : R/2 < dY) :
    piece l e dY R lam n m =
      ∑ S : Finset ↥(mLabels m),
        BoxSingle.mark l e dY R lam n (fun x : ↥(mLabels m) => x.1.1) S * (-1:ℝ)^Sᶜ.card := by
  let mass := fun U : Finset ↥(mLabels m) => ∑ x ∈ U, mWt n m x
  let P := fun x : ↥(mLabels m) => dY < mWt n m x
  let valid := fun U : Finset ↥(mLabels m) => (∀ x ∈ U, P x) ∧ mass U ∈ Set.Ico l e
  let small := fun U V : Finset ↥(mLabels m) =>
    V.Nonempty ∧ Disjoint V U ∧ mass V ≤ R/2
  let f := fun U V : Finset ↥(mLabels m) =>
    if valid U ∧ small U V then
      (mass U-425/1000) * (-1:ℝ)^Uᶜ.card * (2 * ((-1:ℝ)^V.card * lam (∑ x ∈ V, x.1.1)))
    else 0
  have hsum : piece l e dY R lam n m = ∑ U, ∑ V, f U V := by
    change (∑ U : Finset ↥(mLabels m), if valid U then
      (mass U-425/1000) * (-1:ℝ)^Uᶜ.card *
        (2 * ∑ V : Finset ↥(mLabels m),
          if small U V then (-1:ℝ)^V.card * lam (∑ x ∈ V, x.1.1) else 0)
      else 0) = _
    refine sum_congr rfl fun U _ => ?_
    by_cases hu : valid U
    · rw [if_pos hu, mul_sum, mul_sum]
      refine sum_congr rfl fun V _ => ?_
      by_cases hv : small U V <;> simp [f, hu, hv]
    simp [f, hu]
  have hf : ∀ U V, f U V ≠ 0 → Disjoint V U ∧ (∀ x ∈ U, P x) ∧ (∀ x ∈ V, ¬ P x) := by
    intro U V hn
    have h : valid U ∧ small U V := by
      by_contra h
      exact hn (if_neg h)
    refine ⟨h.2.2.1, h.1.1, ?_⟩
    intro x hx
    have hle : mWt n m x ≤ mass V :=
      single_le_sum (f := mWt n m) (fun i _ => by unfold mWt; positivity) hx
    exact not_lt.mpr (hle.trans (h.2.2.2.trans hRd.le))
  rw [hsum, sum_by_union P f hf]
  refine sum_congr rfl fun S _ => ?_
  let U := S.filter P
  let V := S \ U
  have hu : ∀ x ∈ U, P x := fun _ hx => (mem_filter.mp hx).2
  have hd : Disjoint V U := sdiff_disjoint
  change f U V =
    (if mass U ∈ Set.Ico l e ∧ V.Nonempty ∧ mass V ≤ R/2 then
      (mass U-425/1000) * (2 * lam (∑ x ∈ V, x.1.1)) else 0) * (-1:ℝ)^Sᶜ.card
  have he : (valid U ∧ small U V) ↔ mass U ∈ Set.Ico l e ∧ V.Nonempty ∧ mass V ≤ R/2 :=
    ⟨fun h => ⟨h.1.2, h.2.1, h.2.2.2⟩, fun h => ⟨⟨hu,h.1⟩,h.2.1,hd,h.2.2⟩⟩
  unfold f
  by_cases hm : mass U ∈ Set.Ico l e ∧ V.Nonempty ∧ mass V ≤ R/2
  · rw [if_pos (he.mpr hm), if_pos hm]
    have hs : (-1:ℝ)^Uᶜ.card * (-1:ℝ)^V.card = (-1:ℝ)^Sᶜ.card :=
      split_sign (show U ⊆ S from filter_subset _ _)
    rw [← hs]
    ring
  · rw [if_neg (mt he.mp hm), if_neg hm, zero_mul]

end
end BoxSingle
