import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset

private def Valid (P N : Finset ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  (∀ e ∈ S, e.1 ∈ P ∧ e.2 ∈ N ∧ e.1 < e.2) ∧
  (∀ e ∈ S, ∀ f ∈ S, (e.1 = f.1 ∨ e.2 = f.2) → e = f)

private def Stable (P N : Finset ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ x ∈ P, ∀ y ∈ N, x < y →
    ∃ e ∈ S, (e.1 = x ∧ e.2 ≤ y) ∨ (e.2 = y ∧ x ≤ e.1)

open scoped BigOperators

private def low (P : Finset ℕ) (t : ℕ) : Finset ℕ := P.filter (fun x => x < t)
private def high (N : Finset ℕ) (t : ℕ) : Finset ℕ := N.filter (fun y => t ≤ y)
private def fstLow (S : Finset (ℕ × ℕ)) (t : ℕ) : Finset (ℕ × ℕ) := S.filter (fun e => e.1 < t)
private def fstHigh (S : Finset (ℕ × ℕ)) (t : ℕ) : Finset (ℕ × ℕ) := S.filter (fun e => t ≤ e.1)

private theorem splitByFst (S : Finset (ℕ × ℕ)) (t : ℕ) :
    S.card = (fstLow S t).card + (fstHigh S t).card := by
  symm
  simpa only [fstLow,fstHigh,not_lt] using
    (card_filter_add_card_filter_not (s := S) (fun e => e.1 < t))

private theorem lowProjection {P N : Finset ℕ} {S : Finset (ℕ × ℕ)}
    (hv : Valid P N S) (t : ℕ) :
    (fstLow S t).card = ((fstLow S t).image Prod.fst).card ∧
      (fstLow S t).image Prod.fst ⊆ low P t := by
  constructor
  · symm
    exact card_image_of_injOn fun e he f hf h =>
      hv.2 e (mem_filter.mp he).1 f (mem_filter.mp hf).1 (Or.inl h)
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨(hv.1 e (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩

private theorem highProjection {P N : Finset ℕ} {S : Finset (ℕ × ℕ)}
    (hv : Valid P N S) (t : ℕ) :
    (fstHigh S t).card = ((fstHigh S t).image Prod.snd).card ∧
      (fstHigh S t).image Prod.snd ⊆ high N t := by
  constructor
  · symm
    exact card_image_of_injOn fun e he f hf h =>
      hv.2 e (mem_filter.mp he).1 f (mem_filter.mp hf).1 (Or.inr h)
  · intro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    have hh := hv.1 e (mem_filter.mp he).1
    exact mem_filter.mpr ⟨hh.2.1,(mem_filter.mp he).2.trans hh.2.2.le⟩

private theorem cutBound {P N : Finset ℕ} {S : Finset (ℕ × ℕ)}
    (hv : Valid P N S) (t : ℕ) : S.card ≤ (low P t).card + (high N t).card := by
  rw [splitByFst S t, (lowProjection hv t).1, (highProjection hv t).1]
  exact add_le_add (card_le_card (lowProjection hv t).2) (card_le_card (highProjection hv t).2)

private theorem cutExact {P N : Finset ℕ} {S : Finset (ℕ × ℕ)}
    (hv : Valid P N S) (t : ℕ)
    (hL : ∀ x ∈ low P t, ∃ e ∈ S, e.1 = x ∧ e.2 < t)
    (hR : ∀ y ∈ high N t, ∃ e ∈ S, e.2 = y) :
    S.card = (low P t).card + (high N t).card := by
  have h₁ : (fstLow S t).image Prod.fst = low P t := by
    apply Subset.antisymm (lowProjection hv t).2
    intro x hx
    obtain ⟨e,he,h1,h2⟩ := hL x hx
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,h1.symm ▸ (mem_filter.mp hx).2⟩,h1⟩
  have h₂ : (fstHigh S t).image Prod.snd = high N t := by
    apply Subset.antisymm (highProjection hv t).2
    intro y hy
    obtain ⟨e,he,h2⟩ := hR y hy
    have ht : t ≤ e.1 := by
      apply le_of_not_gt
      intro hx
      obtain ⟨f,hf,h1,hlt⟩ := hL e.1 (mem_filter.mpr ⟨(hv.1 e he).1,hx⟩)
      have hfEq := hv.2 f hf e he (Or.inl h1)
      have : e.2 < t := hfEq ▸ hlt
      exact (not_le_of_gt this) (h2.symm ▸ (mem_filter.mp hy).2)
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨he,ht⟩,h2⟩
  rw [splitByFst S t, (lowProjection hv t).1, (highProjection hv t).1, h₁, h₂]

private theorem stableCut {P N : Finset ℕ} {S : Finset (ℕ × ℕ)}
    (hd : Disjoint P N) (hv : Valid P N S) (hs : Stable P N S) :
    ∃ t, S.card = (low P t).card + (high N t).card := by
  let U := N \ S.image Prod.snd
  by_cases h : U.Nonempty
  · let y := U.max' h
    have hy := mem_sdiff.mp (U.max'_mem h)
    refine ⟨y+1, cutExact hv (y+1) ?_ ?_⟩
    · intro x hx
      have hxP := (mem_filter.mp hx).1
      have hxLT := (mem_filter.mp hx).2
      have hne : x ≠ y := fun he => disjoint_left.mp hd hxP (he.symm ▸ hy.1)
      have hxy : x < y := by omega
      obtain ⟨e,he,hc⟩ := hs x hxP y hy.1 hxy
      rcases hc with hc | hc
      · exact ⟨e,he,hc.1,by omega⟩
      · exact (hy.2 (mem_image.mpr ⟨e,he,hc.1⟩)).elim
    · intro z hz
      have hzz := mem_filter.mp hz
      have hzimg : z ∈ S.image Prod.snd := by
        by_contra hn
        have hzU : z ∈ U := mem_sdiff.mpr ⟨hzz.1,hn⟩
        have hle : z ≤ y := U.le_max' z hzU
        omega
      exact mem_image.mp hzimg
  · refine ⟨0,cutExact hv 0 ?_ ?_⟩
    · intro x hx
      exact (Nat.not_lt_zero x (mem_filter.mp hx).2).elim
    · intro y hy
      have hyI : y ∈ S.image Prod.snd := by
        by_contra hn
        exact h ⟨y,mem_sdiff.mpr ⟨(mem_filter.mp hy).1,hn⟩⟩
      exact mem_image.mp hyI

private theorem stableMax {P N : Finset ℕ} {S T : Finset (ℕ × ℕ)}
    (hd : Disjoint P N) (hv : Valid P N S) (hs : Stable P N S) (ht : Valid P N T) :
    T.card ≤ S.card := by
  obtain ⟨t, h₁⟩ := stableCut hd hv hs
  exact (cutBound ht t).trans_eq h₁.symm


private def insideLow (S : Finset (ℕ × ℕ)) (t : ℕ) : Finset (ℕ × ℕ) :=
  S.filter (fun e => e.2 < t)

private def across (S : Finset (ℕ × ℕ)) (t : ℕ) : Finset (ℕ × ℕ) :=
  S.filter (fun e => e.1 < t ∧ t ≤ e.2)

private theorem restrictLowV {P N : Finset ℕ} {S : Finset (ℕ × ℕ)} (hv : Valid P N S) (t : ℕ) :
    Valid (low P t) (low N t) (insideLow S t) := by
  constructor
  · intro e he
    have h := mem_filter.mp he
    have hd := hv.1 e h.1
    exact ⟨mem_filter.mpr ⟨hd.1,hd.2.2.trans h.2⟩,
      mem_filter.mpr ⟨hd.2.1,h.2⟩,hd.2.2⟩
  · intro e he f hf h
    exact hv.2 e (mem_filter.mp he).1 f (mem_filter.mp hf).1 h

private theorem restrictHighV {P N : Finset ℕ} {S : Finset (ℕ × ℕ)} (hv : Valid P N S) (t : ℕ) :
    Valid (high P t) (high N t) (fstHigh S t) := by
  constructor
  · intro e he
    have h := mem_filter.mp he
    have hd := hv.1 e h.1
    exact ⟨mem_filter.mpr ⟨hd.1,h.2⟩,
      mem_filter.mpr ⟨hd.2.1,h.2.trans hd.2.2.le⟩,hd.2.2⟩
  · intro e he f hf h
    exact hv.2 e (mem_filter.mp he).1 f (mem_filter.mp hf).1 h

private theorem restrictLowS {P N : Finset ℕ} {S : Finset (ℕ × ℕ)} (hs : Stable P N S) (t : ℕ) :
    Stable (low P t) (low N t) (insideLow S t) := by
  intro x hx y hy hxy
  have hx' := mem_filter.mp hx
  have hy' := mem_filter.mp hy
  obtain ⟨e,he,h⟩ := hs x hx'.1 y hy'.1 hxy
  have hlt : e.2 < t := h.elim (fun h => h.2.trans_lt hy'.2) (fun h => h.1.symm ▸ hy'.2)
  exact ⟨e,mem_filter.mpr ⟨he,hlt⟩,h⟩

private theorem restrictHighS {P N : Finset ℕ} {S : Finset (ℕ × ℕ)} (hs : Stable P N S) (t : ℕ) :
    Stable (high P t) (high N t) (fstHigh S t) := by
  intro x hx y hy hxy
  have hx' := mem_filter.mp hx
  have hy' := mem_filter.mp hy
  obtain ⟨e,he,h⟩ := hs x hx'.1 y hy'.1 hxy
  have hge : t ≤ e.1 := h.elim (fun h => h.1.symm ▸ hx'.2) (fun h => hx'.2.trans h.2)
  exact ⟨e,mem_filter.mpr ⟨he,hge⟩,h⟩

private theorem splitAtBoth {P N : Finset ℕ} {S : Finset (ℕ × ℕ)} (hv : Valid P N S) (t : ℕ) :
    S.card = (insideLow S t).card + (across S t).card + (fstHigh S t).card := by
  have h₁ : (fstLow S t).filter (fun e => e.2 < t) = insideLow S t := by
    ext e
    simp only [fstLow,insideLow,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,
      fun h => ⟨⟨h.1,(hv.1 e h.1).2.2.trans h.2⟩,h.2⟩⟩
  have h₂ : (fstLow S t).filter (fun e => ¬ e.2 < t) = across S t := by
    ext e
    simp only [fstLow,across,mem_filter,not_lt]
    tauto
  have h := card_filter_add_card_filter_not (s := fstLow S t) (fun e => e.2 < t)
  rw [h₁,h₂] at h
  rw [splitByFst S t, h]

private theorem dominance {P N : Finset ℕ} {S T : Finset (ℕ × ℕ)}
    (hd : Disjoint P N) (hv : Valid P N S) (hs : Stable P N S)
    (ht : Valid P N T) (hcard : S.card = T.card) :
    ∀ t : ℕ, (across S t).card ≤ (across T t).card := by
  intro t
  have hdL : Disjoint (low P t) (low N t) := hd.mono (filter_subset _ _) (filter_subset _ _)
  have hdH : Disjoint (high P t) (high N t) := hd.mono (filter_subset _ _) (filter_subset _ _)
  have hL := stableMax hdL (restrictLowV hv t) (restrictLowS hs t) (restrictLowV ht t)
  have hH := stableMax hdH (restrictHighV hv t) (restrictHighS hs t) (restrictHighV ht t)
  have hsc := splitAtBoth hv t
  have htc := splitAtBoth ht t
  omega


private def step (g : ℕ → ℕ) (i : ℕ) : ℕ := g (i+1) - g i

private theorem telescope (g : ℕ → ℕ) (hg : Monotone g) (a b : ℕ) (h : a ≤ b) :
    (∑ i ∈ Ico a b, step g i) = g b - g a := by
  induction b generalizing a with
  | zero =>
    have hz : a = 0 := by omega
    subst a
    simp
  | succ b ih =>
    by_cases hab : a ≤ b
    · rw [sum_Ico_succ_top hab, ih a hab]
      have h₁ := hg hab
      have h₂ : g b ≤ g (b+1) := hg (Nat.le_succ b)
      unfold step
      change g b - g a + (g (b+1) - g b) = g (b+1) - g a
      omega
    · have he : a = b+1 := by omega
      subst a
      simp

private theorem weightedCount {N : Finset ℕ} {S : Finset (ℕ × ℕ)} (M : ℕ)
    (hN : ∀ y ∈ N, y ≤ M)
    (hS : ∀ e ∈ S, e.2 ∈ N ∧ e.1 ≤ e.2)
    (g : ℕ → ℕ) (hg : Monotone g) :
    (∑ e ∈ S, (g e.2 - g e.1)) =
      ∑ k ∈ range M, (across S (k+1)).card * step g k := by
  have he (e : ℕ × ℕ) (h : e ∈ S) :
      g e.2 - g e.1 = ∑ k ∈ range M,
        (if e.1 < k+1 ∧ k+1 ≤ e.2 then step g k else 0) := by
    rw [← sum_filter]
    have hf : (range M).filter (fun k => e.1 < k+1 ∧ k+1 ≤ e.2) = Ico e.1 e.2 := by
      ext k
      simp only [mem_filter,mem_range,mem_Ico]
      have heM := hN e.2 (hS e h).1
      omega
    rw [hf, telescope g hg _ _ (hS e h).2]
  calc
    (∑ e ∈ S, (g e.2 - g e.1)) =
        ∑ e ∈ S, ∑ k ∈ range M, (if e.1 < k+1 ∧ k+1 ≤ e.2 then step g k else 0) :=
      sum_congr rfl he
    _ = ∑ k ∈ range M, ∑ e ∈ S, (if e.1 < k+1 ∧ k+1 ≤ e.2 then step g k else 0) := sum_comm
    _ = _ := by
      refine sum_congr rfl fun k _ => ?_
      rw [← sum_filter]
      exact sum_const_nat fun _ _ => rfl

private theorem transportCost {P N : Finset ℕ} {S T : Finset (ℕ × ℕ)}
    (hv : Valid P N S) (ht : Valid P N T)
    (hc : ∀ t : ℕ, (across S t).card ≤ (across T t).card)
    (g : ℕ → ℕ) (hg : Monotone g) :
    (∑ e ∈ S, (g e.2 - g e.1)) ≤ ∑ e ∈ T, (g e.2 - g e.1) := by
  let M := ∑ y ∈ N, y
  have hM (y : ℕ) (hy : y ∈ N) : y ≤ M := single_le_sum (fun z _ => Nat.zero_le z) hy
  rw [weightedCount M hM (fun e he => ⟨(hv.1 e he).2.1,(hv.1 e he).2.2.le⟩) g hg,
    weightedCount M hM (fun e he => ⟨(ht.1 e he).2.1,(ht.1 e he).2.2.le⟩) g hg]
  exact sum_le_sum fun k _ => Nat.mul_le_mul_right (step g k) (hc (k+1))


theorem Conjectures.Goldbach.Hpz60mTransport : (by
  classical
  exact
    ∀ (P N : Finset ℕ), Disjoint P N →
      let valid := fun S : Finset (ℕ × ℕ) =>
        (∀ e ∈ S, e.1 ∈ P ∧ e.2 ∈ N ∧ e.1 < e.2) ∧
        (∀ e ∈ S, ∀ f ∈ S, (e.1 = f.1 ∨ e.2 = f.2) → e = f)
      let stable := fun S : Finset (ℕ × ℕ) =>
        ∀ x ∈ P, ∀ y ∈ N, x < y →
          ∃ e ∈ S, (e.1 = x ∧ e.2 ≤ y) ∨ (e.2 = y ∧ x ≤ e.1)
      ∀ S T, valid S → stable S → valid T → S.card = T.card →
        (∀ t : ℕ, (S.filter (fun e => e.1 < t ∧ t ≤ e.2)).card ≤
          (T.filter (fun e => e.1 < t ∧ t ≤ e.2)).card) ∧
        ∀ g : ℕ → ℕ, Monotone g →
          (∑ e ∈ S, (g e.2 - g e.1)) ≤ ∑ e ∈ T, (g e.2 - g e.1)) := by
  intro P N hd
  dsimp only
  intro S T hV hS hT hC
  have hc := dominance hd hV hS hT hC
  exact ⟨hc, transportCost hV hT hc⟩
