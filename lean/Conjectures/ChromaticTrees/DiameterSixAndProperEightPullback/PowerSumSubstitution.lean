module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.DeskBridge
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval

section

public section

namespace DiameterSix.Graph
open Classical Finset MvPolynomial
noncomputable section


private theorem side_map_chromaticEval {U K A B : Type*} [Fintype U] [Fintype K]
    [CommRing A] [CommRing B] (T : SimpleGraph U) (f : A →+* B) (x : K → A) :
    f (chromaticEval T x) = chromaticEval T (fun i => f (x i)) := by
  classical
  unfold chromaticEval
  rw [map_sum]
  apply sum_congr rfl
  intro c _
  split <;> simp [map_prod]

theorem csf_product_eq_of_coloring_products {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (G₀ : SimpleGraph A) (G₁ : SimpleGraph B) (H₀ : SimpleGraph C) (H₁ : SimpleGraph D)
    [Fintype G₀.edgeSet] [Fintype G₁.edgeSet] [Fintype H₀.edgeSet] [Fintype H₁.edgeSet]
    (g₀ : G₀.IsTree) (g₁ : G₁.IsTree) (h₀ : H₀.IsTree) (h₁ : H₁.IsTree)
    (he : ∀ n : ℕ,
      chromaticEval G₀ (X : Fin n → MvPolynomial _ ℚ) * chromaticEval G₁ X =
      chromaticEval H₀ X * chromaticEval H₁ X) :
    csfInPowerSums G₀ * csfInPowerSums G₁ = csfInPowerSums H₀ * csfInPowerSums H₁ := by
  classical
  let inc : ℤ →+* ℚ := Int.castRingHom ℚ
  apply sub_eq_zero.mp
  apply (MvPolynomial.map_injective inc Int.cast_injective)
  rw [map_zero]
  apply powerSums_separate
  intro K _ x
  let e := Fintype.equivFin K
  let y (i : Fin (Fintype.card K)) := x (e.symm i)
  have obs := congrArg (eval y) (he (Fintype.card K))
  simp only [map_mul, side_map_chromaticEval, eval_X] at obs
  rw [chromaticEval_eq_eval_csfInPowerSums g₀, chromaticEval_eq_eval_csfInPowerSums g₁,
    chromaticEval_eq_eval_csfInPowerSums h₀, chromaticEval_eq_eval_csfInPowerSums h₁] at obs
  have same : (fun n : ℕ => ∑ i, y i ^ n) = (fun n => ∑ i : K, x i ^ n) := by
    funext n
    exact e.symm.sum_comp (fun i => x i ^ n)
  rw [same] at obs
  rw [eval_map]
  change eval₂Hom inc _ (_ - _) = 0
  rw [map_sub, map_mul, map_mul, sub_eq_zero]
  exact obs

end
end DiameterSix.Graph
end
end

section

public section

namespace DiameterSix.Graph
open Classical Finset MvPolynomial SimpleGraph
noncomputable section

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]

private theorem size_sum (H : SimpleGraph V) : (componentSizes H).sum = Fintype.card V := by
  classical
  have h := card_eq_sum_card_fiberwise
    (s := (univ : Finset V)) (t := univ.image H.connectedComponentMk)
    (fun v hv => mem_image_of_mem H.connectedComponentMk hv)
  simpa only [componentSizes, sum_eq_multiset_sum, card_univ] using h.symm

private theorem cut_size_pos (H : SimpleGraph V) {k : ℕ} (hk : k ∈ componentSizes H) : 0 < k := by
  classical
  unfold componentSizes at hk
  obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.mp hk
  obtain ⟨v,_,hv⟩ := mem_image.mp hc
  exact card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _, hv⟩⟩

private theorem size_of_large_part {H : SimpleGraph V} {k : ℕ} (hn : Fintype.card V ≤ k)
    (hk : k ∈ componentSizes H) : componentSizes H = {k} := by
  classical
  let s := (componentSizes H).erase k
  have hcon : k ::ₘ s = componentSizes H := Multiset.cons_erase hk
  have hs := congrArg Multiset.sum hcon
  simp only [Multiset.sum_cons, size_sum] at hs
  have hz : s.sum = 0 := by omega
  have e : s = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro a ha
    have ha' := (Multiset.mem_of_mem_erase ha)
    have hp := cut_size_pos H ha'
    have hl := Multiset.le_sum_of_mem ha
    omega
  rw [← hcon, e]
  rfl

private theorem uncut (g : G.IsTree) : componentSizes G = {Fintype.card V} := by
  classical
  letI : Nonempty V := g.connected.nonempty
  obtain ⟨v⟩ := g.connected.nonempty
  have hall : ∀ w, G.connectedComponentMk w = G.connectedComponentMk v :=
    fun w => ConnectedComponent.sound (g.connected w v)
  have hi : (univ.image G.connectedComponentMk) = {G.connectedComponentMk v} := by
    ext c
    simp only [mem_image, mem_univ, true_and, mem_singleton]
    exact ⟨fun ⟨w,hw⟩ => hw.symm.trans (hall w), fun h => ⟨v,h.symm⟩⟩
  rw [componentSizes, hi]
  simp [hall]

private theorem full_count (g : G.IsTree) :
    (cutShapes G).count {Fintype.card V} = 1 := by
  classical
  rw [cutShapes, Multiset.count_map]
  change (G.edgeFinset.powerset.filter fun D : Finset (Sym2 V) =>
    ({Fintype.card V} : Multiset ℕ) = componentSizes (G.deleteEdges (↑D))).card = 1
  have he : G.edgeFinset.powerset.filter (fun D : Finset (Sym2 V) =>
      ({Fintype.card V} : Multiset ℕ) = componentSizes (G.deleteEdges (↑D))) = {∅} := by
    ext D
    simp only [mem_filter, mem_singleton, mem_powerset]
    constructor
    · rintro ⟨hD,he⟩
      have h := componentSizes_card_delete g D hD
      rw [← he, Multiset.card_singleton] at h
      exact card_eq_zero.mp (by omega)
    · rintro rfl
      exact ⟨empty_subset _, by simpa using (uncut G g).symm⟩
  rw [he, card_singleton]


theorem csf_full_coeff (g : G.IsTree) :
    powerCoeff (Finsupp.single (Fintype.card V) 1) (csfInPowerSums G) =
      (-1 : ℤ)^(Fintype.card V-1) := by
  rw [← Multiset.toFinsupp_singleton]
  change powerCoeff _ _ = _
  rw [coeff_csfInPowerSums, signedPowerCoeff, full_count G g, Multiset.card_singleton]
  simp


theorem csf_other_support (g : G.IsTree) {k : ℕ} (hk : Fintype.card V ≤ k)
    {p : Multiset ℕ} (hp : p ∈ cutShapes G) (hn : p ≠ {Fintype.card V}) :
    k ∉ p := by
  intro hmem
  obtain ⟨D,_,rfl⟩ := Multiset.mem_map.mp hp
  have e := size_of_large_part hk hmem
  have hz := congrArg Multiset.sum e
  simp only [size_sum, Multiset.sum_singleton] at hz
  exact hn (hz ▸ e)

end
end DiameterSix.Graph
end
end

section

public section

namespace DiameterSix.Graph
open Classical Finset MvPolynomial SimpleGraph
noncomputable section

abbrev PowerPoly := MvPolynomial ℕ ℤ

abbrev replacePower (k : ℕ) (z : PowerPoly) : PowerPoly →+* PowerPoly :=
  eval₂Hom C (fun i => if i = k then z else X i)

private theorem replacePower_monomial_absent (k : ℕ) (z : PowerPoly)
    (p : Multiset ℕ) (a : ℤ) (hp : k ∉ p) :
    replacePower k z (monomial (Multiset.toFinsupp p) a) =
      monomial (Multiset.toFinsupp p) a := by
  classical
  rw [replacePower, eval₂Hom_monomial, monomial_eq]
  congr 1
  unfold Finsupp.prod
  apply prod_congr rfl
  intro i hi
  have hn : i ≠ k := by
    rintro rfl
    exact (Finsupp.mem_support_iff.mp hi) (Multiset.count_eq_zero_of_notMem hp)
  simp [hn]

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]

theorem csf_ne_zero (g : G.IsTree) : csfInPowerSums G ≠ 0 := by
  intro hz
  have h := csf_full_coeff G g
  rw [hz] at h
  have h0 : powerCoeff (Finsupp.single (Fintype.card V) 1) (0 : PowerPoly) = 0 := rfl
  exact (pow_ne_zero _ (by decide : (-1 : ℤ) ≠ 0)) (h.symm.trans h0)

theorem replacePower_csf (g : G.IsTree) {k : ℕ} (hk : Fintype.card V ≤ k) (z : PowerPoly) :
    replacePower k z (csfInPowerSums G) = csfInPowerSums G +
      if Fintype.card V = k then C ((-1 : ℤ)^(k-1)) * (z - X k) else 0 := by
  classical
  let n := Fintype.card V
  let rest := ∑ p ∈ (cutShapes G).toFinset.erase {n},
    monomial (Multiset.toFinsupp p) (signedPowerCoeff G p)
  have hc : signedPowerCoeff G {n} = (-1 : ℤ)^(n-1) := by
    have h := csf_full_coeff G g
    rwa [← Multiset.toFinsupp_singleton, coeff_csfInPowerSums] at h
  have hin : {n} ∈ (cutShapes G).toFinset := by
    by_contra hn
    have hh : {n} ∉ cutShapes G := fun h => hn (Multiset.mem_toFinset.mpr h)
    have hz := Multiset.count_eq_zero_of_notMem hh
    unfold signedPowerCoeff at hc
    rw [hz] at hc
    exact (pow_ne_zero _ (by decide : (-1 : ℤ) ≠ 0)) (hc.symm.trans (by simp))
  have split_csf : csfInPowerSums G = rest + C ((-1 : ℤ)^(n-1)) * X n := by
    unfold csfInPowerSums
    have h := sum_erase_add (cutShapes G).toFinset
      (fun p => monomial (Multiset.toFinsupp p) (signedPowerCoeff G p)) hin
    rw [hc, Multiset.toFinsupp_singleton, ← C_mul_X_eq_monomial] at h
    exact h.symm
  have fix_rest : replacePower k z rest = rest := by
    unfold rest
    rw [map_sum]
    apply sum_congr rfl
    intro p hp
    obtain ⟨hn,hm⟩ := mem_erase.mp hp
    exact replacePower_monomial_absent k z p _ (csf_other_support G g hk (Multiset.mem_toFinset.mp hm) hn)
  rw [split_csf, map_add, fix_rest, map_mul]
  have hC : replacePower k z (C ((-1 : ℤ)^(n-1))) = C ((-1 : ℤ)^(n-1)) := eval₂Hom_C _ _ _
  have hX : replacePower k z (X n) = if n = k then z else X n := eval₂Hom_X' _ _ _
  rw [hC, hX]
  change rest + C ((-1 : ℤ)^(n-1)) * (if n = k then z else X n) =
    rest + C ((-1 : ℤ)^(n-1)) * X n +
      if n = k then C ((-1 : ℤ)^(k-1)) * (z - X k) else 0
  by_cases h : n = k
  · rw [if_pos h, if_pos h, ← h, mul_sub, add_assoc, ← add_sub_assoc, add_sub_cancel_left]
  · rw [if_neg h, if_neg h, add_zero]

end
end DiameterSix.Graph
end
end
