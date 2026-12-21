import Conjectures.Goldbach.DswCubic.ModelDecay
import Conjectures.TwinPrimes.OddtwinEightBoxSecondVariable.Tail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open scoped BigOperators Classical Polynomial ENNReal Topology
open Polynomial Finset Filter
open UniqueFactorizationMonoid hiding moebius
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.Mark DswCubicOT.Certs.Char3
open DswCubicOT.Char3ClosureAssembly DswCubicOT.RoughDiscrepancy
open DswCubicOT.Char3UnsignedAndGrid DswCubicOT.Char3SingleRowAndReflection
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.PolynomialPrimeLower
open DswCubicOT.ExactIdentities (factorProduct)
open DswCubicOT.PrimeJetRayLabels DswCubicOT.PrimeJetRayMoments
open DswCubicOT.PrimeJetFixedClass DswCubicOT.PrimeJetProgressionLower
open DswCubicOT.DoubleEmptyDyadicRoughSieve DswCubicOT.DoubleEmptyBoundedRoughCRT
open DswCubicOT.DoubleEmptyUnsharedPrime DswCubicOT.DoubleEmptyShortProductSieve
open DswCubicOT.DoubleEmptyShortBlockProfile
open DswCubicOT.HayesBridge
open DswCubicOT.Char3UnsignedClosure
open DswCubicOT.ExactIdentities
namespace DswCubicOT.WeightedBox
noncomputable section
variable {F : Type} [Field F] [Fintype F]
def multiMark (n : ℕ) (c : ℝ) (φ : Multiset ℕ → ℝ) (m : Multiset ℕ) : ℝ :=
  ∑ s : Finset ↥(partLabels m),
    if mass (partWeight n m) s ≤ c then mobiusSign s * φ (s.val.map fun x => x.1.1) else 0
theorem multiMark_eq_divisor_sum {n y : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c)
    (φ : Multiset ℕ → ℝ) {X : F[X]} (hX : X ∈ Rough F n y) :
    multiMark n c φ (AsymmetricRough.factorDegreeType X) =
      ∑ E ∈ squarefreeRoughDivisors F y (Nat.floor (c * (n : ℝ))),
        if E ∣ X then (moebius F E : ℝ) * φ (AsymmetricRough.factorDegreeType E) else 0 := by
  have hm := hX.1.1
  have hsq := hX.2.1
  have hrough := ((AsymmetricRough.mem_rough_iff_factors n y).mp hX).2.2
  -- Step 1: transfer from `partLabels (factorDegreeType X)` to `factorSet X`.
  let wF : ↥(AsymmetricRough.factorSet X) → ℝ := fun p => (p.1.natDegree : ℝ) / (n : ℝ)
  have hstep1 :
      multiMark n c φ (AsymmetricRough.factorDegreeType X) =
        ∑ s : Finset ↥(AsymmetricRough.factorSet X),
          if mass wF s ≤ c then mobiusSign s * φ (s.val.map fun p => p.1.natDegree) else 0 := by
    unfold multiMark
    symm

    let e := factorSetEquivPartLabels hm hsq
    let U := Equiv.finsetCongr e
    rw [← U.sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hd : (U s).val.map (fun x => x.1.1) = s.val.map (fun x => x.1.natDegree) := by
      change (s.val.map e.toEmbedding).map (fun x => x.1.1) = _
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun p _ => factorSetEquivPartLabels_degree hm hsq p
    have hm' : mass (partWeight n (AsymmetricRough.factorDegreeType X)) (U s) = mass wF s := by
      unfold mass
      change (∑ b ∈ s.map e.toEmbedding, partWeight n (AsymmetricRough.factorDegreeType X) b) = _
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold partWeight wF
      rw [show (e.toEmbedding p).1.1 = p.1.natDegree from factorSetEquivPartLabels_degree hm hsq p]
    have hc' : (U s).card = s.card := Finset.card_map _
    rw [hm',hd,mobiusSign,mobiusSign,hc']
  -- Step 2: transfer from `Finset ↥(factorSet X)` to `(factorSet X).powerset`.
  let liftSet : Finset ↥(AsymmetricRough.factorSet X) → Finset F[X] :=
    fun s => s.map ⟨Subtype.val, Subtype.val_injective⟩
  have hstep2 :
      (∑ s : Finset ↥(AsymmetricRough.factorSet X),
          if mass wF s ≤ c then mobiusSign s * φ (s.val.map fun p => p.1.natDegree) else 0) =
        ∑ S ∈ (AsymmetricRough.factorSet X).powerset,
          if ((∑ p ∈ S, p.natDegree : ℕ) : ℝ) / (n : ℝ) ≤ c then
            (-1 : ℝ) ^ S.card * φ (S.val.map Polynomial.natDegree)
          else 0 := by
    refine Finset.sum_nbij' liftSet
      (fun S => (AsymmetricRough.factorSet X).attach.filter fun p => p.1 ∈ S)
      (fun s _ => mem_powerset.mpr fun p hp => by
        obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
        exact q.2)
      (fun _ _ => mem_univ _)
      (fun s _ => by
        ext ⟨p, hp⟩
        simp [liftSet])
      (fun S hS => by
        ext p
        simp only [liftSet, Finset.mem_map, mem_filter, mem_attach, true_and, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨q, hq, rfl⟩; exact hq
        · intro hp; exact ⟨⟨p, mem_powerset.mp hS hp⟩, hp, rfl⟩)
      (fun s _ => ?_)
    have hcard : (liftSet s).card = s.card := Finset.card_map _
    have hmass : mass wF s = ((∑ p ∈ liftSet s, p.natDegree : ℕ) : ℝ) / (n : ℝ) := by
      unfold mass wF liftSet
      rw [Finset.sum_map, Nat.cast_sum, Finset.sum_div]
      rfl

    have hd : (liftSet s).val.map Polynomial.natDegree = s.val.map (fun x => x.1.natDegree) := by
      unfold liftSet
      change (s.val.map (fun x => x.val)).map Polynomial.natDegree = _
      rw [Multiset.map_map] <;> rfl
    rw [hmass, mobiusSign, hcard,hd]
  -- Step 3: transfer from `(factorSet X).powerset` to `squarefreeMonicDivisors X` via `factorProduct`.
  have hfs_prop : ∀ p ∈ AsymmetricRough.factorSet X, Irreducible p ∧ p.Monic := fun p hp =>
    let h := (AsymmetricRough.mem_factorSet hm.ne_zero).mp hp
    ⟨h.1, h.2.1⟩
  have hfp_inj : Set.InjOn factorProduct ((AsymmetricRough.factorSet X).powerset : Set (Finset F[X])) := by
    intro S hS T hT hEq
    have hS' := mem_powerset.mp hS
    have hT' := mem_powerset.mp hT
    have hnorm : ∀ U : Finset F[X], U ⊆ AsymmetricRough.factorSet X →
        normalizedFactors (factorProduct U) = U.val := fun U hU => by
      have hU' : ∀ p ∈ U, Irreducible p ∧ p.Monic := fun p hp => hfs_prop p (hU hp)
      rw [show factorProduct U = U.val.prod by simp [factorProduct, Finset.prod_val],
        normalizedFactors_prod_eq _ (fun p hp => (hU' p hp).1)]
      calc
        U.val.map normalize = U.val.map id :=
          Multiset.map_congr rfl fun p hp => (hU' p hp).2.normalize_eq_self
        _ = U.val := Multiset.map_id _
    apply Finset.val_injective
    rw [← hnorm S hS', ← hnorm T hT', hEq]
  have hstep3 :
      (∑ S ∈ (AsymmetricRough.factorSet X).powerset,
          if ((∑ p ∈ S, p.natDegree : ℕ) : ℝ) / (n : ℝ) ≤ c then
            (-1 : ℝ) ^ S.card * φ (S.val.map Polynomial.natDegree)
          else 0) =
        ∑ E ∈ squarefreeMonicDivisors X,
          if (E.natDegree : ℝ) / (n : ℝ) ≤ c then
            (moebius F E : ℝ) * φ (AsymmetricRough.factorDegreeType E)
          else 0 := by
    have himg : squarefreeMonicDivisors X =
        (AsymmetricRough.factorSet X).powerset.image factorProduct := rfl
    rw [himg, Finset.sum_image hfp_inj]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hS' := mem_powerset.mp hS
    have hSm : ∀ p ∈ S, p.Monic := fun p hp => (hfs_prop p (hS' hp)).2
    have hSi : ∀ p ∈ S, Irreducible p := fun p hp => (hfs_prop p (hS' hp)).1
    have hdeg : (factorProduct S).natDegree = ∑ p ∈ S, p.natDegree :=
      natDegree_prod_of_monic S id hSm
    have hnorm : normalizedFactors (factorProduct S) = S.val := by
      rw [show factorProduct S = S.val.prod by simp [factorProduct, Finset.prod_val],
        normalizedFactors_prod_eq _ hSi]
      calc
        S.val.map normalize = S.val.map id :=
          Multiset.map_congr rfl fun p hp => (hSm p hp).normalize_eq_self
        _ = S.val := Multiset.map_id _
    have hsqS : Squarefree (factorProduct S) :=
      (squarefree_iff_nodup_normalizedFactors (monic_prod_of_monic S id hSm).ne_zero).mpr
        (hnorm.symm ▸ S.nodup)
    have hmobS : (moebius F (factorProduct S) : ℝ) = (-1 : ℝ) ^ S.card := by
      unfold moebius
      rw [hsqS.moebius_eq]
      have hcard : (UniqueFactorizationMonoid.factors (factorProduct S)).card = S.card := by
        simpa only [normalizedFactors, Multiset.card_map, Finset.card_def] using congrArg Multiset.card hnorm
      rw [hcard]
      push_cast
      rfl
    rw [hdeg, hmobS, AsymmetricRough.factorDegreeType, hnorm]
  -- Step 4: rewrite the filtered sum over `squarefreeMonicDivisors X` as a sum over
  -- `squarefreeRoughDivisors F y ⌊c n⌋`.
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdeg_iff (E : F[X]) :
      (E.natDegree : ℝ) / (n : ℝ) ≤ c ↔ E.natDegree ≤ Nat.floor (c * (n : ℝ)) := by
    rw [div_le_iff₀ hnpos, Nat.le_floor_iff (mul_nonneg hc hnpos.le)]
  have hstep4 :
      (∑ E ∈ squarefreeMonicDivisors X,
          if (E.natDegree : ℝ) / (n : ℝ) ≤ c then
            (moebius F E : ℝ) * φ (AsymmetricRough.factorDegreeType E)
          else 0) =
        ∑ E ∈ squarefreeRoughDivisors F y (Nat.floor (c * (n : ℝ))),
          if E ∣ X then (moebius F E : ℝ) * φ (AsymmetricRough.factorDegreeType E) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext E
    simp only [mem_filter, mem_squarefreeMonicDivisors hsq, mem_squarefreeRoughDivisors, hdeg_iff]
    constructor
    · rintro ⟨⟨hEm, hEX⟩, hEdeg⟩
      refine ⟨⟨hEm, hsq.squarefree_of_dvd hEX, hEdeg, fun π hπ => ?_⟩, hEX⟩
      have hπf := (AsymmetricRough.mem_factorSet hEm.ne_zero).mp hπ
      exact hrough π ((AsymmetricRough.mem_factorSet hm.ne_zero).mpr
        ⟨hπf.1, hπf.2.1, hπf.2.2.trans hEX⟩)
    · rintro ⟨⟨hEm, _, hEdeg, _⟩, hEX⟩
      exact ⟨⟨hEm, hEX⟩, hEdeg⟩
  rw [hstep1, hstep2, hstep3, hstep4]
/-- Divisor-sieve main model `M₁(κ, n, c, φ)` for an unsigned mark `multiMark n c φ`:
`n * (∏_{π ≤ y} (1 - |π|⁻¹)) * ∑_{E ∈ squarefreeRoughDivisors F y ⌊c n⌋} μ(E) φ(deg E / n) q^{-deg E}`. -/
def multiMain (F : Type*) [Field F] [Fintype F] (κ : ℝ) (n : ℕ) (c : ℝ) (φ : Multiset ℕ → ℝ) : ℝ :=
  (n : ℝ) *
    (∏ π ∈ smallPrimes (F := F) (roughCutoff κ n), (1 - ((Fintype.card F : ℝ) ^ π.natDegree)⁻¹)) *
    ∑ E ∈ squarefreeRoughDivisors F (roughCutoff κ n) (Nat.floor (c * (n : ℝ))),
      (moebius F E : ℝ) * φ (AsymmetricRough.factorDegreeType E) *
        ((Fintype.card F : ℝ) ^ E.natDegree)⁻¹

/-- Pointwise bound `|multiMark n c φ m| ≤ M_φ * 2^{m.card}` whenever `|φ| ≤ M_φ`. -/
theorem abs_multiMark_le {n : ℕ} {c : ℝ} {φ : Multiset ℕ → ℝ} {M_φ : ℝ} (hM : 0 ≤ M_φ)
    (hφ : ∀ t, |φ t| ≤ M_φ) (m : Multiset ℕ) :
    |multiMark n c φ m| ≤ M_φ * (2 : ℝ) ^ m.card := by
  unfold multiMark
  calc
    |∑ s : Finset ↥(partLabels m),
        if mass (partWeight n m) s ≤ c then mobiusSign s * φ (s.val.map fun x => x.1.1) else 0|
      ≤ ∑ s : Finset ↥(partLabels m),
          |if mass (partWeight n m) s ≤ c then mobiusSign s * φ (s.val.map fun x => x.1.1) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Finset ↥(partLabels m), M_φ := by
        refine Finset.sum_le_sum fun s _ => ?_
        split_ifs
        · rw [abs_mul, mobiusSign, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hφ _
        · rw [abs_zero]; exact hM
    _ = (Fintype.card (Finset ↥(partLabels m)) : ℝ) * M_φ := by simp
    _ = M_φ * (2 : ℝ) ^ m.card := by
        rw [Fintype.card_finset, Fintype.card_coe, card_partLabels, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
open TubeSieve FqtShort OddtwinEightTail in
lemma weighted_sum {κ : ℝ} {n D : ℕ} (hk : 0 < κ) (hk1 : κ < 1) (hn : 0 < n)
    (hy : 1 ≤ roughCutoff κ n) (hD : D ≤ n)
    {φ : Multiset ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hw : ∀ m, |φ m| ≤ B * 8^m.card) :
    (∑ E ∈ squarefreeRoughDivisors F (roughCutoff κ n) D,
      |(moebius F E : ℝ) * φ (AsymmetricRough.factorDegreeType E)| *
        (((Fintype.card F : ℝ)^E.natDegree)⁻¹)) ≤ (3/κ) * (B*(3/κ)^7) := by
  let y := roughCutoff κ n
  have hyn : y < n := roughCutoff_lt hn
  have hsub : squarefreeRoughDivisors F y D ⊆ goodDivs F y D := by
    intro E hE
    obtain ⟨hm,hs,hd,hr⟩ := mem_squarefreeRoughDivisors.mp hE
    refine mem_filter.mpr ⟨mem_upto.mpr ⟨hm,hd⟩,hs,?_⟩
    intro P hP hp
    obtain ⟨hu,hi⟩ := mem_filter.mp hP
    obtain ⟨hmo,hdeg⟩ := mem_upto.mp hu
    exact (not_lt_of_ge hdeg) (hr P ((AsymmetricRough.mem_factorSet hm.ne_zero).mpr ⟨hi,hmo,hp⟩))
  have hrat : (n:ℝ)/((y:ℝ)+1) ≤ 1/κ := by
    rw [div_le_div_iff₀ (by positivity) hk, one_mul, mul_comm,
      show y = ⌊κ * n⌋₊ from roughCutoff_eq_floor hk1 hn]
    exact (Nat.lt_floor_add_one _).le
  have h8 := sum_goodDivs_pow_le (F := F) (k := 8) hy hyn hD
  norm_num only [Nat.cast_ofNat] at h8
  calc
    _ ≤ B * ∑ E ∈ squarefreeRoughDivisors F y D,
        (8:ℝ)^(pr E).card * (orderF F ^ E.natDegree)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun E hE => ?_
      obtain ⟨hm,hs,_,_⟩ := mem_squarefreeRoughDivisors.mp hE
      have he := (sqfree_pr_card_and_deg (n := E.natDegree) (mem_mon.mpr ⟨hm,rfl⟩) hs).1
      rw [← mul_assoc, he, abs_mul]
      have hm1 : |(moebius F E : ℝ)| = 1 := by
        unfold moebius; rw [hs.moebius_eq]; push_cast
        rw [abs_pow, abs_neg, abs_one, one_pow]
      rw [hm1, one_mul]
      exact mul_le_mul_of_nonneg_right (hw _) (by positivity)
    _ ≤ B * ∑ E ∈ goodDivs F y D,
        (8:ℝ)^(pr E).card * (orderF F ^ E.natDegree)⁻¹ := by
      have hq : 0 < orderF F := order_pos
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) hB
    _ ≤ B * (3*(1/κ))^8 := mul_le_mul_of_nonneg_left (h8.trans
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hrat (by norm_num)) _)) hB
    _ = _ := by ring

end
end DswCubicOT.WeightedBox
