import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Hpq18aNoiseMenuAux

private abbrev Idx (N d : ℕ) := Fin N ⊕ (Fin N ⊕ Fin d)

private def normal (N d : ℕ) : Idx N d → Fin (d + 1) → ℚ
  | Sum.inl i => Fin.lastCases (-1) (fun k => (Nat.choose (i.val + 1) (k.val + 1) : ℚ))
  | Sum.inr (Sum.inl i) => Fin.lastCases (-1) (fun k => -(Nat.choose (i.val + 1) (k.val + 1) : ℚ))
  | Sum.inr (Sum.inr k) => fun j => if j = k.castSucc then 1 else 0

private def rhs (N d : ℕ) : Idx N d → ℚ
  | Sum.inl _ => -1
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 0

private def toPair {d : ℕ} (x : Fin (d + 1) → ℚ) : (ℕ → ℚ) × ℚ :=
  (fun k => if h : 1 ≤ k ∧ k ≤ d then x ⟨k - 1, by omega⟩ else 0, x (Fin.last d))

private def ofPair {d : ℕ} (c : ℕ → ℚ) (e : ℚ) : Fin (d + 1) → ℚ :=
  Fin.lastCases e (fun k => c (k.val + 1))

private lemma dot_inl {N d : ℕ} (i : Fin N) (x : Fin (d + 1) → ℚ) :
    dotProduct (normal N d (Sum.inl i)) x =
      (∑ k : Fin d, (Nat.choose (i.val + 1) (k.val + 1) : ℚ) * x k.castSucc) - x (Fin.last d) := by
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp only [normal, Fin.lastCases_castSucc, Fin.lastCases_last]
  ring

private lemma dot_inr_inl {N d : ℕ} (i : Fin N) (x : Fin (d + 1) → ℚ) :
    dotProduct (normal N d (Sum.inr (Sum.inl i))) x =
      -(∑ k : Fin d, (Nat.choose (i.val + 1) (k.val + 1) : ℚ) * x k.castSucc) - x (Fin.last d) := by
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp only [normal, Fin.lastCases_castSucc, Fin.lastCases_last]
  rw [← Finset.sum_neg_distrib]
  have h1 : ∑ k : Fin d, -(Nat.choose (i.val + 1) (k.val + 1) : ℚ) * x k.castSucc =
      ∑ k : Fin d, -((Nat.choose (i.val + 1) (k.val + 1) : ℚ) * x k.castSucc) :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [h1]
  ring

private lemma dot_inr_inr {N d : ℕ} (k : Fin d) (x : Fin (d + 1) → ℚ) :
    dotProduct (normal N d (Sum.inr (Sum.inr k))) x = x k.castSucc := by
  rw [dotProduct]
  have h1 : ∀ j : Fin (d + 1),
      normal N d (Sum.inr (Sum.inr k)) j * x j = if j = k.castSucc then x k.castSucc else 0 := by
    intro j
    dsimp only [normal]
    split_ifs with h
    · subst h; simp
    · simp
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_ite_eq']
  simp

private lemma sum_Icc_eq_fin {d : ℕ} (g : ℕ → ℚ) :
    ∑ k ∈ Finset.Icc 1 d, g k = ∑ k : Fin d, g (k.val + 1) := by
  let φ : Fin d → ℕ := fun k => k.val + 1
  have hinj : Set.InjOn φ (Finset.univ : Finset (Fin d)) := by
    intro a _ b _ h
    dsimp only [φ] at h
    exact Fin.ext (by omega)
  have himg : (Finset.univ : Finset (Fin d)).image φ = Finset.Icc 1 d := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc, φ]
    constructor
    · rintro ⟨j, rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨⟨k - 1, by omega⟩, by dsimp only; omega⟩
  rw [← himg, Finset.sum_image hinj]

private lemma ok_toPair_iff {N d : ℕ} (x : Fin (d + 1) → ℚ) :
    (∀ i ∈ Finset.Icc 1 N,
      |1 + ∑ k ∈ Finset.Icc 1 d, (toPair x).1 k * (Nat.choose i k : ℚ)| ≤ (toPair x).2) ↔
    (∀ i : Fin N, dotProduct (normal N d (Sum.inl i)) x ≤ rhs N d (Sum.inl i) ∧
      dotProduct (normal N d (Sum.inr (Sum.inl i))) x ≤ rhs N d (Sum.inr (Sum.inl i))) := by
  have hsum_eq : ∀ i : Fin N,
      ∑ k ∈ Finset.Icc 1 d, (toPair x).1 k * (Nat.choose (i.val + 1) k : ℚ) =
        ∑ k : Fin d, (Nat.choose (i.val + 1) (k.val + 1) : ℚ) * x k.castSucc := by
    intro i
    rw [sum_Icc_eq_fin]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [toPair]
    have hcond : 1 ≤ k.val + 1 ∧ k.val + 1 ≤ d := ⟨by omega, by omega⟩
    simp only [hcond, and_self, ↓reduceDIte]
    have hcast : (⟨k.val + 1 - 1, by omega⟩ : Fin (d + 1)) = k.castSucc := Fin.ext (by simp)
    rw [hcast, mul_comm]
  constructor
  · intro h i
    have hi : i.val + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have habs := h (i.val + 1) hi
    rw [hsum_eq i, abs_le] at habs
    dsimp only [toPair, rhs] at habs ⊢
    rw [dot_inl, dot_inr_inl]
    constructor <;> linarith
  · intro h i hi
    rcases Finset.mem_Icc.mp hi with ⟨h1, h2⟩
    let i' : Fin N := ⟨i - 1, by omega⟩
    have hi'_eq : i'.val + 1 = i := by dsimp only [i']; omega
    have hpair := h i'
    rw [dot_inl, dot_inr_inl] at hpair
    dsimp only [rhs] at hpair
    rw [← hi'_eq, hsum_eq i', abs_le]
    dsimp only [toPair]
    constructor <;> linarith

private lemma choose_tri_zero {d : ℕ} (v : Fin d → ℚ)
    (h : ∀ m : Fin d, ∑ k : Fin d, (Nat.choose (m.val + 1) (k.val + 1) : ℚ) * v k = 0) :
    ∀ k : Fin d, v k = 0 := by
  have hind : ∀ t ≤ d, ∀ k : Fin d, k.val < t → v k = 0 := by
    intro t
    induction t with
    | zero => intro _ k hk; omega
    | succ t ih =>
      intro htd k hk
      by_cases hlt : k.val < t
      · exact ih (by omega) k hlt
      · have hkt : k.val = t := by omega
        have hm := h ⟨t, by omega⟩
        have hsingle : ∀ j : Fin d,
            (Nat.choose (t + 1) (j.val + 1) : ℚ) * v j =
              if j = k then v k else 0 := by
          intro j
          by_cases hjk : j = k
          · subst hjk
            simp only [↓reduceIte, hkt, Nat.choose_self, Nat.cast_one, one_mul]
          · simp only [hjk, ↓reduceIte]
            have hne : j.val ≠ t := fun h => hjk (Fin.ext (h.trans hkt.symm))
            by_cases hjlt : j.val < t
            · rw [ih (by omega) j hjlt, mul_zero]
            · have hjgt : t + 1 < j.val + 1 := by omega
              rw [Nat.choose_eq_zero_of_lt hjgt, Nat.cast_zero, zero_mul]
        rw [Finset.sum_congr rfl fun j _ => hsingle j, Finset.sum_ite_eq'] at hm
        simpa using hm
  intro k
  exact hind d (le_refl d) k k.isLt

private lemma exists_subset_linindep_span {ι : Type*} [DecidableEq ι] {d : ℕ}
    (s : Finset ι) (a : ι → Fin d → ℚ) :
    ∃ J ⊆ s,
      LinearIndependent ℚ (fun j : J => a j.1) ∧
      Submodule.span ℚ (Set.range (fun j : J => a j.1)) = Submodule.span ℚ (a '' (s : Set ι)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, Finset.empty_subset _, linearIndependent_empty_type, ?_⟩
    simp
  | insert x s hx ih =>
    rcases ih with ⟨J, hJsub, hJli, hJspan⟩
    by_cases hmem : a x ∈ Submodule.span ℚ (Set.range (fun j : J => a j.1))
    · refine ⟨J, Finset.Subset.trans hJsub (Finset.subset_insert x s), hJli, ?_⟩
      rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, ← hJspan,
        sup_eq_right.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))]
    · have hxnotJ : x ∉ J := fun h => hx (hJsub h)
      let J' : Finset ι := insert x J
      refine ⟨J', Finset.insert_subset_insert x hJsub, ?_, ?_⟩
      · rw [Fintype.linearIndependent_iff]
        intro g hg
        have hsum_split :
            ∑ j : J', g j • a j.1 =
              g ⟨x, Finset.mem_insert_self x J⟩ • a x +
                ∑ j : J, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • a j.1 := by
          let g0 : ι → ℚ := fun i => if hi : i ∈ J' then g ⟨i, hi⟩ else 0
          have h2 : ∑ j : J', g j • a j.1 = ∑ i ∈ J', g0 i • a i := by
            rw [← Finset.sum_attach J' (fun i => g0 i • a i)]
            refine Finset.sum_congr rfl fun j _ => by simp [g0, j.2]
          have h3 : ∑ j : J, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • a j.1 =
              ∑ i ∈ J, g0 i • a i := by
            rw [← Finset.sum_attach J (fun i => g0 i • a i)]
            refine Finset.sum_congr rfl fun j _ => by
              have hmem' : j.1 ∈ J' := Finset.mem_insert_of_mem j.2
              simp [g0, hmem']
          rw [h2, h3]
          dsimp only [J']
          rw [Finset.sum_insert hxnotJ]
          simp [g0, J']
        rw [hsum_split] at hg
        have hgx0 : g ⟨x, Finset.mem_insert_self x J⟩ = 0 := by
          by_contra hne
          have hax : a x =
              (-((g ⟨x, Finset.mem_insert_self x J⟩)⁻¹)) •
                ∑ j : J, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • a j.1 := by
            have h1 : g ⟨x, Finset.mem_insert_self x J⟩ • a x =
                -(∑ j : J, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • a j.1) := eq_neg_of_add_eq_zero_left hg
            have h2 := congrArg ((g ⟨x, Finset.mem_insert_self x J⟩)⁻¹ • ·) h1
            simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg] at h2
            rw [← neg_smul] at h2
            exact h2
          apply hmem
          rw [hax]
          refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
          exact Submodule.subset_span ⟨j, rfl⟩
        rw [hgx0, zero_smul, zero_add] at hg
        have hrest := (Fintype.linearIndependent_iff.mp hJli)
          (fun j : J => g ⟨j.1, Finset.mem_insert_of_mem j.2⟩) hg
        intro j
        rcases Finset.mem_insert.mp j.2 with hjx | hjJ
        · have : j = ⟨x, Finset.mem_insert_self x J⟩ := Subtype.ext hjx
          rw [this, hgx0]
        · exact hrest ⟨j.1, hjJ⟩
      · rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, ← hJspan]
        have hrange : Set.range (fun j : J' => a j.1) =
            insert (a x) (Set.range (fun j : J => a j.1)) := by
          ext v
          simp only [Set.mem_range, Set.mem_insert_iff]
          constructor
          · rintro ⟨⟨j, hj⟩, rfl⟩
            rcases Finset.mem_insert.mp hj with rfl | hjJ
            · left; rfl
            · right; exact ⟨⟨j, hjJ⟩, rfl⟩
          · rintro (rfl | ⟨⟨j, hjJ⟩, rfl⟩)
            · exact ⟨⟨x, Finset.mem_insert_self x J⟩, rfl⟩
            · exact ⟨⟨j, Finset.mem_insert_of_mem hjJ⟩, rfl⟩
        rw [hrange, Submodule.span_insert]

private lemma exists_kernel_vec {ι : Type*} [DecidableEq ι] {d : ℕ}
    (s : Finset ι) (a : ι → Fin (d + 1) → ℚ)
    (hlt : Module.finrank ℚ (Submodule.span ℚ (a '' (s : Set ι))) < d + 1) :
    ∃ v : Fin (d + 1) → ℚ, v ≠ 0 ∧ ∀ i ∈ s, dotProduct (a i) v = 0 := by
  classical
  rcases exists_subset_linindep_span s a with ⟨J, hJsub, hJli, hJspan⟩
  have hJcard : J.card < d + 1 := by
    have hfr := finrank_span_eq_card hJli
    rw [hJspan, Fintype.card_coe] at hfr
    omega
  let φ : (Fin (d + 1) → ℚ) →ₗ[ℚ] (J → ℚ) :=
    { toFun := fun v j => dotProduct (a j.1) v
      map_add' := fun v1 v2 => by funext j; simp [dotProduct_add]
      map_smul' := fun r v => by funext j; simp [dotProduct_smul] }
  have hnot_inj : ¬ Function.Injective φ := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_coe] at hle
    omega
  have hex : ∃ v : Fin (d + 1) → ℚ, v ≠ 0 ∧ φ v = 0 := by
    by_contra hall
    apply hnot_inj
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    exact hall ⟨v, hne, hv⟩
  rcases hex with ⟨v, hv_ne, hv_ker⟩
  refine ⟨v, hv_ne, fun i hi => ?_⟩
  have hmem : a i ∈ Submodule.span ℚ (Set.range (fun j : J => a j.1)) := by
    rw [hJspan]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  let K : Submodule ℚ (Fin (d + 1) → ℚ) :=
    { carrier := {w | dotProduct w v = 0}, zero_mem' := by simp, add_mem' := fun {w1 w2} h1 h2 => by rw [Set.mem_ofPred_eq] at h1 h2 ⊢; rw [add_dotProduct, h1, h2, add_zero],
      smul_mem' := fun r {w} h => by rw [Set.mem_ofPred_eq] at h ⊢; rw [smul_dotProduct, h, smul_zero] }
  have hleK : Submodule.span ℚ (Set.range (fun j : J => a j.1)) ≤ K := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact congrFun hv_ker j
  exact hleK hmem

private noncomputable def matOfSubset (N d : ℕ) (J : Finset (Idx N d)) (hcard : J.card = d + 1) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ :=
  let e : Fin (d + 1) ≃ J := (J.equivFinOfCardEq hcard).symm
  Matrix.of fun r c => normal N d (e r).1 c

private noncomputable def rhsOfSubset (N d : ℕ) (J : Finset (Idx N d)) (hcard : J.card = d + 1) :
    Fin (d + 1) → ℚ :=
  let e : Fin (d + 1) ≃ J := (J.equivFinOfCardEq hcard).symm
  fun r => rhs N d (e r).1

private noncomputable def solOfSubset (N d : ℕ) (J : Finset (Idx N d)) : Fin (d + 1) → ℚ :=
  if hcard : J.card = d + 1 then
    (matOfSubset N d J hcard)⁻¹.mulVec (rhsOfSubset N d J hcard)
  else 0

private lemma det_ne_zero_of_linindep {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ)
    (hli : LinearIndependent ℚ (fun r : Fin (d + 1) => M r)) : M.det ≠ 0 := by
  intro hdet0
  have hnot_inj : ¬ Function.Injective (Matrix.mulVecLin M.transpose) := by
    intro hinj
    have htr_det : M.transpose.det = 0 := by rw [Matrix.det_transpose]; exact hdet0
    have hker : LinearMap.ker (Matrix.mulVecLin M.transpose) = ⊥ :=
      LinearMap.ker_eq_bot.mpr hinj
    have hsurj : Function.Surjective (Matrix.mulVecLin M.transpose) :=
      LinearMap.injective_iff_surjective.mp hinj
    have hbi : Function.Bijective (Matrix.mulVecLin M.transpose) := ⟨hinj, hsurj⟩
    let eqv := LinearEquiv.ofBijective (Matrix.mulVecLin M.transpose) hbi
    let Nmat := Matrix.toLin'.symm (eqv.symm.toLinearMap)
    have hmul : M.transpose * Nmat = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'.apply_symm_apply]
      apply LinearMap.ext
      intro v
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLin'_apply]
      exact eqv.apply_symm_apply v
    have hdet1 : (M.transpose * Nmat).det = 1 := by rw [hmul, Matrix.det_one]
    rw [Matrix.det_mul, htr_det, zero_mul] at hdet1
    norm_num at hdet1
  have hex : ∃ v : Fin (d + 1) → ℚ, v ≠ 0 ∧ M.transpose.mulVec v = 0 := by
    by_contra hall
    apply hnot_inj
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    exact hall ⟨v, hne, hv⟩
  rcases hex with ⟨v, hv_ne, hv0⟩
  have hsum0 : ∑ r : Fin (d + 1), v r • M r = 0 := by
    funext c
    have hc := congrFun hv0 c
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hrew : ∑ r : Fin (d + 1), v r * M r c = ∑ r : Fin (d + 1), M r c * v r :=
      Finset.sum_congr rfl fun r _ => mul_comm _ _
    rw [hrew, hc]
  have hv_zero := Fintype.linearIndependent_iff.mp hli v hsum0
  exact hv_ne (funext hv_zero)

private lemma sol_eq_of_active {N d : ℕ} (x : Fin (d + 1) → ℚ)
    (J : Finset (Idx N d)) (hcard : J.card = d + 1)
    (hli : LinearIndependent ℚ (fun j : J => normal N d j.1))
    (hact : ∀ α ∈ J, dotProduct (normal N d α) x = rhs N d α) :
    solOfSubset N d J = x := by
  let e : Fin (d + 1) ≃ J := (J.equivFinOfCardEq hcard).symm
  have hli_fin : LinearIndependent ℚ (fun r : Fin (d + 1) => matOfSubset N d J hcard r) := by
    have hcomp : (fun r : Fin (d + 1) => matOfSubset N d J hcard r) =
        (fun j : J => normal N d j.1) ∘ e := by
      funext r c
      simp [matOfSubset, e]
    rw [hcomp]
    exact hli.comp e e.injective
  have hdet_ne : (matOfSubset N d J hcard).det ≠ 0 := det_ne_zero_of_linindep _ hli_fin
  have hunit : IsUnit (matOfSubset N d J hcard).det := isUnit_iff_ne_zero.mpr hdet_ne
  have hmul : (matOfSubset N d J hcard).mulVec x = rhsOfSubset N d J hcard := by
    funext r
    simp only [Matrix.mulVec, matOfSubset, rhsOfSubset, Matrix.of_apply]
    exact hact (e r).1 (e r).2
  simp only [solOfSubset, hcard, ↓reduceDIte]
  rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

end Hpq18aNoiseMenuAux

theorem Conjectures.Goldbach.Hpq18aNoiseMenu : (by
  classical
  exact
    ∀ N d : ℕ, 0 < N → d ≤ N →
      let S := Finset.Icc 1 N
      let K := Finset.Icc 1 d
      let ok := fun (c : ℕ → ℚ) (e : ℚ) =>
        ∀ i ∈ S, |1 + ∑ k ∈ K, c k * Nat.choose i k| ≤ e

      ∃ T : Finset ((ℕ → ℚ) × ℚ), T.card ≤ Nat.choose (2*N+d) (d+1) ∧
        (∀ p ∈ T, ok p.1 p.2) ∧
        ∀ (M : ℚ) (b : ℕ → ℚ), 0 < M → (∀ k ∈ K, 0 ≤ b k) →
          let cost := fun (c : ℕ → ℚ) (e : ℚ) => M*e + ∑ k ∈ K, b k * |c k|
          ∃ p ∈ T, ∀ c e, ok c e → cost p.1 p.2 ≤ cost c e) := by
  classical
  intro N d hN hdN S K ok
  let Pset := (Finset.univ : Finset (Hpq18aNoiseMenuAux.Idx N d)).powersetCard (d + 1)
  let GoodJ := Pset.filter (fun J =>
    ok (Hpq18aNoiseMenuAux.toPair (Hpq18aNoiseMenuAux.solOfSubset N d J)).1
       (Hpq18aNoiseMenuAux.toPair (Hpq18aNoiseMenuAux.solOfSubset N d J)).2)
  let T : Finset ((ℕ → ℚ) × ℚ) :=
    GoodJ.image (fun J => Hpq18aNoiseMenuAux.toPair (Hpq18aNoiseMenuAux.solOfSubset N d J))
  have hT_card : T.card ≤ Nat.choose (2 * N + d) (d + 1) := by
    have hidx_card : Fintype.card (Hpq18aNoiseMenuAux.Idx N d) = 2 * N + d := by
      simp only [Hpq18aNoiseMenuAux.Idx, Fintype.card_sum, Fintype.card_fin]
      omega
    calc T.card
        ≤ GoodJ.card := Finset.card_image_le
      _ ≤ Pset.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = Nat.choose (2 * N + d) (d + 1) := by
          simp [Pset, Finset.card_powersetCard, hidx_card]
  have hT_ok : ∀ p ∈ T, ok p.1 p.2 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨J, hJ, rfl⟩
    exact (Finset.mem_filter.mp hJ).2
  refine ⟨T, hT_card, hT_ok, ?_⟩
  intro M b hM hb cost
  let act : (Fin (d + 1) → ℚ) → Finset (Hpq18aNoiseMenuAux.Idx N d) := fun x =>
    Finset.univ.filter (fun α => dotProduct (Hpq18aNoiseMenuAux.normal N d α) x =
      Hpq18aNoiseMenuAux.rhs N d α)
  let spanAct : (Fin (d + 1) → ℚ) → Submodule ℚ (Fin (d + 1) → ℚ) := fun x =>
    Submodule.span ℚ (Hpq18aNoiseMenuAux.normal N d '' ((act x : Finset _) : Set _))
  have hclimb : ∀ r : ℕ, ∀ x : Fin (d + 1) → ℚ,
      ok (Hpq18aNoiseMenuAux.toPair x).1 (Hpq18aNoiseMenuAux.toPair x).2 →
      d + 1 - Module.finrank ℚ (spanAct x) ≤ r →
      ∃ p ∈ T, cost p.1 p.2 ≤
        cost (Hpq18aNoiseMenuAux.toPair x).1 (Hpq18aNoiseMenuAux.toPair x).2 := by
    intro r
    induction r with
    | zero =>
      intro x hx_ok hrank0
      have hfr_le : Module.finrank ℚ (spanAct x) ≤ d + 1 := by
        have h := Submodule.finrank_le (spanAct x)
        simpa [Module.finrank_fintype_fun_eq_card] using h
      have hfr_eq : Module.finrank ℚ (spanAct x) = d + 1 := by omega
      rcases Hpq18aNoiseMenuAux.exists_subset_linindep_span (act x)
          (Hpq18aNoiseMenuAux.normal N d) with ⟨J, hJsub, hJli, hJspan⟩
      have hJcard : J.card = d + 1 := by
        have h1 := finrank_span_eq_card hJli
        rw [hJspan, Fintype.card_coe] at h1
        change Module.finrank ℚ (spanAct x) = J.card at h1
        omega
      have hsol : Hpq18aNoiseMenuAux.solOfSubset N d J = x :=
        Hpq18aNoiseMenuAux.sol_eq_of_active x J hJcard hJli
          (fun α hα => (Finset.mem_filter.mp (hJsub hα)).2)
      have hJmem : J ∈ GoodJ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJcard⟩, ?_⟩
        rw [hsol]
        exact hx_ok
      refine ⟨Hpq18aNoiseMenuAux.toPair x, ?_, le_refl _⟩
      rw [← hsol]
      exact Finset.mem_image_of_mem _ hJmem
    | succ r ih =>
      intro x hx_ok hrank
      by_cases hfull : d + 1 ≤ Module.finrank ℚ (spanAct x)
      · exact ih x hx_ok (by omega)
      · have hfr_lt : Module.finrank ℚ (spanAct x) < d + 1 := by omega
        rcases Hpq18aNoiseMenuAux.exists_kernel_vec (act x)
            (Hpq18aNoiseMenuAux.normal N d) hfr_lt with ⟨v0, hv0_ne, hv0_ker⟩
        let sgn : Fin d → ℚ := fun k =>
          if 0 < x k.castSucc then 1 else if x k.castSucc < 0 then -1 else 0
        let Lcost : (Fin (d + 1) → ℚ) → ℚ := fun v =>
          M * v (Fin.last d) + ∑ k : Fin d, b (k.val + 1) * sgn k * v k.castSucc
        have hLcost_neg : ∀ v, Lcost (-v) = -Lcost v := by
          intro v
          dsimp only [Lcost]
          simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
          ring
        have hex_v : ∃ v : Fin (d + 1) → ℚ,
            v ≠ 0 ∧ (∀ α ∈ act x, dotProduct (Hpq18aNoiseMenuAux.normal N d α) v = 0) ∧
            Lcost v ≤ 0 := by
          by_cases hle0 : Lcost v0 ≤ 0
          · exact ⟨v0, hv0_ne, hv0_ker, hle0⟩
          · refine ⟨-v0, neg_ne_zero.mpr hv0_ne, fun α hα => ?_, ?_⟩
            · rw [dotProduct_neg, hv0_ker α hα, neg_zero]
            · rw [hLcost_neg]; linarith
        rcases hex_v with ⟨v, hv_ne, hv_ker, hv_cost⟩
        have hx_feas := (Hpq18aNoiseMenuAux.ok_toPair_iff x).mp hx_ok
        let BlockInl := Finset.univ.filter (fun i : Fin N =>
          0 < dotProduct (Hpq18aNoiseMenuAux.normal N d (Sum.inl i)) v)
        let BlockInr := Finset.univ.filter (fun i : Fin N =>
          0 < dotProduct (Hpq18aNoiseMenuAux.normal N d (Sum.inr (Sum.inl i))) v)
        let BlockZero := Finset.univ.filter (fun k : Fin d =>
          x k.castSucc * v k.castSucc < 0)
        let tInl : Fin N → ℚ := fun i =>
          (Hpq18aNoiseMenuAux.rhs N d (Sum.inl i) -
            dotProduct (Hpq18aNoiseMenuAux.normal N d (Sum.inl i)) x) /
          dotProduct (Hpq18aNoiseMenuAux.normal N d (Sum.inl i)) v
        let tInr : Fin N → ℚ := fun i =>
          (Hpq18aNoiseMenuAux.rhs N d (Sum.inr (Sum.inl i)) -
            dotProduct (Hpq18aNoiseMenuAux.normal N d (Sum.inr (Sum.inl i))) x) /
          dotProduct (Hpq18aNoiseMenuAux.normal N d (Sum.inr (Sum.inl i))) v
        let tZero : Fin d → ℚ := fun k => -(x k.castSucc) / v k.castSucc
        let Tset : Finset ℚ :=
          BlockInl.image tInl ∪ BlockInr.image tInr ∪ BlockZero.image tZero
        have hTset_ne : Tset.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hB1 : ∀ i : Fin N, dotProduct (Hpq18aNoiseMenuAux.normal N d (Sum.inl i)) v ≤ 0 := by
            intro i
            by_contra hgt
            push Not at hgt
            have hm : tInl i ∈ Tset := Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)))
            rw [hemp] at hm
            exact Finset.notMem_empty _ hm
          have hB2 : ∀ i : Fin N,
              dotProduct (Hpq18aNoiseMenuAux.normal N d (Sum.inr (Sum.inl i))) v ≤ 0 := by
            intro i
            by_contra hgt
            push Not at hgt
            have hm : tInr i ∈ Tset := Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)))
            rw [hemp] at hm
            exact Finset.notMem_empty _ hm
          have hB3 : ∀ k : Fin d, 0 ≤ x k.castSucc * v k.castSucc := by
            intro k
            by_contra hlt
            push Not at hlt
            have hm : tZero k ∈ Tset := Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩))
            rw [hemp] at hm
            exact Finset.notMem_empty _ hm
          have hde_nn : 0 ≤ v (Fin.last d) := by
            have h1 := hB1 ⟨0, hN⟩
            have h2 := hB2 ⟨0, hN⟩
            rw [Hpq18aNoiseMenuAux.dot_inl] at h1
            rw [Hpq18aNoiseMenuAux.dot_inr_inl] at h2
            linarith
          by_cases hde_pos : 0 < v (Fin.last d)
          · have hsum_nn : 0 ≤ ∑ k : Fin d, b (k.val + 1) * sgn k * v k.castSucc := by
              refine Finset.sum_nonneg fun k _ => ?_
              have hbk : 0 ≤ b (k.val + 1) := hb (k.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              have hxv := hB3 k
              have hsv : 0 ≤ sgn k * v k.castSucc := by
                dsimp only [sgn]
                split_ifs with hp hn
                · rw [one_mul]; nlinarith
                · nlinarith
                · simp
              have heq : b (k.val + 1) * sgn k * v k.castSucc =
                  b (k.val + 1) * (sgn k * v k.castSucc) := by ring
              rw [heq]
              exact mul_nonneg hbk hsv
            have hMde : 0 < M * v (Fin.last d) := mul_pos hM hde_pos
            dsimp only [Lcost] at hv_cost
            linarith
          · have hde0 : v (Fin.last d) = 0 := by linarith
            have hv_cast0 : ∀ k : Fin d, v k.castSucc = 0 := by
              refine Hpq18aNoiseMenuAux.choose_tri_zero (fun k : Fin d => v k.castSucc) fun m => ?_
              have h1 := hB1 ⟨m.val, by omega⟩
              have h2 := hB2 ⟨m.val, by omega⟩
              rw [Hpq18aNoiseMenuAux.dot_inl, hde0, sub_zero] at h1
              rw [Hpq18aNoiseMenuAux.dot_inr_inl, hde0, sub_zero] at h2
              linarith
            apply hv_ne
            funext j
            refine Fin.lastCases hde0 hv_cast0 j
        set tstar := Tset.min' hTset_ne
        have htstar_mem : tstar ∈ Tset := Finset.min'_mem Tset hTset_ne
        have htstar_pos : 0 < tstar := by
          have hpos_all : ∀ q ∈ Tset, 0 < q := by
            intro q hq
            simp only [Tset, Finset.mem_union, Finset.mem_image] at hq
            rcases hq with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨k, hk, rfl⟩
            · have hv_pos := (Finset.mem_filter.mp hi).2
              have hle := (hx_feas i).1
              have hne : dotProduct (Hpq18aNoiseMenuAux.normal N d (Sum.inl i)) x ≠
                  Hpq18aNoiseMenuAux.rhs N d (Sum.inl i) := by
                intro heq
                have hact_i : Sum.inl i ∈ act x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
                linarith [hv_ker _ hact_i]
              exact div_pos (by linarith [lt_of_le_of_ne hle hne]) hv_pos
            · have hv_pos := (Finset.mem_filter.mp hi).2
              have hle := (hx_feas i).2
              have hne : dotProduct (Hpq18aNoiseMenuAux.normal N d (Sum.inr (Sum.inl i))) x ≠
                  Hpq18aNoiseMenuAux.rhs N d (Sum.inr (Sum.inl i)) := by
                intro heq
                have hact_i : Sum.inr (Sum.inl i) ∈ act x :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
                linarith [hv_ker _ hact_i]
              exact div_pos (by linarith [lt_of_le_of_ne hle hne]) hv_pos
            · have hxv := (Finset.mem_filter.mp hk).2
              dsimp only [tZero]
              rcases lt_or_gt_of_ne (show v k.castSucc ≠ 0 by intro h0; rw [h0, mul_zero] at hxv; linarith) with hvn | hvp
              · exact div_pos_of_neg_of_neg (by nlinarith) hvn
              · exact div_pos (by nlinarith) hvp
          exact hpos_all tstar htstar_mem
        let x' : Fin (d + 1) → ℚ := x + tstar • v
        have hx'_dot : ∀ α, dotProduct (Hpq18aNoiseMenuAux.normal N d α) x' =
            dotProduct (Hpq18aNoiseMenuAux.normal N d α) x +
              tstar * dotProduct (Hpq18aNoiseMenuAux.normal N d α) v := by
          intro α
          dsimp only [x']
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        have hx'_ok : ok (Hpq18aNoiseMenuAux.toPair x').1 (Hpq18aNoiseMenuAux.toPair x').2 := by
          dsimp only [ok, S, K]
          rw [Hpq18aNoiseMenuAux.ok_toPair_iff]
          intro i
          constructor
          · rw [hx'_dot]
            by_cases hpos : 0 < dotProduct (Hpq18aNoiseMenuAux.normal N d (Sum.inl i)) v
            · have hle_t : tstar ≤ tInl i := Finset.min'_le Tset _
                (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩))))
              have hmul := mul_le_mul_of_nonneg_right hle_t (le_of_lt hpos)
              dsimp only [tInl] at hmul
              rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at hmul
              linarith
            · push Not at hpos
              have hnp : tstar * dotProduct (Hpq18aNoiseMenuAux.normal N d (Sum.inl i)) v ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (le_of_lt htstar_pos) hpos
              linarith [(hx_feas i).1]
          · rw [hx'_dot]
            by_cases hpos : 0 < dotProduct (Hpq18aNoiseMenuAux.normal N d (Sum.inr (Sum.inl i))) v
            · have hle_t : tstar ≤ tInr i := Finset.min'_le Tset _
                (Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩))))
              have hmul := mul_le_mul_of_nonneg_right hle_t (le_of_lt hpos)
              dsimp only [tInr] at hmul
              rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at hmul
              linarith
            · push Not at hpos
              have hnp : tstar * dotProduct (Hpq18aNoiseMenuAux.normal N d (Sum.inr (Sum.inl i))) v ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (le_of_lt htstar_pos) hpos
              linarith [(hx_feas i).2]
        have hx'_cost : cost (Hpq18aNoiseMenuAux.toPair x').1 (Hpq18aNoiseMenuAux.toPair x').2 ≤
            cost (Hpq18aNoiseMenuAux.toPair x).1 (Hpq18aNoiseMenuAux.toPair x).2 := by
          have habs_step : ∀ k : Fin d,
              |x' k.castSucc| = |x k.castSucc| + tstar * (sgn k * v k.castSucc) := by
            intro k
            have hx'k : x' k.castSucc = x k.castSucc + tstar * v k.castSucc := by
              simp [x']
            rw [hx'k]
            by_cases hxp : 0 < x k.castSucc
            · have hsgn : sgn k = 1 := by simp [sgn, hxp]
              rw [hsgn, one_mul, abs_of_pos hxp]
              have hnn : 0 ≤ x k.castSucc + tstar * v k.castSucc := by
                by_cases hvn : v k.castSucc < 0
                · have hxv : x k.castSucc * v k.castSucc < 0 := mul_neg_of_pos_of_neg hxp hvn
                  have hle_t : tstar ≤ tZero k := Finset.min'_le Tset _
                    (Finset.mem_union_right _ (Finset.mem_image_of_mem _
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxv⟩)))
                  have hmul := mul_le_mul_of_nonpos_right hle_t (le_of_lt hvn)
                  dsimp only [tZero] at hmul
                  rw [div_mul_cancel₀ _ (ne_of_lt hvn)] at hmul
                  linarith
                · push Not at hvn
                  nlinarith
              rw [abs_of_nonneg hnn]
            · by_cases hxn : x k.castSucc < 0
              · have hsgn : sgn k = -1 := by simp [sgn, hxp, hxn]
                rw [hsgn, abs_of_neg hxn]
                have hnp : x k.castSucc + tstar * v k.castSucc ≤ 0 := by
                  by_cases hvp : 0 < v k.castSucc
                  · have hxv : x k.castSucc * v k.castSucc < 0 := mul_neg_of_neg_of_pos hxn hvp
                    have hle_t : tstar ≤ tZero k := Finset.min'_le Tset _
                      (Finset.mem_union_right _ (Finset.mem_image_of_mem _
                        (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxv⟩)))
                    have hmul := mul_le_mul_of_nonneg_right hle_t (le_of_lt hvp)
                    dsimp only [tZero] at hmul
                    rw [div_mul_cancel₀ _ (ne_of_lt (neg_lt_zero.mpr hvp) |>.symm |> fun _ => ne_of_gt hvp)] at hmul
                    linarith
                  · push Not at hvp
                    nlinarith
                rw [abs_of_nonpos hnp]
                ring
              · have hx0 : x k.castSucc = 0 := by linarith
                have hact_k : Sum.inr (Sum.inr k) ∈ act x := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  rw [Hpq18aNoiseMenuAux.dot_inr_inr, hx0]; rfl
                have hv0 : v k.castSucc = 0 := by
                  have := hv_ker _ hact_k
                  rwa [Hpq18aNoiseMenuAux.dot_inr_inr] at this
                simp [hx0, hv0]
          have hcost_eq : ∀ y : Fin (d + 1) → ℚ,
              cost (Hpq18aNoiseMenuAux.toPair y).1 (Hpq18aNoiseMenuAux.toPair y).2 =
                M * y (Fin.last d) + ∑ k : Fin d, b (k.val + 1) * |y k.castSucc| := by
            intro y
            dsimp only [cost]
            rw [Hpq18aNoiseMenuAux.sum_Icc_eq_fin]
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp only [Hpq18aNoiseMenuAux.toPair]
            have hcond : 1 ≤ k.val + 1 ∧ k.val + 1 ≤ d := ⟨by omega, by omega⟩
            simp only [hcond, and_self, ↓reduceDIte]
            have hcast : (⟨k.val + 1 - 1, by omega⟩ : Fin (d + 1)) = k.castSucc := Fin.ext (by simp)
            rw [hcast]
          rw [hcost_eq x', hcost_eq x]
          have hexp : M * x' (Fin.last d) + ∑ k : Fin d, b (k.val + 1) * |x' k.castSucc| =
              M * x (Fin.last d) + ∑ k : Fin d, b (k.val + 1) * |x k.castSucc| + tstar * Lcost v := by
            have hx'last : x' (Fin.last d) = x (Fin.last d) + tstar * v (Fin.last d) := by simp [x']
            rw [hx'last]
            have hsum_step : ∑ k : Fin d, b (k.val + 1) * |x' k.castSucc| =
                (∑ k : Fin d, b (k.val + 1) * |x k.castSucc|) +
                  tstar * ∑ k : Fin d, b (k.val + 1) * sgn k * v k.castSucc := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [habs_step k]
              ring
            rw [hsum_step]
            dsimp only [Lcost]
            ring
          rw [hexp]
          have hnp : tstar * Lcost v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt htstar_pos) hv_cost
          linarith
        have hact_sub : act x ⊆ act x' := by
          intro α hα
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ α, ?_⟩
          rw [hx'_dot α, hv_ker α hα, mul_zero, add_zero]
          exact (Finset.mem_filter.mp hα).2
        have hex_new : ∃ α ∈ act x', dotProduct (Hpq18aNoiseMenuAux.normal N d α) v ≠ 0 := by
          simp only [Tset, Finset.mem_union, Finset.mem_image] at htstar_mem
          rcases htstar_mem with (⟨i, hi, heq⟩ | ⟨i, hi, heq⟩) | ⟨k, hk, heq⟩
          · have hv_pos := (Finset.mem_filter.mp hi).2
            refine ⟨Sum.inl i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ne_of_gt hv_pos⟩
            rw [hx'_dot, ← heq]
            dsimp only [tInl]
            rw [div_mul_cancel₀ _ (ne_of_gt hv_pos)]
            ring
          · have hv_pos := (Finset.mem_filter.mp hi).2
            refine ⟨Sum.inr (Sum.inl i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ne_of_gt hv_pos⟩
            rw [hx'_dot, ← heq]
            dsimp only [tInr]
            rw [div_mul_cancel₀ _ (ne_of_gt hv_pos)]
            ring
          · have hxv := (Finset.mem_filter.mp hk).2
            have hv_ne_k : v k.castSucc ≠ 0 := by
              intro h0; rw [h0, mul_zero] at hxv; linarith
            refine ⟨Sum.inr (Sum.inr k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [hx'_dot, Hpq18aNoiseMenuAux.dot_inr_inr, Hpq18aNoiseMenuAux.dot_inr_inr, ← heq]
              dsimp only [tZero, Hpq18aNoiseMenuAux.rhs]
              rw [div_mul_cancel₀ _ hv_ne_k]
              ring
            · rw [Hpq18aNoiseMenuAux.dot_inr_inr]
              exact hv_ne_k
        have hspan_lt : spanAct x < spanAct x' := by
          have hle : spanAct x ≤ spanAct x' :=
            Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hact_sub))
          refine lt_of_le_of_ne hle ?_
          intro heq_span
          rcases hex_new with ⟨α, hα', hdot_ne⟩
          have hmem : Hpq18aNoiseMenuAux.normal N d α ∈ spanAct x := by
            rw [heq_span]
            exact Submodule.subset_span ⟨α, hα', rfl⟩
          let Ksub : Submodule ℚ (Fin (d + 1) → ℚ) :=
            { carrier := {w | dotProduct w v = 0}, zero_mem' := by simp, add_mem' := fun {w1 w2} h1 h2 => by rw [Set.mem_ofPred_eq] at h1 h2 ⊢; rw [add_dotProduct, h1, h2, add_zero],
              smul_mem' := fun r {w} h => by rw [Set.mem_ofPred_eq] at h ⊢; rw [smul_dotProduct, h, smul_zero] }
          have hleK : spanAct x ≤ Ksub := by
            rw [Submodule.span_le]
            rintro _ ⟨β, hβ, rfl⟩
            exact hv_ker β hβ
          exact hdot_ne (hleK hmem)
        have hfr_gt : Module.finrank ℚ (spanAct x) < Module.finrank ℚ (spanAct x') := by
          have hle_fr : Module.finrank ℚ (spanAct x) ≤ Module.finrank ℚ (spanAct x') :=
            LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective (le_of_lt hspan_lt))
          refine lt_of_le_of_ne hle_fr fun heq => ?_
          exact hspan_lt.ne (Submodule.eq_of_le_of_finrank_eq (le_of_lt hspan_lt) heq)
        rcases ih x' hx'_ok (by omega) with ⟨p, hpT, hp_le⟩
        exact ⟨p, hpT, le_trans hp_le hx'_cost⟩
  have hT_ne : T.Nonempty := by
    let x0 : Fin (d + 1) → ℚ := Fin.lastCases 1 (fun _ => 0)
    have hx0_ok : ok (Hpq18aNoiseMenuAux.toPair x0).1 (Hpq18aNoiseMenuAux.toPair x0).2 := by
      dsimp only [ok, S, K]
      rw [Hpq18aNoiseMenuAux.ok_toPair_iff]
      intro i
      rw [Hpq18aNoiseMenuAux.dot_inl, Hpq18aNoiseMenuAux.dot_inr_inl]
      simp [x0, Hpq18aNoiseMenuAux.rhs]
    rcases hclimb (d + 1) x0 hx0_ok (by omega) with ⟨p, hpT, _⟩
    exact ⟨p, hpT⟩
  rcases Finset.exists_min_image T (fun p => cost p.1 p.2) hT_ne with ⟨pmin, hpminT, hpmin⟩
  refine ⟨pmin, hpminT, ?_⟩
  intro c e hok_ce
  let x : Fin (d + 1) → ℚ := Hpq18aNoiseMenuAux.ofPair c e
  have hpair_eq : ∀ k ∈ K, (Hpq18aNoiseMenuAux.toPair x).1 k = c k := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
    dsimp only [Hpq18aNoiseMenuAux.toPair, x, Hpq18aNoiseMenuAux.ofPair]
    simp only [h1, h2, and_self, ↓reduceDIte]
    have hcast : (⟨k - 1, by omega⟩ : Fin (d + 1)) = (⟨k - 1, by omega⟩ : Fin d).castSucc := Fin.ext rfl
    rw [hcast, Fin.lastCases_castSucc]
    congr 1
    dsimp only
    omega
  have he_eq : (Hpq18aNoiseMenuAux.toPair x).2 = e := by
    simp [Hpq18aNoiseMenuAux.toPair, x, Hpq18aNoiseMenuAux.ofPair]
  have hx_ok : ok (Hpq18aNoiseMenuAux.toPair x).1 (Hpq18aNoiseMenuAux.toPair x).2 := by
    intro i hi
    rw [he_eq]
    have hsum : ∑ k ∈ K, (Hpq18aNoiseMenuAux.toPair x).1 k * (Nat.choose i k : ℚ) =
        ∑ k ∈ K, c k * (Nat.choose i k : ℚ) :=
      Finset.sum_congr rfl fun k hk => by rw [hpair_eq k hk]
    rw [hsum]
    exact hok_ce i hi
  have hcost_x : cost (Hpq18aNoiseMenuAux.toPair x).1 (Hpq18aNoiseMenuAux.toPair x).2 = cost c e := by
    dsimp only [cost]
    rw [he_eq]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by rw [hpair_eq k hk]
  rcases hclimb (d + 1) x hx_ok (by omega) with ⟨p, hpT, hple⟩
  rw [hcost_x] at hple
  exact le_trans (hpmin p hpT) hple
