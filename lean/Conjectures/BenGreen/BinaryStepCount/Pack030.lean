import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Conjectures.BenGreen.BinaryStepCount.Pack023
import Conjectures.BenGreen.BinaryStepCount.Pack028

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/RestrictionPotential.lean
section
open scoped BigOperators
namespace Green17
open Classical

 
theorem finite_mass_ge_of_mean_ge {Z : Type*} [Fintype Z]
    (p X : Z → ℝ) {t M d : ℝ}
    (hp : ∀ z, 0 ≤ p z) (hsum : ∑ z, p z = 1)
    (ht : 0 ≤ t) (hM : 0 < M) (hbound : ∀ z, X z ≤ M)
    (hmean : t + d ≤ ∑ z, p z * X z) :
    d / M ≤ ∑ z, if t ≤ X z then p z else 0 := by
  have hpt (z : Z) : p z * X z ≤ p z * t + M * (if t ≤ X z then p z else 0) := by
    split
    · have h₁ := mul_le_mul_of_nonneg_left (hbound z) (hp z)
      have h₂ := mul_nonneg (hp z) ht
      linarith
    · rename_i hz
      have h₁ := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hz)) (hp z)
      simpa using h₁
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun z _ => hpt z)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum, one_mul] at hh
  exact (div_le_iff₀ hM).2 (by linarith)

 
theorem restrictionPotential_mass {Z : Type*} [Fintype Z]
    (p e g s : Z → ℝ) (C δ B E G s₀ : ℝ)
    (hp : ∀ z, 0 ≤ p z) (hsum : ∑ z, p z = 1)
    (hC : 0 < C) (hδ : 0 < δ) (hB : 0 < B) (hE : 0 < E) (hG : 0 ≤ G) (hs₀ : 0 ≤ s₀)
    (he : ∀ z, 0 ≤ e z ∧ e z ≤ B^2) (hg : ∀ z, 0 ≤ g z)
    (hs : ∀ z, 0 ≤ s z ∧ s z ≤ e z)
    (hmeanE : ∑ z, p z * e z = E) (hmeanG : ∑ z, p z * g z = G)
    (hmeanS : s₀ ≤ ∑ z, p z * s z) :
    let Φ := (C * s₀ - G) / E
    let K := C + 2*δ + G/E
    δ * E / (K * B^2) ≤
      ∑ z, if Φ - 2*δ ≤ (C * s z - g z) / e z ∧ δ * E / K ≤ e z then p z else 0 := by
  classical
  dsimp only
  let Φ := (C * s₀ - G) / E
  let K := C + 2*δ + G/E
  let X (z : Z) := C * s z - g z - (Φ - 2*δ) * e z
  have hΦ : Φ * E = C * s₀ - G := div_mul_cancel₀ _ hE.ne'
  have hK : 0 < K := by
    have hge : 0 ≤ G/E := div_nonneg hG hE.le
    dsimp [K]
    linarith
  have hΦlower : -G/E ≤ Φ := by
    dsimp [Φ]
    apply (div_le_div_iff_of_pos_right hE).2
    linarith [mul_nonneg hC.le hs₀]
  have hbound (z : Z) : X z ≤ K * e z := by
    have hsz := mul_le_mul_of_nonneg_left (hs z).2 hC.le
    have hez := mul_le_mul_of_nonneg_right hΦlower (he z).1
    simp only [neg_div] at hez
    dsimp [X,K]
    linarith [hg z]
  have hmax (z : Z) : X z ≤ K * B^2 :=
    (hbound z).trans (mul_le_mul_of_nonneg_left (he z).2 hK.le)
  have hmeanEq : (∑ z, p z * X z) =
      C * (∑ z, p z * s z) - G - (Φ - 2*δ) * E := by
    rw [← hmeanG, ← hmeanE]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    dsimp [X]
    ring
  have hmean : δ*E + δ*E ≤ ∑ z, p z * X z := by
    rw [hmeanEq]
    linarith [mul_le_mul_of_nonneg_left hmeanS hC.le]
  have hgood (z : Z) (hz : δ*E ≤ X z) :
      Φ - 2*δ ≤ (C * s z - g z) / e z ∧ δ * E / K ≤ e z := by
    have hze : δ * E / K ≤ e z :=
      (div_le_iff₀ hK).2 (by simpa [mul_comm] using hz.trans (hbound z))
    have hep : 0 < e z := (div_pos (mul_pos hδ hE) hK).trans_le hze
    refine ⟨(le_div_iff₀ hep).2 ?_, hze⟩
    dsimp [X] at hz
    linarith [mul_nonneg hδ.le hE.le]
  calc
    _ ≤ ∑ z, if δ*E ≤ X z then p z else 0 :=
      finite_mass_ge_of_mean_ge p X hp hsum (mul_nonneg hδ.le hE.le)
        (mul_pos hK (sq_pos_of_pos hB)) hmax hmean
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z _
      by_cases hz : δ*E ≤ X z
      · simp [hz,hgood z hz,Φ,K]
      · simp only [ite_eq_right hz]
        split
        · exact hp z
        · exact le_rfl

 
theorem restrictionPotential_exists {Z : Type*} [Fintype Z]
    (p e g s : Z → ℝ) (C δ B E G s₀ : ℝ)
    (hp : ∀ z, 0 ≤ p z) (hsum : ∑ z, p z = 1)
    (hC : 0 < C) (hδ : 0 < δ) (hB : 0 < B) (hE : 0 < E) (hG : 0 ≤ G) (hs₀ : 0 ≤ s₀)
    (he : ∀ z, 0 ≤ e z ∧ e z ≤ B^2) (hg : ∀ z, 0 ≤ g z)
    (hs : ∀ z, 0 ≤ s z ∧ s z ≤ e z)
    (hmeanE : ∑ z, p z * e z = E) (hmeanG : ∑ z, p z * g z = G)
    (hmeanS : s₀ ≤ ∑ z, p z * s z) :
    let Φ := (C * s₀ - G) / E
    let K := C + 2*δ + G/E
    ∃ z, 0 < p z ∧ Φ - 2*δ ≤ (C * s z - g z) / e z ∧ δ * E / K ≤ e z := by
  classical
  dsimp only
  let good (z : Z) : Prop := (C * s₀ - G) / E - 2*δ ≤ (C * s z - g z) / e z ∧
    δ * E / (C + 2*δ + G/E) ≤ e z
  change ∃ z, 0 < p z ∧ good z
  have hmass := restrictionPotential_mass p e g s C δ B E G s₀ hp hsum hC hδ hB hE hG hs₀
    he hg hs hmeanE hmeanG hmeanS
  change δ * E / ((C + 2*δ + G/E) * B^2) ≤ ∑ z, if good z then p z else 0 at hmass
  have hpos : 0 < δ * E / ((C + 2*δ + G/E) * B^2) := by
    have hn := div_nonneg hG hE.le
    exact div_pos (mul_pos hδ hE) (mul_pos (by linarith) (sq_pos_of_pos hB))
  by_contra hn
  have hz (z : Z) : (if good z then p z else 0) ≤ 0 := by
    by_cases hb : good z
    · have hpz : ¬ 0 < p z := fun h => hn ⟨z,h,hb⟩
      simpa [hb] using le_of_not_gt hpz
    · simp [hb]
  have hle : (∑ z, if good z then p z else 0) ≤ 0 := Finset.sum_nonpos (fun z _ => hz z)
  exact (not_le_of_gt hpos) (hmass.trans hle)

end Green17
end

-- Green17/WeightedProjectionRank.lean
section
open scoped BigOperators
namespace Green17

private noncomputable def weightedEuclidean {A : Type*} (u : A → ℝ)
    (x : A → ℂ) : EuclideanSpace ℂ A :=
  WithLp.toLp 2 (fun a => (Real.sqrt (u a) : ℂ) * x a)

private noncomputable def unweightedEuclidean {A : Type*} (u : A → ℝ)
    (x : EuclideanSpace ℂ A) (a : A) : ℂ :=
  x a / (Real.sqrt (u a) : ℂ)

private theorem weightedEuclidean_unscale {A : Type*} (u : A → ℝ) (hu : ∀ a, 0 < u a)
    (x : EuclideanSpace ℂ A) :
    weightedEuclidean u (unweightedEuclidean u x) = x := by
  apply PiLp.ext
  intro a
  change (Real.sqrt (u a) : ℂ) * (x a / (Real.sqrt (u a) : ℂ)) = x a
  field_simp [show (Real.sqrt (u a) : ℂ) ≠ 0 by exact_mod_cast (Real.sqrt_pos.2 (hu a)).ne']

private theorem weightedEuclidean_inner {A : Type*} [Fintype A] (u : A → ℝ)
    (hu : ∀ a, 0 ≤ u a) (f g : A → ℂ) :
    inner ℂ (weightedEuclidean u g) (weightedEuclidean u f) = finiteWeightedInner u f g := by
  unfold finiteWeightedInner
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro a _
  change ((Real.sqrt (u a) : ℂ) * f a) * star ((Real.sqrt (u a) : ℂ) * g a) = _
  have h : ((Real.sqrt (u a) : ℂ))^2 = (u a : ℂ) := by exact_mod_cast Real.sq_sqrt (hu a)
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← h]
  ring

private theorem weightedEuclidean_norm_sq {A : Type*} [Fintype A] (u : A → ℝ)
    (hu : ∀ a, 0 ≤ u a) (f : A → ℂ) :
    ‖weightedEuclidean u f‖^2 = ∑ a, u a * ‖f a‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro a _
  change ‖(Real.sqrt (u a) : ℂ) * f a‖^2 = _
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hu a)]

 
theorem finiteWeightedBessel {A J : Type*} [Fintype A] [Fintype J] [DecidableEq J]
    (u : A → ℝ) (hu : ∀ a, 0 ≤ u a) (v : J → A → ℂ) (x : A → ℂ)
    (hv : ∀ i j, finiteWeightedInner u (v i) (v j) = if i = j then 1 else 0) :
    (∑ i, ‖finiteWeightedInner u x (v i)‖^2) ≤ ∑ a, u a * ‖x a‖^2 := by
  let V (i : J) := weightedEuclidean u (v i)
  have ho : Orthonormal ℂ V := by
    apply orthonormal_iff_ite.2
    intro i j
    change inner ℂ (weightedEuclidean u (v i)) (weightedEuclidean u (v j)) = _
    rw [weightedEuclidean_inner u hu, hv]
    by_cases hij : i = j
    · subst j; simp
    · simp [hij, Ne.symm hij]
  simpa only [V, weightedEuclidean_inner u hu, weightedEuclidean_norm_sq u hu] using
    ho.sum_inner_products_le (s := Finset.univ) (weightedEuclidean u x)

 
theorem finiteWeightedOverlap_le_card {A J K : Type*} [Fintype A] [Fintype J]
    [Fintype K] [DecidableEq J] [DecidableEq K]
    (u : A → ℝ) (hu : ∀ a, 0 ≤ u a) (v : J → A → ℂ) (q : K → A → ℂ)
    (hv : ∀ i j, finiteWeightedInner u (v i) (v j) = if i = j then 1 else 0)
    (hq : ∀ i j, finiteWeightedInner u (q i) (q j) = if i = j then 1 else 0) :
    (∑ i, ∑ k, ‖finiteWeightedInner u (v i) (q k)‖^2) ≤ (Fintype.card K : ℝ) := by
  rw [Finset.sum_comm]
  have hconj (f g : A → ℂ) : star (finiteWeightedInner u f g) = finiteWeightedInner u g f := by
    rw [← weightedEuclidean_inner u hu, ← weightedEuclidean_inner u hu]
    exact inner_conj_symm _ _
  calc
    _ ≤ ∑ k : K, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      have hb := finiteWeightedBessel u hu v (q k) hv
      have hn : (∑ a, u a * ‖q k a‖ ^ 2) = 1 := by
        apply Complex.ofReal_injective
        rw [← finiteWeightedInner_self, hq]
        simp
      rw [hn] at hb
      have hh (i : J) : ‖finiteWeightedInner u (v i) (q k)‖ =
          ‖finiteWeightedInner u (q k) (v i)‖ := by
        rw [← hconj, norm_star]
      simpa only [hh] using hb
    _ = _ := by simp

 
theorem weightedProjectionRank {A J : Type*} [Fintype A] [Fintype J]
    (u : A → ℝ) (hu : ∀ a, 0 < u a) (l : J → A → ℂ) :
    ∃ (d : ℕ) (q : Fin d → A → ℂ), d ≤ Fintype.card J ∧
      (∀ i j, finiteWeightedInner u (q i) (q j) = if i = j then 1 else 0) ∧
      (∀ x : A → ℂ, (∑ k, ‖finiteWeightedInner u x (q k)‖^2) ≤ ∑ a, u a * ‖x a‖^2) ∧
      (∀ (x : A → ℂ) (c : J → ℂ),
        (∑ a, u a * ‖x a‖^2) - (∑ k, ‖finiteWeightedInner u x (q k)‖^2) ≤
          ∑ a, u a * ‖x a - ∑ j, c j * l j a‖^2) := by
  classical
  let W := EuclideanSpace ℂ A
  let L (j : J) : W := weightedEuclidean u (l j)
  let K : Submodule ℂ W := Submodule.span ℂ (Set.range L)
  let d := Module.finrank ℂ K
  let b : OrthonormalBasis (Fin d) ℂ K := stdOrthonormalBasis ℂ K
  let q (k : Fin d) := unweightedEuclidean u (b k : W)
  have hn (a : A) : 0 ≤ u a := (hu a).le
  have hscale (k : Fin d) : weightedEuclidean u (q k) = (b k : W) :=
    weightedEuclidean_unscale u hu _
  have hd : d ≤ Fintype.card J := by
    have hset : Set.range L = ↑(Finset.univ.image L) := by ext j; simp
    change Module.finrank ℂ (Submodule.span ℂ (Set.range L)) ≤ _
    rw [hset]
    exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans_eq Finset.card_univ)
  have hq (i j : Fin d) : finiteWeightedInner u (q i) (q j) = if i = j then 1 else 0 := by
    rw [← weightedEuclidean_inner u hn, hscale, hscale]
    change inner ℂ (b j) (b i) = _
    rw [orthonormal_iff_ite.mp b.orthonormal]
    by_cases he : i = j
    · subst j; simp
    · simp [he, Ne.symm he]
  refine ⟨d,q,hd,hq,fun x => finiteWeightedBessel u hn q x hq,?_⟩
  intro x c
  let X : W := weightedEuclidean u x
  let Y : W := weightedEuclidean u (fun a => ∑ j, c j * l j a)
  have hYeq : Y = ∑ j, c j • L j := by
    apply PiLp.ext
    intro a
    change (PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : A => ℂ) a) Y = (PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : A => ℂ) a) (∑ j, c j • L j)
    rw [map_sum]
    simp only [map_smul]
    change (Real.sqrt (u a) : ℂ) * (∑ j, c j * l j a) =
      ∑ j, c j * ((Real.sqrt (u a) : ℂ) * l j a)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hY : Y ∈ K := by
    rw [hYeq]
    exact K.sum_mem fun j _ => K.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))
  have hdifference : X - Y = weightedEuclidean u (fun a => x a - ∑ j, c j * l j a) := by
    apply PiLp.ext
    intro a
    change (Real.sqrt (u a) : ℂ) * x a - (Real.sqrt (u a) : ℂ) * (∑ j, c j * l j a) =
      (Real.sqrt (u a) : ℂ) * (x a - ∑ j, c j * l j a)
    ring
  have hcap : (∑ k, ‖finiteWeightedInner u x (q k)‖^2) =
      ‖K.orthogonalProjectionOnto X‖^2 := by
    rw [← b.sum_sq_norm_inner_right]
    apply Finset.sum_congr rfl
    intro k _
    rw [← weightedEuclidean_inner u hn, hscale]
    change ‖inner ℂ (b k : W) X‖^2 = ‖inner ℂ (b k) (K.orthogonalProjectionOnto X)‖^2
    rw [K.inner_orthogonalProjectionOnto_eq_of_mem_left]
  have hmin : ‖X - K.starProjection X‖ ≤ ‖X-Y‖ := by
    rw [K.starProjection_minimal]
    apply ciInf_le (c := (⟨Y,hY⟩ : K))
    exact ⟨0, by rintro a ⟨y, rfl⟩; exact norm_nonneg _⟩
  have hpy := Submodule.norm_sq_eq_add_norm_sq_starProjection X K
  rw [Submodule.starProjection_orthogonal] at hpy
  rw [hcap, ← weightedEuclidean_norm_sq u hn x,
    ← weightedEuclidean_norm_sq u hn, ← hdifference]
  change ‖X‖^2 - ‖K.orthogonalProjectionOnto X‖^2 ≤ ‖X - Y‖^2
  change ‖X‖^2 = ‖K.orthogonalProjectionOnto X‖^2 + ‖X - K.starProjection X‖^2 at hpy
  nlinarith [norm_nonneg (X - K.starProjection X), norm_nonneg (X - Y)]

end Green17
end

-- Green17/RectSchmidt.lean
section
open scoped BigOperators
namespace Green17

theorem finiteWeightedInner_star_both {A : Type*} [Fintype A]
    (w : A → ℝ) (f g : A → ℂ) :
    finiteWeightedInner w (fun x => star (f x)) (fun x => star (g x)) =
      star (finiteWeightedInner w f g) := by
  unfold finiteWeightedInner
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro a _
  have H : star (w a : ℂ) = (w a : ℂ) := Complex.conj_ofReal _
  simp only [star_mul, star_star, H]
  ring

 
theorem rectGram_schmidt {A B K : Type*} [Fintype B] [Fintype K] [DecidableEq K]
    (v : B → ℝ) (F : A → B → ℂ) (a : K → A → ℂ) (b : K → B → ℂ) (c : K → ℝ)
    (hb : ∀ i j, finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0)
    (hF : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y)) (x x' : A) :
    rectGram v F F x x' = ∑ i, (((c i)^2 : ℝ) : ℂ) * (a i x * star (a i x')) := by
  change finiteWeightedInner v (F x) (F x') = _
  have H (z : A) : F z = fun y => ∑ i, ((c i : ℂ) * a i z) * b i y := by
    funext y
    simpa only [mul_assoc] using hF z y
  rw [H x,H x',finiteWeightedInner_sum_mul]
  simp_rw [hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · have hc : star (c i : ℂ) = (c i : ℂ) := Complex.conj_ofReal _
    simp only [ite_true, mul_one, star_mul, hc, Complex.ofReal_pow]
    ring
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem rectEnergy_schmidt {A B K : Type*} [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
    (u : A → ℝ) (v : B → ℝ) (F : A → B → ℂ) (a : K → A → ℂ) (b : K → B → ℂ) (c : K → ℝ)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0)
    (hF : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y)) :
    rectEnergy u v F F = ∑ i, c i ^ 4 := by
  let W (x : A × A) := u x.1 * u x.2
  let P (i : K) (x : A × A) := a i x.1 * star (a i x.2)
  have hP (i j : K) : finiteWeightedInner W (P i) (P j) = if i = j then 1 else 0 := by
    dsimp only [W,P]
    rw [finiteWeightedInner_prod u (a i) (fun x => star (a i x)) (a j) (fun x => star (a j x)),
      finiteWeightedInner_star_both,ha]
    by_cases h : i = j <;> simp [h]
  unfold rectEnergy
  simp_rw [rectGram_schmidt v F a b c hb hF]
  calc
    _ = ∑ x : A × A, W x * ‖∑ i, ((c i^2 : ℝ) : ℂ) * P i x‖ ^ 2 := by
      simp only [Fintype.sum_prod_type, W, P]
    _ = ∑ i, ‖((c i^2 : ℝ) : ℂ)‖ ^ 2 := weighted_orthonormal_sum_norm_sq _ _ _ hP
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (c i)),← pow_mul]

 
theorem rect_schmidt_peel_energy {A B K : Type*} [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
    (u : A → ℝ) (v : B → ℝ) (F : A → B → ℂ) (a : K → A → ℂ) (b : K → B → ℂ) (c : K → ℝ)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0)
    (hF : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y)) (j : K) :
    (∑ x : A, ∑ y : B,
      u x * v y * ‖F x y - (c j : ℂ) * (a j x * b j y)‖ ^ 2)
        = (∑ i, c i ^ 2) - c j ^ 2 := by
  let W (x : A × B) := u x.1 * v x.2
  let P (i : K) (x : A × B) := a i x.1 * b i x.2
  let d (i : K) : ℂ := if i = j then 0 else c i
  have hP (i k : K) : finiteWeightedInner W (P i) (P k) = if i = k then 1 else 0 := by
    dsimp only [W,P]
    rw [finiteWeightedInner_rect_prod,ha,hb]
    by_cases h : i = k <;> simp [h]
  have he (x : A) (y : B) : F x y - (c j : ℂ) * (a j x * b j y) =
      ∑ i, d i * (a i x * b i y) := by
    rw [hF, ← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    simp only [d,ite_true,zero_mul,add_zero,add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro i hi
    simp [(Finset.mem_erase.mp hi).1]
  simp_rw [he]
  calc
    _ = ∑ x : A × B, W x * ‖∑ i, d i * P i x‖^2 := by simp only [Fintype.sum_prod_type,W,P]
    _ = ∑ i, ‖d i‖ ^ 2 := weighted_orthonormal_sum_norm_sq _ _ _ hP
    _ = _ := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      simp only [d,ite_true,norm_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero, add_sub_cancel_right]
      apply Finset.sum_congr rfl
      intro i hi
      simp [(Finset.mem_erase.mp hi).1,Complex.norm_real,Real.norm_eq_abs,sq_abs]

noncomputable def rectL2Energy {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (F : A → B → ℂ) : ℝ :=
  ∑ x : A, ∑ y : B, u x * v y * ‖F x y‖ ^ 2

theorem rectEnergy_le_L2_sq_of_positive_weights {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (hu : ∀ a, 0 < u a) (hv : ∀ b, 0 < v b) (F : A → B → ℂ) :
    rectEnergy u v F F ≤ rectL2Energy u v F ^ 2 := by
  classical
  obtain ⟨eig,c,a,b,_,ha,hb,hF,hc⟩ := weightedSchmidt u v hu hv F
  have hA (i j : {k : A // 0 < eig k}) :
      finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0 := by
    by_cases h : i = j <;> simpa [h] using ha i j
  have hB (i j : {k : A // 0 < eig k}) :
      finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0 := by
    by_cases h : i = j <;> simpa [h] using hb i j
  rw [rectEnergy_schmidt u v F a b c hA hB hF]
  change (∑ i, c i^2) = rectL2Energy u v F at hc
  rw [← hc, pow_two, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ = c i^2 * c i^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i)) (sq_nonneg (c i))

 
theorem rectSchmidt_peel {A B : Type*} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (hu : ∀ a, 0 < u a) (hv : ∀ b, 0 < v b)
    (F : A → B → ℂ) (hF₀ : 0 < rectL2Energy u v F) :
    ∃ (c : ℝ) (a : A → ℂ) (b : B → ℂ),
      0 < c ∧ (∑ x, u x * ‖a x‖ ^ 2) = 1 ∧ (∑ y, v y * ‖b y‖ ^ 2) = 1 ∧
      rectEnergy u v F F / rectL2Energy u v F ≤ c^2 ∧
      rectL2Energy u v (fun x y => F x y - (c : ℂ) * (a x * b y)) =
        rectL2Energy u v F - c^2 := by
  classical
  obtain ⟨eig,c,a,b,hc₀,ha,hb,hF,hc⟩ := weightedSchmidt u v hu hv F
  let K := {x : A // 0 < eig x}
  have hk : Nonempty K := by
    rcases isEmpty_or_nonempty K with h | h
    · let _ := h
      have hz : (∑ j : K, c j^2) = 0 := Finset.sum_of_isEmpty _
      change (∑ j : K, c j^2) = rectL2Energy u v F at hc
      rw [hz] at hc
      exact False.elim ((ne_of_gt hF₀) hc.symm)
    · exact h
  have hA (i j : K) : finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0 := by
    by_cases h : i = j <;> simpa [h] using ha i j
  have hB (i j : K) : finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0 := by
    by_cases h : i = j <;> simpa [h] using hb i j
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset K) (fun j => c j^2) Finset.univ_nonempty
  refine ⟨c j,a j,b j,hc₀ j,?_,?_,?_,?_⟩
  · have h := hA j j
    simp only [ite_true, finiteWeightedInner_self] at h
    exact_mod_cast h
  · have h := hB j j
    simp only [ite_true, finiteWeightedInner_self] at h
    exact_mod_cast h
  · apply (div_le_iff₀ hF₀).2
    have hc' : (∑ i, c i^2) = rectL2Energy u v F := hc
    rw [rectEnergy_schmidt u v F a b c hA hB hF, ← hc', Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    calc
      _ = c i^2*c i^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hj i (Finset.mem_univ i)) (sq_nonneg (c i))
  · unfold rectL2Energy
    rw [rect_schmidt_peel_energy u v F a b c hA hB hF j, hc]

end Green17
end

-- Green17/WordRestrictionPotential.lean
section
open scoped BigOperators
namespace Green17

 
theorem word_restriction_potential_mass {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]
    [DecidableEq I] [DecidableEq J]
    (w : I ⊕ J → S → ℝ) (f g : (I ⊕ J → S) → ℂ)
    (C δ B : ℝ) (hw : ∀ i a, 0 ≤ w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (hC : 0 < C) (hδ : 0 < δ) (hB : 0 < B) (hf : ∀ x, ‖f x‖ ≤ B)
    (hfE : 0 < wordL2Energy w f) :
    let v : J → S → ℝ := fun j => w (Sum.inr j)
    let p (x : I → S) := ∏ i, w (Sum.inl i) (x i)
    let E := wordL2Energy w f
    let G := wordL2Energy w g
    let e (x : I → S) := wordL2Energy v (restrictSumLeft f x)
    let d (x : I → S) := wordL2Energy v (restrictSumLeft g x)
    let s (x : I → S) :=
      √(wordSwapEnergy v (restrictSumLeft f x) (restrictSumLeft f x))
    let Φ := (C*√(wordSwapEnergy w f f)-G)/E
    let K := C+2*δ+G/E
    δ*E/(K*B^2) ≤ ∑ x, if Φ-2*δ ≤ (C*s x-d x)/e x ∧ δ*E/K ≤ e x then p x else 0 := by
  classical
  dsimp only
  let v : J → S → ℝ := fun j => w (Sum.inr j)
  let h₁ (j : J) (a : S) : 0 ≤ v j a := hw (Sum.inr j) a
  let h₂ (j : J) : (∑ a, v j a) = 1 := hw₁ (Sum.inr j)
  exact restrictionPotential_mass
    (fun x : I → S => ∏ i, w (Sum.inl i) (x i))
    (fun x => wordL2Energy v (restrictSumLeft f x))
    (fun x => wordL2Energy v (restrictSumLeft g x))
    (fun x => √(wordSwapEnergy v (restrictSumLeft f x) (restrictSumLeft f x)))
    C δ B (wordL2Energy w f) (wordL2Energy w g) (√(wordSwapEnergy w f f))
    (fun _ => Finset.prod_nonneg fun i _ => hw (Sum.inl i) _)
    (wordProductMass_total _ (fun i => hw₁ (Sum.inl i)))
    hC hδ hB hfE (wordL2Energy_nonneg w g hw) (Real.sqrt_nonneg _)
    (fun x => ⟨wordL2Energy_nonneg _ _ h₁,wordL2Energy_bound _ _ h₁ h₂ B (fun _ => hf _)⟩)
    (fun _ => wordL2Energy_nonneg _ _ h₁)
    (fun _ => ⟨Real.sqrt_nonneg _,sqrt_wordSwapEnergy_le_L2 _ _ h₁⟩)
    (wordL2Energy_restriction_mean w f) (wordL2Energy_restriction_mean w g)
    (wordSwapEnergy_sum_restriction_mono w f hw)

end Green17
end

-- Green17/MaskPeel.lean
section
open scoped BigOperators
namespace Green17

theorem wordL2Energy_mask_rectangle {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) :
    wordL2Energy w f =
      rectL2Energy (outsideWeight m w) (maskWeight m w) (Function.swap (splitFn m f)) := by
  unfold wordL2Energy rectL2Energy
  let e := (maskWords (S := S) m).trans (Equiv.prodComm _ _)
  rw [← Fintype.sum_prod_type (fun p : ({i : I // i ∉ m} → S) × (↥m → S) =>
    outsideWeight m w p.1 * maskWeight m w p.2 * ‖splitFn m f p.2 p.1‖ ^ 2)]
  apply Fintype.sum_equiv e
  intro x
  dsimp only [e, Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  simp only [splitFn, Prod.mk.eta, Equiv.symm_apply_apply]
  rw [mul_comm (outsideWeight m w _)]
  exact congrArg (fun r : ℝ => r * ‖f x‖^2) (maskWords_product_weight m w x).symm

theorem maskEnergy_le_wordL2_sq {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i a, 0 < w i a) :
    maskEnergy m w f f ≤ wordL2Energy w f ^ 2 := by
  rw [wordL2Energy_mask_rectangle m]
  exact rectEnergy_le_L2_sq_of_positive_weights _ _
    (fun _ => Finset.prod_pos fun i _ => hw i.1 _)
    (fun _ => Finset.prod_pos fun i _ => hw i.1 _) _

 
theorem high_mask_mass {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i a, 0 < w i a)
    (he : 0 < wordL2Energy w f) :
    let p : ℝ := (Fintype.card (Finset I) : ℝ)⁻¹
    wordSwapEnergy w f f / (2 * wordL2Energy w f ^ 2) ≤
      ∑ m : Finset I, if wordSwapEnergy w f f / 2 ≤ maskEnergy m w f f then p else 0 := by
  classical
  dsimp only
  let p : ℝ := (Fintype.card (Finset I) : ℝ)⁻¹
  have hp₀ : 0 ≤ p := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hcard : (Fintype.card (Finset I) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Finset I) ≠ 0)
  have hsum : (∑ _ : Finset I, p) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, p, mul_inv_cancel₀ hcard]
  let q := wordSwapEnergy w f f
  have hmean : q / 2 + q / 2 ≤ ∑ m : Finset I, p * maskEnergy m w f f := by
    have H : (∑ m : Finset I, p * maskEnergy m w f f) = q := by
      rw [← Finset.mul_sum]
      unfold q wordSwapEnergy p
      ring
    rw [H]
    linarith
  have h := finite_mass_ge_of_mean_ge (fun _ : Finset I => p) (fun m => maskEnergy m w f f)
    (fun _ => hp₀) hsum
    (div_nonneg (wordSwapEnergy_nonneg w f f (fun i a => (hw i a).le)) (by norm_num))
    (sq_pos_of_pos he) (fun m => maskEnergy_le_wordL2_sq m w f hw) hmean
  have harith : q/2/(wordL2Energy w f ^ 2) = q/(2*wordL2Energy w f ^ 2) := by ring
  rw [← harith]
  exact h

 
theorem fixed_mask_schmidt_peel {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i a, 0 < w i a)
    (he : 0 < wordL2Energy w f) :
    ∃ (c : ℝ) (a : ({i : I // i ∉ m} → S) → ℂ) (b : (↥m → S) → ℂ),
      0 < c ∧ maskEnergy m w f f / wordL2Energy w f ≤ c^2 ∧
      wordL2Energy w (fun x => f x - (c:ℂ) * (a (maskWords m x).2 * b (maskWords m x).1)) =
        wordL2Energy w f - c^2 := by
  let u := outsideWeight m w
  let v := maskWeight m w
  let F := Function.swap (splitFn m f)
  have hs : wordL2Energy w f = rectL2Energy u v F := wordL2Energy_mask_rectangle m w f
  obtain ⟨c,a,b,hc,ha,hb,hc',he'⟩ := rectSchmidt_peel u v
    (fun _ => Finset.prod_pos fun i _ => hw i.1 _) (fun _ => Finset.prod_pos fun i _ => hw i.1 _)
    F (hs ▸ he)
  refine ⟨c,a,b,hc,?_,?_⟩
  · rw [hs]
    exact hc'
  · let G (x : I → S) := f x - (c:ℂ) * (a (maskWords m x).2 * b (maskWords m x).1)
    change wordL2Energy w G = _
    rw [wordL2Energy_mask_rectangle m w G, hs]
    have H : Function.swap (splitFn m G) = fun x y => F x y - (c:ℂ) * (a x * b y) := by
      funext x y
      simp only [Function.swap, splitFn, G,F,Equiv.apply_symm_apply]
    rw [H]
    exact he'

 
theorem high_mask_quantitative_peel {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i a, 0 < w i a)
    (he : 0 < wordL2Energy w f) (hm : wordSwapEnergy w f f / 2 ≤ maskEnergy m w f f) :
    ∃ (c : ℝ) (a : ({i : I // i ∉ m} → S) → ℂ) (b : (↥m → S) → ℂ),
      0 < c ∧ wordSwapEnergy w f f / (2*wordL2Energy w f) ≤ c^2 ∧
      wordL2Energy w (fun x => f x - (c:ℂ) * (a (maskWords m x).2 * b (maskWords m x).1)) =
        wordL2Energy w f - c^2 := by
  obtain ⟨c,a,b,hc,hc',hr⟩ := fixed_mask_schmidt_peel m w f hw he
  refine ⟨c,a,b,hc,?_,hr⟩
  rw [← div_div]
  exact (div_le_div_of_nonneg_right hm he.le).trans hc'

end Green17
end

-- Green17/AgreementMasks.lean
section
open scoped BigOperators
namespace Green17

 
def agreementMask {I : Type*} [Fintype I] [DecidableEq I]
    (s t : Finset I) : Finset I :=
  (s ∩ t) ∪ ((Finset.univ \ s) ∩ (Finset.univ \ t))

theorem mem_agreementMask {I : Type*} [Fintype I] [DecidableEq I]
    (s t : Finset I) (i : I) :
    i ∈ agreementMask s t ↔ (i ∈ s ↔ i ∈ t) := by
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [agreementMask, hs, ht]

theorem agreementMask_involutive {I : Type*} [Fintype I] [DecidableEq I] (s : Finset I) :
    Function.Involutive (agreementMask s) := by
  intro t
  ext i
  by_cases hs : i ∈ s <;> simp only [mem_agreementMask, hs, true_iff, false_iff, not_not]

 
theorem agreementMask_uniform {I A : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid A]
    (s : Finset I) (f : Finset I → A) :
    (∑ t, f (agreementMask s t)) = ∑ t, f t :=
  Fintype.sum_equiv ((agreementMask_involutive s).toPerm _) _ _ (fun _ => rfl)

end Green17
end

-- Green17/FractionalTopWeights.lean
section
open scoped BigOperators
namespace Green17

 
theorem exists_top_weight_subset {K : Type*} [DecidableEq K]
    (w : K → ℝ) (S : Finset K) (r : ℕ) (hr : r ≤ S.card) :
    ∃ T ⊆ S, T.card = r ∧
      ∀ i ∈ T, ∀ j ∈ S, j ∉ T → w j ≤ w i := by
  induction r generalizing S with
  | zero =>
      refine ⟨∅,Finset.empty_subset _,rfl,?_⟩
      simp
  | succ r ih =>
      have hS : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image S w hS
      have hcard : r ≤ (S.erase k).card := by
        rw [Finset.card_erase_of_mem hk]
        omega
      obtain ⟨T,hT,hTcard,hordered⟩ := ih (S.erase k) hcard
      have hkT : k ∉ T := fun h => (Finset.mem_erase.mp (hT h)).1 rfl
      refine ⟨insert k T, Finset.insert_subset hk (fun i hi => (Finset.mem_erase.mp (hT hi)).2),
        ?_,?_⟩
      · rw [Finset.card_insert_of_notMem hkT, hTcard]
      · intro i hi j hj hjT
        rcases Finset.mem_insert.mp hi with he | hi
        · subst i
          exact hmax j hj
        · have hjk : j ≠ k := fun he => hjT (Finset.mem_insert.mpr (Or.inl he))
          exact hordered i hi j (Finset.mem_erase.mpr ⟨hjk,hj⟩)
            (fun h => hjT (Finset.mem_insert.mpr (Or.inr h)))

 
theorem fractional_weight_le_top_subset {K : Type*} [Fintype K] [DecidableEq K]
    (w p : K → ℝ) (T : Finset K)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hpSum : (∑ i, p i) ≤ T.card)
    (hT : ∀ i ∈ T, ∀ j ∉ T, w j ≤ w i) :
    (∑ i, w i * p i) ≤ ∑ i ∈ T, w i := by
  rcases T.eq_empty_or_nonempty with hT₀ | hT₀
  · subst T
    simp only [Finset.card_empty, Nat.cast_zero, Finset.sum_empty] at hpSum ⊢
    have hi (i : K) : p i = 0 :=
      le_antisymm ((Finset.single_le_sum (fun j _ => (hp j).1) (Finset.mem_univ i)).trans hpSum) (hp i).1
    simp [hi]
  · obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image T w hT₀
    let m := w a
    have hm : 0 ≤ m := hw a
    have hone (i : K) :
        w i * p i ≤ m * p i + if i ∈ T then w i - m else 0 := by
      by_cases hi : i ∈ T
      · have hdiff : 0 ≤ w i - m := sub_nonneg.mpr (hmin i hi)
        have H := mul_le_of_le_one_right hdiff (hp i).2
        simp only [hi, ite_true]
        linarith
      · have H := mul_le_mul_of_nonneg_right (hT a ha i hi) (hp i).1
        simpa [hi, m] using H
    have hsum : (∑ i : K, if i ∈ T then w i - m else 0) = ∑ i ∈ T, (w i-m) := by
      rw [← Finset.sum_filter]
      simp
    calc
      _ ≤ ∑ i, (m*p i + if i ∈ T then w i-m else 0) :=
        Finset.sum_le_sum fun i _ => hone i
      _ = m*(∑ i,p i) + ∑ i ∈ T, (w i-m) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
      _ ≤ m*T.card + ∑ i ∈ T, (w i-m) := add_le_add (mul_le_mul_of_nonneg_left hpSum hm) (le_refl _)
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        ring

 
theorem fractional_weight_top_rank {K : Type*} [Fintype K] [DecidableEq K]
    (w : K → ℝ) (r : ℕ) (hw : ∀ i, 0 ≤ w i) :
    ∃ T : Finset K, T.card = min r (Fintype.card K) ∧
      ∀ p : K → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1) → (∑ i, p i) ≤ r →
        (∑ i, w i * p i) ≤ ∑ i ∈ T, w i := by
  let N := Fintype.card K
  obtain ⟨T,_,hcard,htop⟩ := exists_top_weight_subset w Finset.univ (min r N)
    (by simpa only [Finset.card_univ] using (min_le_right r N))
  refine ⟨T,hcard,?_⟩
  intro p hp hsum
  apply fractional_weight_le_top_subset w p T hw hp _ (fun i hi j hj => htop i hi j (Finset.mem_univ j) hj)
  rw [hcard, Nat.cast_min]
  apply le_min hsum
  calc
    _ ≤ ∑ _ : K, (1:ℝ) := Finset.sum_le_sum fun i _ => (hp i).2
    _ = _ := by simp [N]

end Green17
end

-- Green17/AgreementRank.lean
section
open scoped BigOperators
namespace Green17

 
def MaskRank {I S K : Type*} [DecidableEq I] [Fintype K]
    (m : Finset I) (f : (I → S) → ℂ) : Prop :=
  ∃ (a : K → (↥m → S) → ℂ) (b : K → ({i : I // i ∉ m} → S) → ℂ),
    ∀ x, f x = ∑ k, a k (maskWords m x).1 * b k (maskWords m x).2

theorem maskRank_add {I S K L : Type*} [DecidableEq I] [Fintype K] [Fintype L]
    (m : Finset I) (f g : (I → S) → ℂ)
    (hf : MaskRank (K := K) m f) (hg : MaskRank (K := L) m g) :
    MaskRank (K := K ⊕ L) m (fun x => f x + g x) := by
  obtain ⟨a,b,ha⟩ := hf
  obtain ⟨c,d,hc⟩ := hg
  refine ⟨Sum.elim a c, Sum.elim b d, ?_⟩
  intro x
  dsimp only
  rw [Fintype.sum_sum_type, ha, hc]
  rfl

 
def pullMask {I : Type*} [DecidableEq I] (keep m : Finset I) : Finset ↥keep :=
  Finset.univ.filter fun i => i.1 ∈ m

@[simp] theorem mem_pullMask {I : Type*} [DecidableEq I]
    (keep m : Finset I) (i : ↥keep) : i ∈ pullMask keep m ↔ i.1 ∈ m := by simp [pullMask]

def sliceMask {I S : Type*} [DecidableEq I] (keep : Finset I)
    (z : {i : I // i ∉ keep} → S) (f : (I → S) → ℂ) (x : ↥keep → S) : ℂ :=
  f ((maskWords keep).symm (x,z))

 
theorem maskRank_restrict {I S K : Type*} [DecidableEq I] [Fintype K]
    (m keep : Finset I) (z : {i : I // i ∉ keep} → S) (f : (I → S) → ℂ)
    (hf : MaskRank (K := K) m f) :
    MaskRank (K := K) (pullMask keep m) (sliceMask keep z f) := by
  obtain ⟨a,b,h⟩ := hf
  let liftIn (x : ↥(pullMask keep m) → S) (i : ↥m) :=
    if hi : i.1 ∈ keep then x ⟨⟨i.1,hi⟩,(mem_pullMask keep m _).2 i.2⟩ else z ⟨i.1,hi⟩
  let liftOut (x : {i : ↥keep // i ∉ pullMask keep m} → S) (i : {i : I // i ∉ m}) :=
    if hi : i.1 ∈ keep then x ⟨⟨i.1,hi⟩,fun hm => i.2 ((mem_pullMask keep m _).1 hm)⟩
      else z ⟨i.1,hi⟩
  refine ⟨fun k x => a k (liftIn x),fun k x => b k (liftOut x),?_⟩
  intro x
  unfold sliceMask
  rw [h]
  have hI : liftIn (maskWords (pullMask keep m) x).1 =
        (maskWords m ((maskWords keep).symm (x,z))).1 := by
    funext i
    by_cases hi : i.1 ∈ keep <;> simp [liftIn,maskWords,hi]
  have hO : liftOut (maskWords (pullMask keep m) x).2 =
        (maskWords m ((maskWords keep).symm (x,z))).2 := by
    funext i
    by_cases hi : i.1 ∈ keep <;> simp [liftOut,maskWords,hi]
  dsimp only
  rw [hI,hO]

 
theorem pullMask_agreement_eq {I : Type*} [Fintype I] [DecidableEq I] (s t : Finset I) :
    pullMask (agreementMask s t) s = pullMask (agreementMask s t) t := by
  ext i
  rw [mem_pullMask,mem_pullMask]
  exact (mem_agreementMask s t i.1).1 i.2

 
theorem maskRank_agreement_add {I S K L : Type*} [Fintype I] [DecidableEq I]
    [Fintype K] [Fintype L] (s t : Finset I)
    (z : {i : I // i ∉ agreementMask s t} → S) (f g : (I → S) → ℂ)
    (hf : MaskRank (K := K) s f) (hg : MaskRank (K := L) t g) :
    MaskRank (K := K ⊕ L) (pullMask (agreementMask s t) s)
      (sliceMask (agreementMask s t) z (fun x => f x + g x)) := by
  have hf' := maskRank_restrict s (agreementMask s t) z f hf
  have hg' := maskRank_restrict t (agreementMask s t) z g hg
  rw [← pullMask_agreement_eq s t] at hg'
  exact maskRank_add _ _ _ hf' hg'

end Green17
end

-- Green17/RankCapture.lean
section
open scoped BigOperators
namespace Green17

 
theorem capturedSchmidt_energy {A B K Q : Type*}
    [Fintype A] [Fintype B] [Fintype K] [Fintype Q] [DecidableEq K]
    (u : A → ℝ) (v : B → ℝ) (F : A → B → ℂ)
    (a : K → A → ℂ) (b : K → B → ℂ) (c : K → ℝ) (q : Q → A → ℂ)
    (hb : ∀ i j, finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0)
    (hF : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y)) :
    (∑ y : B, v y * ∑ k : Q, ‖finiteWeightedInner u (fun x => F x y) (q k)‖ ^ 2) =
      ∑ i : K, c i^2 * ∑ k : Q, ‖finiteWeightedInner u (a i) (q k)‖^2 := by
  have hproj (y : B) (k : Q) :
      finiteWeightedInner u (fun x => F x y) (q k) =
        ∑ i, ((c i : ℂ) * finiteWeightedInner u (a i) (q k)) * b i y := by
    have he : (fun x => F x y) = fun x => ∑ i, ((c i : ℂ) * b i y) * a i x := by
      funext x
      rw [hF]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he, finiteWeightedInner_sum_left]
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc
    _ = ∑ k : Q, ∑ y : B, v y * ‖finiteWeightedInner u (fun x => F x y) (q k)‖^2 := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ k : Q, ∑ i : K, ‖(c i : ℂ) * finiteWeightedInner u (a i) (q k)‖^2 := by
      apply Finset.sum_congr rfl
      intro k _
      simp_rw [hproj]
      exact weighted_orthonormal_sum_norm_sq v b _ hb
    _ = _ := by
      simp_rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.mul_sum]
      exact Finset.sum_comm

 
theorem schmidt_rect_orthonormal {A B K : Type*}
    [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
    (u : A → ℝ) (v : B → ℝ) (a : K → A → ℂ) (b : K → B → ℂ)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0)
    (i j : K) :
    finiteWeightedInner (fun p : A × B => u p.1 * v p.2)
      (fun p => a i p.1 * b i p.2) (fun p => a j p.1 * b j p.2) =
      if i = j then 1 else 0 := by
  rw [finiteWeightedInner_rect_prod, ha, hb]
  by_cases h : i = j <;> simp [h]

noncomputable def schmidtTruncation {A B K : Type*}
    (T : Finset K) (a : K → A → ℂ) (b : K → B → ℂ) (c : K → ℝ) (x : A) (y : B) : ℂ :=
  ∑ i ∈ T, (c i : ℂ) * (a i x * b i y)

 
theorem truncated_schmidt_residual_energy {A B K : Type*}
    [Fintype A] [Fintype B] [Fintype K] [DecidableEq K]
    (u : A → ℝ) (v : B → ℝ) (F : A → B → ℂ) (a : K → A → ℂ) (b : K → B → ℂ) (c : K → ℝ)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0)
    (hF : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y)) (T : Finset K) :
    rectL2Energy u v (fun x y => F x y - schmidtTruncation T a b c x y) =
      (∑ i : K, c i^2) - ∑ i ∈ T, c i^2 := by
  let d (i : K) : ℂ := if i ∈ T then 0 else c i
  let W (p : A × B) := u p.1 * v p.2
  let P (i : K) (p : A × B) := a i p.1 * b i p.2
  have hP : ∀ i j, finiteWeightedInner W (P i) (P j) = if i = j then 1 else 0 :=
    schmidt_rect_orthonormal u v a b ha hb
  have he (x : A) (y : B) :
      F x y - schmidtTruncation T a b c x y = ∑ i, d i * (a i x * b i y) := by
    rw [hF, schmidtTruncation]
    have hs : (∑ i ∈ Finset.univ \ T, (c i : ℂ) * (a i x * b i y)) +
        (∑ i ∈ T, (c i : ℂ) * (a i x * b i y)) =
        ∑ i, (c i : ℂ) * (a i x * b i y) := Finset.sum_sdiff (Finset.subset_univ T)
    rw [← hs, add_sub_cancel_right]
    have ht : (Finset.univ.filter (fun i : K => i ∉ T)) = Finset.univ \ T := by ext i; simp
    rw [← ht, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ T <;> simp [d,h]
  unfold rectL2Energy
  simp_rw [he]
  calc
    _ = ∑ p : A × B, W p * ‖∑ i, d i * P i p‖^2 := by simp only [Fintype.sum_prod_type, W,P]
    _ = ∑ i, ‖d i‖^2 := weighted_orthonormal_sum_norm_sq _ _ _ hP
    _ = _ := by
      have h : (∑ i : K, ‖d i‖^2) = ∑ i ∈ Finset.univ \ T, c i^2 := by
        have h' : (Finset.univ.filter (fun i : K => i ∉ T)) = Finset.univ \ T := by ext i; simp
        rw [← h', Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ T <;> simp [d,hi,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      rw [h]
      have hg : (∑ i ∈ Finset.univ \ T, c i^2) + (∑ i ∈ T, c i^2) =
          ∑ i, c i^2 := Finset.sum_sdiff (Finset.subset_univ T)
      linarith

end Green17
end

-- Green17/MaskRankBound.lean
section
open scoped BigOperators
namespace Green17

def MaskRankLE {I S : Type*} [DecidableEq I]
    (r : ℕ) (m : Finset I) (f : (I → S) → ℂ) : Prop :=
  ∃ d ≤ r, MaskRank (K := Fin d) m f

theorem maskRank_index_equiv {I S K L : Type*} [DecidableEq I] [Fintype K] [Fintype L]
    (e : K ≃ L) (m : Finset I) (f : (I → S) → ℂ) (hf : MaskRank (K := K) m f) :
    MaskRank (K := L) m f := by
  obtain ⟨a,b,h⟩ := hf
  refine ⟨a ∘ e.symm,b ∘ e.symm,?_⟩
  intro x
  rw [h]
  apply Fintype.sum_equiv e
  intro k
  simp

theorem maskRankLE_zero {I S : Type*} [DecidableEq I] (r : ℕ) (m : Finset I) :
    MaskRankLE r m (fun _ : I → S => (0:ℂ)) := by
  refine ⟨0,Nat.zero_le _,fun _ => 0,fun _ => 0,?_⟩
  simp

theorem maskRankLE_one {I S : Type*} [DecidableEq I] (m : Finset I)
    (a : (↥m → S) → ℂ) (b : ({i : I // i ∉ m} → S) → ℂ) :
    MaskRankLE 1 m (fun x => a (maskWords m x).1 * b (maskWords m x).2) := by
  refine ⟨1,le_rfl,fun _ => a,fun _ => b,?_⟩
  simp

theorem maskRankLE_agreement_add {I S : Type*} [Fintype I] [DecidableEq I]
    (s t : Finset I) (r d : ℕ)
    (z : {i : I // i ∉ agreementMask s t} → S) (f g : (I → S) → ℂ)
    (hf : MaskRankLE r s f) (hg : MaskRankLE d t g) :
    MaskRankLE (r+d) (pullMask (agreementMask s t) s)
      (sliceMask (agreementMask s t) z (fun x => f x + g x)) := by
  obtain ⟨k,hk,hF⟩ := hf
  obtain ⟨l,hl,hG⟩ := hg
  have H := maskRank_agreement_add s t z f g hF hG
  exact ⟨k+l,Nat.add_le_add hk hl,maskRank_index_equiv finSumFinEquiv _ _ H⟩

end Green17
end

-- Green17/WeightedEckartYoung.lean
section
open scoped BigOperators
namespace Green17
open Classical

 
theorem schmidt_top_residual_le_separated {A B K R : Type*}
    [Fintype A] [Fintype B] [Fintype K] [Fintype R] [DecidableEq K]
    (u : A → ℝ) (v : B → ℝ) (hu : ∀ x, 0 < u x) (hv : ∀ y, 0 ≤ v y)
    (F : A → B → ℂ) (a : K → A → ℂ) (b : K → B → ℂ) (c : K → ℝ)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0)
    (hF : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y))
    (hc : (∑ i, c i^2) = rectL2Energy u v F)
    (r : ℕ) (T : Finset K)
    (hT : ∀ p : K → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1) → (∑ i, p i) ≤ r →
      (∑ i, c i^2 * p i) ≤ ∑ i ∈ T, c i^2)
    (hr : Fintype.card R ≤ r) (l : R → A → ℂ) (k : R → B → ℂ) :
    rectL2Energy u v (fun x y => F x y - schmidtTruncation T a b c x y) ≤
      rectL2Energy u v (fun x y => F x y - ∑ j : R, l j x * k j y) := by
  obtain ⟨d,q,hd,hq,hcontract,hres⟩ := weightedProjectionRank u hu l
  let p (i : K) := ∑ t : Fin d, ‖finiteWeightedInner u (a i) (q t)‖ ^ 2
  have hp (i : K) : 0 ≤ p i ∧ p i ≤ 1 := by
    have hnorm (i : K) : (∑ x, u x * ‖a i x‖^2) = 1 := by
      have hh := ha i i
      simp only [ite_true, finiteWeightedInner_self] at hh
      exact_mod_cast hh
    exact ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, (hcontract (a i)).trans_eq (hnorm i)⟩
  have hP : (∑ i, p i) ≤ r := by
    have H := finiteWeightedOverlap_le_card u (fun x => (hu x).le) a q ha hq
    rw [Fintype.card_fin] at H
    exact H.trans (by exact_mod_cast (hd.trans hr))
  have hcapture : (∑ y : B, v y * ∑ t : Fin d,
      ‖finiteWeightedInner u (fun x => F x y) (q t)‖^2) =
      ∑ i, c i^2 * p i := capturedSchmidt_energy u v F a b c q hb hF
  have hcolumn (y : B) :
      (∑ x : A, u x * ‖F x y‖^2) -
          (∑ t : Fin d, ‖finiteWeightedInner u (fun x => F x y) (q t)‖^2) ≤
        ∑ x : A, u x * ‖F x y - ∑ j : R, l j x * k j y‖^2 := by
    have h := hres (fun x => F x y) (fun j => k j y)
    have he (x : A) : (∑ j : R, k j y * l j x) = ∑ j : R, l j x * k j y := by
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    simpa only [he] using h
  have hmatrix :
      rectL2Energy u v F - (∑ i, c i^2 * p i) ≤
        rectL2Energy u v (fun x y => F x y - ∑ j : R, l j x * k j y) := by
    have hE : (∑ y : B, v y * ∑ x : A, u x * ‖F x y‖^2) = rectL2Energy u v F := by
      unfold rectL2Energy
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    calc
      _ = ∑ y : B, v y * ((∑ x : A, u x * ‖F x y‖^2) -
          ∑ t : Fin d, ‖finiteWeightedInner u (fun x => F x y) (q t)‖^2) := by
        simp only [mul_sub, Finset.sum_sub_distrib, hE, hcapture]
      _ ≤ ∑ y : B, v y * ∑ x : A, u x * ‖F x y - ∑ j : R, l j x * k j y‖^2 :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hcolumn y) (hv y)
      _ = _ := by
        unfold rectL2Energy
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        rw [← mul_assoc, mul_comm (v y)]
  rw [truncated_schmidt_residual_energy u v F a b c ha hb hF T, hc]
  exact (sub_le_sub_left (hT p hp hP) _).trans hmatrix

 
theorem weightedEckartYoung {A B : Type} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (hu : ∀ x, 0 < u x) (hv : ∀ y, 0 < v y)
    (F : A → B → ℂ) (r : ℕ) :
    ∃ (eig : A → ℝ) (c : {i // 0 < eig i} → ℝ)
      (a : {i // 0 < eig i} → A → ℂ) (b : {i // 0 < eig i} → B → ℂ)
      (T : Finset {i // 0 < eig i}),
      T.card ≤ r ∧
      (∀ i, 0 < c i) ∧
      (∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0) ∧
      (∀ i j, finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0) ∧
      (∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y)) ∧
      (∀ i ∈ T, ∀ j ∉ T, c j^2 ≤ c i^2) ∧
      (∀ {R : Type} [Fintype R], Fintype.card R ≤ r → ∀ (l : R → A → ℂ) (k : R → B → ℂ),
        rectL2Energy u v (fun x y => F x y - schmidtTruncation T a b c x y) ≤
          rectL2Energy u v (fun x y => F x y - ∑ j, l j x * k j y)) := by
  classical
  obtain ⟨eig,c,a,b,hc₀,ha,hb,hF,hc⟩ := weightedSchmidt u v hu hv F
  let K := {i : A // 0 < eig i}
  let W (i : K) := c i^2
  obtain ⟨T,_,hcard,hord⟩ := exists_top_weight_subset W (Finset.univ : Finset K) (min r (Fintype.card K))
    (by rw [Finset.card_univ]; exact min_le_right _ _)
  have hT₁ : T.card ≤ r := hcard.le.trans (min_le_left _ _)
  have hord' (i : K) (hi : i ∈ T) (j : K) (hj : j ∉ T) : W j ≤ W i :=
    hord i hi j (Finset.mem_univ j) hj
  refine ⟨eig,c,a,b,T,hT₁,hc₀,ha,hb,hF,hord',?_⟩
  intro R _ hr l k
  have hA (i j : K) : finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0 := by
    by_cases h : i = j <;> simpa [h] using ha i j
  have hB (i j : K) : finiteWeightedInner v (b i) (b j) = if i = j then 1 else 0 := by
    by_cases h : i = j <;> simpa [h] using hb i j
  apply schmidt_top_residual_le_separated u v hu (fun y => (hv y).le) F a b c hA hB hF hc r T _ hr l k
  intro p hp hsum
  apply fractional_weight_le_top_subset W p T (fun i => sq_nonneg (c i)) hp _ hord'
  rw [hcard, Nat.cast_min]
  apply le_min hsum
  simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset K)) fun i _ => (hp i).2)

end Green17
end

-- Green17/OptimalWordRank.lean
section
open scoped BigOperators
namespace Green17

open Classical

 
def IsTopMaskSchmidt {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f G : (I → S) → ℂ) (r : ℕ) : Prop :=
  ∃ (eig : ({i : I // i ∉ m} → S) → ℝ)
    (c : {k // 0 < eig k} → ℝ)
    (a : {k // 0 < eig k} → ({i : I // i ∉ m} → S) → ℂ)
    (b : {k // 0 < eig k} → (↥m → S) → ℂ)
    (T : Finset {k // 0 < eig k}),
    T.card ≤ r ∧ (∀ i, 0 < c i) ∧
    (∀ i j, finiteWeightedInner (outsideWeight m w) (a i) (a j) = if i = j then 1 else 0) ∧
    (∀ i j, finiteWeightedInner (maskWeight m w) (b i) (b j) = if i = j then 1 else 0) ∧
    (∀ x y, f ((maskWords m).symm (y,x)) = ∑ i, (c i : ℂ) * (a i x * b i y)) ∧
    (∀ i ∈ T, ∀ j ∉ T, c j^2 ≤ c i^2) ∧
    (∀ z, G z = schmidtTruncation T a b c (maskWords m z).2 (maskWords m z).1)

 
theorem optimalMaskRank_certified {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i a, 0 < w i a) (r : ℕ) :
    ∃ G : (I → S) → ℂ, IsTopMaskSchmidt m w f G r ∧ MaskRankLE r m G ∧
      (∀ H, MaskRankLE r m H →
        wordL2Energy w (fun x => f x - G x) ≤ wordL2Energy w (fun x => f x - H x)) ∧
      wordL2Energy w (fun x => f x-G x) ≤ wordL2Energy w f := by
  classical
  let u := outsideWeight m w
  let v := maskWeight m w
  let F := Function.swap (splitFn m f)
  obtain ⟨eig,c,a,b,T,hT,hc,ha,hb,hF,hord,hopt⟩ :=
    weightedEckartYoung u v (fun _ => Finset.prod_pos fun i _ => hw i.1 _)
      (fun _ => Finset.prod_pos fun i _ => hw i.1 _) F r
  let K := {j : ({i : I // i ∉ m} → S) // 0 < eig j}
  let G (x : I → S) := schmidtTruncation T a b c (maskWords m x).2 (maskWords m x).1
  have hg : MaskRankLE r m G := by
    have hs : MaskRank (K := ↥T) m G := by
      refine ⟨fun j x => (c j.1 : ℂ) * b j.1 x,fun j y => a j.1 y,?_⟩
      intro x
      unfold G schmidtTruncation
      dsimp only
      rw [Finset.sum_coe_sort T (fun j => (c j : ℂ) * b j (maskWords m x).1 * a j (maskWords m x).2)]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hcard : Fintype.card (↥T) = T.card := Fintype.card_coe _
    exact ⟨Fintype.card (↥T),hcard.le.trans hT,maskRank_index_equiv (Fintype.equivFin ↥T) _ _ hs⟩
  have hsplit (H : (I → S) → ℂ) :
      Function.swap (splitFn m (fun x => f x-H x)) =
        fun x y => F x y-H ((maskWords m).symm (y,x)) := rfl
  have hgoal (H : (I → S) → ℂ) (hH : MaskRankLE r m H) :
      wordL2Energy w (fun x => f x-G x) ≤ wordL2Energy w (fun x => f x-H x) := by
    obtain ⟨d,hd,hD⟩ := hH
    obtain ⟨a',b',hH'⟩ := hD
    rw [wordL2Energy_mask_rectangle m w (fun x => f x-G x),
      wordL2Energy_mask_rectangle m w (fun x => f x-H x), hsplit G, hsplit H]
    have he (x : {i : I // i ∉ m} → S) (y : ↥m → S) :
        H ((maskWords m).symm (y,x)) = ∑ j : Fin d, b' j x * a' j y := by
      rw [hH', Equiv.apply_symm_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hG' (x : {i : I // i ∉ m} → S) (y : ↥m → S) :
        G ((maskWords m).symm (y,x)) = schmidtTruncation T a b c x y := by
      unfold G
      rw [Equiv.apply_symm_apply]
    simp_rw [he,hG']
    exact hopt (R := Fin d) (by simpa only [Fintype.card_fin] using hd) b' a'
  have hcert : IsTopMaskSchmidt m w f G r :=
    ⟨eig,c,a,b,T,hT,hc,
      (fun i j => by by_cases he : i = j <;> simpa [he] using ha i j),
      (fun i j => by by_cases he : i = j <;> simpa [he] using hb i j),
      hF,hord,fun _ => rfl⟩
  exact ⟨G,hcert,hg,hgoal,by simpa only [sub_zero] using hgoal (fun _ => 0) (maskRankLE_zero r m)⟩

theorem optimalMaskRank {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ) (hw : ∀ i a, 0 < w i a) (r : ℕ) :
    ∃ G : (I → S) → ℂ, MaskRankLE r m G ∧
      (∀ H, MaskRankLE r m H →
        wordL2Energy w (fun x => f x - G x) ≤ wordL2Energy w (fun x => f x - H x)) ∧
      wordL2Energy w (fun x => f x-G x) ≤ wordL2Energy w f := by
  obtain ⟨G,_,hG⟩ := optimalMaskRank_certified m w f hw r
  exact ⟨G,hG⟩

end Green17
end
