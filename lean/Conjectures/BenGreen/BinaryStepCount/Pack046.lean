import Conjectures.BenGreen.BinaryStepCount.Pack001
import Conjectures.BenGreen.BinaryStepCount.Pack009
import Conjectures.BenGreen.BinaryStepCount.Pack018
import Conjectures.BenGreen.BinaryStepCount.Pack022
import Conjectures.BenGreen.BinaryStepCount.Pack039
import Conjectures.BenGreen.BinaryStepCount.Pack044
import Conjectures.BenGreen.BinaryStepCount.Pack045

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/TernaryNoiseSmallSet.lean
section
open scoped BigOperators
namespace Green17
open Classical

private theorem weighted_indicator_fourth {X : Type*} [Fintype X]
    (w : X → ℝ) (A : X → Prop) (h : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    let μ := ∑ x, if A x then w x else 0
    |∑ x, (if A x then w x else 0) * h x|^4 ≤ μ^3 * ∑ x, w x * (h x)^4 := by
  dsimp only
  let v (x : X) := if A x then w x else 0
  let μ := ∑ x, v x
  let H₂ := ∑ x, v x*(h x)^2
  let H₄ := ∑ x, w x*(h x)^4
  let H := ∑ x, v x*|h x|
  have hv (x : X) : 0 ≤ v x := by dsimp [v]; split <;> first | exact hw x | exact le_rfl
  have hva (x : X) : v x ≤ w x := by dsimp [v]; split <;> first | exact hw x | exact le_rfl
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun x _ => hv x
  have h₂n : 0 ≤ H₂ := Finset.sum_nonneg fun x _ => mul_nonneg (hv x) (sq_nonneg _)
  have h₁ : H^2 ≤ H₂*μ := by
    have hcs := sum_sq_le_sum_mul_sum_of_pointwise Finset.univ v (fun x => |h x|)
      (fun x => (h x)^2) (fun _ => 1) (fun x _ => hv x) (fun _ _ => abs_nonneg _)
      (fun _ _ => sq_nonneg _) (fun _ _ => zero_le_one)
      (fun _ _ => by rw [sq_abs,mul_one])
    simpa only [H,H₂,μ,mul_one] using hcs
  have h₂ : H₂^2 ≤ H₄*μ := by
    have hcs := sum_sq_le_sum_mul_sum_of_pointwise Finset.univ v (fun x => (h x)^2)
      (fun x => (h x)^4) (fun _ => 1) (fun x _ => hv x) (fun _ _ => sq_nonneg _)
      (fun _ _ => by positivity) (fun _ _ => zero_le_one)
      (fun _ _ => by rw [← pow_mul,mul_one])
    simp only [mul_one] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hva x) (by positivity)) hμ)
  have habs : |∑ x, v x * h x| ≤ H := by
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun x _ => by rw [abs_mul,abs_of_nonneg (hv x)])
  calc
    _ ≤ H^4 := pow_le_pow_left₀ (abs_nonneg _) habs 4
    _ = (H^2)^2 := by ring
    _ ≤ (H₂*μ)^2 := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ = H₂^2*μ^2 := by ring
    _ ≤ (H₄*μ)*μ^2 := mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)
    _ = _ := by ring

private theorem smoothedTernary_indicator_energy (θ : ℝ)
    (hQ : ∀ (n : ℕ) (f : (Fin n → Fin 3) → ℝ),
      (∑ x, tensorWordMass (ternaryNoiseWeight) x *
        (∑ y, tensorWordNoise (ternaryNoiseKernel θ) x y * f y)^4) ≤
      (∑ x, tensorWordMass (ternaryNoiseWeight) x * (f x)^2)^2)
    {n : ℕ} (A : (Fin n → Fin 3) → Prop) :
    let w := tensorWordMass (n := n) (ternaryNoiseWeight)
    let μ := ∑ x, if A x then w x else 0
    let f (x : Fin n → Fin 3) : ℝ := if A x then 1 else 0
    (∑ x, w x * (∑ y, tensorWordNoise (ternaryNoiseKernel θ) x y * f y)^2) ≤ μ*√μ := by
  dsimp only
  let w := tensorWordMass (n := n) (ternaryNoiseWeight)
  let μ := ∑ x, if A x then w x else 0
  let f (x : Fin n → Fin 3) : ℝ := if A x then 1 else 0
  let T (g : (Fin n → Fin 3) → ℝ) (x : Fin n → Fin 3) :=
    ∑ y, tensorWordNoise (ternaryNoiseKernel θ) x y * g y
  let g := T f
  let E := ∑ x, w x * (g x)^2
  have hw (x : Fin n → Fin 3) : 0 ≤ w x :=
    Finset.prod_nonneg fun i _ => by norm_num [ternaryNoiseWeight]
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun x _ => by split <;> first | exact hw x | exact le_rfl
  have hEq : E = ∑ x, (if A x then w x else 0) * T g x := by
    have hg := ternaryWordNoise_bilinear θ g f
    have hf := ternaryWordNoise_bilinear θ f g
    change (∑ x, w x*g x*g x) = _ at hg
    change (∑ x, w x*f x*T g x) = _ at hf
    calc
      _ = ∑ x, w x*g x*g x := Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ k, θ^ternaryWordDegree k * ternaryWordCoeff g k * ternaryWordCoeff f k := hg
      _ = ∑ x, w x*f x*T g x := by
        rw [hf]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : A x <;> simp [f,hx,w]
  have h := weighted_indicator_fourth w A (T g) hw
  change |∑ x, (if A x then w x else 0) * T g x|^4 ≤ μ^3 * _ at h
  rw [← hEq] at h
  have hE : 0 ≤ E := Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  rw [abs_of_nonneg hE] at h
  have hh : E^4 ≤ μ^3*E^2 := h.trans
    (mul_le_mul_of_nonneg_left (hQ n g) (pow_nonneg hμ _))
  change E ≤ μ*√μ
  by_cases hE0 : E = 0
  · rw [hE0]
    exact mul_nonneg hμ (Real.sqrt_nonneg _)
  · have hE2 : 0 < E^2 := sq_pos_of_pos (lt_of_le_of_ne hE (Ne.symm hE0))
    have h₂ : E^2 ≤ μ^3 := (mul_le_mul_iff_left₀ hE2).mp (by nlinarith only [hh])
    apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hμ (Real.sqrt_nonneg _))
    rw [mul_pow,Real.sq_sqrt hμ]
    nlinarith only [h₂]

theorem ternaryWordNoise_coeff (θ : ℝ) {n : ℕ}
    (f : (Fin n → Fin 3) → ℝ) (k : Fin n → Fin 3) :
    ternaryWordCoeff (fun x => ∑ y, tensorWordNoise (ternaryNoiseKernel θ) x y * f y) k =
      θ^ternaryWordDegree k * ternaryWordCoeff f k := by
  classical
  let u := tensorWordMass (n := n) (ternaryNoiseWeight)
  let φ := ternaryWordScore (n := n)
  let c := ternaryWordCoeff f
  unfold ternaryWordCoeff
  simp_rw [ternaryWordNoise_expansion θ f]
  change (∑ x, u x * (∑ j, (θ^ternaryWordDegree j*c j)*φ j x)*φ k x) = _
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, (θ^ternaryWordDegree j*c j)*(∑ x, u x*(φ j x*φ k x)) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp [u,φ,c,ternaryWordScore_orthogonal]
      rw [← Finset.mul_sum]
      rfl

private theorem ternaryWordNoise_energy (θ : ℝ) {n : ℕ}
    (f : (Fin n → Fin 3) → ℝ) :
    (∑ x, tensorWordMass (ternaryNoiseWeight) x *
      (∑ y, tensorWordNoise (ternaryNoiseKernel θ) x y * f y)^2) =
      ∑ k, (θ^ternaryWordDegree k)^2 * (ternaryWordCoeff f k)^2 := by
  rw [ternaryWordCoeff_parseval]
  simp only [ternaryWordNoise_coeff θ, mul_pow]

 
theorem exists_ternary_bucket_bound (θ ell r : ℝ)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hell : 0 ≤ ell) (hell1 : ell < 1) (hr : 0 < r)
    (hsite : ∀ f : Fin 3 → ℝ,
      (∑ x, ternaryNoiseWeight x * (∑ y, ternaryNoiseKernel θ x y * f y)^4) ≤
      (∑ x, ternaryNoiseWeight x * (f x)^2)^2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (A : (Fin n → Fin 3) → Prop),
      let w := tensorWordMass (n := n) (ternaryNoiseWeight)
      let μ := ∑ x, if A x then w x else 0
      (∑ x, ∑ y, if A x ∧ A y then
        w x * tensorWordNoise (ternaryNoiseKernel ell) x y else 0) ≤ C*μ*√μ+r*μ := by
  classical
  have Hθ := tensorWordNoise_quartic ternaryNoiseWeight (ternaryNoiseKernel θ)
    (fun _ => by norm_num [ternaryNoiseWeight]) hsite
  obtain ⟨d,hd⟩ : ∃ d : ℕ, ell^d < r := exists_pow_lt_of_lt_one hr hell1
  let C := ((θ^d)^2)⁻¹
  have hθd : 0 < (θ^d)^2 := sq_pos_of_pos (pow_pos hθ _)
  have hC : 0 < C := inv_pos.mpr hθd
  refine ⟨C,hC,?_⟩
  intro n A
  dsimp only
  let w := tensorWordMass (n := n) (ternaryNoiseWeight)
  let f (x : Fin n → Fin 3) : ℝ := if A x then 1 else 0
  let μ := ∑ x, if A x then w x else 0
  let c := ternaryWordCoeff f
  have hP : (∑ k, (c k)^2) = μ := by
    rw [← ternaryWordCoeff_parseval f]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : A x <;> simp [f,hx,w]
  have hθE := smoothedTernary_indicator_energy θ Hθ A
  dsimp only at hθE
  rw [ternaryWordNoise_energy θ] at hθE
  have hlower (k : Fin n → Fin 3) (hk : ternaryWordDegree k ≤ d) :
      1 ≤ C*(θ^ternaryWordDegree k)^2 := by
    have H := pow_le_pow_of_le_one hθ.le hθ1.le hk
    have hsq := pow_le_pow_left₀ (pow_nonneg hθ.le _) H 2
    exact (show 1 = C*(θ^d)^2 by exact (inv_mul_cancel₀ hθd.ne').symm).le.trans
      (mul_le_mul_of_nonneg_left hsq hC.le)
  have hhigh (k : Fin n → Fin 3) (hk : ¬ ternaryWordDegree k ≤ d) :
      ell^ternaryWordDegree k ≤ r :=
    (pow_le_pow_of_le_one hell hell1.le (by omega : d ≤ ternaryWordDegree k)).trans hd.le
  have hsum : (∑ k, ell^ternaryWordDegree k*(c k)^2) ≤
      C*(∑ k, (θ^ternaryWordDegree k)^2*(c k)^2)+r*(∑ k, (c k)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : ternaryWordDegree k ≤ d
    · have hg := (pow_le_one₀ hell hell1.le (n := ternaryWordDegree k)).trans (hlower k hk)
      have hb := mul_le_mul_of_nonneg_right hg (sq_nonneg (c k))
      nlinarith [mul_nonneg hr.le (sq_nonneg (c k))]
    · have hb := mul_le_mul_of_nonneg_right (hhigh k hk) (sq_nonneg (c k))
      nlinarith [mul_nonneg hC.le (mul_nonneg (sq_nonneg (θ^ternaryWordDegree k)) (sq_nonneg (c k)))]
  calc
    _ = ∑ x, w x*f x*(∑ y, tensorWordNoise (ternaryNoiseKernel ell) x y*f y) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases hx : A x <;> by_cases hy : A y <;> simp [f,hx,hy,w]
    _ = ∑ k, ell^ternaryWordDegree k*(c k)^2 := by
      rw [ternaryWordNoise_bilinear ell]
      exact Finset.sum_congr rfl fun _ _ => by dsimp [c]; ring
    _ ≤ _ := hsum.trans (by
      rw [hP]
      exact add_le_add (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hθE hC.le) le_rfl)

end Green17
end

-- Green17/TernaryNearPairGood.lean
section
open scoped BigOperators
open MeasureTheory
namespace Green17
open Classical

noncomputable def ternaryWordPairMass (ℓ : ℝ) {n : ℕ}
    (q : (Fin n → Fin 3) × (Fin n → Fin 3)) : ℝ :=
  tensorWordMass ternaryNoiseWeight q.1 * tensorWordNoise (ternaryNoiseKernel ℓ) q.1 q.2

noncomputable def independentTernaryWordPairMass {n : ℕ}
    (q : (Fin n → Fin 3) × (Fin n → Fin 3)) : ℝ :=
  tensorWordMass ternaryNoiseWeight q.1 * tensorWordMass ternaryNoiseWeight q.2

theorem ternaryWordMass_nonneg {n : ℕ} (x : Fin n → Fin 3) :
    0 ≤ tensorWordMass ternaryNoiseWeight x :=
  Finset.prod_nonneg fun _ _ => by norm_num [ternaryNoiseWeight]

theorem ternaryWordMass_total (n : ℕ) :
    (∑ x : Fin n → Fin 3, tensorWordMass ternaryNoiseWeight x) = 1 := by
  unfold tensorWordMass
  rw [← Fintype.prod_sum (fun (_ : Fin n) x => ternaryNoiseWeight x)]
  have h : (∑ x : Fin 3, ternaryNoiseWeight x) = 1 := by norm_num [ternaryNoiseWeight]
  simp only [h, Finset.prod_const_one]

theorem ternaryWordPairMass_nonneg (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) {n : ℕ}
    (q : (Fin n → Fin 3) × (Fin n → Fin 3)) : 0 ≤ ternaryWordPairMass ℓ q := by
  apply mul_nonneg (ternaryWordMass_nonneg _)
  apply Finset.prod_nonneg
  intro i _
  unfold ternaryNoiseKernel
  apply add_nonneg
  · split <;> first | exact hℓ | exact le_rfl
  · exact mul_nonneg (sub_nonneg.mpr hℓ1) (by norm_num [ternaryNoiseWeight])

theorem qualitative_ternary_near_pair_transfer_on
    (ℓ D ε : ℝ)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (n : ℕ) (f : (Fin n → Fin 3) → E) (G : (Fin n → Fin 3) → Prop),
        ε ≤ finitePairEventMass (ternaryWordPairMass ℓ)
          (fun q => G q.1 ∧ G q.2 ∧ ‖f q.1-f q.2‖ ≤ D) →
        δ ≤ finitePairEventMass (independentTernaryWordPairMass)
          (fun q => G q.1 ∧ G q.2 ∧ ‖f q.1-f q.2‖ ≤ R) := by
  let r := ε / 16
  have hr : 0 < r := div_pos hε (by norm_num)
  obtain ⟨θ,hθ,hθ1,hq⟩ := FiniteAlphabetNoise.exists_uniform_kernel_quartic
    ternaryNoiseWeight (by intro x; norm_num [ternaryNoiseWeight]) (by norm_num [ternaryNoiseWeight])
  have hsite : ∀ f : Fin 3 → ℝ,
      (∑ x, ternaryNoiseWeight x * (∑ y, ternaryNoiseKernel θ x y * f y)^4) ≤
      (∑ x, ternaryNoiseWeight x * (f x)^2)^2 := hq
  obtain ⟨C,hC,hsmall⟩ := exists_ternary_bucket_bound θ ℓ r hθ hθ1 hℓ hℓ1 hr hsite
  obtain ⟨R,hR,δ,hδ,H⟩ := GaussianHash.near_pairs_of_noisy_pairs_of_bucket_bound D C ε hC.le hε
  refine ⟨R,hR,δ,hδ,?_⟩
  intro E _ _ _ _ _ n f G hnear
  let X := Fin n → Fin 3
  let μ (x : X) := if G x then tensorWordMass ternaryNoiseWeight x else 0
  let ν (z : X × X) := if G z.1 ∧ G z.2 then ternaryWordPairMass ℓ z else 0
  have hμ (x : X) : 0 ≤ μ x := by
    dsimp only [μ]
    split <;> simp [ternaryWordMass_nonneg]
  have hμ1 : ∑ x, μ x ≤ 1 := by
    rw [← ternaryWordMass_total n]
    apply Finset.sum_le_sum
    intro x _
    dsimp only [μ]
    split <;> simp [ternaryWordMass_nonneg]
  have hν (z : X × X) : 0 ≤ ν z := by
    dsimp only [ν]
    split <;> simp [ternaryWordPairMass_nonneg ℓ hℓ hℓ1.le]
  have hlocal (A : Finset X) :
      finitePairEventMass ν (fun q => q.1 ∈ A ∧ q.2 ∈ A) ≤
        C * finiteSubsetMass μ A * √(finiteSubsetMass μ A) + r * finiteSubsetMass μ A := by
    have hh := hsmall n (fun x => x ∈ A ∧ G x)
    dsimp only at hh
    have hm : (∑ x, if x ∈ A ∧ G x then tensorWordMass ternaryNoiseWeight x else 0) =
        finiteSubsetMass μ A := by
      unfold finiteSubsetMass
      have hs := Finset.sum_subset (f := fun x : X =>
        if x ∈ A ∧ G x then tensorWordMass ternaryNoiseWeight x else 0) (Finset.subset_univ A)
        (fun x _ hx => by simp [hx])
      rw [← hs]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hg : G x <;> simp [μ, hx, hg]
    have hh' :
        (∑ x : X, ∑ y : X, if (x ∈ A ∧ G x) ∧ (y ∈ A ∧ G y) then
          tensorWordMass ternaryNoiseWeight x * tensorWordNoise (ternaryNoiseKernel ℓ) x y else 0) ≤
          C * (∑ x : X, if x ∈ A ∧ G x then tensorWordMass ternaryNoiseWeight x else 0) *
            √(∑ x : X, if x ∈ A ∧ G x then tensorWordMass ternaryNoiseWeight x else 0) +
          r * (∑ x : X, if x ∈ A ∧ G x then tensorWordMass ternaryNoiseWeight x else 0) := by
      convert hh using 1
      · apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        by_cases he : (x ∈ A ∧ G x) ∧ (y ∈ A ∧ G y) <;> simp [he]
      · congr 2 <;> first
        | (apply Finset.sum_congr rfl; intro x _; by_cases he : x ∈ A ∧ G x <;> simp [he])
        | (congr 1; apply Finset.sum_congr rfl; intro x _; by_cases he : x ∈ A ∧ G x <;> simp [he])
    rw [hm] at hh'
    convert hh' using 1
    unfold finitePairEventMass
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
      by_cases hgx : G x <;> by_cases hgy : G y <;> simp [hx,hy,hgx,hgy,ν,ternaryWordPairMass]
  have hne : ε ≤ finitePairEventMass ν (fun q => ‖f q.1 - f q.2‖ ≤ D) := by
    apply hnear.trans_eq
    apply Finset.sum_congr rfl
    intro z _
    by_cases hg : G z.1 ∧ G z.2 <;> by_cases hd : ‖f z.1 - f z.2‖ ≤ D <;>
      simp [ν,hg,hd]
  apply (H f μ ν r hμ hμ1 hν hr.le le_rfl hlocal hne).trans_eq
  apply Finset.sum_congr rfl
  intro z _
  by_cases hgx : G z.1 <;> by_cases hgy : G z.2 <;>
    by_cases hd : ‖f z.1-f z.2‖ ≤ R <;> simp [μ,hgx,hgy,hd,independentTernaryWordPairMass]

end Green17
end

-- Green17/TernaryGoodCenter.lean
section
open scoped BigOperators
open MeasureTheory
namespace Green17
open Classical

theorem qualitative_ternary_good_center (ℓ D ε : ℝ)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (n : ℕ) (f : (Fin n → Fin 3) → E) (G : (Fin n → Fin 3) → Prop),
        ε ≤ finitePairEventMass (ternaryWordPairMass ℓ)
          (fun q => G q.1 ∧ G q.2 ∧ ‖f q.1-f q.2‖ ≤ D) →
        ∃ a, G a ∧ δ ≤ ∑ b, if G b ∧ ‖f a-f b‖ ≤ R then
          tensorWordMass ternaryNoiseWeight b else 0 := by
  obtain ⟨R,hR,δ,hδ,H⟩ := qualitative_ternary_near_pair_transfer_on ℓ D ε hℓ hℓ1 hε
  refine ⟨R,hR,δ,hδ,?_⟩
  intro E _ _ _ _ _ n f G hnear
  exact exists_center_of_independent_close (tensorWordMass ternaryNoiseWeight) G
    (fun x y => ‖f x-f y‖ ≤ R) δ ternaryWordMass_nonneg (ternaryWordMass_total n).le
    hδ (H n f G hnear)

theorem ternaryNoiseKernel_total (ℓ : ℝ) (x : Fin 3) :
    (∑ y, ternaryNoiseKernel ℓ x y) = 1 := by
  unfold ternaryNoiseKernel
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ x), ← Finset.mul_sum]
  have h : (∑ y : Fin 3, ternaryNoiseWeight y) = 1 := by norm_num [ternaryNoiseWeight]
  rw [h]
  ring

theorem ternaryWordNoise_total (ℓ : ℝ) {n : ℕ} (x : Fin n → Fin 3) :
    (∑ y, tensorWordNoise (ternaryNoiseKernel ℓ) x y) = 1 := by
  unfold tensorWordNoise
  rw [← Fintype.prod_sum (fun i y => ternaryNoiseKernel ℓ (x i) y)]
  simp only [ternaryNoiseKernel_total,Finset.prod_const_one]

theorem ternaryWordPairMass_total (ℓ : ℝ) (n : ℕ) :
    (∑ q : (Fin n → Fin 3) × (Fin n → Fin 3), ternaryWordPairMass ℓ q) = 1 := by
  unfold ternaryWordPairMass
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ternaryWordNoise_total, mul_one]
  exact ternaryWordMass_total n

theorem ternaryWordPair_event_le_one (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) {n : ℕ}
    (P : ((Fin n → Fin 3) × (Fin n → Fin 3)) → Prop) :
    finitePairEventMass (ternaryWordPairMass ℓ) P ≤ 1 := by
  unfold finitePairEventMass
  rw [← ternaryWordPairMass_total ℓ n]
  apply Finset.sum_le_sum
  intro q _
  by_cases h : P q <;> simp [h,ternaryWordPairMass_nonneg ℓ hℓ hℓ1 q]

 
theorem mean_le_mass_of_half_threshold {P : Type*} [Fintype P]
    (μ Q : P → ℝ) (ε : ℝ) (hμ : ∀ p, 0 ≤ μ p) (hμ1 : ∑ p, μ p = 1)
    (hε : 0 ≤ ε) (hQ : ∀ p, Q p ≤ 1) (hmean : ε ≤ ∑ p, μ p * Q p) :
    ε/2 ≤ ∑ p, if ε/2 ≤ Q p then μ p else 0 := by
  have H : (∑ p, μ p * Q p) ≤
      (∑ p, if ε/2 ≤ Q p then μ p else 0) + ε/2 := by
    calc
      _ ≤ ∑ p, ((if ε/2 ≤ Q p then μ p else 0) + μ p * (ε/2)) := by
        apply Finset.sum_le_sum
        intro p _
        by_cases h : ε/2 ≤ Q p
        · rw [ite_eq_left h]
          have h1 := mul_le_mul_of_nonneg_left (hQ p) (hμ p)
          have h2 : 0 ≤ μ p * (ε/2) := mul_nonneg (hμ p) (by positivity)
          linarith
        · rw [ite_eq_right h, zero_add]
          exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (hμ p)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hμ1, one_mul]
  linarith

noncomputable def ternaryGoodNearMass {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (ℓ D : ℝ) (f : (Fin n → Fin 3) → E) (G : (Fin n → Fin 3) → Prop) : ℝ :=
  finitePairEventMass (ternaryWordPairMass ℓ)
    (fun q => G q.1 ∧ G q.2 ∧ ‖f q.1-f q.2‖ ≤ D)

noncomputable def ternaryGoodBallMass {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (R : ℝ) (f : (Fin n → Fin 3) → E) (G : (Fin n → Fin 3) → Prop)
    (a : Fin n → Fin 3) : ℝ :=
  ∑ b, if G b ∧ ‖f a-f b‖ ≤ R then tensorWordMass ternaryNoiseWeight b else 0

 
theorem qualitative_ternary_family_good_center (ℓ D ε : ℝ)
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ < 1) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ {P E : Type} [Fintype P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (n : P → ℕ) (μ : P → ℝ) (f : (p : P) → (Fin (n p) → Fin 3) → E)
        (G : (p : P) → (Fin (n p) → Fin 3) → Prop),
        (∀ p, 0 ≤ μ p) → (∑ p, μ p = 1) →
        ε ≤ (∑ p, μ p * ternaryGoodNearMass ℓ D (f p) (G p)) →
        (ε/2 ≤ ∑ p, if ε/2 ≤ ternaryGoodNearMass ℓ D (f p) (G p) then μ p else 0) ∧
        (∀ p, ε/2 ≤ ternaryGoodNearMass ℓ D (f p) (G p) →
          ∃ a, G p a ∧ δ ≤ ternaryGoodBallMass R (f p) (G p) a) := by
  obtain ⟨R,hR,δ,hδ,H⟩ := qualitative_ternary_good_center ℓ D (ε/2) hℓ hℓ1 (by positivity)
  refine ⟨R,hR,δ,hδ,?_⟩
  intro P E _ _ _ _ _ _ n μ f G hμ hμ1 hmean
  constructor
  · exact mean_le_mass_of_half_threshold μ _ ε hμ hμ1 hε.le
      (fun p => ternaryWordPair_event_le_one ℓ hℓ hℓ1.le _) hmean
  · intro p hp
    exact H (n p) (f p) (G p) hp

end Green17
end

-- Green17/TernaryExteriorReindex.lean
section
open scoped BigOperators
namespace Green17
namespace TernaryRestrictionPairLaw
open Classical

abbrev Exterior {I : Type*} (m : I → Bool) := {i : I // ¬m i = true}

noncomputable def exteriorWordToFin {I : Type*} [Fintype I] (m : I → Bool) :
    (Exterior m → Letter) ≃ (Fin (Fintype.card (Exterior m)) → Letter) :=
  wordReindex (Fintype.equivFin (Exterior m))

theorem exteriorPairMass_reindex {I : Type*} [Fintype I]
    (ρ : ℝ) (m : I → Bool) (x y : Exterior m → Letter) :
    ((∏ i, ternaryNoiseWeight (x i)) *
      ∏ i, ternaryNoiseKernel (noiseKeep ρ) (x i) (y i)) =
      ternaryWordPairMass (noiseKeep ρ) (exteriorWordToFin m x,exteriorWordToFin m y) := by
  let e := Fintype.equivFin (Exterior m)
  unfold ternaryWordPairMass tensorWordMass tensorWordNoise
  congr 1
  · apply Fintype.prod_equiv e
    intro i
    change ternaryNoiseWeight (x i) = ternaryNoiseWeight (x (e.symm (e i)))
    rw [e.symm_apply_apply]
  · apply Fintype.prod_equiv e
    intro i
    change ternaryNoiseKernel (noiseKeep ρ) (x i) (y i) =
      ternaryNoiseKernel (noiseKeep ρ) (x (e.symm (e i))) (y (e.symm (e i)))
    rw [e.symm_apply_apply]

theorem exteriorPair_expectation_reindex {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (m : I → Bool) (F : (Exterior m → Letter) × (Exterior m → Letter) → ℝ) :
    (∑ x : Exterior m → Letter, ∑ y : Exterior m → Letter,
      ((∏ i, ternaryNoiseWeight (x i)) *
        ∏ i, ternaryNoiseKernel (noiseKeep ρ) (x i) (y i)) * F (x,y)) =
      ∑ q, ternaryWordPairMass (noiseKeep ρ) q *
        F ((exteriorWordToFin m).symm q.1,(exteriorWordToFin m).symm q.2) := by
  rw [← Fintype.sum_prod_type (fun q : (Exterior m → Letter) × (Exterior m → Letter) =>
    ((∏ i, ternaryNoiseWeight (q.1 i)) *
      ∏ i, ternaryNoiseKernel (noiseKeep ρ) (q.1 i) (q.2 i))*F q)]
  apply Fintype.sum_equiv ((exteriorWordToFin m).prodCongr (exteriorWordToFin m))
  intro q
  change _ = ternaryWordPairMass (noiseKeep ρ) (exteriorWordToFin m q.1,exteriorWordToFin m q.2) *
    F ((exteriorWordToFin m).symm (exteriorWordToFin m q.1),
      (exteriorWordToFin m).symm (exteriorWordToFin m q.2))
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,exteriorPairMass_reindex]

 
theorem sourceWord_finExterior_event {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (E : (m : I → Bool) → (Exterior m → Letter) → (Exterior m → Letter) → Prop) :
    (∑ a : I → Source,
      if let o := optionAsRestriction (fun i => outcome (a i))
         E o.1 (fun i => (o.2 i).1) (fun i => (o.2 i).2)
      then ∏ i, sourceMass ρ (a i) else 0) =
      ∑ m : I → Bool, bernoulliWordMass (ρ/2) m *
        finitePairEventMass (ternaryWordPairMass (noiseKeep ρ))
          (fun q => E m ((exteriorWordToFin m).symm q.1) ((exteriorWordToFin m).symm q.2)) := by
  let F (o : BernoulliRestriction I (Letter × Letter)) : ℝ :=
    if E o.1 (fun i => (o.2 i).1) (fun i => (o.2 i).2) then 1 else 0
  have hs := sourceWord_split_expectation ρ hρ hρ1 F
  calc
    _ = ∑ a : I → Source, (∏ i, sourceMass ρ (a i)) *
          F (optionAsRestriction (fun i => outcome (a i))) := by
      apply Finset.sum_congr rfl
      intro a _
      dsimp [F]
      split <;> simp
    _ = _ := by
      rw [hs]
      apply Finset.sum_congr rfl
      intro m _
      have he := exteriorPair_expectation_reindex ρ m
        (fun xy => if E m xy.1 xy.2 then (1:ℝ) else 0)
      congr 1
      refine he.trans ?_
      unfold finitePairEventMass
      apply Finset.sum_congr rfl
      intro q _
      split <;> simp

end TernaryRestrictionPairLaw
end Green17
end

-- Green17/TernaryExteriorCluster.lean
section
open scoped BigOperators
open MeasureTheory
namespace Green17
namespace TernaryRestrictionPairLaw
open Classical

private theorem ite_same_dec {P : Prop} {R : Type*} (d₁ d₂ : Decidable P) (x y : R) :
    @ite R P d₁ x y = @ite R P d₂ x y :=
  congrArg (fun d => @ite R P d x y) (Subsingleton.elim d₁ d₂)

 
theorem source_exterior_cluster
    (ρ D ε : ℝ) (N : ℕ) (hN : 0 < N) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E]
      (n : ℕ) (L : (m : Fin n → Bool) → (Exterior m → Letter) → Fin N → E)
      (G : (m : Fin n → Bool) → (Exterior m → Letter) → Prop),
      ε ≤ (∑ a : Fin n → Source,
        if let o := optionAsRestriction (fun i => outcome (a i))
           let x := fun i => (o.2 i).1
           let y := fun i => (o.2 i).2
           G o.1 x ∧ G o.1 y ∧ ∃ j k, ‖L o.1 x j-L o.1 y k‖ ≤ D
        then ∏ i, sourceMass ρ (a i) else 0) →
      ε/(2*(N:ℝ)^2) ≤ ∑ m : Fin n → Bool,
        if ∃ x j, G m x ∧ δ ≤ ∑ y : Exterior m → Letter,
          if G m y ∧ ∃ k, ‖L m x j-L m y k‖ ≤ R
          then ∏ i, ternaryNoiseWeight (y i) else 0
        then bernoulliWordMass (ρ/2) m else 0 := by
  let e := ε/(N:ℝ)^2
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have he : 0 < e := div_pos hε (sq_pos_of_pos hN')
  have hℓ := noiseKeep_mem ρ hρ hρ1
  obtain ⟨R,hR,δ,hδ,H⟩ := qualitative_ternary_family_good_center (noiseKeep ρ) D e hℓ.1.le hℓ.2 he
  refine ⟨R,δ,hR,hδ,?_⟩
  intro E _ _ _ _ _ n L G hmean
  let X := (m : Fin n → Bool) × (Exterior m → Letter)
  let Z := Fin n → Source
  let out (z : Z) := optionAsRestriction (fun i => outcome (z i))
  let x (z : Z) : X := ⟨(out z).1,fun i => ((out z).2 i).1⟩
  let y (z : Z) : X := ⟨(out z).1,fun i => ((out z).2 i).2⟩
  let w (z : Z) : ℝ := ∏ i, sourceMass ρ (z i)
  let C (z : Z) (j k : Fin N) := ‖L (x z).1 (x z).2 j - L (y z).1 (y z).2 k‖ ≤ D
  let A (z : Z) := G (x z).1 (x z).2 ∧ G (y z).1 (y z).2 ∧ ∃ j k, C z j k
  have hw₀ (z : Z) : 0 ≤ w z := by
    apply Finset.prod_nonneg
    intro i _
    unfold sourceMass
    refine mul_nonneg (mul_nonneg ?_ (by norm_num)) ?_
    · cases (z i).1 <;> simp [bernoulliBitMass,hρ.le,hρ1.le]
    · split
      · norm_num [ternaryNoiseWeight]
      · split <;> norm_num [ternaryNoiseWeight]
  obtain ⟨pick,hpick⟩ := FiniteListChoice.exists_choice_average w x y A N hN C hw₀
    (fun z _ h j => by unfold C; rw [h,sub_self,norm_zero]; exact hD) (fun z h => h.2.2)
  have hsuccess : e ≤ ∑ z : Z, if G (x z).1 (x z).2 ∧ G (y z).1 (y z).2 ∧
      C z (pick (x z)) (pick (y z)) then w z else 0 := by
    have hmean' : ε ≤ ∑ z : Z, @ite ℝ (A z) (Classical.propDecidable _) (w z) 0 := by
      apply hmean.trans_eq
      apply Finset.sum_congr rfl
      intro z _
      exact ite_same_dec _ _ _ _
    apply (div_le_div_of_nonneg_right hmean' (sq_nonneg (N:ℝ))).trans (hpick.trans _)
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : A z ∧ C z (pick (x z)) (pick (y z))
    · rw [ite_eq_left hz,ite_eq_left ⟨hz.1.1,hz.1.2.1,hz.2⟩]
    · rw [ite_eq_right hz]
      split
      · exact hw₀ z
      · exact le_rfl
  let F (m : Fin n → Bool) (a : Exterior m → Letter) := L m a (pick ⟨m,a⟩)
  let f (m : Fin n → Bool) (a : Fin (Fintype.card (Exterior m)) → Letter) := F m ((exteriorWordToFin m).symm a)
  let g (m : Fin n → Bool) (a : Fin (Fintype.card (Exterior m)) → Letter) := G m ((exteriorWordToFin m).symm a)
  have hSource := sourceWord_finExterior_event (I := Fin n) ρ hρ hρ1
    (fun m a b => G m a ∧ G m b ∧ ‖F m a - F m b‖ ≤ D)
  have hM : e ≤ ∑ m, bernoulliWordMass (ρ/2) m * ternaryGoodNearMass (noiseKeep ρ) D (f m) (g m) :=
    hsuccess.trans_eq (Eq.trans (by
      apply Finset.sum_congr rfl
      intro z _
      exact ite_same_dec _ _ _ _) hSource)
  have hμ0 : 0 ≤ ρ/2 := by positivity
  have hμ1 : ρ/2 ≤ 1 := by linarith
  obtain ⟨hmass,hball⟩ := H (fun m => Fintype.card (Exterior m)) (bernoulliWordMass (ρ/2)) f g
    (bernoulliWordMass_nonneg _ hμ0 hμ1) (bernoulliWordMass_total _) hM
  have heq : ε/(2*(N:ℝ)^2) = e/2 := by dsimp [e]; ring
  rw [heq]
  apply hmass.trans
  apply Finset.sum_le_sum
  intro m _
  by_cases hm : e/2 ≤ ternaryGoodNearMass (noiseKeep ρ) D (f m) (g m)
  · obtain ⟨a,ha,hma⟩ := hball m hm
    let am := (exteriorWordToFin m).symm a
    have ha' : G m am := ha
    have H' : δ ≤ ∑ y : Exterior m → Letter, if G m y ∧ ∃ k, ‖F m am - L m y k‖ ≤ R
        then ∏ i, ternaryNoiseWeight (y i) else 0 := by
      apply hma.trans
      have Hre : ternaryGoodBallMass R (f m) (g m) a =
          ∑ y : Exterior m → Letter, if G m y ∧ ‖F m am - F m y‖ ≤ R
            then ∏ i, ternaryNoiseWeight (y i) else 0 := by
        unfold ternaryGoodBallMass
        refine Fintype.sum_equiv (exteriorWordToFin m).symm _ _ ?_
        intro b
        let c := (exteriorWordToFin m).symm b
        have hw : tensorWordMass ternaryNoiseWeight b = ∏ i, ternaryNoiseWeight (c i) := by
          unfold tensorWordMass
          exact Fintype.prod_equiv (Fintype.equivFin (Exterior m)).symm _ _ (fun i => by
            simp [ternaryNoiseWeight])
        by_cases hc : G m c ∧ ‖F m am - F m c‖ ≤ R
        · rw [ite_eq_left (show g m b ∧ ‖f m a-f m b‖ ≤ R from hc),
            ite_eq_left (show G m c ∧ ‖F m am-F m c‖ ≤ R from hc),hw]
        · rw [ite_eq_right (show ¬(g m b ∧ ‖f m a-f m b‖ ≤ R) from hc),
            ite_eq_right (show ¬(G m c ∧ ‖F m am-F m c‖ ≤ R) from hc)]
      rw [Hre]
      apply Finset.sum_le_sum
      intro y _
      by_cases hy : G m y ∧ ‖F m am - F m y‖ ≤ R
      · rw [ite_eq_left hy, ite_eq_left
          (show G m y ∧ ∃ k, ‖F m am-L m y k‖ ≤ R from ⟨hy.1,pick ⟨m,y⟩,hy.2⟩)]
      · rw [ite_eq_right hy]
        split
        · exact Finset.prod_nonneg (fun _ _ => by norm_num [ternaryNoiseWeight])
        · exact le_rfl

    rw [ite_eq_left hm]
    exact le_of_eq (ite_eq_left
      (show ∃ x j, G m x ∧ δ ≤ ∑ y : Exterior m → Letter, if G m y ∧ ∃ k, ‖L m x j-L m y k‖ ≤ R
        then ∏ i, ternaryNoiseWeight (y i) else 0 from ⟨am,pick ⟨m,am⟩,ha',H'⟩)).symm
  · rw [ite_eq_right hm]
    split
    · exact bernoulliWordMass_nonneg _ hμ0 hμ1 m
    · exact le_rfl

end TernaryRestrictionPairLaw
end Green17
end

-- Green17/ExteriorPhaseGeometry.lean
section
open scoped BigOperators
namespace Green17
open Classical TernaryRestrictionPairLaw

def maskExteriorIndices {I : Type*} [Fintype I] (a : I → Bool) :
    {i : I // i ∉ maskFinset a} ≃ Exterior a :=
  Equiv.subtypeEquivRight (fun i => by simp [maskFinset])

def maskExteriorWord {I S : Type*} [Fintype I] (a : I → Bool) :
    (Exterior a → S) ≃ ({i : I // i ∉ maskFinset a} → S) :=
  (wordReindex (maskExteriorIndices a)).symm

theorem maskExteriorWord_weight {I : Type*} [Fintype I] (a : I → Bool) (y : Exterior a → Fin 3) :
    (∏ i, ternaryNoiseWeight (y i)) =
      ∏ i, ternaryNoiseWeight (maskExteriorWord a y i) := by
  exact Fintype.prod_equiv (maskExteriorIndices a).symm _ _ (fun i => by simp [ternaryNoiseWeight])

noncomputable def projectedPhase {I S : Type*} [Fintype I]
    (σ : S) (a : I → Bool) (P : UnitPhaseWord I S) : PhaseVector (I × S) :=
  WithLp.toLp 2 (fun i => if a i.1 then canonicalPhase σ (P.val i.1) i.2 else 0)

theorem projectedPhase_dist_sq {I S : Type*} [Fintype I] [Fintype S]
    (σ : S) (a : I → Bool) (P Q : UnitPhaseWord I S) :
    ‖projectedPhase σ a P-projectedPhase σ a Q‖^2 =
      maskedPhaseDistance (maskFinset a) σ P.val Q.val := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  unfold maskedPhaseDistance
  rw [maskFinset,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : a i = true
  · simp only [hi,ite_true]
    apply Finset.sum_congr rfl
    intro s _
    change ‖(if a i then canonicalPhase σ (P.val i) s else 0) -
      (if a i then canonicalPhase σ (Q.val i) s else 0)‖^2 = _
    simp only [hi,ite_true]
  · simp only [hi,ite_false]
    apply Finset.sum_eq_zero
    intro s _
    change ‖((if a i then canonicalPhase σ (P.val i) s else 0) -
      (if a i then canonicalPhase σ (Q.val i) s else 0))‖^2 = 0
    simp [hi]

end Green17
end

-- Green17/ExteriorPhaseFrequent.lean
section
open scoped BigOperators
open MeasureTheory
namespace Green17
open Classical TernaryRestrictionPairLaw

theorem source_exterior_frequent_phase (ρ B ε : ℝ) (N : ℕ) (hN : 0 < N)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ K q : ℝ, 0 ≤ K ∧ 0 < q ∧
    ∀ (n : ℕ) (η : ℝ) (σ : Fin 3) (f : (Fin n → Fin 3) → ℂ)
      (L : (m : Fin n → Bool) → (Exterior m → Letter) → Fin N → UnitPhaseWord (Fin n) Letter)
      (G : (m : Fin n → Bool) → (Exterior m → Letter) → Prop),
      (∀ m x, G m x → ∀ j, η ≤ phaseSliceScore (fun i => i ∈ maskFinset m)
        (fun _ => ternaryNoiseWeight) f (L m x j).val (maskExteriorWord m x)) →
      ε ≤ (∑ a : Fin n → Source,
        if let o := optionAsRestriction (fun i => outcome (a i))
           let x := fun i => (o.2 i).1
           let y := fun i => (o.2 i).2
           G o.1 x ∧ G o.1 y ∧ ∃ j k,
             maskedPhaseDistance (maskFinset o.1) σ (L o.1 x j).val (L o.1 y k).val ≤ B
        then ∏ i, sourceMass ρ (a i) else 0) →
      ε/(2*(N:ℝ)^2) ≤ ∑ a : Fin n → Bool,
        if ∃ P : UnitPhaseWord (Fin n) Letter,
          q ≤ frequentPhaseMass (maskFinset a) σ (fun _ => ternaryNoiseWeight) f P.val η K
        then bernoulliWordMass (ρ/2) a else 0 := by
  obtain ⟨R,q,hR,hq,H⟩ := source_exterior_cluster ρ (√B) ε N hN hρ hρ1 (Real.sqrt_nonneg _) hε
  refine ⟨R^2,q,sq_nonneg _,hq,?_⟩
  intro n η σ f L G hcorr hmass
  let E := PhaseVector (Fin n × Fin 3)
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let L' (m : Fin n → Bool) (x : Exterior m → Letter) (j : Fin N) : E :=
    projectedPhase σ m (L m x j)
  have heq (m : Fin n → Bool) (x y : Exterior m → Letter) (j k : Fin N) :
      ‖L' m x j - L' m y k‖ ≤ √B ↔
        maskedPhaseDistance (maskFinset m) σ (L m x j).val (L m y k).val ≤ B := by
    rw [Real.le_sqrt (norm_nonneg _) hB, projectedPhase_dist_sq]
  have hmass' : ε ≤ ∑ a : Fin n → Source,
        if let o := optionAsRestriction (fun i => outcome (a i))
           let x := fun i => (o.2 i).1
           let y := fun i => (o.2 i).2
           G o.1 x ∧ G o.1 y ∧ ∃ j k, ‖L' o.1 x j-L' o.1 y k‖ ≤ √B
        then ∏ i, sourceMass ρ (a i) else 0 := by
    simpa only [heq] using hmass
  have hh := H n L' G hmass'
  refine hh.trans ?_
  apply Finset.sum_le_sum
  intro m _
  let P₀ := ∃ x j, G m x ∧ q ≤ ∑ y : Exterior m → Letter,
    if G m y ∧ ∃ k, ‖L' m x j-L' m y k‖ ≤ R then ∏ i, ternaryNoiseWeight (y i) else 0
  let P₁ := ∃ P : UnitPhaseWord (Fin n) Letter,
    q ≤ frequentPhaseMass (maskFinset m) σ (fun _ => ternaryNoiseWeight) f P.val η (R^2)
  have Hp : P₀ → P₁ := by
    rintro ⟨x,j,hx,hnear⟩
    refine ⟨L m x j,hnear.trans ?_⟩
    let u := maskExteriorWord (S := Letter) m
    have hRe :
        (∑ y : Exterior m → Letter, if G m y ∧ ∃ k, ‖L' m x j-L' m y k‖ ≤ R
            then ∏ i, ternaryNoiseWeight (y i) else 0) =
          ∑ z : {i : Fin n // i ∉ maskFinset m} → Letter,
            if G m (u.symm z) ∧ ∃ k, ‖L' m x j-L' m (u.symm z) k‖ ≤ R
            then ∏ i, ternaryNoiseWeight (z i) else 0 := by
      refine Fintype.sum_equiv u _ _ ?_
      intro y
      rw [Equiv.symm_apply_apply]
      refine @ite_congr _ _ _ _ _ _ _ _ _ rfl ?_ (fun _ => rfl)
      intro _
      exact Fintype.prod_equiv (maskExteriorIndices m).symm _ _ (fun i => rfl)
    rw [hRe]
    unfold frequentPhaseMass
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : G m (u.symm z) ∧ ∃ k, ‖L' m x j-L' m (u.symm z) k‖ ≤ R
    · obtain ⟨hG,k,hk⟩ := hz
      have hc := hcorr m (u.symm z) hG k
      have hdist := pow_le_pow_left₀ (norm_nonneg _) hk 2
      rw [projectedPhase_dist_sq] at hdist
      have hh' : ∃ Q : UnitPhaseWord (Fin n) Letter,
          η ≤ phaseSliceScore (fun i => i ∈ maskFinset m) (fun _ => ternaryNoiseWeight) f Q.val z ∧
            maskedPhaseDistance (maskFinset m) σ (L m x j).val Q.val ≤ R^2 := by
        refine ⟨L m (u.symm z) k, ?_, hdist⟩
        exact (u.apply_symm_apply z) ▸ hc
      rw [ite_eq_left (show G m (u.symm z) ∧ ∃ k, ‖L' m x j-L' m (u.symm z) k‖ ≤ R
        from ⟨hG,k,hk⟩),ite_eq_left hh']
    · rw [ite_eq_right hz]
      split
      · exact Finset.prod_nonneg (fun _ _ => by norm_num [ternaryNoiseWeight])
      · exact le_rfl
  by_cases h : P₀
  · rw [ite_eq_left h,ite_eq_left (Hp h)]
  · rw [ite_eq_right h]
    split
    · exact bernoulliWordMass_nonneg _ (by positivity) (by linarith) m
    · exact le_rfl

end Green17
end
