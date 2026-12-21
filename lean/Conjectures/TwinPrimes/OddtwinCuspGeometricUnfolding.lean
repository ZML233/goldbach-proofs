import Mathlib

open Polynomial

namespace CGU

section Defs
variable {F : Type} [Field F]

noncomputable def tt : RatFunc F := (algebraMap (Polynomial F) (RatFunc F) Polynomial.X)⁻¹

noncomputable def xx (k : ℕ) (v : Fin k → F) : RatFunc F :=
  ∑ i : Fin k, algebraMap (Polynomial F) (RatFunc F) (Polynomial.C (v i)) * tt^((i:ℕ)+1)

noncomputable def test (k : ℕ) (s : F) (v : Fin k → F) : Matrix (Fin 2) (Fin 2) (RatFunc F) :=
  !![tt^k, algebraMap (Polynomial F) (RatFunc F) (Polynomial.C s) * xx k v; 0, 1]

noncomputable def WW (k : ℕ) (c : F) (v : Fin k → F) : Matrix (Fin 2) (Fin 2) (RatFunc F) :=
  !![1, xx k v; 0, 1] * !![0, -algebraMap (Polynomial F) (RatFunc F) (Polynomial.C c) * tt^k; 1, 0]

noncomputable def PP (k : ℕ) (s : F) (v : Fin k → F) : F[X] :=
  ∑ i : Fin k, C (s * v i) * X^(k - 1 - (i:ℕ))

noncomputable def mkV (k : ℕ) (c : Fin k → F) : F[X] := ∑ i : Fin k, C (c i) * X ^ (i : ℕ)

noncomputable def mkM (k : ℕ) (c : Fin k → F) : F[X] := X ^ k + mkV k c

noncomputable def dig (k : ℕ) (c a : F[X]) (t : Fin k) : F :=
  ((X ^ (t : ℕ) * a) %ₘ c).coeff (c.natDegree - 1)

abbrev Sg (Q : F[X]) (A B : Matrix (Fin 2) (Fin 2) (RatFunc F)) : Type :=
  {g : Matrix (Fin 2) (Fin 2) (Polynomial F) //
          g.det = 1 ∧ Q ∣ g 1 0 ∧
          ∀ i j : Fin 2, let x := (A⁻¹ * (g.map (algebraMap (Polynomial F) (RatFunc F))) * B - 1) i j
                         x = 0 ∨ RatFunc.intDegree x < 0}

/-- the four polynomial conditions equivalent to membership (see kappa_cond) -/
def Kc (c0 : F) (M : Matrix (Fin 2) (Fin 2) F[X]) (Pv Ps : F[X]) (i k j d : ℕ) : Prop :=
  -M 1 0 - X^d ∈ degreeLT F d ∧ M 0 0 * X^j + M 1 0 * Ps ∈ degreeLT F d ∧
  M 1 1 * X^(i+k) + M 1 0 * Pv ∈ degreeLT F d ∧
  (M 0 1 * X^(i+k+j) + M 1 1 * Ps * X^(i+k) + M 1 0 * Pv * Ps + M 0 0 * Pv * X^j -
    C c0 * X^d) ∈ degreeLT F d

open Classical in
noncomputable def Tc [Fintype F] (Q H : F[X]) (d i j : ℕ) (v : Fin i → F) (s : Fin j → F) : ℕ :=
  (Finset.univ.filter (fun x : (Fin d → F) × (Fin d → F) × (Fin d → F) =>
    Q ∣ mkM d x.1 ∧ mkM d x.1 ∣ mkV d x.2.1 * mkV d x.2.2 - H ∧
    dig i (mkM d x.1) (mkV d x.2.1) = v ∧ dig j (mkM d x.1) (mkV d x.2.2) = s)).card

end Defs

section QDhelp
variable {F : Type} [Field F]

def qsm (x : RatFunc F) : Prop := x = 0 ∨ RatFunc.intDegree x < 0
def qbd (x : RatFunc F) : Prop := x = 0 ∨ RatFunc.intDegree x ≤ 0

lemma qsm_bd {x : RatFunc F} (h : qsm x) : qbd x := h.imp id le_of_lt

lemma qsm_add {x y : RatFunc F} (hx : qsm x) (hy : qsm y) : qsm (x + y) := by
  by_cases h0 : x + y = 0
  · exact Or.inl h0
  rcases hx with hx | hx
  · rw [hx, zero_add]; exact hy
  rcases hy with hy | hy
  · rw [hy, add_zero]; exact Or.inr hx
  exact Or.inr (lt_of_le_of_lt (RatFunc.intDegree_add_le h0) (max_lt hx hy))

lemma qsm_neg {x : RatFunc F} (hx : qsm x) : qsm (-x) := by
  rcases hx with hx | hx
  · left; rw [hx, neg_zero]
  · right; rw [RatFunc.intDegree_neg]; exact hx

lemma qsm_sub {x y : RatFunc F} (hx : qsm x) (hy : qsm y) : qsm (x - y) := by
  rw [sub_eq_add_neg]; exact qsm_add hx (qsm_neg hy)

lemma qsm_mul_bd {x y : RatFunc F} (hx : qsm x) (hy : qbd y) : qsm (x * y) := by
  by_cases hx0 : x = 0
  · left; rw [hx0, zero_mul]
  by_cases hy0 : y = 0
  · left; rw [hy0, mul_zero]
  rcases hx with hx | hx
  · exact absurd hx hx0
  rcases hy with hy | hy
  · exact absurd hy hy0
  right; rw [RatFunc.intDegree_mul hx0 hy0]; omega

lemma qunit {δ : RatFunc F} (h : qsm δ) : (1 + δ) ≠ 0 ∧ qbd ((1 + δ)⁻¹) := by
  rcases h with h | h
  · rw [h, add_zero, inv_one]; exact ⟨one_ne_zero, Or.inr (by simp)⟩
  have hne : (1 + δ) ≠ 0 := by
    intro h0
    have h1 : δ = -1 := by linear_combination h0
    rw [h1, RatFunc.intDegree_neg, RatFunc.intDegree_one] at h
    omega
  refine ⟨hne, Or.inr ?_⟩
  rw [RatFunc.intDegree_inv]
  have key := RatFunc.intDegree_add_le (x := 1 + δ) (y := -δ)
    (by rw [add_neg_cancel_right]; exact one_ne_zero)
  rw [add_neg_cancel_right, RatFunc.intDegree_one, RatFunc.intDegree_neg] at key
  rcases le_max_iff.mp key with k | k <;> omega

def qK (κ : Matrix (Fin 2) (Fin 2) (RatFunc F)) : Prop := ∀ i j, qsm ((κ - 1) i j)

lemma qK_mul {κ κ' : Matrix (Fin 2) (Fin 2) (RatFunc F)} (h : qK κ) (h' : qK κ') :
    qK (κ * κ') := by
  intro i j
  have e : κ * κ' - 1 = (κ - 1) * (κ' - 1) + (κ - 1) + (κ' - 1) := by noncomm_ring
  rw [e, Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  exact qsm_add (qsm_add (qsm_add (qsm_mul_bd (h i 0) (qsm_bd (h' 0 j)))
    (qsm_mul_bd (h i 1) (qsm_bd (h' 1 j)))) (h i j)) (h' i j)

lemma qK_inv {κ : Matrix (Fin 2) (Fin 2) (RatFunc F)} (h : qK κ) : qK κ⁻¹ := by
  have h00 : qsm (κ 0 0 - 1) := by have := h 0 0; simpa [Matrix.sub_apply] using this
  have h01 : qsm (κ 0 1) := by have := h 0 1; simpa [Matrix.sub_apply] using this
  have h10 : qsm (κ 1 0) := by have := h 1 0; simpa [Matrix.sub_apply] using this
  have h11 : qsm (κ 1 1 - 1) := by have := h 1 1; simpa [Matrix.sub_apply] using this
  set δ := (κ 0 0 - 1) + (κ 1 1 - 1) + (κ 0 0 - 1) * (κ 1 1 - 1) - κ 0 1 * κ 1 0 with hδ
  have hδs : qsm δ := qsm_sub (qsm_add (qsm_add h00 h11) (qsm_mul_bd h00 (qsm_bd h11)))
    (qsm_mul_bd h01 (qsm_bd h10))
  have hdet : κ.det = 1 + δ := by rw [Matrix.det_fin_two, hδ]; ring
  obtain ⟨hne, hu⟩ := qunit hδs
  have hinv : κ⁻¹ = (1 + δ)⁻¹ • !![κ 1 1, -κ 0 1; -κ 1 0, κ 0 0] := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', hdet, Matrix.adjugate_fin_two]
  have hu1 : (1 + δ)⁻¹ * (1 + δ) = 1 := inv_mul_cancel₀ hne
  clear_value δ
  intro i j
  rw [hinv]
  fin_cases i <;> fin_cases j
  · have e : ((1 + δ)⁻¹ • !![κ 1 1, -κ 0 1; -κ 1 0, κ 0 0] - 1 : Matrix (Fin 2) (Fin 2) (RatFunc F)) 0 0
        = ((κ 1 1 - 1) - δ) * (1 + δ)⁻¹ := by
      simp; linear_combination hu1
    simp only [Fin.zero_eta, Fin.isValue] at e ⊢
    rw [e]; exact qsm_mul_bd (qsm_sub h11 hδs) hu
  · have e : ((1 + δ)⁻¹ • !![κ 1 1, -κ 0 1; -κ 1 0, κ 0 0] - 1 : Matrix (Fin 2) (Fin 2) (RatFunc F)) 0 1
        = (-κ 0 1) * (1 + δ)⁻¹ := by
      simp; ring
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one] at e ⊢
    rw [e]; exact qsm_mul_bd (qsm_neg h01) hu
  · have e : ((1 + δ)⁻¹ • !![κ 1 1, -κ 0 1; -κ 1 0, κ 0 0] - 1 : Matrix (Fin 2) (Fin 2) (RatFunc F)) 1 0
        = (-κ 1 0) * (1 + δ)⁻¹ := by
      simp; ring
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one] at e ⊢
    rw [e]; exact qsm_mul_bd (qsm_neg h10) hu
  · have e : ((1 + δ)⁻¹ • !![κ 1 1, -κ 0 1; -κ 1 0, κ 0 0] - 1 : Matrix (Fin 2) (Fin 2) (RatFunc F)) 1 1
        = ((κ 0 0 - 1) - δ) * (1 + δ)⁻¹ := by
      simp; linear_combination hu1
    simp only [Fin.isValue, Fin.mk_one] at e ⊢
    rw [e]; exact qsm_mul_bd (qsm_sub h00 hδs) hu

lemma qmem_iff (A B : Matrix (Fin 2) (Fin 2) (RatFunc F)) (g : Matrix (Fin 2) (Fin 2) F[X]) :
    (∀ i j : Fin 2, let x := (A⁻¹ * (g.map (algebraMap (Polynomial F) (RatFunc F))) * B - 1) i j;
                         x = 0 ∨ RatFunc.intDegree x < 0) ↔
      qK (A⁻¹ * (g.map (algebraMap (Polynomial F) (RatFunc F))) * B) := Iff.rfl

noncomputable def qone (Q : F[X]) (A : Matrix (Fin 2) (Fin 2) (RatFunc F)) (hA : IsUnit A.det) :
    Sg Q A A :=
  ⟨1, Matrix.det_one, by simp, by
    rw [qmem_iff]
    have e : A⁻¹ * ((1 : Matrix (Fin 2) (Fin 2) F[X]).map (algebraMap F[X] (RatFunc F))) * A = 1 := by
      rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, Matrix.nonsing_inv_mul A hA]
    rw [e]; intro i j; left; simp⟩

noncomputable def qmul (Q : F[X]) {A A' A'' : Matrix (Fin 2) (Fin 2) (RatFunc F)}
    (hA' : IsUnit A'.det) (g : Sg Q A A') (g' : Sg Q A' A'') : Sg Q A A'' :=
  ⟨g.1 * g'.1, by rw [Matrix.det_mul, g.2.1, g'.2.1, one_mul], by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_left g.2.2.1 _) (dvd_mul_of_dvd_right g'.2.2.1 _), by
    rw [qmem_iff]
    have e : A⁻¹ * ((g.1 * g'.1).map (algebraMap F[X] (RatFunc F))) * A'' =
        (A⁻¹ * g.1.map (algebraMap F[X] (RatFunc F)) * A') *
          (A'⁻¹ * g'.1.map (algebraMap F[X] (RatFunc F)) * A'') := by
      rw [Matrix.map_mul]
      simp only [Matrix.mul_assoc]
      rw [Matrix.mul_nonsing_inv_cancel_left A' _ hA']
    rw [e]
    exact qK_mul g.2.2.2 g'.2.2.2⟩

noncomputable def qadj (Q : F[X]) {A A' : Matrix (Fin 2) (Fin 2) (RatFunc F)}
    (hA : IsUnit A.det) (hA' : IsUnit A'.det) (g : Sg Q A A') : Sg Q A' A :=
  ⟨g.1.adjugate, by rw [Matrix.det_adjugate, g.2.1, one_pow], by
    rw [Matrix.adjugate_fin_two]
    simpa using g.2.2.1, by
    rw [qmem_iff]
    have hG : (g.1.map (algebraMap F[X] (RatFunc F))).det = 1 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, g.2.1, map_one]
    have hadj : g.1.adjugate.map (algebraMap F[X] (RatFunc F)) =
        (g.1.map (algebraMap F[X] (RatFunc F))).adjugate :=
      RingHom.map_adjugate (algebraMap F[X] (RatFunc F)) g.1
    have e : A'⁻¹ * g.1.adjugate.map (algebraMap F[X] (RatFunc F)) * A =
        (A⁻¹ * g.1.map (algebraMap F[X] (RatFunc F)) * A')⁻¹ := by
      symm
      apply Matrix.inv_eq_left_inv
      rw [hadj]
      simp only [Matrix.mul_assoc]
      rw [Matrix.mul_nonsing_inv_cancel_left A _ hA, ← Matrix.mul_assoc (Matrix.adjugate _),
        Matrix.adjugate_mul, hG, one_smul, Matrix.one_mul, Matrix.nonsing_inv_mul _ hA']
    rw [e]
    exact qK_inv g.2.2.2⟩

lemma qcard_eq1 (Q : F[X]) {A B : Matrix (Fin 2) (Fin 2) (RatFunc F)}
    (hA : IsUnit A.det) (hB : IsUnit B.det) (g0 : Sg Q A B) :
    Nat.card (Sg Q A B) = Nat.card (Sg Q A A) := by
  symm
  apply Nat.card_congr
  exact
    { toFun := fun h => qmul Q hA h g0
      invFun := fun k => qmul Q hB k (qadj Q hA hB g0)
      left_inv := fun h => by
        apply Subtype.ext
        change h.1 * g0.1 * g0.1.adjugate = h.1
        rw [Matrix.mul_assoc, Matrix.mul_adjugate, g0.2.1, one_smul, Matrix.mul_one]
      right_inv := fun k => by
        apply Subtype.ext
        change k.1 * g0.1.adjugate * g0.1 = k.1
        rw [Matrix.mul_assoc, Matrix.adjugate_mul, g0.2.1, one_smul, Matrix.mul_one] }

lemma qcard_symm (Q : F[X]) {A B : Matrix (Fin 2) (Fin 2) (RatFunc F)}
    (hA : IsUnit A.det) (hB : IsUnit B.det) :
    Nat.card (Sg Q A B) = Nat.card (Sg Q B A) := by
  apply Nat.card_congr
  exact
    { toFun := fun g => qadj Q hA hB g
      invFun := fun g => qadj Q hB hA g
      left_inv := fun g => by
        apply Subtype.ext
        change g.1.adjugate.adjugate = g.1
        rw [Matrix.adjugate_adjugate', g.2.1, one_pow, one_smul]
      right_inv := fun g => by
        apply Subtype.ext
        change g.1.adjugate.adjugate = g.1
        rw [Matrix.adjugate_adjugate', g.2.1, one_pow, one_smul] }

lemma qexpand {L K1 K2 : Type} [Fintype L] [Fintype K1] [Fintype K2] (w : L → ℝ)
    (g1 : L → K1 → ℝ) (g2 : L → K2 → ℝ) (c1 : K1 → ℂ) (c2 : K2 → ℂ) :
    ∑ p, ∑ s, ((∑ l, w l * g1 l p * g2 l s : ℝ) : ℂ) * starRingEnd ℂ (c1 p) * c2 s =
      ∑ l, (w l : ℂ) * (starRingEnd ℂ (∑ p, (g1 l p : ℂ) * c1 p) * ∑ s, (g2 l s : ℂ) * c2 s) := by
  calc ∑ p, ∑ s, ((∑ l, w l * g1 l p * g2 l s : ℝ) : ℂ) * starRingEnd ℂ (c1 p) * c2 s
      = ∑ p, ∑ s, ∑ l, (w l : ℂ) * (((g1 l p : ℂ) * starRingEnd ℂ (c1 p)) * ((g2 l s : ℂ) * c2 s)) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => ?_
        push_cast
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ p, ∑ l, ∑ s, (w l : ℂ) * (((g1 l p : ℂ) * starRingEnd ℂ (c1 p)) * ((g2 l s : ℂ) * c2 s)) :=
        Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ l, ∑ p, ∑ s, (w l : ℂ) * (((g1 l p : ℂ) * starRingEnd ℂ (c1 p)) * ((g2 l s : ℂ) * c2 s)) :=
        Finset.sum_comm
    _ = ∑ l, (w l : ℂ) * (starRingEnd ℂ (∑ p, (g1 l p : ℂ) * c1 p) * ∑ s, (g2 l s : ℂ) * c2 s) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [map_mul, Complex.conj_ofReal]

lemma qcs_gen {J1 J2 L : Type} [Fintype J1] [Fintype J2] [Fintype L] (w : L → ℝ)
    (hw : ∀ l, 0 ≤ w l) (e : L → J1 → ℝ) (f : L → J2 → ℝ) (a : J1 → ℂ) (b : J2 → ℂ) :
    ‖∑ p, ∑ s, ((∑ l, w l * e l p * f l s : ℝ) : ℂ) * starRingEnd ℂ (a p) * b s‖ ^ 2 ≤
    |(∑ p, ∑ p', ((∑ l, w l * e l p * e l p' : ℝ) : ℂ) * starRingEnd ℂ (a p) * a p').re| *
    |(∑ s, ∑ s', ((∑ l, w l * f l s * f l s' : ℝ) : ℂ) * starRingEnd ℂ (b s) * b s').re| := by
  rw [qexpand w e f a b, qexpand w e e a a, qexpand w f f b b]
  set α : L → ℂ := fun l => ∑ p, (e l p : ℂ) * a p with hα
  set β : L → ℂ := fun l => ∑ s, (f l s : ℂ) * b s with hβ
  have hsq : ∀ γ : L → ℂ, (∑ l, (w l : ℂ) * (starRingEnd ℂ (γ l) * γ l)) =
      ((∑ l, w l * ‖γ l‖ ^ 2 : ℝ) : ℂ) := by
    intro γ; push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.conj_mul']
  rw [hsq α, hsq β, Complex.ofReal_re, Complex.ofReal_re]
  have n1 : 0 ≤ ∑ l, w l * ‖α l‖ ^ 2 := Finset.sum_nonneg fun l _ => mul_nonneg (hw l) (sq_nonneg _)
  have n2 : 0 ≤ ∑ l, w l * ‖β l‖ ^ 2 := Finset.sum_nonneg fun l _ => mul_nonneg (hw l) (sq_nonneg _)
  rw [abs_of_nonneg n1, abs_of_nonneg n2]
  have h1 : ‖∑ l, (w l : ℂ) * (starRingEnd ℂ (α l) * β l)‖ ≤ ∑ l, w l * ‖α l‖ * ‖β l‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_))
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (hw l)]
    ring
  have h2 : (∑ l, w l * ‖α l‖ * ‖β l‖) ^ 2 ≤ (∑ l, w l * ‖α l‖ ^ 2) * (∑ l, w l * ‖β l‖ ^ 2) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => Real.sqrt (w l) * ‖α l‖)
      (fun l => Real.sqrt (w l) * ‖β l‖)
    have e1 : ∀ l, Real.sqrt (w l) * ‖α l‖ * (Real.sqrt (w l) * ‖β l‖) = w l * ‖α l‖ * ‖β l‖ := by
      intro l
      have := Real.mul_self_sqrt (hw l)
      linear_combination (‖α l‖ * ‖β l‖) * this
    have e2 : ∀ (l : L) (γ : L → ℂ), (Real.sqrt (w l) * ‖γ l‖) ^ 2 = w l * ‖γ l‖ ^ 2 := by
      intro l γ
      rw [mul_pow, Real.sq_sqrt (hw l)]
    simp only [e1, e2] at this
    exact this
  calc ‖∑ l, (w l : ℂ) * (starRingEnd ℂ (α l) * β l)‖ ^ 2
      ≤ (∑ l, w l * ‖α l‖ * ‖β l‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

end QDhelp

section QD
variable {F : Type} [Field F]
theorem psd_cs {J1 J2 : Type} [Fintype J1] [Fintype J2] (Q : F[X])
    (A : J1 → Matrix (Fin 2) (Fin 2) (RatFunc F)) (B : J2 → Matrix (Fin 2) (Fin 2) (RatFunc F))
    (hA : ∀ p, (A p).det ≠ 0) (hB : ∀ s, (B s).det ≠ 0) (a : J1 → ℂ) (b : J2 → ℂ) :
    ‖∑ p, ∑ s, (Nat.card (Sg Q (A p) (B s)) : ℂ) * starRingEnd ℂ (a p) * b s‖ ^ 2 ≤
      |(∑ p, ∑ p', (Nat.card (Sg Q (A p) (A p')) : ℂ) * starRingEnd ℂ (a p) * a p').re| *
      |(∑ s, ∑ s', (Nat.card (Sg Q (B s) (B s')) : ℂ) * starRingEnd ℂ (b s) * b s').re| := by
  classical
  let C : J1 ⊕ J2 → Matrix (Fin 2) (Fin 2) (RatFunc F) := Sum.elim A B
  have hC : ∀ x, IsUnit (C x).det := by
    intro x
    rcases x with p | s
    · exact isUnit_iff_ne_zero.mpr (hA p)
    · exact isUnit_iff_ne_zero.mpr (hB s)
  let R : J1 ⊕ J2 → J1 ⊕ J2 → Prop := fun x y => Nonempty (Sg Q (C x) (C y))
  have Rrefl : ∀ x, R x x := fun x => ⟨qone Q (C x) (hC x)⟩
  have Rsymm : ∀ x y, R x y → R y x := fun x y h => h.elim fun g => ⟨qadj Q (hC x) (hC y) g⟩
  have Rtrans : ∀ x y z, R x y → R y z → R x z := fun x y z h h' =>
    h.elim fun g => h'.elim fun g' => ⟨qmul Q (hC y) g g'⟩
  let N : J1 ⊕ J2 → J1 ⊕ J2 → ℕ := fun x y => Nat.card (Sg Q (C x) (C y))
  have Nrel : ∀ x y, R x y → N x y = N x x := fun x y h =>
    h.elim fun g => qcard_eq1 Q (hC x) (hC y) g
  have Nnot : ∀ x y, ¬ R x y → N x y = 0 := fun x y h => by
    simp only [N]
    rw [Nat.card_eq_zero]
    left
    exact not_nonempty_iff.mp h
  have Ndiag : ∀ x y, R x y → N y y = N x x := fun x y h => by
    rw [← Nrel y x (Rsymm x y h)]
    simp only [N]
    rw [← qcard_symm Q (hC x) (hC y)]
    exact Nrel x y h
  let cls : J1 ⊕ J2 → Finset (J1 ⊕ J2) := fun x => Finset.univ.filter (fun l => R x l)
  let w : J1 ⊕ J2 → ℝ := fun l => (N l l : ℝ) / (cls l).card
  let e : J1 ⊕ J2 → J1 ⊕ J2 → ℝ := fun l x => if R l x then 1 else 0
  have hw : ∀ l, 0 ≤ w l := fun l => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have key : ∀ x y, (N x y : ℝ) = ∑ l, w l * e l x * e l y := by
    intro x y
    by_cases hxy : R x y
    · have hterm : ∀ l, w l * e l x * e l y =
          if R x l then (N x x : ℝ) / (cls x).card else 0 := by
        intro l
        by_cases hl : R x l
        · have hlx : R l x := Rsymm x l hl
          have hly : R l y := Rtrans l x y hlx hxy
          have hcls : cls l = cls x := by
            ext m
            simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => Rtrans x l m hl h, fun h => Rtrans l x m hlx h⟩
          simp only [e, w, if_pos hlx, if_pos hly, if_pos hl, mul_one, hcls, Ndiag x l hl]
        · have hn : ¬ R l x := fun h => hl (Rsymm l x h)
          simp only [e, if_neg hn, if_neg hl, mul_zero, zero_mul]
      rw [Finset.sum_congr rfl (fun l _ => hterm l), ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, Nrel x y hxy]
      have hmem : x ∈ cls x := by simp [cls, Rrefl x]
      have hpos : ((cls x).card : ℝ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr ⟨x, hmem⟩).ne'
      change (N x x : ℝ) = ((cls x).card : ℝ) * ((N x x : ℝ) / (cls x).card)
      field_simp
    · rw [Nnot x y hxy]
      push_cast
      symm
      apply Finset.sum_eq_zero
      intro l _
      by_cases h1 : R l x
      · by_cases h2 : R l y
        · exact absurd (Rtrans x l y (Rsymm l x h1) h2) hxy
        · simp [e, h2]
      · simp [e, h1]
  have hAB : ∀ p s, (Nat.card (Sg Q (A p) (B s)) : ℂ) =
      ((∑ l, w l * e l (Sum.inl p) * e l (Sum.inr s) : ℝ) : ℂ) := by
    intro p s
    rw [← key (Sum.inl p) (Sum.inr s)]
    push_cast
    rfl
  have hAA : ∀ p p', (Nat.card (Sg Q (A p) (A p')) : ℂ) =
      ((∑ l, w l * e l (Sum.inl p) * e l (Sum.inl p') : ℝ) : ℂ) := by
    intro p p'
    rw [← key (Sum.inl p) (Sum.inl p')]
    push_cast
    rfl
  have hBB : ∀ s s', (Nat.card (Sg Q (B s) (B s')) : ℂ) =
      ((∑ l, w l * e l (Sum.inr s) * e l (Sum.inr s') : ℝ) : ℂ) := by
    intro s s'
    rw [← key (Sum.inr s) (Sum.inr s')]
    push_cast
    rfl
  simp only [hAB, hAA, hBB]
  exact qcs_gen w hw (fun l p => e l (Sum.inl p)) (fun l s => e l (Sum.inr s)) a b

theorem sg_smul (Q : F[X]) (A B : Matrix (Fin 2) (Fin 2) (RatFunc F)) (μ : RatFunc F)
    (hμ : μ ≠ 0) : Nat.card (Sg Q (μ • A) (μ • B)) = Nat.card (Sg Q A B) := by
  have hinv : (μ • A)⁻¹ = μ⁻¹ • A⁻¹ := by
    by_cases hA : IsUnit A.det
    · apply Matrix.inv_eq_left_inv
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [mul_inv_cancel₀ hμ, one_smul, Matrix.nonsing_inv_mul _ hA]
    · have hA' : ¬ IsUnit (μ • A).det := by
        rw [Matrix.det_smul]
        intro hu
        apply hA
        rw [isUnit_iff_ne_zero] at hu ⊢
        intro h0
        apply hu
        rw [h0, mul_zero]
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hA', Matrix.nonsing_inv_apply_not_isUnit _ hA,
        smul_zero]
  have key : ∀ g : Matrix (Fin 2) (Fin 2) F[X],
      (μ • A)⁻¹ * (g.map (algebraMap (Polynomial F) (RatFunc F))) * (μ • B) =
        A⁻¹ * (g.map (algebraMap (Polynomial F) (RatFunc F))) * B := by
    intro g
    rw [hinv]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_inv_cancel₀ hμ, one_smul]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro g
  rw [key g]
end QD

section ED
variable {F : Type} [Field F]

lemma ed_u_ne : (algebraMap F[X] (RatFunc F) X) ≠ 0 := by
  intro h0; apply X_ne_zero (R := F); apply IsFractionRing.injective F[X] (RatFunc F); simpa using h0

lemma ed_rat_ne (p : F[X]) (hp : p ≠ 0) : algebraMap F[X] (RatFunc F) p ≠ 0 := by
  intro h0; apply hp; apply IsFractionRing.injective F[X] (RatFunc F); simpa using h0

lemma ed_ut (k : ℕ) : (algebraMap F[X] (RatFunc F) X)^k * (tt (F := F))^k = 1 := by
  unfold tt; rw [← mul_pow, mul_inv_cancel₀ ed_u_ne, one_pow]

lemma ed_y_eq (k : ℕ) (s : F) (v : Fin k → F) :
    algebraMap F[X] (RatFunc F) (C s) * xx k v = algebraMap F[X] (RatFunc F) (PP k s v) * tt^k := by
  unfold xx PP
  rw [Finset.mul_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hi := i.2
  have hsplit : (tt (F := F))^k = tt^(k-1-(i:ℕ)) * tt^((i:ℕ)+1) := by
    rw [← pow_add]; congr 1; omega
  have h1 := ed_ut (F := F) (k-1-(i:ℕ))
  rw [hsplit]
  simp only [map_mul, map_pow, C_mul]
  linear_combination (-(algebraMap F[X] (RatFunc F) (C s) * algebraMap F[X] (RatFunc F) (C (v i)) * tt^((i:ℕ)+1))) * h1

lemma ed_sm_iff (N : F[X]) (d : ℕ) :
    (algebraMap F[X] (RatFunc F) N * tt^d = 0 ∨
      RatFunc.intDegree (algebraMap F[X] (RatFunc F) N * tt^d) < 0) ↔ N ∈ degreeLT F d := by
  rw [mem_degreeLT]
  by_cases hN : N = 0
  · simp [hN]
  have hu := ed_u_ne (F := F)
  have hNr := ed_rat_ne N hN
  have htt : (tt (F := F))^d ≠ 0 := by unfold tt; exact pow_ne_zero _ (inv_ne_zero hu)
  have hdeg : RatFunc.intDegree (algebraMap F[X] (RatFunc F) N * tt^d) = (N.natDegree:ℤ) - d := by
    rw [RatFunc.intDegree_mul hNr htt]
    unfold tt
    rw [inv_pow, RatFunc.intDegree_inv, ← map_pow, RatFunc.intDegree_polynomial,
      RatFunc.intDegree_polynomial, natDegree_X_pow]
    ring
  rw [degree_eq_natDegree hN, hdeg]
  constructor
  · rintro (h | h)
    · exact absurd h (mul_ne_zero hNr htt)
    · exact_mod_cast (by omega : N.natDegree < d)
  · intro h
    right
    have : N.natDegree < d := by exact_mod_cast h
    omega

lemma ed_unit (c : F) (hc : c ≠ 0) (N : F[X]) (d : ℕ) :
    C c * N ∈ degreeLT F d ↔ N ∈ degreeLT F d := by
  simp only [mem_degreeLT, degree_C_mul hc]

lemma ed_PP_neg (j : ℕ) (s : Fin j → F) : PP j (-1) s = -PP j 1 s := by
  unfold PP
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [C_neg]

theorem kappa_cond (c0 : F) (hc0 : c0 ≠ 0) (a b h' : F[X]) (ha : a ≠ 0) (hh : h' ≠ 0)
    (i j k d : ℕ) (v : Fin i → F) (w : Fin k → F) (s : Fin j → F) (g : Matrix (Fin 2) (Fin 2) F[X]) :
    (∀ i' j' : Fin 2,
      let x := ((!![algebraMap F[X] (RatFunc F) a, algebraMap F[X] (RatFunc F) b;
                    0, algebraMap F[X] (RatFunc F) h'] * (test i 1 v * WW k c0 w))⁻¹ *
          (g.map (algebraMap F[X] (RatFunc F))) *
          ((algebraMap F[X] (RatFunc F) (a * h') * (algebraMap F[X] (RatFunc F) X)^j * tt^d) •
            test j (-1) s) - 1 : Matrix (Fin 2) (Fin 2) (RatFunc F)) i' j'
      x = 0 ∨ RatFunc.intDegree x < 0) ↔
    Kc c0 (g.adjugate * !![a, b; 0, h']) (PP i 1 v * X^k + PP k 1 w) (PP j 1 s) i k j d  := by
  have hX : (RatFunc.X : RatFunc F) ≠ 0 := RatFunc.X_ne_zero
  have hα := ed_rat_ne a ha
  have hη := ed_rat_ne h' hh
  have hγ : RatFunc.C c0 ≠ 0 := by
    have := ed_rat_ne (C c0) (C_ne_zero.mpr hc0)
    simpa using this
  have htt : (tt (F := F)) = RatFunc.X⁻¹ := by unfold tt; simp
  have hxk : xx k w = algebraMap F[X] (RatFunc F) (PP k 1 w) * tt^k := by
    have := ed_y_eq k 1 w
    simpa using this
  have hxi : xx i v = algebraMap F[X] (RatFunc F) (PP i 1 v) * tt^i := by
    have := ed_y_eq i 1 v
    simpa using this
  have hxj : algebraMap F[X] (RatFunc F) (C (-1)) * xx j s
      = -(algebraMap F[X] (RatFunc F) (PP j 1 s) * tt^j) := by
    rw [ed_y_eq, ed_PP_neg, map_neg, neg_mul]
  have hT : test i 1 v = !![tt^i, algebraMap F[X] (RatFunc F) (PP i 1 v) * tt^i; 0, 1] := by
    unfold test; rw [hxi]; simp
  have hW : WW k c0 w = !![1, algebraMap F[X] (RatFunc F) (PP k 1 w) * tt^k; 0, 1] *
      !![0, -RatFunc.C c0 * tt^k; 1, 0] := by
    unfold WW; rw [hxk]; simp
  have hY : test j (-1) s = !![tt^j, -(algebraMap F[X] (RatFunc F) (PP j 1 s) * tt^j); 0, 1] := by
    unfold test; rw [hxj]
  have hg : g.map (algebraMap F[X] (RatFunc F)) =
      !![algebraMap F[X] (RatFunc F) (g 0 0), algebraMap F[X] (RatFunc F) (g 0 1);
         algebraMap F[X] (RatFunc F) (g 1 0), algebraMap F[X] (RatFunc F) (g 1 1)] := by
    ext p q; fin_cases p <;> fin_cases q <;> rfl
  have hM00 : (g.adjugate * !![a, b; 0, h']) 0 0 = g 1 1 * a := by
    simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hM01 : (g.adjugate * !![a, b; 0, h']) 0 1 = g 1 1 * b - g 0 1 * h' := by
    simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hM10 : (g.adjugate * !![a, b; 0, h']) 1 0 = -(g 1 0 * a) := by
    simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hM11 : (g.adjugate * !![a, b; 0, h']) 1 1 = -(g 1 0 * b) + g 0 0 * h' := by
    simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  have e00 : ((!![algebraMap F[X] (RatFunc F) a, algebraMap F[X] (RatFunc F) b;
                    0, algebraMap F[X] (RatFunc F) h'] * (test i 1 v * WW k c0 w))⁻¹ *
          (g.map (algebraMap F[X] (RatFunc F))) *
          ((algebraMap F[X] (RatFunc F) (a * h') * (algebraMap F[X] (RatFunc F) X)^j * tt^d) •
            test j (-1) s) - 1 : Matrix (Fin 2) (Fin 2) (RatFunc F)) 0 0 =
      algebraMap F[X] (RatFunc F) (-(-(g 1 0 * a)) - X^d) * tt^d := by
    rw [hT, hW, hY, hg, htt]
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C, map_inv₀]
    generalize algebraMap F[X] (RatFunc F) a = α at hα ⊢
    generalize algebraMap F[X] (RatFunc F) h' = η at hη ⊢
    generalize algebraMap F[X] (RatFunc F) b = β
    generalize algebraMap F[X] (RatFunc F) (g 0 0) = g00
    generalize algebraMap F[X] (RatFunc F) (g 0 1) = g01
    generalize algebraMap F[X] (RatFunc F) (g 1 0) = g10
    generalize algebraMap F[X] (RatFunc F) (g 1 1) = g11
    generalize algebraMap F[X] (RatFunc F) (PP i 1 v) = P1
    generalize algebraMap F[X] (RatFunc F) (PP k 1 w) = P2
    generalize algebraMap F[X] (RatFunc F) (PP j 1 s) = P3
    generalize RatFunc.C c0 = γ at hγ ⊢
    generalize (RatFunc.X : RatFunc F) = u at hX ⊢
    rw [Matrix.inv_def]
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.det_fin_two]
    field_simp
    try ring
  have e01 : ((!![algebraMap F[X] (RatFunc F) a, algebraMap F[X] (RatFunc F) b;
                    0, algebraMap F[X] (RatFunc F) h'] * (test i 1 v * WW k c0 w))⁻¹ *
          (g.map (algebraMap F[X] (RatFunc F))) *
          ((algebraMap F[X] (RatFunc F) (a * h') * (algebraMap F[X] (RatFunc F) X)^j * tt^d) •
            test j (-1) s) - 1 : Matrix (Fin 2) (Fin 2) (RatFunc F)) 0 1 =
      algebraMap F[X] (RatFunc F) (g 1 1 * a * X^j + -(g 1 0 * a) * PP j 1 s) * tt^d := by
    rw [hT, hW, hY, hg, htt]
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C, map_inv₀]
    generalize algebraMap F[X] (RatFunc F) a = α at hα ⊢
    generalize algebraMap F[X] (RatFunc F) h' = η at hη ⊢
    generalize algebraMap F[X] (RatFunc F) b = β
    generalize algebraMap F[X] (RatFunc F) (g 0 0) = g00
    generalize algebraMap F[X] (RatFunc F) (g 0 1) = g01
    generalize algebraMap F[X] (RatFunc F) (g 1 0) = g10
    generalize algebraMap F[X] (RatFunc F) (g 1 1) = g11
    generalize algebraMap F[X] (RatFunc F) (PP i 1 v) = P1
    generalize algebraMap F[X] (RatFunc F) (PP k 1 w) = P2
    generalize algebraMap F[X] (RatFunc F) (PP j 1 s) = P3
    generalize RatFunc.C c0 = γ at hγ ⊢
    generalize (RatFunc.X : RatFunc F) = u at hX ⊢
    rw [Matrix.inv_def]
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.det_fin_two]
    field_simp
    try ring
  have e10 : ((!![algebraMap F[X] (RatFunc F) a, algebraMap F[X] (RatFunc F) b;
                    0, algebraMap F[X] (RatFunc F) h'] * (test i 1 v * WW k c0 w))⁻¹ *
          (g.map (algebraMap F[X] (RatFunc F))) *
          ((algebraMap F[X] (RatFunc F) (a * h') * (algebraMap F[X] (RatFunc F) X)^j * tt^d) •
            test j (-1) s) - 1 : Matrix (Fin 2) (Fin 2) (RatFunc F)) 1 0 =
      algebraMap F[X] (RatFunc F) (C (-c0⁻¹) * ((-(g 1 0 * b) + g 0 0 * h') * X^(i+k) + -(g 1 0 * a) * (PP i 1 v * X^k + PP k 1 w))) * tt^d := by
    rw [hT, hW, hY, hg, htt]
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C, map_inv₀]
    generalize algebraMap F[X] (RatFunc F) a = α at hα ⊢
    generalize algebraMap F[X] (RatFunc F) h' = η at hη ⊢
    generalize algebraMap F[X] (RatFunc F) b = β
    generalize algebraMap F[X] (RatFunc F) (g 0 0) = g00
    generalize algebraMap F[X] (RatFunc F) (g 0 1) = g01
    generalize algebraMap F[X] (RatFunc F) (g 1 0) = g10
    generalize algebraMap F[X] (RatFunc F) (g 1 1) = g11
    generalize algebraMap F[X] (RatFunc F) (PP i 1 v) = P1
    generalize algebraMap F[X] (RatFunc F) (PP k 1 w) = P2
    generalize algebraMap F[X] (RatFunc F) (PP j 1 s) = P3
    generalize RatFunc.C c0 = γ at hγ ⊢
    generalize (RatFunc.X : RatFunc F) = u at hX ⊢
    rw [Matrix.inv_def]
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.det_fin_two]
    field_simp
    try ring
  have e11 : ((!![algebraMap F[X] (RatFunc F) a, algebraMap F[X] (RatFunc F) b;
                    0, algebraMap F[X] (RatFunc F) h'] * (test i 1 v * WW k c0 w))⁻¹ *
          (g.map (algebraMap F[X] (RatFunc F))) *
          ((algebraMap F[X] (RatFunc F) (a * h') * (algebraMap F[X] (RatFunc F) X)^j * tt^d) •
            test j (-1) s) - 1 : Matrix (Fin 2) (Fin 2) (RatFunc F)) 1 1 =
      algebraMap F[X] (RatFunc F) (C c0⁻¹ * ((g 1 1 * b - g 0 1 * h') * X^(i+k+j) + (-(g 1 0 * b) + g 0 0 * h') * PP j 1 s * X^(i+k) + -(g 1 0 * a) * (PP i 1 v * X^k + PP k 1 w) * PP j 1 s + g 1 1 * a * (PP i 1 v * X^k + PP k 1 w) * X^j - C c0 * X^d)) * tt^d := by
    rw [hT, hW, hY, hg, htt]
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C, map_inv₀]
    generalize algebraMap F[X] (RatFunc F) a = α at hα ⊢
    generalize algebraMap F[X] (RatFunc F) h' = η at hη ⊢
    generalize algebraMap F[X] (RatFunc F) b = β
    generalize algebraMap F[X] (RatFunc F) (g 0 0) = g00
    generalize algebraMap F[X] (RatFunc F) (g 0 1) = g01
    generalize algebraMap F[X] (RatFunc F) (g 1 0) = g10
    generalize algebraMap F[X] (RatFunc F) (g 1 1) = g11
    generalize algebraMap F[X] (RatFunc F) (PP i 1 v) = P1
    generalize algebraMap F[X] (RatFunc F) (PP k 1 w) = P2
    generalize algebraMap F[X] (RatFunc F) (PP j 1 s) = P3
    generalize RatFunc.C c0 = γ at hγ ⊢
    generalize (RatFunc.X : RatFunc F) = u at hX ⊢
    rw [Matrix.inv_def]
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.det_fin_two]
    field_simp
    try ring
  simp only [Fin.forall_fin_two]
  rw [e00, e01, e10, e11, ed_sm_iff, ed_sm_iff, ed_sm_iff, ed_sm_iff,
    ed_unit _ (neg_ne_zero.mpr (inv_ne_zero hc0)), ed_unit _ (inv_ne_zero hc0)]
  unfold Kc
  rw [hM00, hM01, hM10, hM11]
  tauto
end ED

section QB
variable {F : Type} [Field F]

theorem qb_coeff_mul_le {p q : F[X]} {m n : ℕ} (hp : p.natDegree ≤ m)
    (hq : q.natDegree ≤ n) : (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [coeff_mul, Finset.sum_eq_single (m, n)]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rcases lt_trichotomy i m with h | h | h
    · rw [coeff_eq_zero_of_natDegree_lt (show q.natDegree < j by omega), mul_zero]
    · exact absurd (Prod.ext h (by simp at hij ⊢; omega)) hne
    · rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega), zero_mul]
  · intro h; simp at h

theorem qb_PP_coeff (k : ℕ) (s : F) (w : Fin k → F) (n : ℕ) :
    (PP k s w).coeff n = ∑ t : Fin k, if n = k - 1 - (t:ℕ) then s * w t else 0 := by
  unfold PP
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [coeff_C_mul_X_pow]

theorem qb_PP_coeff_ge (k : ℕ) (s : F) (w : Fin k → F) (n : ℕ) (hn : k ≤ n) :
    (PP k s w).coeff n = 0 := by
  rw [qb_PP_coeff]
  refine Finset.sum_eq_zero (fun t _ => ?_)
  have := t.isLt
  rw [if_neg (by omega)]

theorem qb_PP_coeff_at (k : ℕ) (w : Fin k → F) (m : Fin k) :
    (PP k 1 w).coeff (k - 1 - (m:ℕ)) = w m := by
  rw [qb_PP_coeff, Finset.sum_eq_single m]
  · simp
  · intro t _ htm
    have h1 := t.isLt
    have h2 := m.isLt
    have : (t:ℕ) ≠ (m:ℕ) := fun h => htm (Fin.ext h)
    rw [if_neg (by omega)]
  · intro h; exact absurd (Finset.mem_univ m) h

theorem qb_add_mul_div (c f g : F[X]) (hc : c.Monic) : (f + c * g) /ₘ c = f /ₘ c + g := by
  refine (div_modByMonic_unique (f /ₘ c + g) (f %ₘ c) hc ⟨?_, degree_modByMonic_lt f hc⟩).1
  have := modByMonic_add_div f c
  linear_combination this

theorem qb_top_div (c p : F[X]) (hc : c.Monic) (n : ℕ) (hp : p.natDegree < c.natDegree + n + 1) :
    (p /ₘ c).coeff n = p.coeff (c.natDegree + n) := by
  have e := modByMonic_add_div p c
  conv_rhs => rw [← e]
  rw [coeff_add]
  have hc0 : c ≠ 0 := hc.ne_zero
  have h0 : (p %ₘ c).coeff (c.natDegree + n) = 0 := by
    apply coeff_eq_zero_of_degree_lt
    refine lt_of_lt_of_le (degree_modByMonic_lt p hc) ?_
    rw [degree_eq_natDegree hc0]
    exact_mod_cast (Nat.le_add_right _ _)
  rw [h0, zero_add]
  have hdeg : (p /ₘ c).natDegree ≤ n := by
    rw [natDegree_divByMonic p hc]; omega
  rw [qb_coeff_mul_le le_rfl hdeg, hc.coeff_natDegree, one_mul]

theorem digit_match (c aT : F[X]) (hc : c.Monic) (ha : aT ∈ degreeLT F c.natDegree) (i k : ℕ)
    (v : Fin i → F) (w : Fin k → F) :
    aT * X^(i+k) - c * (PP i 1 v * X^k + PP k 1 w) ∈ degreeLT F c.natDegree ↔
      (∀ m : Fin i, ((X^(m:ℕ) * aT) %ₘ c).coeff (c.natDegree - 1) = v m) ∧
      (∀ m : Fin k, ((X^(i + (m:ℕ)) * aT) %ₘ c).coeff (c.natDegree - 1) = w m) := by
  classical
  have hc0 : c ≠ 0 := hc.ne_zero
  have hdc : c.degree = (c.natDegree : WithBot ℕ) := degree_eq_natDegree hc0
  -- step 1
  have h1 : aT * X^(i+k) - c * (PP i 1 v * X^k + PP k 1 w) ∈ degreeLT F c.natDegree ↔
      PP i 1 v * X^k + PP k 1 w = (aT * X^(i+k)) /ₘ c := by
    constructor
    · intro h
      rw [mem_degreeLT] at h
      refine ((div_modByMonic_unique (f := aT * X^(i+k)) (PP i 1 v * X^k + PP k 1 w)
        (aT * X^(i+k) - c * (PP i 1 v * X^k + PP k 1 w)) hc ⟨by ring, ?_⟩).1).symm
      rw [hdc]; exact h
    · intro h
      rw [h, ← modByMonic_eq_sub_mul_div, mem_degreeLT, ← hdc]
      exact degree_modByMonic_lt _ hc
  -- coefficients of the quotient
  have hQ : ∀ n, i + k ≤ n → ((aT * X^(i+k)) /ₘ c).coeff n = 0 := by
    intro n hn
    by_cases haT : aT = 0
    · subst haT; simp
    have haD : aT.natDegree < c.natDegree := by
      rw [mem_degreeLT] at ha
      exact (natDegree_lt_iff_degree_lt haT).mpr ha
    have hnd : (aT * X^(i+k)).natDegree = aT.natDegree + (i+k) := natDegree_mul_X_pow _ haT
    rw [qb_top_div c _ hc n (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hQd : ∀ m, m < i + k → ((aT * X^(i+k)) /ₘ c).coeff (i + k - 1 - m) =
      ((X^m * aT) %ₘ c).coeff (c.natDegree - 1) := by
    intro m hm
    set r := (X^m * aT) %ₘ c with hr
    set q := (X^m * aT) /ₘ c with hq
    have e : X^m * aT = r + c * q := (modByMonic_add_div _ c).symm
    have e2 : aT * X^(i+k) = X^(i+k-m) * r + c * (X^(i+k-m) * q) := by
      have : X^(i+k) = (X^(i+k-m) * X^m : F[X]) := by
        rw [← pow_add]; congr 1; omega
      rw [this]
      linear_combination (X^(i+k-m) : F[X]) * e
    rw [e2, qb_add_mul_div c _ _ hc, coeff_add, coeff_X_pow_mul', if_neg (by omega), add_zero]
    by_cases hr0 : r = 0
    · rw [hr0]; simp
    have hrD : r.natDegree < c.natDegree := by
      have := degree_modByMonic_lt (X^m * aT) hc
      rw [← hr] at this
      rw [hdc] at this
      exact (natDegree_lt_iff_degree_lt hr0).mpr this
    have hpd : (X^(i+k-m) * r).natDegree = (i+k-m) + r.natDegree := by
      rw [mul_comm, natDegree_mul_X_pow _ hr0]; ring
    rw [qb_top_div c _ hc _ (by omega), coeff_X_pow_mul', if_pos (by omega)]
    congr 1; omega
  -- coefficients of Pv
  have hP0 : ∀ n, i + k ≤ n → (PP i 1 v * X^k + PP k 1 w).coeff n = 0 := by
    intro n hn
    rw [coeff_add, coeff_mul_X_pow', if_pos (by omega), qb_PP_coeff_ge i 1 v _ (by omega),
      qb_PP_coeff_ge k 1 w _ (by omega), add_zero]
  have hPv : ∀ m : Fin i, (PP i 1 v * X^k + PP k 1 w).coeff (i + k - 1 - m) = v m := by
    intro m
    have := m.isLt
    rw [coeff_add, coeff_mul_X_pow', if_pos (by omega), qb_PP_coeff_ge k 1 w _ (by omega), add_zero,
      show i + k - 1 - (m:ℕ) - k = i - 1 - m by omega, qb_PP_coeff_at]
  have hPw : ∀ m : Fin k, (PP i 1 v * X^k + PP k 1 w).coeff (i + k - 1 - (i + m)) = w m := by
    intro m
    have := m.isLt
    rw [coeff_add, coeff_mul_X_pow', if_neg (by omega), zero_add,
      show i + k - 1 - (i + (m:ℕ)) = k - 1 - m by omega, qb_PP_coeff_at]
  rw [h1]
  constructor
  · intro h
    refine ⟨fun m => ?_, fun m => ?_⟩
    · have := m.isLt
      rw [← hQd m (by omega), ← h, hPv]
    · have := m.isLt
      rw [← hQd (i + m) (by omega), ← h, hPw]
  · rintro ⟨hv, hw⟩
    ext n
    by_cases hn : i + k ≤ n
    · rw [hP0 n hn, hQ n hn]
    · have hn' : n = i + k - 1 - (i + k - 1 - n) := by omega
      by_cases hm : i + k - 1 - n < i
      · rw [hn', hPv ⟨i + k - 1 - n, hm⟩, hQd _ (by omega)]
        exact (hv _).symm
      · have hm2 : i + k - 1 - n - i < k := by omega
        have := hPw ⟨i + k - 1 - n - i, hm2⟩
        simp only at this
        rw [show i + (i + k - 1 - n - i) = i + k - 1 - n by omega] at this
        rw [hn', this, hQd _ (by omega)]
        have := (hw ⟨i + k - 1 - n - i, hm2⟩).symm
        simp only at this
        rw [show i + (i + k - 1 - n - i) = i + k - 1 - n by omega] at this
        exact this

open Classical in
theorem T_split [Fintype F] (Q H : F[X]) (d i j : ℕ) (f : (Fin j → F) → ℂ) (v : Fin i → F) :
    (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Q ∣ mkM d c),
        ∑ a : Fin d → F, ∑ e : Fin d → F,
          if mkM d c ∣ mkV d a * mkV d e - H ∧ dig i (mkM d c) (mkV d a) = v
          then f (dig j (mkM d c) (mkV d e)) else (0:ℂ)) =
    ∑ s : Fin j → F, (Tc Q H d i j v s : ℂ) * f s := by
  have hL : (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Q ∣ mkM d c),
        ∑ a : Fin d → F, ∑ e : Fin d → F,
          if mkM d c ∣ mkV d a * mkV d e - H ∧ dig i (mkM d c) (mkV d a) = v
          then f (dig j (mkM d c) (mkV d e)) else (0:ℂ)) =
      ∑ x : (Fin d → F) × (Fin d → F) × (Fin d → F),
        if Q ∣ mkM d x.1 ∧ mkM d x.1 ∣ mkV d x.2.1 * mkV d x.2.2 - H ∧
            dig i (mkM d x.1) (mkV d x.2.1) = v
        then f (dig j (mkM d x.1) (mkV d x.2.2)) else 0 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Fintype.sum_prod_type]
    by_cases hQ : Q ∣ mkM d c
    · simp only [hQ, true_and, if_true]
    · simp only [hQ, false_and, if_false, Finset.sum_const_zero]
  rw [hL]
  have hR : ∀ s : Fin j → F, (Tc Q H d i j v s : ℂ) * f s =
      ∑ x : (Fin d → F) × (Fin d → F) × (Fin d → F),
        if (Q ∣ mkM d x.1 ∧ mkM d x.1 ∣ mkV d x.2.1 * mkV d x.2.2 - H ∧
            dig i (mkM d x.1) (mkV d x.2.1) = v) ∧ dig j (mkM d x.1) (mkV d x.2.2) = s
        then f s else 0 := by
    intro s
    unfold Tc
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h : Q ∣ mkM d x.1 ∧ mkM d x.1 ∣ mkV d x.2.1 * mkV d x.2.2 - H ∧
        dig i (mkM d x.1) (mkV d x.2.1) = v ∧ dig j (mkM d x.1) (mkV d x.2.2) = s
    · rw [if_pos h, if_pos ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩]; simp
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.1, h'.1.2.1, h'.1.2.2, h'.2⟩)]; simp
  rw [Finset.sum_congr rfl (fun s _ => hR s), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases h : Q ∣ mkM d x.1 ∧ mkM d x.1 ∣ mkV d x.2.1 * mkV d x.2.2 - H ∧
      dig i (mkM d x.1) (mkV d x.2.1) = v
  · simp only [h, true_and, if_true]
    rw [Finset.sum_ite_eq]
    simp
  · simp only [h, false_and, if_false, Finset.sum_const_zero]

open Classical in
theorem assemble {V S P : Type} [Fintype V] [Fintype S] [Fintype P] (π : P → V)
    (Ncr : P → S → ℕ) (f : S → ℂ) (y : V → ℂ) (n : V → S → ℕ)
    (hn : ∀ v s, (∑ p ∈ Finset.univ.filter (fun p => π p = v), Ncr p s) = n v s)
    (hy : ∀ v, y v = ∑ s, (n v s : ℂ) * f s) (G1 G2 : ℝ) :
    let mean := (∑ v, y v) / (Fintype.card V : ℂ)
    let u := fun v => y v - mean
    ‖∑ p, ∑ s, (Ncr p s : ℂ) * starRingEnd ℂ (u (π p)) * f s‖ ^ 2 ≤ G1 * G2 →
    (∑ v, ‖u v‖ ^ 2) ^ 2 ≤ G1 * G2 := by
  intro mean u h
  have hsum : ∑ v, u v = 0 := by
    by_cases hV : Fintype.card V = 0
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
      simp
    · have hV' : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast hV
      simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mean]
      field_simp
      ring
  have hcross : ∑ p, ∑ s, (Ncr p s : ℂ) * starRingEnd ℂ (u (π p)) * f s =
      ∑ v, starRingEnd ℂ (u v) * y v := by
    rw [← Finset.sum_fiberwise Finset.univ π]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [hy v, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← hn v s, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [(Finset.mem_filter.mp hp).2]
    ring
  have hy' : ∀ v, y v = u v + mean := by intro v; simp [u]
  have hval : ∑ v, starRingEnd ℂ (u v) * y v = ((∑ v, ‖u v‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hy', mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum, hsum, map_zero, zero_mul, add_zero]
    push_cast
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  rw [hcross, hval, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  exact h

end QB

section EE
variable {F : Type} [Field F]



noncomputable def toV (d : ℕ) (P : F[X]) : Fin d → F := fun m => P.coeff m

lemma coeff_mkV (d : ℕ) (c : Fin d → F) (n : ℕ) :
    (mkV d c).coeff n = if h : n < d then c ⟨n, h⟩ else 0 := by
  unfold mkV
  rw [Polynomial.finsetSum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro b _ hb
      rw [coeff_C_mul, coeff_X_pow]
      have : n ≠ (b : ℕ) := fun h' => hb (Fin.ext h'.symm)
      simp [this]
    · simp
  · refine Finset.sum_eq_zero (fun b _ => ?_)
    rw [coeff_C_mul, coeff_X_pow]
    have : n ≠ (b : ℕ) := by have := b.2; omega
    simp [this]

lemma mkV_mem (d : ℕ) (c : Fin d → F) : mkV d c ∈ degreeLT F d := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero]
  intro n hn
  rw [coeff_mkV, dif_neg (by omega)]

lemma toV_mkV (d : ℕ) (c : Fin d → F) : toV d (mkV d c) = c := by
  funext m
  simp [toV, coeff_mkV]

lemma mkV_toV (d : ℕ) (P : F[X]) (hP : P ∈ degreeLT F d) : mkV d (toV d P) = P := by
  ext n
  rw [coeff_mkV]
  split_ifs with h
  · rfl
  · rw [mem_degreeLT, degree_lt_iff_coeff_zero] at hP
    exact (hP n (by omega)).symm

lemma mkM_toV (d : ℕ) (c : F[X]) (hc : c - X^d ∈ degreeLT F d) : mkM d (toV d c) = c := by
  have h1 : toV d c = toV d (c - X^d) := by
    funext m
    simp only [toV, coeff_sub, coeff_X_pow]
    have := m.2
    have : (m : ℕ) ≠ d := by omega
    simp [this]
  unfold mkM
  rw [h1, mkV_toV d _ hc]
  ring

lemma mkM_sub (d : ℕ) (c : Fin d → F) : mkM d c - X^d ∈ degreeLT F d := by
  have : mkM d c - X^d = mkV d c := by unfold mkM; ring
  rw [this]; exact mkV_mem d c

lemma monic_of_sub (d : ℕ) (c : F[X]) (hc : c - X^d ∈ degreeLT F d) :
    c.Monic ∧ c.natDegree = d := by
  have he : c = X^d + (c - X^d) := by ring
  rw [mem_degreeLT] at hc
  have hm : (X^d + (c - X^d) : F[X]).Monic := (monic_X_pow d).add_of_left (by
    rw [degree_X_pow]; exact hc)
  have hd : (X^d + (c - X^d) : F[X]).natDegree = d := by
    rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hc), natDegree_X_pow]
  rw [← he] at hm hd
  exact ⟨hm, hd⟩

lemma mkM_monic (d : ℕ) (c : Fin d → F) : (mkM d c).Monic ∧ (mkM d c).natDegree = d :=
  monic_of_sub d _ (mkM_sub d c)


lemma mul_mem_LT (p q : F[X]) (m n : ℕ) (hp : p ∈ degreeLT F (m+1)) (hq : q ∈ degreeLT F n) :
    p * q ∈ degreeLT F (m + n) := by
  by_cases hp0 : p = 0
  · simp [hp0]
  by_cases hq0 : q = 0
  · simp [hq0]
  rw [mem_degreeLT, degree_eq_natDegree hp0] at hp
  rw [mem_degreeLT, degree_eq_natDegree hq0] at hq
  rw [mem_degreeLT, degree_eq_natDegree (mul_ne_zero hp0 hq0), natDegree_mul hp0 hq0]
  have h1 : p.natDegree < m + 1 := by exact_mod_cast hp
  have h2 : q.natDegree < n := by exact_mod_cast hq
  exact_mod_cast (by omega : p.natDegree + q.natDegree < m + n)

lemma LT_mono {p : F[X]} {m n : ℕ} (hmn : m ≤ n) (hp : p ∈ degreeLT F m) : p ∈ degreeLT F n :=
  degreeLT_mono hmn hp

lemma X_pow_mul_LT (p : F[X]) (m n : ℕ) (hp : p ∈ degreeLT F m) : p * X^n ∈ degreeLT F (m + n) := by
  by_cases hp0 : p = 0
  · simp [hp0]
  rw [mem_degreeLT, degree_eq_natDegree hp0] at hp
  rw [mem_degreeLT, degree_eq_natDegree (mul_ne_zero hp0 (pow_ne_zero _ X_ne_zero)),
    natDegree_mul hp0 (pow_ne_zero _ X_ne_zero), natDegree_X_pow]
  have h1 : p.natDegree < m := by exact_mod_cast hp
  exact_mod_cast (by omega : p.natDegree + n < m + n)

lemma LT_of_X_pow_mul (p : F[X]) (m n : ℕ) (hp : p * X^n ∈ degreeLT F (m + n)) : p ∈ degreeLT F m := by
  by_cases hp0 : p = 0
  · simp [hp0]
  rw [mem_degreeLT, degree_eq_natDegree (mul_ne_zero hp0 (pow_ne_zero _ X_ne_zero)),
    natDegree_mul hp0 (pow_ne_zero _ X_ne_zero), natDegree_X_pow] at hp
  rw [mem_degreeLT, degree_eq_natDegree hp0]
  have h1 : p.natDegree + n < m + n := by exact_mod_cast hp
  exact_mod_cast (by omega : p.natDegree < m)

lemma LT_of_monic_mul (c E : F[X]) (d n : ℕ) (hc : c.Monic) (hd : c.natDegree = d)
    (h : c * E ∈ degreeLT F (d + n)) : E ∈ degreeLT F n := by
  by_cases hE : E = 0
  · simp [hE]
  rw [mem_degreeLT, degree_eq_natDegree (mul_ne_zero hc.ne_zero hE), hc.natDegree_mul' hE, hd] at h
  rw [mem_degreeLT, degree_eq_natDegree hE]
  have h1 : d + E.natDegree < d + n := by exact_mod_cast h
  exact_mod_cast (by omega : E.natDegree < n)

/-- K10-type condition forces the entry into degreeLT d -/
lemma entry_LT (P c' Q : F[X]) (d L : ℕ) (hc : -c' - X^d ∈ degreeLT F d) (hQ : Q ∈ degreeLT F L)
    (h : P * X^L + c' * Q ∈ degreeLT F d) : P ∈ degreeLT F d := by
  have hc1 : c' ∈ degreeLT F (d+1) := by
    have e : c' = -(-c' - X^d) - X^d := by ring
    rw [e]
    refine Submodule.sub_mem _ (Submodule.neg_mem _ (LT_mono (by omega) hc)) ?_
    rw [mem_degreeLT, degree_X_pow]; exact_mod_cast (by omega : d < d + 1)
  have h2 := mul_mem_LT c' Q d L hc1 hQ
  apply LT_of_X_pow_mul P d L
  have e : P * X^L = (P * X^L + c' * Q) - c' * Q := by ring
  rw [e]
  exact Submodule.sub_mem _ (LT_mono (by omega) h) h2

lemma K11_auto (H : F[X]) (hH : H ≠ 0) (M : Matrix (Fin 2) (Fin 2) F[X]) (Pv Ps : F[X])
    (i k j d : ℕ) (hL : i + k + j + H.natDegree = 2 * d)
    (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = H)
    (h00 : -M 1 0 - X^d ∈ degreeLT F d) (h01 : M 0 0 * X^j + M 1 0 * Ps ∈ degreeLT F d)
    (h10 : M 1 1 * X^(i+k) + M 1 0 * Pv ∈ degreeLT F d) :
    (M 0 1 * X^(i+k+j) + M 1 1 * Ps * X^(i+k) + M 1 0 * Pv * Ps + M 0 0 * Pv * X^j -
      C H.leadingCoeff * X^d) ∈ degreeLT F d := by
  obtain ⟨hcm, hcd⟩ := monic_of_sub d (-M 1 0) h00
  apply LT_of_monic_mul (-M 1 0) _ d d hcm hcd
  have key : (-M 1 0) * (M 0 1 * X^(i+k+j) + M 1 1 * Ps * X^(i+k) + M 1 0 * Pv * Ps +
      M 0 0 * Pv * X^j - C H.leadingCoeff * X^d) =
      (H - C H.leadingCoeff * X^H.natDegree) * X^(i+k+j)
        - C H.leadingCoeff * ((-M 1 0 - X^d) * X^d)
        - (M 0 0 * X^j + M 1 0 * Ps) * (M 1 1 * X^(i+k) + M 1 0 * Pv) := by
    have hx : (X : F[X])^H.natDegree * X^(i+k+j) = X^d * X^d := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    linear_combination (X^(i+k+j)) * hdet + C H.leadingCoeff * hx
  rw [key]
  have hHl : H - C H.leadingCoeff * X^H.natDegree ∈ degreeLT F H.natDegree := by
    rw [self_sub_C_mul_X_pow, mem_degreeLT]
    have := degree_eraseLead_lt hH
    rwa [degree_eq_natDegree hH] at this
  refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
  · have := X_pow_mul_LT _ _ (i+k+j) hHl
    exact LT_mono (by omega) this
  · have := X_pow_mul_LT _ _ d h00
    have h2 := Submodule.smul_mem (degreeLT F (d+d)) H.leadingCoeff this
    rw [Polynomial.smul_eq_C_mul] at h2
    exact LT_mono (by omega) h2
  · have := mul_mem_LT _ _ (d-1) d (LT_mono (by omega) h01) h10
    exact LT_mono (by omega) this

lemma herm_unique (g g' : Matrix (Fin 2) (Fin 2) F[X]) (a b h a' b' h' : F[X])
    (hg : g.det = 1) (hg' : g'.det = 1) (ha : a.Monic) (ha' : a'.Monic) (hh : h ≠ 0)
    (hb : b ∈ degreeLT F h.natDegree) (hb' : b' ∈ degreeLT F h'.natDegree)
    (hM : g.adjugate * !![a, b; 0, h] = g'.adjugate * !![a', b'; 0, h']) :
    g = g' ∧ a = a' ∧ b = b' := by
  set U := g' * g.adjugate with hU
  have hUB : U * !![a, b; 0, h] = !![a', b'; 0, h'] := by
    rw [hU, Matrix.mul_assoc, hM, ← Matrix.mul_assoc, Matrix.mul_adjugate, hg', one_smul,
      Matrix.one_mul]
  have hdetU : U.det = 1 := by
    rw [hU, Matrix.det_mul, Matrix.det_adjugate, hg, hg']; simp
  have e00 := congrFun (congrFun hUB 0) 0
  have e01 := congrFun (congrFun hUB 0) 1
  have e10 := congrFun (congrFun hUB 1) 0
  have e11 := congrFun (congrFun hUB 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.head_fin_const, mul_zero, add_zero] at e00 e01 e10 e11
  have hu10 : U 1 0 = 0 := by
    rcases mul_eq_zero.mp e10 with h1 | h1
    · exact h1
    · exact absurd h1 ha.ne_zero
  rw [Matrix.det_fin_two, hu10, mul_zero, sub_zero] at hdetU
  have hunit : IsUnit (U 0 0) := IsUnit.of_mul_eq_one _ hdetU
  obtain ⟨x, -, hx⟩ := Polynomial.isUnit_iff.mp hunit
  have hx1 : x = 1 := by
    have := congrArg Polynomial.leadingCoeff e00
    rw [← hx, leadingCoeff_mul, leadingCoeff_C, ha.leadingCoeff, ha'.leadingCoeff, mul_one] at this
    exact this
  have hu00 : U 0 0 = 1 := by rw [← hx, hx1, C_1]
  have hu11 : U 1 1 = 1 := by rw [hu00, one_mul] at hdetU; exact hdetU
  rw [hu00, one_mul] at e00
  rw [hu10, hu11, zero_mul, zero_add, one_mul] at e11
  rw [hu00, one_mul] at e01
  have hu01 : U 0 1 = 0 := by
    by_contra hne
    have hmem : U 0 1 * h ∈ degreeLT F h.natDegree := by
      have e : U 0 1 * h = b' - b := by linear_combination e01
      rw [e]; rw [← e11] at hb'; exact Submodule.sub_mem _ hb' hb
    rw [mem_degreeLT, degree_eq_natDegree (mul_ne_zero hne hh), natDegree_mul hne hh] at hmem
    have h3 : (U 0 1).natDegree + h.natDegree < h.natDegree := by exact_mod_cast hmem
    omega
  rw [hu01, zero_mul, add_zero] at e01
  have hU1 : U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hu00, hu01, hu10, hu11]
  refine ⟨?_, e00, e01⟩
  have h1 : g' * g.adjugate * g = g := by rw [← hU, hU1, Matrix.one_mul]
  rw [Matrix.mul_assoc, Matrix.adjugate_mul, hg, one_smul, Matrix.mul_one] at h1
  exact h1.symm

lemma herm_exists (Q H c aT e' : F[X]) (hH : H ≠ 0) (hc : c ≠ 0) (hQc : Q ∣ c)
    (hcop : IsCoprime Q H) (hdiv : c ∣ aT * e' - H) :
    ∃ (g : Matrix (Fin 2) (Fin 2) F[X]) (a b : F[X]), a.Monic ∧ a ∣ H ∧
      b ∈ degreeLT F (H / a).natDegree ∧ g.det = 1 ∧ Q ∣ g 1 0 ∧
      (g.adjugate * !![a, b; 0, H / a]) 0 0 = e' ∧ (g.adjugate * !![a, b; 0, H / a]) 1 0 = -c ∧
      (g.adjugate * !![a, b; 0, H / a]) 1 1 = aT := by
  classical
  set a := gcd e' c with ha_def
  have ha0 : a ≠ 0 := by
    intro h0; rw [ha_def, gcd_eq_zero_iff] at h0; exact hc h0.2
  have ham : a.Monic := by
    rw [ha_def, ← normalize_gcd]; exact Polynomial.monic_normalize (by rwa [← ha_def])
  obtain ⟨δ, hδ⟩ : a ∣ e' := gcd_dvd_left e' c
  obtain ⟨γ, hγ⟩ : a ∣ c := gcd_dvd_right e' c
  obtain ⟨x, y, hxy⟩ := exists_gcd_eq_mul_add_mul e' c
  have hcop1 : x * δ + y * γ = 1 := by
    have h1 : a * (x * δ + y * γ - 1) = 0 := by
      rw [← ha_def] at hxy
      linear_combination (-1 : F[X]) * hxy - x * hδ - y * hγ
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h ha0
    · linear_combination h
  obtain ⟨m, hm⟩ := hdiv
  set h' := aT * δ - γ * m with hh'
  have hH' : H = a * h' := by
    rw [hh']; linear_combination (-1 : F[X]) * hm + aT * hδ - m * hγ
  have hdivH : H / a = h' := by rw [hH', mul_div_cancel_left₀ _ ha0]
  have hh0 : h' ≠ 0 := by rintro h0; rw [h0, mul_zero] at hH'; exact hH hH'
  set b0 := -aT * y - x * m with hb0
  have hγb0 : γ * b0 = x * h' - aT := by
    rw [hb0, hh']; linear_combination (-aT) * hcop1
  set q := b0 / h' with hq
  set b := b0 % h' with hb
  have hdm : h' * q + b = b0 := EuclideanDomain.div_add_mod b0 h'
  refine ⟨!![x - γ * q, -y - q * δ; γ, δ], a, b, ham, ⟨h', hH'⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdivH, mem_degreeLT, ← degree_eq_natDegree hh0]
    exact EuclideanDomain.mod_lt b0 hh0
  · rw [Matrix.det_fin_two_of]; linear_combination hcop1
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
    have hQa : IsCoprime Q a := hcop.of_isCoprime_of_dvd_right ⟨h', hH'⟩
    rw [hγ] at hQc
    exact hQa.dvd_of_dvd_mul_left hQc
  · rw [hdivH]; simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hδ]; ring
  · rw [hdivH]; simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hγ]; ring
  · rw [hdivH]; simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-1 : F[X]) * hγb0 - γ * hdm

lemma PP_mem' (k : ℕ) (s : F) (v : Fin k → F) : PP k s v ∈ degreeLT F k := by
  unfold PP
  refine Submodule.sum_mem _ (fun i _ => ?_)
  rw [mem_degreeLT]
  refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
  have := i.2
  exact_mod_cast (by omega : k - 1 - (i:ℕ) < k)

lemma Pv_mem (i k : ℕ) (v : Fin i → F) (w : Fin k → F) :
    PP i 1 v * X^k + PP k 1 w ∈ degreeLT F (i+k) :=
  Submodule.add_mem _ (X_pow_mul_LT _ _ _ (PP_mem' i 1 v)) (LT_mono (by omega) (PP_mem' k 1 w))

lemma toV_mkM (d : ℕ) (c : Fin d → F) : toV d (mkM d c) = c := by
  funext m
  have : (m : ℕ) ≠ d := by have := m.2; omega
  simp [toV, mkM, coeff_mkV, coeff_X_pow, this]

lemma monic_sub_LT (a : F[X]) (ha : a.Monic) : a - X^a.natDegree ∈ degreeLT F a.natDegree := by
  have h := self_sub_C_mul_X_pow a
  rw [ha.leadingCoeff, C_1, one_mul] at h
  rw [h, mem_degreeLT]
  have := degree_eraseLead_lt ha.ne_zero
  rwa [degree_eq_natDegree ha.ne_zero] at this

abbrev RH (H : F[X]) := {e : Σ r : Fin (H.natDegree+1), (Fin (r:ℕ) → F) ×
        (Fin (H.natDegree-(r:ℕ)) → F) // mkM _ e.2.1 ∣ H}

lemma e_props (H : F[X]) (hH : H ≠ 0) (e : RH H) :
    (mkM _ e.val.2.1).Monic ∧ mkM _ e.val.2.1 * (H / mkM _ e.val.2.1) = H ∧
    H / mkM _ e.val.2.1 ≠ 0 ∧
    mkV _ e.val.2.2 ∈ degreeLT F (H / mkM _ e.val.2.1).natDegree := by
  obtain ⟨hm, hd⟩ := mkM_monic _ e.val.2.1
  have hmul : mkM _ e.val.2.1 * (H / mkM _ e.val.2.1) = H :=
    EuclideanDomain.mul_div_cancel' hm.ne_zero e.2
  have hne : H / mkM _ e.val.2.1 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; exact hH hmul.symm
  refine ⟨hm, hmul, hne, ?_⟩
  have hdeg := natDegree_mul hm.ne_zero hne
  rw [hmul, hd] at hdeg
  have : (H / mkM _ e.val.2.1).natDegree = H.natDegree - (e.val.1 : ℕ) := by omega
  rw [this]
  exact mkV_mem _ _

lemma e_ext (H : F[X]) (e e' : RH H) (h1 : mkM _ e.val.2.1 = mkM _ e'.val.2.1)
    (h2 : mkV _ e.val.2.2 = mkV _ e'.val.2.2) : e = e' := by
  obtain ⟨⟨r, ac, bc⟩, he⟩ := e
  obtain ⟨⟨r', ac', bc'⟩, he'⟩ := e'
  simp only at h1 h2
  have hr : r = r' := by
    apply Fin.ext
    have := congrArg natDegree h1
    rwa [(mkM_monic _ _).2, (mkM_monic _ _).2] at this
  subst hr
  have hac : ac = ac' := by rw [← toV_mkM _ ac, h1, toV_mkM]
  have hbc : bc = bc' := by rw [← toV_mkV _ bc, h2, toV_mkV]
  subst hac hbc
  rfl

noncomputable def Mof (H : F[X]) (e : RH H) (g : Matrix (Fin 2) (Fin 2) F[X]) :
    Matrix (Fin 2) (Fin 2) F[X] :=
  g.adjugate * !![mkM _ e.val.2.1, mkV _ e.val.2.2; 0, H / mkM _ e.val.2.1]

def Sp (Q H : F[X]) (i j k d : ℕ) (v : Fin i → F) (s : Fin j → F) (p : (Fin k → F) × RH H) :
    Type :=
  {g : Matrix (Fin 2) (Fin 2) F[X] // g.det = 1 ∧ Q ∣ g 1 0 ∧
    Kc H.leadingCoeff (Mof H p.2 g) (PP i 1 v * X^k + PP k 1 p.1) (PP j 1 s) i k j d}

def TP (Q H : F[X]) (d i j : ℕ) (v : Fin i → F) (s : Fin j → F)
    (x : (Fin d → F) × (Fin d → F) × (Fin d → F)) : Prop :=
  Q ∣ mkM d x.1 ∧ mkM d x.1 ∣ mkV d x.2.1 * mkV d x.2.2 - H ∧
    dig i (mkM d x.1) (mkV d x.2.1) = v ∧ dig j (mkM d x.1) (mkV d x.2.2) = s

lemma det_Mof (H : F[X]) (hH : H ≠ 0) (e : RH H) (g : Matrix (Fin 2) (Fin 2) F[X])
    (hg : g.det = 1) : Mof H e g 0 0 * Mof H e g 1 1 - Mof H e g 0 1 * Mof H e g 1 0 = H := by
  have h := (e_props H hH e).2.1
  rw [← Matrix.det_fin_two, Mof, Matrix.det_mul, Matrix.det_adjugate, hg, Matrix.det_fin_two_of]
  simp [h]

lemma Mof10 (H : F[X]) (e : RH H) (g : Matrix (Fin 2) (Fin 2) F[X]) :
    Mof H e g 1 0 = -(g 1 0 * mkM _ e.val.2.1) := by
  simp [Mof, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

lemma digs_K01 (c e' Ps : F[X]) (j d : ℕ) (s : Fin j → F) (hc : c.Monic) (hcd : c.natDegree = d)
    (he : e' ∈ degreeLT F d) :
    e' * X^j + (-c) * PP j 1 s ∈ degreeLT F d ↔
      (∀ m : Fin j, ((X^(m:ℕ) * e') %ₘ c).coeff (c.natDegree - 1) = s m) := by
  have h := digit_match c e' hc (by rw [hcd]; exact he) j 0 s (fun m => m.elim0)
  have e1 : e' * X^(j+0) - c * (PP j 1 s * X^0 + PP 0 1 (fun m : Fin 0 => m.elim0)) =
      e' * X^j + (-c) * PP j 1 s := by simp [PP]; ring
  rw [e1, hcd] at h
  rw [h, hcd]
  simp

lemma digs_K10 (c aT : F[X]) (i k d : ℕ) (v : Fin i → F) (w : Fin k → F) (hc : c.Monic)
    (hcd : c.natDegree = d) (ha : aT ∈ degreeLT F d) :
    aT * X^(i+k) + (-c) * (PP i 1 v * X^k + PP k 1 w) ∈ degreeLT F d ↔
      (∀ m : Fin i, ((X^(m:ℕ) * aT) %ₘ c).coeff (c.natDegree - 1) = v m) ∧
      (∀ m : Fin k, ((X^(i + (m:ℕ)) * aT) %ₘ c).coeff (c.natDegree - 1) = w m) := by
  have h := digit_match c aT hc (by rw [hcd]; exact ha) i k v w
  have e1 : aT * X^(i+k) - c * (PP i 1 v * X^k + PP k 1 w) =
      aT * X^(i+k) + (-c) * (PP i 1 v * X^k + PP k 1 w) := by ring
  rw [e1, hcd] at h
  rw [h, hcd]

lemma fwd (Q H : F[X]) (i j k d : ℕ) (v : Fin i → F) (s : Fin j → F)
    (p : (Fin k → F) × RH H) (g : Sp Q H i j k d v s p) :
    (-(Mof H p.2 g.val) 1 0 - X^d ∈ degreeLT F d) ∧ Mof H p.2 g.val 1 1 ∈ degreeLT F d ∧
    Mof H p.2 g.val 0 0 ∈ degreeLT F d ∧
    (∀ m : Fin i, ((X^(m:ℕ) * Mof H p.2 g.val 1 1) %ₘ (-(Mof H p.2 g.val) 1 0)).coeff
        ((-(Mof H p.2 g.val) 1 0).natDegree - 1) = v m) ∧
    (∀ m : Fin k, ((X^(i + (m:ℕ)) * Mof H p.2 g.val 1 1) %ₘ (-(Mof H p.2 g.val) 1 0)).coeff
        ((-(Mof H p.2 g.val) 1 0).natDegree - 1) = p.1 m) ∧
    (∀ m : Fin j, ((X^(m:ℕ) * Mof H p.2 g.val 0 0) %ₘ (-(Mof H p.2 g.val) 1 0)).coeff
        ((-(Mof H p.2 g.val) 1 0).natDegree - 1) = s m) := by
  obtain ⟨_, _, h00, h01, h10, _⟩ := g.2
  obtain ⟨hcm, hcd⟩ := monic_of_sub d _ h00
  have hM11 := entry_LT _ _ _ d (i+k) h00 (Pv_mem i k v p.1) h10
  have hM00 := entry_LT _ _ _ d j h00 (PP_mem' j 1 s) h01
  have hd10 := (digs_K10 (-(Mof H p.2 g.val) 1 0) (Mof H p.2 g.val 1 1) i k d v p.1 hcm hcd
    hM11).mp (by simpa using h10)
  have hd01 := (digs_K01 (-(Mof H p.2 g.val) 1 0) (Mof H p.2 g.val 0 0) 0 j d s hcm hcd
    hM00).mp (by simpa using h01)
  exact ⟨h00, hM11, hM00, hd10.1, hd10.2, hd01⟩

noncomputable def Phi (Q H : F[X]) (i j k d : ℕ) (v : Fin i → F) (s : Fin j → F)
    (x : Σ p : (Fin k → F) × RH H, Sp Q H i j k d v s p) :
    (Fin d → F) × (Fin d → F) × (Fin d → F) :=
  (toV d (-(Mof H x.1.2 x.2.val) 1 0), toV d (Mof H x.1.2 x.2.val 1 1),
    toV d (Mof H x.1.2 x.2.val 0 0))

lemma Phi_TP (Q H : F[X]) (hH : H ≠ 0) (i j k d : ℕ) (v : Fin i → F) (s : Fin j → F)
    (x : Σ p : (Fin k → F) × RH H, Sp Q H i j k d v s p) :
    TP Q H d i j v s (Phi Q H i j k d v s x) := by
  obtain ⟨h00, hM11, hM00, hv, _, hs⟩ := fwd Q H i j k d v s x.1 x.2
  have hdet := det_Mof H hH x.1.2 x.2.val x.2.2.1
  have h10 := Mof10 H x.1.2 x.2.val
  simp only [TP, Phi]
  rw [mkM_toV d _ h00, mkV_toV d _ hM11, mkV_toV d _ hM00]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h10, neg_neg]; exact dvd_mul_of_dvd_left x.2.2.2.1 _
  · exact ⟨-(Mof H x.1.2 x.2.val 0 1), by linear_combination hdet⟩
  · funext m; exact hv m
  · funext m; exact hs m

lemma Phi_inj (Q H : F[X]) (hH : H ≠ 0) (i j k d : ℕ) (v : Fin i → F) (s : Fin j → F) :
    Function.Injective (Phi Q H i j k d v s) := by
  rintro ⟨⟨w, e⟩, g, hg⟩ ⟨⟨w', e'⟩, g', hg'⟩ hxy
  have fx := fwd Q H i j k d v s (w, e) ⟨g, hg⟩
  have fy := fwd Q H i j k d v s (w', e') ⟨g', hg'⟩
  simp only [Phi, Prod.mk.injEq] at hxy fx fy
  obtain ⟨h1, h2, h3⟩ := hxy
  have ec : -(Mof H e g) 1 0 = -(Mof H e' g') 1 0 := by
    rw [← mkM_toV d _ fx.1, ← mkM_toV d _ fy.1, h1]
  have e11 : Mof H e g 1 1 = Mof H e' g' 1 1 := by
    rw [← mkV_toV d _ fx.2.1, ← mkV_toV d _ fy.2.1, h2]
  have e00 : Mof H e g 0 0 = Mof H e' g' 0 0 := by
    rw [← mkV_toV d _ fx.2.2.1, ← mkV_toV d _ fy.2.2.1, h3]
  have e10 : Mof H e g 1 0 = Mof H e' g' 1 0 := by linear_combination -ec
  have hne : Mof H e g 1 0 ≠ 0 := by
    intro h0
    have := (monic_of_sub d _ fx.1).1
    rw [h0, neg_zero] at this
    exact this.ne_zero rfl
  have hdx := det_Mof H hH e g hg.1
  have hdy := det_Mof H hH e' g' hg'.1
  have e01 : Mof H e g 0 1 = Mof H e' g' 0 1 := by
    have h4 : (Mof H e g 0 1 - Mof H e' g' 0 1) * Mof H e g 1 0 = 0 := by
      rw [e11, e00] at hdx; rw [← e10] at hdy; linear_combination hdy - hdx
    rcases mul_eq_zero.mp h4 with h | h
    · linear_combination h
    · exact absurd h hne
  have hM : Mof H e g = Mof H e' g' := by
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b
    · exact e00
    · exact e01
    · exact e10
    · exact e11
  have pe := e_props H hH e
  have pe' := e_props H hH e'
  obtain ⟨hgg, haa, hbb⟩ := herm_unique g g' _ _ _ _ _ _ hg.1 hg'.1 pe.1 pe'.1 pe.2.2.1
    pe.2.2.2 pe'.2.2.2 hM
  have hee := e_ext H e e' haa hbb
  subst hee hgg
  have hww : w = w' := by
    funext m
    rw [← fx.2.2.2.2.1 m, ← fy.2.2.2.2.1 m]
  subst hww
  rfl

lemma Phi_surj (Q H : F[X]) (hH : H ≠ 0) (hcop : IsCoprime Q H) (i j k d : ℕ)
    (hL : i + k + j + H.natDegree = 2 * d) (v : Fin i → F) (s : Fin j → F)
    (y : (Fin d → F) × (Fin d → F) × (Fin d → F)) (hy : TP Q H d i j v s y) :
    ∃ x, Phi Q H i j k d v s x = y := by
  obtain ⟨cc, aTc, ec⟩ := y
  obtain ⟨hQc, hdiv, hdv, hds⟩ := hy
  simp only at hQc hdiv hdv hds
  obtain ⟨hcm, hcd⟩ := mkM_monic d cc
  obtain ⟨g, a, b, ham, haH, hb, hg, hQg, m00, m10, m11⟩ :=
    herm_exists Q H (mkM d cc) (mkV d aTc) (mkV d ec) hH hcm.ne_zero hQc hcop hdiv
  have hr : a.natDegree < H.natDegree + 1 :=
    Nat.lt_succ_of_le (natDegree_le_of_dvd haH hH)
  have hma : mkM a.natDegree (toV a.natDegree a) = a := mkM_toV _ a (monic_sub_LT a ham)
  let e : RH H := ⟨⟨⟨a.natDegree, hr⟩, (toV a.natDegree a, toV (H.natDegree - a.natDegree) b)⟩,
    by simp only; rw [hma]; exact haH⟩
  have hea : mkM _ e.val.2.1 = a := hma
  have hdegh : (H / a).natDegree = H.natDegree - a.natDegree := by
    have hmul : a * (H / a) = H := EuclideanDomain.mul_div_cancel' ham.ne_zero haH
    have hne : H / a ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; exact hH hmul.symm
    have := natDegree_mul ham.ne_zero hne
    rw [hmul] at this; omega
  have heb : mkV _ e.val.2.2 = b := mkV_toV _ b (by rw [← hdegh]; exact hb)
  have hMof : Mof H e g = g.adjugate * !![a, b; 0, H / a] := by
    simp only [Mof]; rw [hea, heb]
  let w : Fin k → F := fun m => ((X^(i + (m:ℕ)) * mkV d aTc) %ₘ mkM d cc).coeff
    ((mkM d cc).natDegree - 1)
  have K00 : -(Mof H e g) 1 0 - X^d ∈ degreeLT F d := by
    rw [hMof, m10, neg_neg]; exact mkM_sub d cc
  have K01 : Mof H e g 0 0 * X^j + Mof H e g 1 0 * PP j 1 s ∈ degreeLT F d := by
    rw [hMof, m10, m00]
    have := (digs_K01 (mkM d cc) (mkV d ec) 0 j d s hcm hcd (mkV_mem d ec)).mpr
      (fun m => congrFun hds m)
    simpa using this
  have K10 : Mof H e g 1 1 * X^(i+k) + Mof H e g 1 0 * (PP i 1 v * X^k + PP k 1 w)
      ∈ degreeLT F d := by
    rw [hMof, m10, m11]
    have := (digs_K10 (mkM d cc) (mkV d aTc) i k d v w hcm hcd (mkV_mem d aTc)).mpr
      ⟨fun m => congrFun hdv m, fun m => rfl⟩
    simpa using this
  have K11 := K11_auto H hH (Mof H e g) _ _ i k j d hL (det_Mof H hH e g hg) K00 K01 K10
  refine ⟨⟨(w, e), ⟨g, hg, hQg, K00, K01, K10, K11⟩⟩, ?_⟩
  simp only [Phi]
  rw [hMof, m10, m11, m00, neg_neg, toV_mkM, toV_mkV, toV_mkV]

open Classical in
theorem count_poly [Fintype F] (Q H : F[X]) (hH : H ≠ 0) (hcop : IsCoprime Q H)
    (i j k d : ℕ) (hL : i + k + j + H.natDegree = 2 * d) (v : Fin i → F) (s : Fin j → F) :
    (∑ w : Fin k → F, ∑ e : RH H, Nat.card (Sp Q H i j k d v s (w, e))) = Tc Q H d i j v s := by
  let Φ : (Σ p : (Fin k → F) × RH H, Sp Q H i j k d v s p) → {y // TP Q H d i j v s y} :=
    fun x => ⟨Phi Q H i j k d v s x, Phi_TP Q H hH i j k d v s x⟩
  have hbij : Function.Bijective Φ := by
    constructor
    · intro x y hxy
      exact Phi_inj Q H hH i j k d v s (congrArg Subtype.val hxy)
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := Phi_surj Q H hH hcop i j k d hL v s y hy
      exact ⟨x, Subtype.ext hx⟩
  have hfin : Finite (Σ p : (Fin k → F) × RH H, Sp Q H i j k d v s p) :=
    Finite.of_injective Φ hbij.1
  have hfin' : ∀ p, Finite (Sp Q H i j k d v s p) := fun p =>
    Finite.of_injective (Sigma.mk p) sigma_mk_injective
  rw [← Fintype.sum_prod_type' (fun w e => Nat.card (Sp Q H i j k d v s (w, e))),
    ← Nat.card_sigma, Nat.card_congr (Equiv.ofBijective Φ hbij), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  unfold Tc
  congr 1
  ext x
  rw [Finset.filter_congr_decidable, Finset.mem_filter, Finset.mem_filter]
  rfl

open Classical in
theorem cross_count [Fintype F] (Q H : F[X]) (hQ : Q.Monic) (hH : H ≠ 0) (hcop : IsCoprime Q H)
    (i j k d : ℕ) (hL : i + k + j + H.natDegree = 2 * d) (v : Fin i → F) (s : Fin j → F) :
    (∑ w : Fin k → F, ∑ e : {e : Σ r : Fin (H.natDegree+1), (Fin (r:ℕ) → F) ×
        (Fin (H.natDegree-(r:ℕ)) → F) // mkM _ e.2.1 ∣ H},
      Nat.card (Sg Q (!![algebraMap F[X] (RatFunc F) (mkM _ e.val.2.1),
          algebraMap F[X] (RatFunc F) (mkV _ e.val.2.2);
          0, algebraMap F[X] (RatFunc F) (H / mkM _ e.val.2.1)] * (test i 1 v * WW k H.leadingCoeff w))
        ((algebraMap F[X] (RatFunc F) H * (algebraMap F[X] (RatFunc F) X)^j * tt^d) •
          test j (-1) s))) = Tc Q H d i j v s := by
  have hc0 : H.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hH
  rw [← count_poly Q H hH hcop i j k d hL v s]
  refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun e _ => ?_))
  obtain ⟨hm, hmul, hne, hb⟩ := e_props H hH e
  have hZ : (algebraMap F[X] (RatFunc F) H * (algebraMap F[X] (RatFunc F) X)^j * tt^d) =
      (algebraMap F[X] (RatFunc F) (mkM _ e.val.2.1 * (H / mkM _ e.val.2.1)) *
        (algebraMap F[X] (RatFunc F) X)^j * tt^d) := by rw [hmul]
  rw [hZ]
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun g => ?_)
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  exact kappa_cond H.leadingCoeff hc0 (mkM _ e.val.2.1) (mkV _ e.val.2.2) (H / mkM _ e.val.2.1)
    hm.ne_zero hne i j k d v w s g

end EE

section EDfinal
variable {F : Type} [Field F]

abbrev Rt (H : F[X]) : Type :=
  {e : Σ r : Fin (H.natDegree+1), (Fin (r:ℕ) → F) × (Fin (H.natDegree-(r:ℕ)) → F) // mkM _ e.2.1 ∣ H}

noncomputable def Bt (H : F[X]) (e : Rt H) : Matrix (Fin 2) (Fin 2) (RatFunc F) :=
  !![algebraMap F[X] (RatFunc F) (mkM _ e.val.2.1), algebraMap F[X] (RatFunc F) (mkV _ e.val.2.2);
     0, algebraMap F[X] (RatFunc F) (H / mkM _ e.val.2.1)]

lemma ef_mkM_monic (n : ℕ) (c : Fin n → F) : (mkM n c).Monic := by
  unfold mkM mkV
  exact Polynomial.monic_X_pow_add (degree_sum_fin_lt _)

lemma ef_rat_ne (p : F[X]) (hp : p ≠ 0) : algebraMap F[X] (RatFunc F) p ≠ 0 := by
  intro h0; apply hp; apply IsFractionRing.injective F[X] (RatFunc F); simpa using h0

lemma ef_tt_ne : (tt (F := F)) ≠ 0 := by
  unfold tt; exact inv_ne_zero (ef_rat_ne X X_ne_zero)

lemma ef_det_test (k : ℕ) (s : F) (v : Fin k → F) : (test k s v).det = tt^k := by
  unfold test; rw [Matrix.det_fin_two_of]; ring

lemma ef_det_WW (k : ℕ) (c : F) (v : Fin k → F) :
    (WW k c v).det = algebraMap F[X] (RatFunc F) (C c) * tt^k := by
  unfold WW; rw [Matrix.det_mul, Matrix.det_fin_two_of, Matrix.det_fin_two_of]; ring

lemma ef_det_Bt (H : F[X]) (hH : H ≠ 0) (e : Rt H) : (Bt H e).det ≠ 0 := by
  unfold Bt
  rw [Matrix.det_fin_two_of]
  have ha : mkM _ e.val.2.1 ≠ 0 := (ef_mkM_monic _ _).ne_zero
  have hq : H / mkM _ e.val.2.1 ≠ 0 := by
    intro h0
    have := EuclideanDomain.mul_div_cancel' ha e.property
    rw [h0, mul_zero] at this
    exact hH this.symm
  simp only [mul_zero, sub_zero]
  exact mul_ne_zero (ef_rat_ne _ ha) (ef_rat_ne _ hq)

open Classical in
theorem final_cgu [Fintype F] (r d i j : ℕ) (Qc : Fin r → F) (H : F[X]) (hH : H ≠ 0)
    (hcop : IsCoprime (mkM r Qc) H) (hL : i + j + H.natDegree ≤ 2*d)
    (f : (Fin j → F) → ℂ) (y : (Fin i → F) → ℂ)
    (hy : ∀ v, y v = ∑ s, (Tc (mkM r Qc) H d i j v s : ℂ) * f s)
    (u : (Fin i → F) → ℂ) (hu : ∀ v, u v = y v - (∑ v, y v) / (((Fintype.card F : ℝ) : ℂ))^i) :
    (∑ v, ‖u v‖^2)^2 ≤
      |(∑ a : ((Fin i → F) × (Fin (2*d-i-j-H.natDegree) → F)) × Rt H,
          ∑ b : ((Fin i → F) × (Fin (2*d-i-j-H.natDegree) → F)) × Rt H,
          (Nat.card (Sg (mkM r Qc)
            (Bt H a.2 * (test i 1 a.1.1 * WW (2*d-i-j-H.natDegree) H.leadingCoeff a.1.2))
            (Bt H b.2 * (test i 1 b.1.1 * WW (2*d-i-j-H.natDegree) H.leadingCoeff b.1.2))) : ℂ) *
            starRingEnd ℂ (u a.1.1) * u b.1.1).re| *
      |(∑ a : Fin j → F, ∑ b : Fin j → F,
          (Nat.card (Sg (mkM r Qc) (test j (-1) a) (test j (-1) b)) : ℂ) *
            starRingEnd ℂ (f a) * f b).re| := by
  set k := 2*d-i-j-H.natDegree with hk
  have hQm := ef_mkM_monic r Qc
  have hc0 : H.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hH
  set μ : RatFunc F := algebraMap F[X] (RatFunc F) H * (algebraMap F[X] (RatFunc F) X)^j * tt^d
    with hμdef
  have hμ : μ ≠ 0 := by
    rw [hμdef]
    exact mul_ne_zero (mul_ne_zero (ef_rat_ne H hH) (pow_ne_zero _ (ef_rat_ne X X_ne_zero)))
      (pow_ne_zero _ ef_tt_ne)
  have hcard : (((Fintype.card F : ℝ) : ℂ))^i = (Fintype.card (Fin i → F) : ℂ) := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; ring
  have hu' : u = fun v => y v - (∑ v, y v) / (Fintype.card (Fin i → F) : ℂ) := by
    funext v; rw [hu v, hcard]
  subst hu'
  have hn : ∀ v s, (∑ p ∈ (Finset.univ : Finset (((Fin i → F) × (Fin k → F)) × Rt H)).filter
      (fun p => p.1.1 = v),
      Nat.card (Sg (mkM r Qc) (Bt H p.2 * (test i 1 p.1.1 * WW k H.leadingCoeff p.1.2))
        (μ • test j (-1) s))) = Tc (mkM r Qc) H d i j v s := by
    intro v s
    rw [← cross_count (mkM r Qc) H hQm hH hcop i j k d (by omega) v s]
    rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single v]
    · simp only [if_true]
      rfl
    · intro b _ hb
      simp [hb]
    · intro h; exact absurd (Finset.mem_univ v) h
  have hdetA : ∀ p : ((Fin i → F) × (Fin k → F)) × Rt H,
      (Bt H p.2 * (test i 1 p.1.1 * WW k H.leadingCoeff p.1.2)).det ≠ 0 := by
    intro p
    rw [Matrix.det_mul, Matrix.det_mul, ef_det_test, ef_det_WW]
    refine mul_ne_zero (ef_det_Bt H hH p.2) (mul_ne_zero (pow_ne_zero _ ef_tt_ne)
      (mul_ne_zero (ef_rat_ne _ (C_ne_zero.mpr hc0)) (pow_ne_zero _ ef_tt_ne)))
  have hdetB : ∀ s : Fin j → F, (μ • test j (-1) s).det ≠ 0 := by
    intro s
    rw [Matrix.det_smul, ef_det_test]
    exact mul_ne_zero (pow_ne_zero _ hμ) (pow_ne_zero _ ef_tt_ne)
  have hps := psd_cs (mkM r Qc)
    (fun p : ((Fin i → F) × (Fin k → F)) × Rt H => Bt H p.2 * (test i 1 p.1.1 * WW k H.leadingCoeff p.1.2))
    (fun s : Fin j → F => μ • test j (-1) s) hdetA hdetB
    (fun p => (fun v => y v - (∑ v, y v) / (Fintype.card (Fin i → F) : ℂ)) p.1.1) f
  simp only [sg_smul _ _ _ μ hμ] at hps
  exact assemble (fun p : ((Fin i → F) × (Fin k → F)) × Rt H => p.1.1)
    (fun p s => Nat.card (Sg (mkM r Qc) (Bt H p.2 * (test i 1 p.1.1 * WW k H.leadingCoeff p.1.2))
        (μ • test j (-1) s))) f y (Tc (mkM r Qc) H d i j) (fun v s => by convert hn v s) hy _ _ hps

end EDfinal

end CGU

theorem Conjectures.TwinPrimes.OddtwinCuspGeometricUnfolding : (
by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let rat := algebraMap (Polynomial F) (RatFunc F)
      let t := (rat Polynomial.X)⁻¹
      let Mat := Matrix (Fin 2) (Fin 2) (RatFunc F)
      let N := fun (Q : Polynomial F) (A B : Mat) =>
        Nat.card {g : Matrix (Fin 2) (Fin 2) (Polynomial F) //
          g.det = 1 ∧ Q ∣ g 1 0 ∧
          ∀ i j : Fin 2, let x := (A⁻¹ * (g.map rat) * B - 1) i j
                         x = 0 ∨ RatFunc.intDegree x < 0}
      let G := fun (I : Type) [Fintype I] (Q : Polynomial F) (A : I → Mat) (z : I → ℂ) =>
        |(∑ a : I, ∑ b : I, (N Q (A a) (A b) : ℂ) * starRingEnd ℂ (z a) * z b).re|
      let x := fun (k : ℕ) (v : Fin k → F) => ∑ i : Fin k, rat (Polynomial.C (v i)) * t^((i:ℕ)+1)
      let test := fun (k : ℕ) (s : F) (v : Fin k → F) =>
        !![t^k, rat (Polynomial.C s) * x k v; 0, 1]
      let W := fun (k : ℕ) (c : F) (v : Fin k → F) =>
        !![1, x k v; 0, 1] * !![0, -rat (Polynomial.C c) * t^k; 1, 0]
      let R := fun H : Polynomial F =>
        {e : Σ r : Fin (H.natDegree+1), (Fin (r:ℕ) → F) × (Fin (H.natDegree-(r:ℕ)) → F) //
          mkM _ e.2.1 ∣ H}
      let B := fun (H : Polynomial F) (e : R H) =>
        let a := mkM _ e.val.2.1
        !![rat a, rat (mkV _ e.val.2.2); 0, rat (H / a)]
      let dig := fun (k : ℕ) (c a : Polynomial F) (t : Fin k) =>
        ((Polynomial.X ^ (t : ℕ) * a) %ₘ c).coeff (c.natDegree-1)
      let T := fun (Q H : Polynomial F) (d i j : ℕ) (f : (Fin j → F) → ℂ) (v : Fin i → F) =>
        ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Q ∣ mkM d c),
          ∑ a : Fin d → F, ∑ e : Fin d → F,
            if mkM d c ∣ mkV d a * mkV d e - H ∧ dig i (mkM d c) (mkV d a) = v
            then f (dig j (mkM d c) (mkV d e)) else 0
      ∀ (r d i j : ℕ) (Q : Fin r → F) (H : Polynomial F),
        H ≠ 0 → IsCoprime (mkM r Q) H → r ≤ d → 1 ≤ i → i + j + H.natDegree ≤ 2*d →
        ∀ f : (Fin j → F) → ℂ,
          let y := T (mkM r Q) H d i j f
          let mean := (∑ v, y v) / (q : ℂ)^i
          let u := fun v => y v - mean
          let k := 2*d-i-j-H.natDegree
          let I := (Fin i → F) × (Fin k → F)
          let A := fun p : I => test i 1 p.1 * W k H.leadingCoeff p.2
          (∑ v, ‖u v‖^2)^2 ≤
            G (I × R H) (mkM r Q) (fun p => B H p.2 * A p.1) (fun p => u p.1.1) *
            G _ (mkM r Q) (test j (-1)) f) := by
  intro F _ _ _ q mkV mkM rat t Mat N G x test W R B dig T r d i j Q H hH hcop _ _ hL f y mean u k I A
  exact CGU.final_cgu r d i j Q H hH hcop hL f y (fun v => CGU.T_split (CGU.mkM r Q) H d i j f v) u
    (fun v => rfl)
