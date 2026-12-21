import Mathlib

open Polynomial Finset

private lemma mkV_degree_lt {F : Type} [Field F] (d : ℕ) (c : Fin d → F) :
    (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).degree < (d : WithBot ℕ) := by
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i _ => ?_
  exact (Polynomial.degree_C_mul_X_pow_le (i : ℕ) (c i)).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)

private lemma mkM_natDegree {F : Type} [Field F] (d : ℕ) (c : Fin d → F) :
    (Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).natDegree = d := by
  have hlt : (∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).degree <
      (Polynomial.X ^ d : Polynomial F).degree := by
    rw [Polynomial.degree_X_pow]
    exact mkV_degree_lt d c
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]

private lemma resChar_add {F : Type} [Field F] (ψ : AddChar F ℂ) (c A B : Polynomial F) :
    ψ (((A + B) %ₘ c).coeff (c.natDegree - 1)) =
      ψ ((A %ₘ c).coeff (c.natDegree - 1)) * ψ ((B %ₘ c).coeff (c.natDegree - 1)) := by
  rw [← Polynomial.modByMonicHom_apply, map_add, Polynomial.coeff_add,
    Polynomial.modByMonicHom_apply, Polynomial.modByMonicHom_apply, ψ.map_add_eq_mul]

private lemma resChar_mkV_mul {F : Type} [Field F] (ψ : AddChar F ℂ)
    (k : ℕ) (m : Fin k → F) (c a : Polynomial F) :
    ψ (((∑ i : Fin k, Polynomial.C (m i) * Polynomial.X ^ (i : ℕ)) * a %ₘ c).coeff (c.natDegree - 1)) =
      ψ (∑ t : Fin k, m t * ((Polynomial.X ^ (t : ℕ) * a) %ₘ c).coeff (c.natDegree - 1)) := by
  rw [Finset.sum_mul, ← Polynomial.modByMonicHom_apply, map_sum, Polynomial.finsetSum_coeff]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_C_mul, Polynomial.coeff_C_mul,
    Polynomial.modByMonicHom_apply]

private lemma sum_congr_deg {F : Type} [Fintype F] {k1 k2 : ℕ} (hk : k1 = k2)
    (g : ∀ k : ℕ, (Fin k → F) → (Fin k → F) → ℂ) :
    (∑ x : Fin k1 → F, ∑ y : Fin k1 → F, g k1 x y) =
      ∑ x : Fin k2 → F, ∑ y : Fin k2 → F, g k2 x y := by
  subst hk
  rfl

theorem Conjectures.TwinPrimes.OddspecCuspFourier : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ),
      Odd (Fintype.card F) → ψ ≠ 1 →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let resChar : Polynomial F → Polynomial F → ℂ := fun c A =>
        ψ ((A %ₘ c).coeff (c.natDegree - 1))
      let U : Polynomial F → Polynomial F → Polynomial F → Polynomial F → ℂ := fun c H m l =>
        ∑ x : Fin c.natDegree → F, ∑ y : Fin c.natDegree → F,
          if c ∣ mkV _ x * mkV _ y - H then resChar c (m * mkV _ x + l * mkV _ y) else 0
      let dig := fun (k : ℕ) (c a : Polynomial F) (t : Fin k) =>
        ((Polynomial.X ^ (t : ℕ) * a) %ₘ c).coeff (c.natDegree-1)
      let T := fun (Q H : Polynomial F) (d i j : ℕ) (f : (Fin j → F) → ℂ) (v : Fin i → F) =>
        ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Q ∣ mkM d c),
          ∑ a : Fin d → F, ∑ e : Fin d → F,
            if mkM d c ∣ mkV d a * mkV d e - H ∧ dig i (mkM d c) (mkV d a) = v
            then f (dig j (mkM d c) (mkV d e)) else 0
      let ft := fun (k : ℕ) (w : (Fin k → F) → ℂ) (x : Fin k → F) =>
        ∑ z : Fin k → F, ψ (∑ t, z t * x t) * w z
      ∀ (Q H : Polynomial F) (d i j : ℕ) (m : Fin i → F) (f : (Fin j → F) → ℂ),
        ft i (T Q H d i j (ft j f)) m =
          ∑ l : Fin j → F,
            (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Q ∣ mkM d c),
              U (mkM d c) H (mkV i m) (mkV j l)) * f l) := by
  intro F _ _ ψ _ _ _q mkV mkM resChar U dig T ft Q H d i j m f
  classical
  dsimp only [ft, T]
  have hlhs :
      (∑ v : Fin i → F, ψ (∑ t, v t * m t) *
        ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Q ∣ mkM d c),
          ∑ a : Fin d → F, ∑ e : Fin d → F,
            if mkM d c ∣ mkV d a * mkV d e - H ∧ dig i (mkM d c) (mkV d a) = v
            then (∑ z : Fin j → F, ψ (∑ t, z t * dig j (mkM d c) (mkV d e) t) * f z) else 0) =
      ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Q ∣ mkM d c),
        ∑ a : Fin d → F, ∑ e : Fin d → F,
          if mkM d c ∣ mkV d a * mkV d e - H then
            ∑ l : Fin j → F,
              (ψ (∑ t, dig i (mkM d c) (mkV d a) t * m t) *
                ψ (∑ t, l t * dig j (mkM d c) (mkV d e) t)) * f l
          else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hdiv : mkM d c ∣ mkV d a * mkV d e - H
    · have heq :
          (∑ v : Fin i → F, ψ (∑ t, v t * m t) *
            if mkM d c ∣ mkV d a * mkV d e - H ∧ dig i (mkM d c) (mkV d a) = v
            then (∑ z : Fin j → F, ψ (∑ t, z t * dig j (mkM d c) (mkV d e) t) * f z) else 0) =
          ψ (∑ t, dig i (mkM d c) (mkV d a) t * m t) *
            ∑ z : Fin j → F, ψ (∑ t, z t * dig j (mkM d c) (mkV d e) t) * f z := by
        have hstep :
            (∑ v : Fin i → F, ψ (∑ t, v t * m t) *
              if mkM d c ∣ mkV d a * mkV d e - H ∧ dig i (mkM d c) (mkV d a) = v
              then (∑ z : Fin j → F, ψ (∑ t, z t * dig j (mkM d c) (mkV d e) t) * f z) else 0) =
            ∑ v : Fin i → F,
              if dig i (mkM d c) (mkV d a) = v then
                ψ (∑ t, v t * m t) *
                  ∑ z : Fin j → F, ψ (∑ t, z t * dig j (mkM d c) (mkV d e) t) * f z
              else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : dig i (mkM d c) (mkV d a) = v
          · simp [hdiv, hv]
          · simp [hdiv, hv]
        rw [hstep, Finset.sum_ite_eq]
        simp
      rw [heq, ite_eq_left_iff.mpr (fun h => False.elim (h hdiv)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    · rw [ite_eq_right_iff.mpr (fun h => False.elim (hdiv h))]
      refine Finset.sum_eq_zero fun v _ => ?_
      simp [hdiv]
  rw [hlhs]
  have hrhs :
      (∑ l : Fin j → F,
        (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Q ∣ mkM d c),
          U (mkM d c) H (mkV i m) (mkV j l)) * f l) =
      ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Q ∣ mkM d c),
        ∑ a : Fin d → F, ∑ e : Fin d → F,
          if mkM d c ∣ mkV d a * mkV d e - H then
            ∑ l : Fin j → F,
              (ψ (∑ t, dig i (mkM d c) (mkV d a) t * m t) *
                ψ (∑ t, l t * dig j (mkM d c) (mkV d e) t)) * f l
          else 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hdeg : (mkM d c).natDegree = d := mkM_natDegree d c
    have hU_eq : ∀ l : Fin j → F,
        U (mkM d c) H (mkV i m) (mkV j l) * f l =
          ∑ a : Fin d → F, ∑ e : Fin d → F,
            if mkM d c ∣ mkV d a * mkV d e - H then
              (ψ (∑ t, dig i (mkM d c) (mkV d a) t * m t) *
                ψ (∑ t, l t * dig j (mkM d c) (mkV d e) t)) * f l
            else 0 := by
      intro l
      dsimp only [U]
      rw [sum_congr_deg hdeg (fun k x y =>
        if mkM d c ∣ mkV k x * mkV k y - H then
          resChar (mkM d c) (mkV i m * mkV k x + mkV j l * mkV k y)
        else 0)]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs with hdiv
      · congr 1
        dsimp only [resChar]
        rw [resChar_add, resChar_mkV_mul ψ i m (mkM d c) (mkV d a),
          resChar_mkV_mul ψ j l (mkM d c) (mkV d e)]
        congr 1
        congr 1
        refine Finset.sum_congr rfl fun t _ => mul_comm _ _
      · ring
    simp_rw [hU_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hdiv : mkM d c ∣ mkV d a * mkV d e - H
    · simp [hdiv]
    · simp [hdiv]
  exact hrhs.symm
