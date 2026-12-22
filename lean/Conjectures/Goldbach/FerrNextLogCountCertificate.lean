import Mathlib

theorem Conjectures.Goldbach.FerrNextLogCountCertificate : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let w := fun a : (ZMod N)ˣ => if (a : ZMod N).val.Prime then Real.log ((a : ZMod N).val : ℝ) else 0
    let F := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (w a : ℂ) * χ (a : ZMod N)
    let T := fun η : DirichletCharacter ℂ N => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F χ) * F (χ * η)
    let d := (N.totient : ℝ)
    let E := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun η => η ≠ 1 ∧ η (-1) = 1)
    let h := fun a : (ZMod N)ˣ => w a * w (-a)
    let B := (Finset.univ : Finset (ZMod N)ˣ).filter (fun a => 0 < h a)
    d * ((T 1).re)^2 ≤ (B.card:ℝ) * (‖T 1‖^2 + ∑ η ∈ E, ‖T η‖^2)) := by
  classical
  intro N inst hn he w F T d E h B
  let f := fun a : (ZMod N)ˣ => (w a : ℂ)
  have ort (a b : (ZMod N)ˣ) : (∑ χ : DirichletCharacter ℂ N, star (χ (a:ZMod N)) * χ (b:ZMod N)) = if a = b then (N.totient : ℂ) else 0 := by
    simpa only [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit, Units.val_inj] using DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit (b:ZMod N)
  have trace (η : DirichletCharacter ℂ N) : T η = (N.totient : ℂ) * ∑ a : (ZMod N)ˣ, f a * f (-a) * η (a : ZMod N) := by
    change (∑ χ : DirichletCharacter ℂ N, χ (-1)*star (F χ)*(∑ b : (ZMod N)ˣ, f b * (χ*η) (b:ZMod N))) = _
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    change (∑ χ : DirichletCharacter ℂ N, χ (-1)*star (∑ a : (ZMod N)ˣ, f a * χ (a:ZMod N)) * (f b * (χ*η) (b:ZMod N))) = _
    simp only [star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    trans ∑ a : (ZMod N)ˣ, (f b*f a*η (b:ZMod N)) * (∑ χ : DirichletCharacter ℂ N, star (χ (a:ZMod N)) * χ ((↑(-b)):ZMod N))
    · apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      have hf : star (f a) = f a := by simp [f]
      have neg : χ ((↑(-b)):ZMod N)=χ (-1)*χ (b:ZMod N) := by rw [←map_mul]; simp
      rw [hf, MulChar.mul_apply, neg]
      ring
    · simp only [ort]; simp <;> ring
  let G := fun η : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (h a:ℂ) * η (a:ZMod N)
  have tg (η : DirichletCharacter ℂ N) : T η = (N.totient:ℂ) * G η := by
    simpa only [G,h,Complex.ofReal_mul,f] using trace η
  have one : T 1 = ((d * ∑ a, h a : ℝ):ℂ) := by
    rw [tg]
    simp [G,d,MulChar.one_apply]
  have re : (T 1).re = d * ∑ a, h a := by rw [one,Complex.ofReal_re]
  have normone : ‖T 1‖^2 = (T 1).re^2 := by rw [re,one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have var : (∑ η ∈ E, ‖T η‖^2) = d^3 * (∑ a : (ZMod N)ˣ, (h a)^2) - (T 1).re^2 := by
    have gg : (∑ η : DirichletCharacter ℂ N, star (G η) * G η) =
        (N.totient:ℂ) * ∑ a, (h a:ℂ)^2 := by
      unfold G
      simp only [star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      trans ∑ b : (ZMod N)ˣ, ((h a:ℂ)*h b) * ∑ χ : DirichletCharacter ℂ N, star (χ (b:ZMod N)) * χ (a:ZMod N)
      · apply Finset.sum_congr rfl
        intro b _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro χ _
        simp only [Complex.star_def,Complex.conj_ofReal];ring
      · simp only [ort];simp;ring
    have hsq (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = star z * z := by
      rw [Complex.star_def,mul_comm,Complex.mul_conj',Complex.ofReal_pow]
    have total : (∑ η : DirichletCharacter ℂ N, ‖T η‖^2) = d^3 * ∑ a, (h a)^2 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sum]
      simp_rw [hsq,tg,Complex.ofReal_pow]
      trans (N.totient:ℂ)^2 * ∑ η : DirichletCharacter ℂ N, star (G η) * G η
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro η _
        rw [star_mul,star_natCast];ring
      · rw [gg]
        simp only [d,Complex.ofReal_natCast];ring
    have odd (η : DirichletCharacter ℂ N) (ne : η (-1) ≠ 1) : T η = 0 := by
      have eq : η (-1) * G η = G η := by
        unfold G
        rw [Finset.mul_sum]
        apply Fintype.sum_equiv (Equiv.neg _)
        intro a
        have neg : η ((↑(-a)):ZMod N)=η (-1)*η (a:ZMod N) := by rw [←map_mul]; simp
        simp only [Equiv.neg_apply,neg,h,neg_neg,Complex.ofReal_mul];ring
      rw [tg, (mul_eq_zero.mp (show (η (-1)-1)*G η = 0 by rw [sub_mul,one_mul,eq,sub_self])).resolve_left (sub_ne_zero.mpr ne),mul_zero]
    rw [← total,← normone,eq_sub_iff_add_eq]
    unfold E
    have es : (∑ η : DirichletCharacter ℂ N, if η = 1 then ‖T η‖^2 else 0) = ‖T 1‖^2 := by simp
    rw [Finset.sum_filter,← es,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro η _
    by_cases e : η = 1
    · simp [e]
    by_cases u : η (-1) = 1
    · simp [e,u]
    · simp [e,u,odd η u]
  have hnw (a : (ZMod N)ˣ) : 0 ≤ w a := by
    unfold w
    split
    · rename_i hp
      exact Real.log_nonneg (by exact_mod_cast hp.one_le)
    · exact le_rfl
  have sm : (∑ a ∈ B, h a) = ∑ a, h a := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    exact le_antisymm (le_of_not_gt (fun hh => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))) (mul_nonneg (hnw a) (hnw (-a)))
  have cs : (∑ a, h a)^2 ≤ (B.card:ℝ) * ∑ a, (h a)^2 := by
    have u := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) h
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,sm] at u
    exact u.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg (h i))) (by positivity))
  have bound : d * ((T 1).re)^2 ≤ (B.card:ℝ) * (‖T 1‖^2 + ∑ η ∈ E, ‖T η‖^2) := by
    rw [var,normone,re]
    have hd : 0 ≤ d := by unfold d; positivity
    linarith only [mul_le_mul_of_nonneg_left cs (pow_nonneg hd 3)]
  exact bound
