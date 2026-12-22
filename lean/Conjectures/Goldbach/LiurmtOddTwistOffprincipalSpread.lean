import Mathlib
set_option maxHeartbeats 1200000 in
private theorem auxPolar : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let O := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)
    let L := fun a : (ZMod N)ˣ => ArithmeticFunction.vonMangoldt (a : ZMod N).val
    let d := (N.totient : ℂ)
    ∀ U V : (ZMod N)ˣ → ℂ,
    let B := fun (W : (ZMod N)ˣ → ℂ) (χ : DirichletCharacter ℂ N) => ∑ a : (ZMod N)ˣ, W a * (L a : ℂ) * χ (a : ZMod N)
    ∀ η : DirichletCharacter ℂ N, η (-1) = 1 →
    2 * (∑ χ ∈ O, star (B U χ) * B V (χ*η)) = d * ∑ a : (ZMod N)ˣ,
      (star (U a) * (L a : ℂ) - star (U (-a)) * (L (-a) : ℂ)) * V a * (L a : ℂ) * η (a : ZMod N)) := by
  classical
  intro N inst hn he O L d U V B η hη
  have ort (a b : (ZMod N)ˣ) : (∑ χ : DirichletCharacter ℂ N, star (χ (a:ZMod N)) * χ (b:ZMod N)) = if a = b then (N.totient : ℂ) else 0 := by
    simpa only [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit, Units.val_inj] using DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit (b:ZMod N)
  trans ∑ χ : DirichletCharacter ℂ N, (1-χ (-1))*star (B U χ)*B V (χ*η)
  · unfold O
    rw [Finset.sum_filter,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ _
    have h : χ (-1) = 1 ∨ χ (-1) = -1 := by
      apply sq_eq_one_iff.mp
      rw [sq,← map_mul,neg_one_mul,neg_neg,map_one]
    rcases h with h|h
    · rw [ite_eq_right (by rw [h];norm_num),h]; ring
    · rw [ite_eq_left h,h]; ring
  · unfold B
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    simp only [star_sum,star_mul,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    trans ∑ a : (ZMod N)ˣ, (star (U a)*(L a:ℂ)*V b*(L b:ℂ)*η (b:ZMod N)) *
      ((∑ χ : DirichletCharacter ℂ N, star (χ (a:ZMod N))*χ (b:ZMod N)) -
       (∑ χ : DirichletCharacter ℂ N, star (χ (a:ZMod N))*χ ((↑(-b)):ZMod N)))
    · apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_sub_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      have neg : χ ((↑(-b)):ZMod N)=χ (-1)*χ (b:ZMod N) := by rw [←map_mul]; simp
      have ha : star (L a:ℂ) = (L a:ℂ) := by simp
      rw [ha,MulChar.mul_apply,neg]
      ring
    · simp only [ort,mul_sub,Finset.sum_sub_distrib]
      simp [d] <;> ring
open Finset
set_option maxHeartbeats 2200000 in

theorem Conjectures.Goldbach.LiurmtOddTwistOffprincipalSpread : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let O := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)
    let L := fun a : (ZMod N)ˣ => ArithmeticFunction.vonMangoldt (a : ZMod N).val
    let d := (N.totient : ℂ)
    let A := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (L a : ℂ) * χ (a : ZMod N)
    let C := fun η : DirichletCharacter ℂ N => ∑ χ ∈ O, star (A χ) * A (χ * η)
    let D := fun η : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (L a : ℂ)^2 * η (a : ZMod N)
    let E := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun η => η (-1) = 1 ∧ η ≠ 1)
    let B := fun a : (ZMod N)ˣ => (L a - L (-a))^2
    let M := (∑ a : (ZMod N)ˣ, B a) / (N.totient : ℝ)
    16 * (∑ η ∈ E, ‖C η‖^2) = (N.totient : ℝ)^3 * ∑ a : (ZMod N)ˣ, (B a - M)^2) := by
  classical
  intro N inst hn he O L d A C D E B M
  let f := fun a : (ZMod N)ˣ => ((B a - M : ℝ) : ℂ)
  let F := fun η : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, f a * η (a:ZMod N)
  have z (η : DirichletCharacter ℂ N) (h : η ≠ 1) : (∑ a : (ZMod N)ˣ, η (a:ZMod N)) = 0 := by
    obtain ⟨a,ha⟩ := MulChar.ne_one_iff.mp h
    refine eq_zero_of_mul_eq_self_left ha ?_
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ ?_
    intro b
    change η (a:ZMod N) * η (b:ZMod N) = η ((↑(a*b)):ZMod N)
    rw [Units.val_mul,map_mul]
  have symmB (a : (ZMod N)ˣ) : B (-a) = B a := by simp only [B,neg_neg];ring
  have off (η : DirichletCharacter ℂ N) (h : η ∉ E) : F η = 0 := by
    by_cases e : η = 1
    · subst η
      have nz : (N.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < N)).ne'
      unfold F f
      simp only [MulChar.one_apply_coe,mul_one,← Complex.ofReal_sum]
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,ZMod.card_units_eq_totient]
      unfold M
      rw [mul_div_cancel₀ _ nz,sub_self,Complex.ofReal_zero]
    have a : η (-1) ≠ 1 := fun heq => h (mem_filter.mpr ⟨mem_univ _,heq,e⟩)
    refine eq_zero_of_mul_eq_self_left a ?_
    unfold F
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ ?_
    intro x
    change _ = f (-x) * η ((↑(-x)):ZMod N)
    have n : η ((↑(-x)):ZMod N) = η (-1)*η (x:ZMod N) := by rw [←map_mul];simp
    unfold f
    rw [n,symmB];ring
  have onE (η : DirichletCharacter ℂ N) (h : η ∈ E) : 4 * C η = d * F η := by
    obtain ⟨_,hη,ne⟩ := mem_filter.mp h
    let G := fun a : (ZMod N)ˣ => ((L a:ℂ) - (L (-a):ℂ)) * L a * η (a:ZMod N)
    have q : 2 * C η = d * ∑ a, G a := by
      simpa only [star_one,one_mul,mul_one] using auxPolar N hn he (fun _ => 1) (fun _ => 1) η hη
    have f0 : F η = ∑ a : (ZMod N)ˣ, (B a:ℂ) * η (a:ZMod N) := by
      unfold F f
      simp only [Complex.ofReal_sub,sub_mul,sum_sub_distrib,← mul_sum,z η ne,mul_zero,sub_zero]
    rw [show (4:ℂ)*C η = 2*C η+2*C η by ring, q]
    have qeq : (∑ a, G a) = ∑ a, G (-a) := (Equiv.sum_comp (Equiv.neg _) G).symm
    rw [← mul_add, f0]
    congr 1
    nth_rw 2 [qeq]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have n : η ((↑(-x)):ZMod N) = η (x:ZMod N) := by rw [show (↑(-x):ZMod N) = (-1)*(x:ZMod N) by simp,map_mul,hη,one_mul]
    simp only [B,G,Complex.ofReal_pow,Complex.ofReal_sub,neg_neg,n]
    ring
  have ort (a b : (ZMod N)ˣ) : (∑ χ : DirichletCharacter ℂ N, star (χ (a:ZMod N)) * χ (b:ZMod N)) = if a = b then (N.totient : ℂ) else 0 := by
    simpa only [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit, Units.val_inj] using DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit (b:ZMod N)
  have par : (∑ η : DirichletCharacter ℂ N, ‖F η‖^2) = (N.totient:ℝ) * ∑ a, (B a - M)^2 := by
    apply Complex.ofReal_injective
    have star_sq (x : ℂ) : ((‖x‖^2:ℝ):ℂ) = star x * x := by
      rw [Complex.ofReal_pow]; exact (Complex.conj_mul' x).symm
    rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum]
    simp only [star_sq,F,star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    trans ∑ b : (ZMod N)ˣ, (star (f b) * f a) *
      (∑ η : DirichletCharacter ℂ N, star (η (b:ZMod N)) * η (a:ZMod N))
    · apply sum_congr rfl
      intro b _
      rw [mul_sum]
      apply sum_congr rfl
      intro η _
      ring
    · simp only [ort]
      simp [f] <;> ring
  have sub : (∑ η ∈ E, ‖F η‖^2) = ∑ η, ‖F η‖^2 := by
    apply sum_subset (subset_univ E)
    intro η _ hη
    simp [off η hη]
  calc
    _ = (N.totient:ℝ)^2 * ∑ η ∈ E, ‖F η‖^2 := by
      rw [mul_sum,mul_sum]
      apply sum_congr rfl
      intro η hη
      have q := congrArg (fun x : ℂ => ‖x‖^2) (onE η hη)
      norm_num [norm_mul,d,mul_pow] at q
      exact q
    _ = _ := by rw [sub,par];ring
