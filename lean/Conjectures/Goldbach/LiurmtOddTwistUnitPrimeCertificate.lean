import Mathlib
set_option maxHeartbeats 1200000 in
private theorem localPolar : (by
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



private theorem modelBand : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let O := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)
    let L := fun a : (ZMod N)ˣ => ArithmeticFunction.vonMangoldt (a : ZMod N).val
    let d := (N.totient : ℂ)
    let A := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (L a : ℂ) * χ (a : ZMod N)
    let C := fun η : DirichletCharacter ℂ N => ∑ χ ∈ O, star (A χ) * A (χ * η)
    let D := fun η : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (L a : ℂ)^2 * η (a : ZMod N)
    ∀ (Z : DirichletCharacter ℂ N → ℂ) (b : ℝ), 0 ≤ b →
    (∀ χ ∈ O, ‖A χ - Z χ‖ ≤ b) →
    let K := fun η : DirichletCharacter ℂ N => ∑ χ ∈ O, star (Z χ) * Z (χ * η)
    let T := 2 * b * (∑ χ ∈ O, ‖Z χ‖) + (O.card : ℝ) * b^2
    ∀ η : DirichletCharacter ℂ N, η (-1) = 1 →
    ‖C η - K η‖ ≤ T) := by
  classical
  intro N inst hN he O L d A C D Z b hb h K T η hη
  have mem (χ : DirichletCharacter ℂ N) : χ * η ∈ O ↔ χ ∈ O := by
    simp only [O,Finset.mem_univ,Finset.mem_filter,MulChar.mul_apply,hη,mul_one]
  have perm : (∑ χ ∈ O, ‖Z (χ * η)‖) = ∑ χ ∈ O, ‖Z χ‖ := by
    refine Finset.sum_bij (fun χ _ => χ * η) (fun χ hχ => (mem χ).mpr hχ) ?_ ?_ (fun _ _ => rfl)
    · intro x _ y _ e
      exact mul_right_cancel e
    · intro χ hχ
      refine ⟨χ * η⁻¹,(mem _).mp ?_,by simp⟩
      simpa using hχ
  unfold C K
  rw [← Finset.sum_sub_distrib]
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ χ ∈ O, (b * ‖Z (χ * η)‖ + b * ‖Z χ‖ + b^2) := by
      apply Finset.sum_le_sum
      intro χ hχ
      have hb' : ‖A (χ * η)‖ ≤ b + ‖Z (χ * η)‖ := by
        calc
          _ = ‖A (χ*η) - Z (χ*η) + Z (χ*η)‖ := by rw [sub_add_cancel]
          _ ≤ _ := (norm_add_le _ _).trans (add_le_add (h _ ((mem χ).mpr hχ)) le_rfl)
      rw [show star (A χ) * A (χ*η) - star (Z χ) * Z (χ*η) =
          star (A χ - Z χ) * A (χ*η) + star (Z χ) * (A (χ*η) - Z (χ*η)) by rw [star_sub]; ring]
      apply le_trans (norm_add_le _ _)
      rw [norm_mul,norm_mul,norm_star,norm_star]
      calc
        _ ≤ b * (b + ‖Z (χ*η)‖) + ‖Z χ‖ * b :=
          by
            exact add_le_add (mul_le_mul (h _ hχ) hb' (norm_nonneg _) hb)
              (mul_le_mul_of_nonneg_left (h _ ((mem χ).mpr hχ)) (norm_nonneg _))
        _ = _ := by ring
    _ = T := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,perm,Finset.sum_const,nsmul_eq_mul]
      unfold T
      ring

set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.LiurmtOddTwistUnitPrimeCertificate : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let O := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)
    let L := fun a : (ZMod N)ˣ => ArithmeticFunction.vonMangoldt (a : ZMod N).val
    let d := (N.totient : ℂ)
    let A := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (L a : ℂ) * χ (a : ZMod N)
    let C := fun η : DirichletCharacter ℂ N => ∑ χ ∈ O, star (A χ) * A (χ * η)
    let D := fun η : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (L a : ℂ)^2 * η (a : ZMod N)
    ∀ (Z : DirichletCharacter ℂ N → ℂ) (b : ℝ), 0 ≤ b →
    (∀ χ ∈ O, ‖A χ - Z χ‖ ≤ b) →
    let K := fun η : DirichletCharacter ℂ N => ∑ χ ∈ O, star (Z χ) * Z (χ * η)
    let T := 2 * b * (∑ χ ∈ O, ‖Z χ‖) + (O.card : ℝ) * b^2
    ∀ η : DirichletCharacter ℂ N, η (-1) = 1 →
    let B := (Finset.univ : Finset (ZMod N)ˣ).filter (fun a : (ZMod N)ˣ => ¬ (a : ZMod N).val.Prime)
    2 * T + 2 * (N.totient : ℝ) * (∑ a ∈ B, L a * L (-a)) < ‖d * D η - 2 * K η‖ →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = N) := by
  classical
  intro N inst hn he O L d A C D Z b hb h K T η hη B big
  let R := fun ξ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (L a : ℂ) * (L (-a) : ℂ) * ξ (a:ZMod N)
  have eq (ξ : DirichletCharacter ℂ N) (hξ : ξ (-1) = 1) :
      2*C ξ = d*(D ξ - R ξ) := by
    have h := localPolar N hn he (fun _ => 1) (fun _ => 1) ξ hξ
    simp only [star_one,one_mul] at h
    refine h.trans ?_
    unfold D R
    rw [← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    dsimp [L]
    ring
  have err : ‖C η - K η‖ ≤ T := modelBand N hn he Z b hb h η hη
  letI : Fact (2 < N) := ⟨by omega⟩
  letI : Fact (1 < N) := ⟨by omega⟩
  by_contra none
  let W := fun a : (ZMod N)ˣ => L a * L (-a)
  let F := fun a : (ZMod N)ˣ => if (a:ZMod N).val.Prime then (0:ℝ) else W a
  have pos (a : (ZMod N)ˣ) : 0 ≤ L a := ArithmeticFunction.vonMangoldt_nonneg
  have nonneg (a : (ZMod N)ˣ) : 0 ≤ W a := mul_nonneg (pos _) (pos _)
  have cover (a : (ZMod N)ˣ) : W a ≤ F a + F (-a) := by
    have lack : ¬ ((a:ZMod N).val.Prime ∧ ((↑(-a)):ZMod N).val.Prime) := by
      intro hp
      apply none
      refine ⟨_,_,hp.1,hp.2,?_,?_⟩
      · intro hh
        have e : (a:ZMod N) = ↑(-a) := ZMod.val_injective N hh
        rw [Units.val_neg] at e
        have hne : (-1:ZMod N) ≠ 1 := ZMod.neg_one_ne_one
        apply hne
        apply a.isUnit.mul_left_cancel
        rw [mul_neg_one,mul_one]
        exact e.symm
      · letI : NeZero (a : ZMod N) := ⟨a.ne_zero⟩
        rw [Units.val_neg,ZMod.val_neg_of_ne_zero]
        have := ZMod.val_lt (a:ZMod N)
        omega
    have e : W (-a) = W a := by simp [W,mul_comm]
    unfold F
    rw [e]
    split_ifs <;> first | contradiction | exact (lack ⟨by assumption,by assumption⟩).elim | linarith [nonneg a]
  have c : ‖R η‖ ≤ 2 * ∑ a ∈ B, L a * L (-a) := by
    have p : (∑ a, F (-a)) = ∑ a, F a := Equiv.sum_comp (Equiv.neg _) F
    have t : (∑ a, F a) = ∑ a ∈ B, L a * L (-a) := by
      simp [F,B,W,Finset.sum_filter,ite_not]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ a, (F a + F (-a)) := by
        apply Finset.sum_le_sum
        intro a _
        rw [norm_mul,η.unit_norm_eq_one a,mul_one,norm_mul,Complex.norm_real,Complex.norm_real,
          Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (pos _),abs_of_nonneg (pos _)]
        exact cover a
      _ = _ := by rw [Finset.sum_add_distrib,p,t,two_mul]
  have e : d * D η - 2 * K η = d * R η + 2 * (C η - K η) := by
    linear_combination -(eq η hη)
  rw [e] at big
  apply (not_le_of_gt big)
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,show ‖d‖ = (N.totient:ℝ) by simp [d],show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith only [err,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg N.totient : (0:ℝ) ≤ N.totient)]
