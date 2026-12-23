import Conjectures.Goldbach.Ogp16DarmonImage.WildLine

/-!
Generation by the two groups of transvections. This uses the transvection
induction approach of Luke Sernau's Lib.Group.Dickson in abc-lean
(Copyright 2026 Anthropic, PBC, Apache-2.0). Here we lift full projective
translation groups over arbitrary finite fields, not just prime fields.
-/

noncomputable section
namespace Large.Wild
open Matrix MulAction
open scoped MatrixGroups Classical

variable {k E : Type} [Field k] [Field E]

private theorem mat_shift (t : k) : (shift t).val = !![1,t;0,1] := rfl

private theorem lift_eq [Algebra k E] {g : GL (Fin 2) k} {t : k}
    (he : action E g = action E (shift t)) :
    g.val = g.val 1 1 • (shift t).val := by
  have hc : g.val 1 0 = 0 := (act_none_iff E g).mp (by rw [he, act_shift]; exact rho_shift_none _)
  have hd := (diag_ne hc).2
  have val (x : k) : g.val 0 0 / g.val 1 1 * x + g.val 0 1 / g.val 1 1 = x+t := by
    have h := DFunLike.congr_fun he (some (algebraMap k E x))
    rw [act_aff E hc, act_shift, rho_shift] at h
    apply (algebraMap k E).injective
    rw [map_add, map_mul, map_add]
    exact Option.some.inj h
  have b : g.val 0 1 / g.val 1 1 = t := by simpa using val 0
  have a : g.val 0 0 / g.val 1 1 = 1 := by simpa [b] using val 1
  have ha := (div_eq_iff hd).mp a
  have hb := (div_eq_iff hd).mp b
  rw [mat_shift]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hc, ha, hb, mul_comm]

private theorem power_shift {g : GL (Fin 2) k} {t a : k}
    (he : g.val = a • (shift t).val) (n : ℕ) :
    (g^n).val = a^n • (shift ((n:k)*t)).val := by
  induction n with
  | zero =>
    simp [mat_shift]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, Units.val_mul, ih, he, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ]
    congr 1
    rw [mat_shift, mat_shift, mat_shift]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_mul, add_comm]

theorem lift_shift [Finite k] [Algebra k E] {H : Subgroup (GL (Fin 2) k)} {t : k}
    (h : action E (shift t) ∈ H.map (action E)) : shift t ∈ H := by
  let := Fintype.ofFinite k
  obtain ⟨g,hg,he⟩ := h
  have eq := lift_eq he
  have hp := power_shift eq (Fintype.card k)
  rw [FiniteField.pow_card, FiniteField.cast_card_eq_zero, zero_mul] at hp
  have hz : (shift (0:k)).val = 1 := by
    rw [mat_shift]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have law : shift t * g^(Fintype.card k) = g := by
    apply Units.ext
    rw [Units.val_mul, hp, hz, Matrix.mul_smul, Matrix.mul_one]
    exact eq.symm
  rw [eq_mul_inv_of_mul_eq law]
  exact H.mul_mem hg (H.inv_mem (H.pow_mem hg _))

def lower (t : k) : GL (Fin 2) k :=
  GeneralLinearGroup.mkOfDetNeZero !![1,0;t,1] (by simp [det_fin_two])

theorem has_lower {H : Subgroup (GL (Fin 2) k)} (hu : ∀ t, shift t ∈ H)
    {g : GL (Fin 2) k} (hg : g ∈ H) (h0 : rho g none = some 0) (s : k) : lower s ∈ H := by
  have hc : g.val 1 0 ≠ 0 := fun e => by
    rw [(rho_none_iff g).mpr e] at h0
    contradiction
  rw [rho_none hc] at h0
  have ha : g.val 0 0 = 0 := (div_eq_zero_iff.mp (Option.some.inj h0)).resolve_right hc
  let t := s * g.val 0 1 / g.val 1 0
  have ht : g.val 1 0 * t = s * g.val 0 1 := by unfold t; field_simp
  have he : lower s * g = g * shift t := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, mat_shift]
    change !![1,0;s,1] * g.val = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, ht]
  rw [eq_mul_inv_of_mul_eq he]
  exact H.mul_mem (H.mul_mem hg (hu t)) (H.inv_mem hg)

theorem generate {H : Subgroup (GL (Fin 2) k)} (hu : ∀ t, shift t ∈ H)
    {g : GL (Fin 2) k} (hg : g ∈ H) (h0 : rho g none = some 0) :
    GeneralLinearGroup.det.ker ≤ H := by
  have all (s : SL(2,k)) : SpecialLinearGroup.toGL s ∈ H := by
    induction s using SL2.transvection_induction with
    | hmul A B hA hB =>
      rw [map_mul]
      exact H.mul_mem hA hB
    | htransvec i j hij c =>
      have ij : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
      rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · have eq : (SpecialLinearGroup.transvection hij c).toGL = shift c := by
          apply Units.ext
          change (SpecialLinearGroup.transvection hij c).val = _
          rw [SpecialLinearGroup.transvection_coe, mat_shift]
          ext a b
          fin_cases a <;> fin_cases b <;> simp [Matrix.single]
        rw [eq]
        exact hu c
      · have eq : (SpecialLinearGroup.transvection hij c).toGL = lower c := by
          apply Units.ext
          change (SpecialLinearGroup.transvection hij c).val = !![1,0;c,1]
          rw [SpecialLinearGroup.transvection_coe]
          ext a b
          fin_cases a <;> fin_cases b <;> simp [Matrix.single]
        rw [eq]
        exact has_lower hu hg h0 c
  intro x hx
  have hd : x.val.det = 1 :=
    congrArg Units.val (show GeneralLinearGroup.det x = 1 from hx)
  exact (show SpecialLinearGroup.toGL (⟨x.val,hd⟩ : SL(2,k)) = x from Units.ext rfl) ▸ all ⟨x.val,hd⟩

end Large.Wild
end
