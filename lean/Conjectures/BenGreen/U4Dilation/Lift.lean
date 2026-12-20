import Conjectures.BenGreen.U4Five

/-! A bounded integral model of a small list, preserving all its additive
quadruples. We will only need the model when the characteristic is larger
than all the minors. -/

namespace GreenDilation

open Finset Matrix
open scoped Classical
noncomputable section

def height (k : ℕ) : ℕ := k.factorial * 4 ^ k

variable {I : Type} [Fintype I] [DecidableEq I]

private lemma det_bound (M : Matrix I I ℤ) (h : ∀ i j, |M i j| ≤ 4) :
    |M.det| ≤ (height (Fintype.card I) : ℤ) := by
  rw [det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm I, (4 : ℤ) ^ Fintype.card I := by
      refine sum_le_sum fun σ _ => ?_
      have hs : |((↑(Equiv.Perm.sign σ) : ℤ) : ℤ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h'|h' <;> simp [h']
      rw [Int.cast_id, abs_mul, hs, one_mul, abs_prod]
      simpa only [prod_const, card_univ] using
        (prod_le_prod₀ (s := univ) (fun i _ => abs_nonneg (M (σ i) i)) (fun i _ => h (σ i) i))
    _ = _ := by simp [height, Fintype.card_perm]

variable {G : Type} [AddCommGroup G]

private def decode (v : I → G) : (I → ℤ) →+ G where
  toFun x := ∑ i, x i • v i
  map_zero' := by simp
  map_add' x y := by simp [add_smul, sum_add_distrib]

private lemma decode_one (v : I → G) (i : I) :
    decode v (Pi.single i 1) = v i := by
  simp [decode, Pi.single_apply, ite_smul]

private lemma maximal_rows (v : I → G) :
    ∃ M : Matrix I I ℤ, M.det ≠ 0 ∧ (∀ i j, |M i j| ≤ 4) ∧
      ∀ i, decode v (M i) ≠ 0 → ∀ r : I → ℤ, (∀ j, |r j| ≤ 4) →
        decode v r = 0 → (M.updateRow i r).det = 0 := by
  let S (M : Matrix I I ℤ) := univ.filter fun i => decode v (M i) = 0
  let good (M : Matrix I I ℤ) := M.det ≠ 0 ∧ ∀ i j, |M i j| ≤ 4
  let T := univ.filter (fun s : Finset I => ∃ M, good M ∧ S M = s)
  have hn : T.Nonempty := by
    refine ⟨S 1, mem_filter.mpr ⟨mem_univ _, 1, ⟨by simp, ?_⟩, rfl⟩⟩
    intro i j
    rw [Matrix.one_apply]
    split <;> norm_num
  obtain ⟨s, hs, hm⟩ := exists_max_image T Finset.card hn
  obtain ⟨M, hM, rfl⟩ := (mem_filter.mp hs).2
  refine ⟨M, hM.1, hM.2, ?_⟩
  intro i hi r hr hz
  by_contra hd
  have hgood : good (M.updateRow i r) := by
    refine ⟨hd, fun a b => ?_⟩
    rw [updateRow_apply]
    split
    · exact hr _
    · exact hM.2 _ _
  refine (hm _ (mem_filter.mpr ⟨mem_univ _, _, hgood, rfl⟩)).not_gt (card_lt_card ?_)
  refine (ssubset_iff_of_subset ?_).mpr ⟨i, by simp [S, hz], by simp [S, hi]⟩
  intro j hj
  have hj0 := (mem_filter.mp hj).2
  have hji : j ≠ i := by rintro rfl; exact hi hj0
  exact mem_filter.mpr ⟨mem_univ _, by rw [updateRow_ne hji]; exact hj0⟩

private lemma back_subst (M : Matrix I I ℤ) (v : I → G) (a : I) :
    ∑ i, M.adjugate a i • decode v (M i) = M.det • v a := by
  simp only [decode, AddMonoidHom.coe_mk, ZeroHom.coe_mk, smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← sum_smul, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
    Finset.sum_ite_eq, mem_univ, ite_true]

theorem integer_model (p : ℕ) [Fact p.Prime] [Module (ZMod p) G]
    (v : I → G) (hp : height (Fintype.card I) < p) :
    ∃ (u : I → I → ℤ) (π : (I → ℤ) →+ G),
      (∀ a i, |u a i| ≤ (height (Fintype.card I) : ℤ)) ∧
      (∀ a, π (u a) = v a) ∧
      ∀ a b c d, v a + v b = v c + v d → u a + u b = u c + u d := by
  obtain ⟨M, hd, hb, hm⟩ := maximal_rows v
  have hdp : (M.det : ZMod p) ≠ 0 := by
    intro he
    apply hd
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)
    have h := det_bound M hb
    rw [Int.abs_eq_natAbs] at h
    exact (Int.ofNat_le.mp h).trans_lt hp
  let w : I → G := fun i => decode v (M i)
  let u : I → I → ℤ := fun a i => if w i = 0 then 0 else M.adjugate a i
  let π : (I → ℤ) →+ G := (M.det : ZMod p)⁻¹ • decode w
  refine ⟨u, π, ?_, ?_, ?_⟩
  · intro a i
    dsimp [u]
    split
    · simp
    rw [Matrix.adjugate_apply]
    apply det_bound
    intro j k
    rw [updateRow_apply]
    split
    · rw [Pi.single_apply]; split <;> norm_num
    · exact hb j k
  · intro a
    have hu : decode w (u a) = M.det • v a := by
      refine Eq.trans ?_ (back_subst M v a)
      change ∑ i, u a i • w i = _
      apply sum_congr rfl
      intro i _
      change u a i • w i = M.adjugate a i • w i
      by_cases h : w i = 0 <;> simp [u, h]
    change (M.det : ZMod p)⁻¹ • decode w (u a) = _
    rw [hu, ← Int.cast_smul_eq_zsmul (ZMod p), inv_smul_smul₀ hdp]
  · intro a b c d he
    let e : I → I → ℤ := fun j => Pi.single j 1
    let r := e a + e b + (-1 : ℤ) • (e c + e d)
    have hr : ∀ j, |r j| ≤ 4 := by
      intro j
      have hh (k : I) : 0 ≤ e k j ∧ e k j ≤ 1 := by
        simp [e, Pi.single_apply]; split <;> norm_num
      simp only [r, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := hh a
      have := hh b
      have := hh c
      have := hh d
      rw [abs_le]
      omega
    have hz : decode v r = 0 := by
      simp [r, e, decode_one, he]
      abel
    funext i
    by_cases hi : w i = 0
    · simp [u, hi]
    have h := hm i hi r hr hz
    simp only [r, Matrix.det_updateRow_add, Matrix.det_updateRow_smul] at h
    simp only [u, hi, ite_false, Pi.add_apply, Matrix.adjugate_apply]
    dsimp only [e] at h
    omega

end
end GreenDilation
