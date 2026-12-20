import Conjectures.Goldbach.FnsIrreducibility.Proof002

/- EvenTwo -/
section
namespace Mazur8
open WeierstrassCurve WeierstrassCurve.Affine
open Conjectures.Goldbach.FnsTwistsAtTwoAux
open scoped Classical

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

theorem inertia_preserves_value (v : Valuation (AlgebraicClosure ℚ) Γ₀) (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ))))
    (hg : ∀ z : (AlgebraicClosure ℚ), v z ≤ 1 → v (g z - z) < 1) (z : (AlgebraicClosure ℚ)) : v (g z) = v z := by
  have strict (x y : (AlgebraicClosure ℚ)) (h : v x < v y) : v (g x) < v (g y) := by
    have hy : 0 < v y := zero_le.trans_lt h
    have hy' : 0 < v (g y) := zero_lt_iff.mpr
      ((map_ne_zero v).mpr ((map_ne_zero g).mpr ((map_ne_zero v).mp hy.ne')))
    have hr : v (x/y) < 1 := by rw [v.map_div]; exact (div_lt_one₀ hy).mpr h
    have e := v.map_add_lt (hg _ hr.le) hr
    rw [sub_add_cancel,map_div₀,v.map_div] at e
    exact (div_lt_one₀ hy').mp e
  let M := (FiniteGaloisIntermediateField.adjoin ℚ ({z} : Set (AlgebraicClosure ℚ))).toIntermediateField
  let w : M := ⟨z,FiniteGaloisIntermediateField.subset_adjoin ℚ {z} (by simp)⟩
  let f := AlgEquiv.restrictNormalHom M g
  let n := orderOf f
  have hn : 0 < n := orderOf_pos f
  have h : AlgEquiv.restrictNormalHom M (g ^ n) = 1 := by
    rw [map_pow]
    exact pow_orderOf_eq_one f
  have e : (g ^ n) z = z := by
    have e := AlgEquiv.restrictNormal_commutes (g ^ n) M w
    change algebraMap M (AlgebraicClosure ℚ) ((AlgEquiv.restrictNormalHom M (g ^ n)) w) = _ at e
    rw [h,AlgEquiv.one_apply] at e
    exact e.symm
  rcases lt_trichotomy (v (g z)) (v z) with hl|hl|hl
  · have aux (k : ℕ) (hk : 0 < k) : v ((g^k) z) < v z := by
      induction k with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl|hk'
        · simpa using hl
        rw [pow_succ',AlgEquiv.mul_apply]
        exact (strict _ _ (ih hk')).trans hl
    exact ((aux n hn).ne (congrArg v e)).elim
  · exact hl
  · have aux (k : ℕ) (hk : 0 < k) : v z < v ((g^k) z) := by
      induction k with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl|hk'
        · simpa using hl
        rw [pow_succ',AlgEquiv.mul_apply]
        exact hl.trans (strict _ _ (ih hk'))
    exact ((aux n hn).ne (congrArg v e.symm)).elim

private theorem slope_contradiction (v : Valuation (AlgebraicClosure ℚ) Γ₀) (h2 : v 2 < 1)
    {U V a : (AlgebraicClosure ℚ)} (ha : v a ≤ 1)
    (hu : v (U^2 + U - a) < 1) (hv : v (V^2 + V - a) < 1)
    (he : v (U - V) = v (U + V + 1)) : False := by
  have hprod : v ((U - V)*(U + V + 1)) < 1 := by
    rw [show (U - V)*(U + V + 1) = (U^2 + U - a) - (V^2 + V - a) by ring]
    exact v.map_sub_lt hu hv
  rw [map_mul, ← he, ← pow_two] at hprod
  have hx : v (U - V) < 1 := by
    by_contra! h
    exact hprod.not_ge (one_le_pow₀ h)
  have hs : v (U + V + 1) < 1 := he ▸ hx
  have hV : v V ≤ 1 := by
    by_contra! h
    have hh : v V < v (V ^ 2) := by
      rw [map_pow,pow_two]
      simpa only [mul_one] using mul_lt_mul_of_pos_left h (zero_lt_one.trans h)
    have hle := v.map_add_le hv.le ha
    rw [sub_add_cancel, v.map_add_eq_of_lt_left hh] at hle
    exact (h.trans hh).not_ge hle
  have ht : v (2 * V) < 1 := by
    rw [map_mul]
    exact (mul_le_mul_right hV _).trans_lt (by simpa using h2)
  have hh := v.map_sub_lt (v.map_sub_lt hs hx) ht
  rw [show U + V + 1 - (U - V) - 2*V = 1 by ring,map_one] at hh
  exact lt_irrefl _ hh

private theorem moved_small (v : Valuation (AlgebraicClosure ℚ) Γ₀) (h2 : v 2 < 1)
    {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (hg : ∀ z : (AlgebraicClosure ℚ), v z ≤ 1 → v (g z - z) < 1)
    (E : WeierstrassCurve ℚ) (ha₁ : (E.baseChange (AlgebraicClosure ℚ)).a₁ = 1) (ha₂ : v (E.baseChange (AlgebraicClosure ℚ)).a₂ ≤ 1)
    (ha₃ : (E.baseChange (AlgebraicClosure ℚ)).a₃ = 0) (ha₄ : v (E.baseChange (AlgebraicClosure ℚ)).a₄ ≤ 1)
    (ha₆ : v (E.baseChange (AlgebraicClosure ℚ)).a₆ ≤ 1)
    {x y : (AlgebraicClosure ℚ)} (h : (E.toAffine.baseChange (AlgebraicClosure ℚ)).Nonsingular x y)
    (ht : p • Point.some x y h = 0) {m : ℤ} (hm : (m : ZMod p)^2 ≠ 1)
    (he : Point.map (W' := E.toAffine) g.toAlgHom (Point.some x y h) = m • Point.some x y h) :
    g x ≠ x ∧ v x < 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h₁ : v (E.baseChange (AlgebraicClosure ℚ)).a₁ ≤ 1 := by rw [ha₁,map_one]
  have h₃ : v (E.baseChange (AlgebraicClosure ℚ)).a₃ ≤ 1 := by rw [ha₃,map_zero]; exact zero_le
  have hoP := addOrderOf_eq_prime ht (Point.some_ne_zero h)
  have heq (n : ℤ) : (m : ZMod p) = n ↔ m • Point.some x y h = n • Point.some x y h := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub,← hoP,addOrderOf_dvd_sub_iff_zsmul_eq_zsmul,eq_comm]
  have hn : g x ≠ x := by
    intro hx
    have hs : m • Point.some x y h = Point.some x y h ∨
        m • Point.some x y h = -Point.some x y h := by
      rw [← he,Point.map_some,Point.neg_some,Point.some.injEq,Point.some.injEq]
      have hh := (WeierstrassCurve.Affine.baseChange_nonsingular E.toAffine
        (RingHom.injective g.toAlgHom.toRingHom) x y).mpr h
      exact (Y_eq_of_X_eq hh.1 h.1 hx).imp (fun z => ⟨hx,z⟩) (fun z => ⟨hx,z⟩)
    apply hm
    rcases hs with hs|hs
    · rw [(heq 1).mpr (by simpa using hs),Int.cast_one,one_pow]
    · rw [(heq (-1)).mpr (by simpa using hs)]
      norm_num
  have hx := valuation_x_le_one_of_odd_torsion v ho h2 h₁ ha₂ h₃ ha₄ ha₆ h ht
  refine ⟨hn,hx.eq_or_lt.resolve_left fun hxe => ?_⟩
  have hy := integral_y_of_integral_x v h.1 hx h₁ ha₂ h₃ ha₄ ha₆
  have hG := congrArg (Point.map (W' := E.toAffine) g.toAlgHom) ht
  rw [map_nsmul,Point.map_some,map_zero] at hG
  have hgrad : v ((E.baseChange (AlgebraicClosure ℚ)).a₁ * x + (E.baseChange (AlgebraicClosure ℚ)).a₃) = 1 := by
    rw [ha₁,ha₃,one_mul,add_zero,hxe]
  have hh := odd_torsion_eq_of_close_of_gradient v ho h2 h₁ ha₂ h₃ ha₄ ha₆
    _ h hG ht (hg x hx) (hg y hy) hgrad
  rw [Point.some.injEq] at hh
  exact hn hh.1

set_option maxHeartbeats 550000 in
theorem nodal_two_square (v : Valuation (AlgebraicClosure ℚ) Γ₀) (h2 : v 2 < 1)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (g : (((AlgebraicClosure ℚ) ≃ₐ[ℚ] (AlgebraicClosure ℚ)))) (hg : ∀ z : (AlgebraicClosure ℚ), v z ≤ 1 → v (g z - z) < 1)
    (E : WeierstrassCurve ℚ) (ha₁ : (E.baseChange (AlgebraicClosure ℚ)).a₁ = 1) (ha₂ : v (E.baseChange (AlgebraicClosure ℚ)).a₂ ≤ 1)
    (ha₃ : (E.baseChange (AlgebraicClosure ℚ)).a₃ = 0) (ha₄ : v (E.baseChange (AlgebraicClosure ℚ)).a₄ ≤ 1)
    (ha₆ : v (E.baseChange (AlgebraicClosure ℚ)).a₆ ≤ 1)
    (P : GeometricPoint E) (hn : P ≠ 0) (ht : p • P = 0)
    (m : ℤ) (hm : Point.map (W' := E.toAffine) g.toAlgHom P = m • P) :
    (m : ZMod p)^2 = 1 := by
  cases P with
  | zero => exact (hn rfl).elim
  | some x y h =>
    by_contra hbad
    let W := E.toAffine.baseChange (AlgebraicClosure ℚ)
    let f := Point.map (W' := E.toAffine) g.toAlgHom
    have ho := hp.odd_of_ne_two (by omega)
    obtain ⟨hne,hx⟩ := moved_small v h2 hp ho g hg E ha₁ ha₂ ha₃ ha₄ ha₆ h ht hbad hm
    have hgx : v (g x) < 1 := by rw [inertia_preserves_value v g hg x]; exact hx
    have h₁ : W.a₁ = 1 := ha₁
    have h₃ : W.a₃ = 0 := ha₃
    have slope (t u : (AlgebraicClosure ℚ)) (h' : W.Nonsingular (W.addX (g x) x t) u)
        (ht' : p • Point.some _ _ h' = 0) (he' : f (Point.some _ _ h') = m • Point.some _ _ h') :
        v (t ^ 2 + t - W.a₂) < 1 := by
      have hx' := (moved_small v h2 hp ho g hg E ha₁ ha₂ ha₃ ha₄ ha₆ h' ht' hbad he').2
      have hh := v.map_add_lt (v.map_add_lt hx' hx) hgx
      rwa [show W.addX (g x) x t + x + g x = t ^ 2 + t - W.a₂ by
        simp only [addX,h₁]; ring] at hh
    let Q := Point.some x y h
    have eq : f Q = m • Q := hm
    have eq' : p • f Q = 0 := by rw [← map_nsmul,show p • Q = 0 from ht,map_zero]
    have pa : p • (f Q + Q) = 0 ∧ f (f Q + Q) = m • (f Q + Q) := by
      rw [nsmul_add,eq',show p • Q = 0 from ht,zero_add,map_add,eq,map_zsmul,smul_add,eq]
      exact ⟨rfl,rfl⟩
    have ps : p • (f Q - Q) = 0 ∧ f (f Q - Q) = m • (f Q - Q) := by
      rw [nsmul_sub,eq',show p • Q = 0 from ht,sub_zero,map_sub,eq,map_zsmul,smul_sub,eq]
      exact ⟨rfl,rfl⟩
    have hn' : g.toAlgHom x ≠ x := hne
    unfold f Q at pa ps
    rw [Point.map_some,Point.add_of_X_ne hn'] at pa
    rw [Point.map_some,sub_eq_add_neg,Point.neg_some,Point.add_of_X_ne hn'] at ps
    let U := W.slope (g x) x (g y) (W.negY x y)
    let V := W.slope (g x) x (g y) y
    have hu := slope U _ _ ps.1 ps.2
    have hv := slope V _ _ pa.1 pa.2
    have hy : 2*y+x ≠ 0 := by
      intro e
      have hy' : y = W.negY x y := by
        simp only [negY,h₁,h₃]
        linear_combination e
      have htwo : 2 • Q = 0 := by unfold Q; rw [two_nsmul,Point.add_self_of_Y_eq hy']
      let : Fact p.Prime := ⟨hp⟩
      have hord := addOrderOf_eq_prime ht hn
      exact (Nat.not_dvd_of_pos_of_lt (by decide : (0:ℕ) < 2) (by omega : 2 < p))
        (hord ▸ addOrderOf_dvd_of_nsmul_eq_zero htwo)
    have e : (U - V)*g (2*y+x) = (U + V + 1)*(2*y+x) := by
      simp only [U,V,slope_of_X_ne hne,negY,h₁,h₃,map_add,map_mul,map_ofNat]
      field_simp [sub_ne_zero.mpr hne]
      ring
    have ee := congrArg v e
    rw [map_mul,map_mul,inertia_preserves_value v g hg (2*y+x)] at ee
    exact slope_contradiction v h2 ha₂ hu hv (mul_right_cancel₀ ((map_ne_zero v).mpr hy) ee)

end Mazur8
end
