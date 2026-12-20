import Conjectures.Erdos.P114.M0511
import Conjectures.Erdos.P114.M0669
import Conjectures.Erdos.P114.M0374
noncomputable section
open Complex Metric Polynomial Set
namespace EHP
theorem exists_centered_polynomial_for_target_line (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hc : IsCentered p) (w u : ℂ) (hu : ‖u‖=1) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree=p.natDegree ∧ IsCentered q ∧
      (∀ j : ℕ, 0<j → ‖q.coeff j‖=‖p.coeff j‖) ∧
      criticalValues q=(fun v => u⁻¹*(v-w)) '' criticalValues p ∧
      diam (criticalValues q)=diam (criticalValues p) ∧
      lineDeficit q=affineLineDeficit p w u := by
  have hu₀ : u≠0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq u (by omega : 0<p.natDegree)
  have hnorm : ‖a‖=1 := (pow_eq_one_iff_of_nonneg (norm_nonneg a) (by omega : p.natDegree≠0)).mp
    (by rw [←norm_pow,ha,hu])
  have ha₀ : a≠0 := norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)
  let f := p-C w
  let q := affineNormalizedPolynomial f a 0
  have hf : f.Monic := hp.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (by omega)))
  have hd : f.natDegree=p.natDegree := natDegree_sub_C
  refine ⟨q,affineNormalizedPolynomial_monic f hf a 0 ha₀,
    (affineNormalizedPolynomial_natDegree f a 0 ha₀).trans hd,
    affineNormalizedPolynomial_centered_zero f (isCentered_sub_C p hn hc w) a ha₀,?_,?_,?_,?_⟩
  · intro j hj
    simp [q,affineNormalizedPolynomial,f,comp_C_mul_X_coeff,coeff_C,hj.ne',norm_inv,norm_pow,hnorm]
  · have hv : criticalValues f=(fun v => v-w) '' criticalValues p := by
      simpa only [f,sub_eq_add_neg,←map_neg] using criticalValues_add_C p (-w)
    dsimp only [q]
    rw [criticalValues_affineNormalizedPolynomial f a 0 ha₀,hd,ha,hv,Set.image_image]
  · dsimp only [q]
    rw [criticalValues_diam_affineNormalizedPolynomial f a 0 ha₀,hnorm,one_pow,inv_one,one_mul]
    simpa only [f,sub_eq_add_neg,←map_neg] using criticalValues_diam_add_C p (-w)
  · have hdir : normalizedTargetDirection f.natDegree a u=1 := by
      simp [normalizedTargetDirection,hd,ha,hnorm,hu₀]
    have hs := affineLineDeficit_normalized f hf (by omega) a 0 0 u ha₀ hu
    rw [mul_zero,hdir,hnorm,inv_one,one_mul] at hs
    have hshift : affineLineDeficit f 0 u=affineLineDeficit p w u := by
      simpa only [f,sub_eq_add_neg,←map_neg,add_neg_cancel] using affineLineDeficit_add_C p (-w) w u
    exact (lineDeficit_eq_affine_zero_one q).trans (hs.trans hshift)
end EHP
