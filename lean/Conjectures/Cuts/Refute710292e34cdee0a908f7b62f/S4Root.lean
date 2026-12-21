import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Probability
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Support
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Finish
noncomputable section
open MeasureTheory Filter Finset V17
open scoped Classical
namespace SM4

lemma single_done : SingleEst := by
  obtain ⟨C,hC,he⟩ := exists_ratio_integral_le
  exact ⟨C,hC,fun r hr hr' => he r ⟨hr,hr'⟩⟩

lemma product_done : ProductEst := productEst_of_singleEst_zetaEst single_done zeta_done

lemma kernels_done : TestEst ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ K in atTop, KernelGoal K C :=
  lineEst_imp_testEst_kernelGoal (lineEst_of_dist_product dist_done product_done)

lemma band_done : BandEst := bandEst_of_zetaEst zeta_done

lemma zetaPt_re_large {l : ℕ} (hl : 2 ≤ l) (k : ℤ) : 1 ≤ (zetaPt l k).re := by
  simp only [zetaPt,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
    Complex.I_im,Complex.ofReal_im,zero_mul,one_mul,sub_zero,add_zero]
  exact one_le_pow₀ (show 1 ≤ (l:ℝ) by exact_mod_cast (show 1 ≤ l by omega))

lemma root_bessel_done (ht : TailLogEst) : RootBessel := by
  intro δ hδ
  have hd : 0 < δ/3 := by positivity
  have he : ∀ᶠ l : ℕ in atTop, Real.exp (-(l:ℝ)) ≤ δ/3 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (-Real.log (δ/3)))] with l hl
    simpa only [Real.exp_log hd] using Real.exp_le_exp.mpr (neg_le.mp hl)
  filter_upwards [eventually_ge_atTop 2,he,tilt_bessel_of_good_events,band_done,ht _ hd]
    with l hl hex hb hband htail
  filter_upwards [eventually_ge_atTop 2,hband,htail,noise_bad_eventually l hd,
      Rtilt_bad_eventually l,tilt_join_eventually l,band_q_cube_eventually l]
    with K hk hbandK htK hnK hrK hjK hcK
  have hbad := (measureReal_union_le (μ := μ K) _ _).trans (add_le_add hrK htK)
  have hbad' := (measureReal_union_le (μ := μ K) _ _).trans (add_le_add hbad hnK)
  refine (measureReal_mono ?_).trans (hbad'.trans (by linarith))
  intro x hx
  rcases hx with ⟨hx,hlt⟩
  by_contra hno
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_lt,not_exists,
    not_and] at hno
  obtain ⟨⟨hm,hta⟩,hn⟩ := hno
  obtain ⟨hc,hj,hne⟩ := hjK x
  exact hlt.not_ge (hb K x hm hta hn hcK.2 hx hc (fun k h => hj k (hn k h))
    hbandK.2.1 hbandK.2.2 (fun k _ => (hne k).1) (fun k _ => (hne k).2)
    (fun k _ => prodL_ne_zero hk x (zetaPt_re_large hl k)) (D_ne_zero hk x))

end SM4
end
