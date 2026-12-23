import Conjectures.TriangleLogSaving.Pf17.Masks
import Conjectures.TriangleLogSaving.Pf17.Counting
import Conjectures.TriangleLogSaving.Pf17.MajorArcs
import Conjectures.TriangleLogSaving.Pf17.MinorArcs
import Conjectures.TriangleLogSaving.Pf17.Summation
import Conjectures.TriangleLogSaving.Pf17.Transform
import Conjectures.TriangleLogSaving.Pf17.Stepanov
import Conjectures.TriangleLogSaving.Pf17.Translation

-- Join
noncomputable section
open scoped Classical
namespace PF
open Filter

theorem mask_reduction (hf : FixedMasks) (hr : Translated) : MaskBound := by
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hf, hr, params, cols_cover_nonempty (1/100) (by norm_num), minor_bound,
     prod_abs, vec_abs, ht.eventually (eventually_ge_atTop 4), eventually_ge_atTop 2]
    with X fixed transl param cover minor prod v hL hX
  obtain ⟨T,hT,size,hprime,colsT⟩ := cover
  obtain ⟨t,hlo,hhi,hdec,hbig⟩ := param
  let H : ℝ := 2^t
  have hl : 0 < Real.log X := by linarith
  have hsize : (T.card:ℝ) + 1 ≤ H := by
    have h : (T.card:ℝ) ≤ Real.log X := by
      refine size.trans ((div_le_iff₀ (by linarith [Real.log_two_gt_d9] :
        0 < 2*Real.log 2)).mpr ?_)
      nlinarith [Real.log_two_gt_d9]
    have h3 : Real.log X ≤ Real.log X ^ 3 := by
      simpa using pow_le_pow_right₀ (show 1 ≤ Real.log X by linarith) (show 1 ≤ 3 by decide)
    exact le_trans (by linarith) hbig
  have hp : 1 ≤ H := by linarith [Nat.cast_nonneg (α := ℝ) T.card]
  have ss := light_estimate X T 2200 H hp (by omega) hsize (by
    intro U _
    apply le_trans (fixed U)
    rw [pow_mul]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hhi _))
  have mm := minor T H hp hhi (fun p h => ⟨(hprime p h).1,(hprime p h).2.1⟩)
    (transl T size hprime)
  intro u hu
  have tot : ∀ n ∈ E X, u n ⊆ T := fun n hn => (hu n hn).trans (colsT n hn)
  obtain ⟨N,hN,large,near⟩ := ss u tot
  have sub : ∀ n ∈ N, u n ⊆ T := fun n hn => tot n (hN hn)
  have corr := band_shift (t := t) hT hN u sub prod mm
  have pv (q : ℕ) : |primes q| ≤ 1 := by unfold primes; split <;> norm_num
  have sq := high_corr hT hN u sub (box X u) (fun n hn => v n (hN hn) _) primes pv near corr
  rw [← Finset.sum_sdiff hN]
  exact le_trans (add_le_add_left large _) (finish_sum hl sq hdec hbig)

theorem conditional (hf : FixedMasks) (hr : Translated) : Desired := by
  obtain ⟨δ,c,hd,hc,hs⟩ := density pool_ok
  exact endgame hd hc hs (transfer (mask_reduction hf hr) wide_size weight_ok)

end PF
end

-- ArcFinal
namespace PF
open Filter
open scoped Classical

theorem num_goal : ArcGoal num := by
  intro D
  filter_upwards [arc_split (minorK (D+5)), major_arc (minorK (D+5)) D, minor_arc D]
    with X hs hmaj hmin
  intro α a b hab
  rcases hs α with h | h
  · exact hmaj α h a b hab
  · exact hmin α h a b hab

theorem uniform_fourier : FourierBound := by
  have h0 (X x : ℕ) : f0 X x = if X ≤ 4*x ∧ x ≤ X then signal X x else 0 := by
    unfold f0 signal weight
    split_ifs <;> first | rfl | grind
  intro D
  filter_upwards [arc_window (signal_goal num_goal) D] with X hX
  intro a b k
  simp_rw [h0]
  exact hX a b k

theorem complete_proof : Desired :=
  conditional (fixed_of_fourier uniform_fourier)
    (translated_of_local (ST.local_of_plus ST.plus_bound))

end PF
