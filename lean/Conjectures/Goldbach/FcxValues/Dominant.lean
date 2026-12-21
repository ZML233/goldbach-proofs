import Conjectures.Goldbach.FcxSquareSmall.Solution

/-
Adapted from Conjectures.Goldbach.FcxSquareSum.Dominant.
-/

/-
SPDX-License-Identifier: Apache-2.0
The height of the degree-six fibre when the sum is the square.
Uses the OpenAI OrderTriple archimedean identity and the isolated
comparison of FcxSquareSmall.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape

private lemma two_point_log : log (11777/5000 : ℝ) ≤ 856711/1000000 := by
  have h := (enclose 11777 5000 856710563 856710566 (by decide) (by decide +kernel)).2
  norm_num at h
  linarith only [h]

private lemma root_dominant {a u r : ℝ} (hu : 0 < u) (ha : 0 ≤ a) (hle : a ≤ u)
    (hr : 0 < r) (he : r^3 = 3*a^(2/3:ℝ)*r + 2*(a+2*u)) :
    log r / 2 ≤ log u / 6 + 0.428356 := by
  let t := u^(1/3:ℝ)
  have ht : 0 < t := by unfold t; positivity
  have ht3 : t^3 = u := by
    rw [show t = u ^ (((3:ℕ):ℝ)⁻¹) by simp [t]]
    exact rpow_inv_natCast_pow hu.le (by decide)
  have ha₂ : a^(2/3:ℝ) ≤ t^2 := by
    unfold t
    rw [← rpow_mul_natCast hu.le]
    norm_num
    exact rpow_le_rpow ha hle (by norm_num)
  have hl : r ≤ 11777/5000*t := by
    by_contra! h₀
    have hp : 0 < (r-11777/5000*t)*(r^2+11777/5000*t*r+((11777/5000:ℝ)^2-3)*t^2) :=
      mul_pos (by linarith) (by positivity)
    linarith only [hp,he,ht3,hu,hle,mul_le_mul_of_nonneg_right ha₂ hr.le]
  have hl' := log_le_log hr hl
  rw [log_mul (by norm_num) ht.ne'] at hl'
  have ht' : log u = 3*log t := by rw [← ht3,log_pow,Nat.cast_ofNat]
  linarith only [hl',ht',two_point_log]

variable {t u v l : ℕ} {X Y' : ℤ}

lemma Signed.dominant (hs : Signed t u v X Y') (he : t+u=v) (hle : t ≤ u)
    {x y : ℂ} (hx : x^2 = X) (hy : y^2 = Y') :
    termInfinity (x+y) (x-y) ≤ log u / 6 + 0.428356 := by
  have h₀ := hs.sum.b_pos
  have hp : (0:ℝ) < u := by exact_mod_cast h₀
  have e : (v:ℝ)+u = t+2*(u:ℝ) := by rw [← he,Nat.cast_add];ring
  have h := Y_cube x y
  rw [hs.norm_diff hx hy,hs.norm_left hx,hs.norm_right hy,e] at h
  exact root_dominant hp (Nat.cast_nonneg _) (by exact_mod_cast hle)
    (Y_pos (by rw [hs.norm_left hx,hs.norm_right hy];positivity)) h

theorem signature_dominant (hs : Signed t u v X Y') (hnr : ¬ IsSquare (-3*X*Y'))
    (he : t+u=v) (hle : t ≤ u) (ft : Full 3 t) (fu : Full 11 u) (fv : Full 2 v) (hl : Carrier u l) :
    0.18213 * log u - 0.12506 * log l + dyadicBonus u * log 2 - triadicCost u * log 3
      < log u / 6 + 82070/300000 := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 2 by decide)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y':Qbar) (show 0 < 2 by decide)
  obtain ⟨w,hw⟩ := hex.exists_root Qbar
  have hn := hs.branch_ne (by decide) hx hy
  have hm : primeSum (targetIso u l) ≤ log u/6 + 0.428356 + log 3/4 + CoverIso.first.fee := by
    refine isolated_comparison w (fun _ : Unit => x+y) (fun _ => x-y) _ _ hw (fun _ => hn) ?_
      (target_sum u l).fin ?_ ?_
    · intro _ z hz
      exact Quadratic.dIso hw hnr hs.ne hx hy ((eq_div_iff hn.2).mp hz)
    · intro σ
      simp only [map_add,map_sub,Fintype.sum_unique,Fintype.card_unit,Nat.cast_one,one_mul]
      exact hs.dominant he hle (x := σ x) (y := σ y)
        (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])
    · intro p σ
      refine ⟨fun _ => targetIso u l p,fun _ => ?_,by simp⟩
      rw [map_add,map_sub]
      exact localIso_bound hs ft fu fv hl p (hw.map σ)
        (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])
  rw [(target_sum u l).eq] at hm
  linarith only [hm, feeIso_lt .first,log_two_lt_d9,log_three_lt_d9]

end OrderTriple
end
