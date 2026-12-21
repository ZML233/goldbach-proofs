import Conjectures.Goldbach.FcxSquareSmall.Solution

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

private lemma two_point_log : log (8/5 : ℝ) ≤ 470004/1000000 := by
  have h := (enclose 8 5 470003627 470003632 (by decide) (by decide +kernel)).2
  norm_num at h
  linarith only [h]

private lemma root_shortDominant {a u r : ℝ} (hu : 0 < u) (ha : 0 ≤ a) (hle : 4096*a ≤ u)
    (hr : 0 < r) (he : r^3 = 3*a^(2/3:ℝ)*r + 2*(a+2*u)) :
    log r / 2 ≤ log u / 6 + 0.235002 := by
  let t := u^(1/3:ℝ)
  have ht : 0 < t := by unfold t; positivity
  have ht3 : t^3 = u := by
    rw [show t = u ^ (((3:ℕ):ℝ)⁻¹) by simp [t]]
    exact rpow_inv_natCast_pow hu.le (by decide)
  have ha₂ : a^(2/3:ℝ) ≤ (t/16)^2 := by
    have h : a ≤ (t/16)^3 := by rw [div_pow,ht3]; linarith only [hle]
    have hd : 0 ≤ t/16 := by positivity
    have hh := rpow_le_rpow ha h (by norm_num : (0:ℝ) ≤ 2/3)
    rw [← rpow_natCast_mul hd] at hh
    norm_num at hh
    exact hh
  have hl : r ≤ 8/5*t := by
    by_contra! h₀
    have hp : 0 < (r-8/5*t)*(r^2+8/5*t*r+((8/5:ℝ)^2-3/256)*t^2) :=
      mul_pos (by linarith) (by positivity)
    linarith only [hp,he,ht3,hu,hle,mul_le_mul_of_nonneg_right ha₂ hr.le]
  have hl' := log_le_log hr hl
  rw [log_mul (by norm_num) ht.ne'] at hl'
  have ht' : log u = 3*log t := by rw [← ht3,log_pow,Nat.cast_ofNat]
  linarith only [hl',ht',two_point_log]

variable {t u v l : ℕ} {X Y' : ℤ}

lemma Signed.shortDominant (hs : Signed t u v X Y') (he : t+u=v) (hle : 4096*t ≤ u)
    {x y : ℂ} (hx : x^2 = X) (hy : y^2 = Y') :
    termInfinity (x+y) (x-y) ≤ log u / 6 + 0.235002 := by
  have h₀ := hs.sum.b_pos
  have hp : (0:ℝ) < u := by exact_mod_cast h₀
  have e : (v:ℝ)+u = t+2*(u:ℝ) := by rw [← he,Nat.cast_add];ring
  have h := Y_cube x y
  rw [hs.norm_diff hx hy,hs.norm_left hx,hs.norm_right hy,e] at h
  exact root_shortDominant hp (Nat.cast_nonneg _) (by exact_mod_cast hle)
    (Y_pos (by rw [hs.norm_left hx,hs.norm_right hy];positivity)) h

theorem signature_shortDominant (hs : Signed t u v X Y') (hnr : ¬ IsSquare (-3*X*Y'))
    (he : t+u=v) (hle : 4096*t ≤ u) (ft : Full 3 t) (fu : Full 11 u) (fv : Full 2 v) (hl : Carrier u l) :
    0.18213 * log u - 0.12506 * log l + dyadicBonus u * log 2 - triadicCost u * log 3
      < log u / 6 + 24100/300000 := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 2 by decide)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y':Qbar) (show 0 < 2 by decide)
  obtain ⟨w,hw⟩ := hex.exists_root Qbar
  have hn := hs.branch_ne (by decide) hx hy
  have hm : primeSum (targetIso u l) ≤ log u/6 + 0.235002 + log 3/4 + CoverIso.first.fee := by
    refine isolated_comparison w (fun _ : Unit => x+y) (fun _ => x-y) _ _ hw (fun _ => hn) ?_
      (target_sum u l).fin ?_ ?_
    · intro _ z hz
      exact Quadratic.dIso hw hnr hs.ne hx hy ((eq_div_iff hn.2).mp hz)
    · intro σ
      simp only [map_add,map_sub,Fintype.sum_unique,Fintype.card_unit,Nat.cast_one,one_mul]
      exact hs.shortDominant he hle (x := σ x) (y := σ y)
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

/-
SPDX-License-Identifier: Apache-2.0
Absolute bounds, including the improvements at primes two and three.
-/

noncomputable section
namespace ShortGrid
open Real OrderTriple OAI.NumberTheory.Beal

variable {x y z p : ℕ}

def ceiling (z : ℕ) : ℝ :=
  24100 + (if 3 ∣ z then 28392 else 75000)*log 3 -
  (if 2 ∣ z then 17664 else 0)*log 2

def Tight (p z : ℕ) : Prop := (4639*(p:ℝ)-37518)*log z < ceiling z

theorem estimate (he : y^3+z^p=x^2) (hle : 4096*y^3 ≤ z^p) (hp : 11 ≤ p)
    (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : x.Coprime y) (hxz : x.Coprime z) (hyz : y.Coprime z) :
    Tight p z := by
  have hx' : 0 < x := by omega
  have hy' : 0 < y := by omega
  have hz' : 0 < z := by omega
  let X : ℤ := ↑(x^2:ℕ)
  let Z : ℤ := ↑(z^p:ℕ)
  have hs : Signed (y^3) (z^p) (x^2) X Z := by
    refine ⟨⟨pow_pos hy' _,pow_pos hz' _,pow_pos hx' _,
      (hyz.pow_left _).pow_right _,(hxz.symm.pow_left _).pow_right _,
      (hxy.symm.pow_left _).pow_right _,by omega⟩,?_,?_,?_⟩
    · unfold X; omega
    · unfold Z; omega
    unfold X Z; omega
  have hn : ¬ IsSquare (-3*X*Z) := by
    rintro ⟨v,hv⟩
    have hneg : -3 * X * Z < 0 := by
      unfold X Z
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by decide) (by positivity)) (by positivity)
    exact (not_lt_of_ge (mul_self_nonneg v)) (hv ▸ hneg)
  have hl : Carrier (z^p) z := ⟨hz',fun _ hq hd => hq.dvd_of_dvd_pow hd⟩
  have hh := signature_shortDominant hs hn he hle (Full.pow hy' 3)
    ((Full.pow hz' p).mono hp) (Full.pow hx' 2) hl
  have h₂ : 2 ∣ z^p ↔ 2 ∣ z :=
    ⟨Nat.prime_two.dvd_of_dvd_pow,fun h => dvd_pow h (by omega)⟩
  have h₃ : 3 ∣ z^p ↔ 3 ∣ z :=
    ⟨Nat.prime_three.dvd_of_dvd_pow,fun h => dvd_pow h (by omega)⟩
  rw [Nat.cast_pow,log_pow,dyadicBonus,triadicCost] at hh
  simp only [h₂,h₃] at hh
  unfold Tight ceiling
  split_ifs at hh ⊢ <;> linarith only [hh]

theorem Tight.general (h : Tight p z) : inRange true p z := by
  refine h.trans_le ?_
  unfold ceiling limitIso
  simp only [ite_true]
  linarith only [log_two_gt_d9]

lemma lower (hp : 11 ≤ p) (hz : 1 < z) (h : Tight p z) : 13511 * log z < ceiling z := by
  have ha : (11:ℝ) ≤ p := by exact_mod_cast hp
  have hb : (0:ℝ) ≤ log z := log_nonneg (by exact_mod_cast hz.le)
  unfold Tight at h
  linarith only [h,mul_le_mul_of_nonneg_right ha hb]

lemma edge (hp : 11 ≤ p) (hz : 1 < z) (h : Tight p z) :
    z ≤ 3000 := by
  by_contra! hn
  have h₀ : 8006700843/1000000000 ≤ log 3001 := by
    simpa only [Int.cast_ofNat,Nat.cast_ofNat,Int.cast_one,Nat.cast_one,div_one] using
      (enclose 3001 1 8006700843 8006700848 (by decide) (by decide +kernel)).1
  have ht' : log 3001 ≤ log (z:ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast (show 3001 ≤ z from hn))
  have hu := lower hp hz h
  unfold ceiling at hu
  split_ifs at hu <;> linarith only [ht',hu,h₀,log_two_gt_d9,log_three_lt_d9]

lemma edge_three (hp : 11 ≤ p) (hz : 1 < z) (h : Tight p z) (ht : 3 ∣ z) :
    z ≤ 100 := by
  by_contra! hn
  have h₀ : 4615120514/1000000000 ≤ log 101 := by
    simpa only [Int.cast_ofNat,Nat.cast_ofNat,Int.cast_one,Nat.cast_one,div_one] using
      (enclose 101 1 4615120514 4615120519 (by decide) (by decide +kernel)).1
  have ht' : log 101 ≤ log (z:ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast (show 101 ≤ z from hn))
  have hu := lower hp hz h
  unfold ceiling at hu
  simp only [ht,↓reduceIte] at hu
  split_ifs at hu <;> linarith only [ht',hu,h₀,log_two_gt_d9,log_three_lt_d9]

end ShortGrid
end
