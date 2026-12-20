import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.FeeData
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Pyramid

/- SPDX-License-Identifier: Apache-2.0
Validate the integer upper bound by rescaling projective coordinates.
-/
open Finset
noncomputable section
namespace EXBrick.SW613.Cones

variable {n p r : ℕ}

def feeRoot (r : ℕ) : ℝ := (r : ℝ) / 10000000000000

theorem feeRoot_pos (hd : dataOK n p r = true) : 0 < feeRoot r := by
  exact div_pos (by exact_mod_cast (dataOK_spec hd).1) (by norm_num)

theorem feeRoot_le (hn : 0 < n) (hp : pointOK n p = true) (hd : dataOK n p r = true) :
    feeRoot r ^ (n+2) ≤ (point n p ⟨0,hn⟩ / 1000000)^2 *
      ∏ j : Fin n, (point n p j / 1000000) := by
  have ha := denom_pos hp
  have h : ((r : ℝ) * denom n p)^(n+2) ≤ (10000000:ℝ)^(n+2) *
      (numer n p 0:ℝ)^2 * ∏ j : Fin n, (numer n p j.val:ℝ) := by
    exact_mod_cast (dataOK_spec hd).2.2
  simp only [point, feeRoot, div_div, div_pow, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, div_mul_div_comm]
  rw [← pow_add, Nat.add_comm 2 n, div_le_div_iff₀ (by positivity) (by positivity),
    mul_pow, ← mul_assoc, ← mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (1000000:ℝ)^(n+2)))
  rw [show (10000000000000:ℝ) = 10000000 * 1000000 by norm_num, mul_pow]
  exact le_of_eq (by ring)

theorem feeD_eq (hn : 0 < n) (hp : pointOK n p = true) (hd : dataOK n p r = true) :
    Pyramid.D (point n p) ⟨0,hn⟩ = (feeX n p:ℝ) / (10000000000 * denom n p) := by
  have ha := denom_pos hp
  have hx := (dataOK_spec hd).2.1
  rw [feeX, Nat.cast_mul, feeGap, Nat.cast_sub hx]
  simp only [Pyramid.D, point, ← Finset.sum_div, Nat.cast_mul,
    feeTotal, feeSum_eq, Nat.cast_add, Nat.cast_sum, Nat.cast_ofNat]
  field_simp
  ring

theorem feeT_eq (hn : 0 < n) (hp : pointOK n p = true) :
    Pyramid.T (point n p) ⟨0,hn⟩ = (feeY n p:ℝ) / (10000000000 * denom n p) := by
  have ha := denom_pos hp
  simp only [Pyramid.T, point, feeY, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

theorem feeD_near (hn : 0 < n) (hp : pointOK n p = true) (hd : dataOK n p r = true)
    (h : 100 * feeGap n p ≤ 99 * numer n p 0) :
    Pyramid.D (point n p) ⟨0,hn⟩ ≤ 0.99 * (point n p ⟨0,hn⟩ / 1000000) := by
  have ha := denom_pos hp
  have h' : (100:ℝ) * feeGap n p ≤ 99 * (numer n p 0:ℝ) := by exact_mod_cast h
  rw [feeD_eq hn hp hd, feeX, Nat.cast_mul, point]
  norm_num
  field_simp
  linarith

variable {ps roots : Fin (n+1) → ℕ}

theorem feeMod_eq (ps roots : Fin (n+1) → ℕ) :
    (∏ i, (denom n (ps i):ℝ)) * (∏ i, feeRoot (roots i)) =
      (feeMod n ps roots:ℝ) / 10000000000000^(n+1) := by
  simp only [feeRoot, Finset.prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
    ← mul_div_assoc, feeMod, feeProd_eq, feeZ, Nat.cast_prod, Nat.cast_mul, prod_mul_distrib]

theorem feeSumTop_eq (hp : ∀ i, pointOK n (ps i) = true)
    (hd : ∀ i, dataOK n (ps i) (roots i) = true) (top : ℕ → ℕ → ℕ) :
    (∑ i, (top n (ps i):ℝ) / (10000000000 * denom n (ps i)) / feeRoot (roots i)) =
      1000 * (feeSumTop n ps roots top:ℝ) / feeMod n ps roots := by
  simp only [feeSumTop, feeSum_eq, Nat.cast_sum, Nat.cast_mul, mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ha := denom_pos (hp i)
  have hr : 0 < (roots i:ℝ) := by exact_mod_cast (dataOK_spec (hd i)).1
  have hm : 0 < (feeMod n ps roots:ℝ) := by exact_mod_cast feeMod_pos hp hd
  have he : (denom n (ps i):ℝ) * roots i *
      ((feeMod n ps roots / feeZ n (ps i) (roots i):ℕ):ℝ) = (feeMod n ps roots:ℝ) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← feeZ, Nat.mul_div_cancel' (feeZ_dvd ps roots i)]
  rw [feeRoot]
  field_simp
  rw [← he]
  ring

theorem feeDen_pos (b : Bool) (x y : ℕ) (hy : 0 < y) : 0 < feeDen b x y := by
  cases b <;> simp only [feeDen, Bool.false_eq_true, ite_false, ite_true] <;> omega

def feeChoice (b : Bool) (A B : ℝ) : Prop :=
  (A = 0 ∧ B = 1.126) ∨ (A = 2.005 ∧ B = 0.0045) ∨
    (b = true ∧ ∃ q : ℝ, 0 ≤ q ∧ A = 2.005 / (1+q)^2 ∧
       B = 2.005*q^2 / (1+q)^2 + 0.0045)

theorem fee_choice (b : Bool) (x y : ℕ) (hy : 0 < y) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ feeChoice b A B ∧
      2000 * (A * x + B * y) = (feeNum b x y:ℝ) / feeDen b x y := by
  have hr : 0 < (y:ℝ) := by exact_mod_cast hy
  have hb : 0 < (feeDen b x y:ℝ) := by exact_mod_cast feeDen_pos b x y hy
  by_cases hh : feeLin b x y ≤ 2252*y*feeDen b x y
  · rw [feeNum, min_eq_left hh]
    cases b with
    | false =>
      refine ⟨2.005,0.0045,by norm_num,by norm_num,Or.inr (Or.inl ⟨rfl,rfl⟩),?_⟩
      norm_num [feeLin,feeDen]
      ring
    | true =>
      let q := (x:ℝ)/y
      have hq : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) hr.le
      refine ⟨2.005/(1+q)^2,2.005*q^2/(1+q)^2 + 0.0045,by positivity,by positivity,
        Or.inr (Or.inr ⟨rfl,q,hq,rfl,rfl⟩),?_⟩
      have hxy : 0 < (x:ℝ) + y := by positivity
      have e : 1 + q = ((x:ℝ)+y)/y := by dsimp [q]; field_simp; ring
      rw [e]
      norm_num [feeLin,feeDen,q]
      field_simp
      ring
  · refine ⟨0,1.126,le_rfl,by norm_num,Or.inl ⟨rfl,rfl⟩,?_⟩
    rw [feeNum, min_eq_right (le_of_not_ge hh), Nat.cast_mul, Nat.cast_mul]
    field_simp
    norm_num
    <;> ring

theorem feeRound_bound (n det M top bot : ℕ) (hM : 0 < M) (hb : 0 < bot) :
    ((top:ℝ) * det * 10000000000000^(n+1)) /
      (bot * 2 * (M:ℝ)^2 * 1000000^n * (n+1).factorial) ≤
      (feeRound n det M top bot:ℝ) / 10^18 := by
  let a := top * det * 10000000000000^(n+1)
  let d := bot * 2 * M^2 * 1000000^n * (n+1).factorial
  have hd : 0 < d := by
    have := Nat.factorial_pos (n+1)
    dsimp [d]
    positivity
  have h : a * 1000000000000000000 < feeRound n det M top bot * d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have he : (0:ℝ) < d := by exact_mod_cast hd
  have hs : (1000000000000000000:ℝ) = 10^18 := by norm_num
  have hh : (a:ℝ) / d ≤ (feeRound n det M top bot:ℝ) / 1000000000000000000 := by
    rw [div_le_div_iff₀ he (by norm_num)]
    exact_mod_cast h.le
  rw [hs] at hh
  simpa only [a, d, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using hh

theorem fee_reduce (m det M top bot : ℕ) {C V D G : ℝ} (hM : 0 < M) (hb : 0 < bot)
    (hD : 0 < D) (hG : 0 < G)
    (hC : C = (top:ℝ) / (bot * 2 * (M:ℝ)))
    (hDG : D * G = (M:ℝ) / 10000000000000^(m+1)) (hV : V ≤ det / D) :
    C * V / G / 1000000^m ≤
      ((m+1).factorial:ℝ) * ((feeRound m det M top bot:ℝ) / 10^18) := by
  have hf : 0 < ((m+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hc : 0 ≤ C := by rw [hC]; positivity
  rw [← div_le_iff₀' hf]
  apply le_trans _ (feeRound_bound m det M top bot hM hb)
  apply le_trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV hc) hG.le)
      (by positivity : 0 ≤ (1000000:ℝ)^m)) hf.le)
  have e : C * ((det:ℝ) / D) / G = C * det / (D*G) := by
    rw [← mul_div_assoc, div_div]
  rw [e, hDG, hC]
  apply le_of_eq
  field_simp
  <;> ring

theorem fee_sum_exact (hn : 0 < n) (hp : ∀ i, pointOK n (ps i) = true)
    (hd : ∀ i, dataOK n (ps i) (roots i) = true) (A B : ℝ) (top bot : ℕ)
    (he : 2000 * (A * feeSumTop n ps roots feeX + B * feeSumTop n ps roots feeY) =
      (top:ℝ) / bot) (hb : 0 < bot) :
    (∑ i, (A * Pyramid.D (point n (ps i)) ⟨0,hn⟩ +
      B * Pyramid.T (point n (ps i)) ⟨0,hn⟩) / feeRoot (roots i)) =
      (top:ℝ) / (bot * 2 * (feeMod n ps roots:ℝ)) := by
  have hm : 0 < (feeMod n ps roots:ℝ) := by exact_mod_cast feeMod_pos hp hd
  have hb' : (0:ℝ) < bot := by exact_mod_cast hb
  have split (a b c : ℝ) : (a+b)/c = a/c+b/c := by simp only [div_eq_mul_inv, add_mul]
  simp only [fun i => feeD_eq hn (hp i) (hd i), fun i => feeT_eq hn (hp i),
    split, mul_div_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [feeSumTop_eq hp hd feeX, feeSumTop_eq hp hd feeY]
  rw [eq_div_iff hb'.ne'] at he
  rw [← he]
  field_simp
  <;> ring

def locus (n : ℕ) (ps : Fin (n+1) → ℕ) : Set (Fin (n+2) → ℝ) :=
  {z | ∃ (u X : Fin n → ℝ) (t h r : ℝ),
    let Δ := 0.613 - (∑ i, u i) - 2*t
    (∀ i, 0.01 ≤ u i ∧ u i ≤ 0.204318) ∧
    (∀ i : Fin n, i.val = 0 → u i = t) ∧ 0 ≤ Δ ∧
    (∀ i, X i ≤ 1000000*u i ∧ 1000000*u i ≤ X i+0.0001) ∧
    0 < r ∧ 0 < h ∧ h ≤ r * (High.fee t Δ * t^2) ∧
    r^(n+2) * (t^2 * ∏ i, u i) ≤ 1 ∧ z = Pyramid.point h r X ∧
    Hull (fun i => point n (ps i)) X}

theorem fee_subset (hn : 0 < n) (hp : ∀ i, pointOK n (ps i) = true)
    (hd : ∀ i, dataOK n (ps i) (roots i) = true)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : feeChoice (feeNear n ps) A B) :
    locus n ps ⊆ Pyramid.plot (fun i => point n (ps i))
      (fun i => A * Pyramid.D (point n (ps i)) ⟨0,hn⟩ +
        B * Pyramid.T (point n (ps i)) ⟨0,hn⟩) (fun i => feeRoot (roots i)) := by
  intro z hz
  obtain ⟨u,X,t,h,ρ,hu,hu0,hΔ,hX,hρ,hh,hfee,hpow,rfl,hHull⟩ := hz
  have hg := fun i => feeRoot_pos (hd i)
  have hv : ∀ i j, 0 ≤ point n (ps i) j :=
    fun i _ => div_nonneg (Nat.cast_nonneg _) (denom_pos (hp i)).le
  have hD (i) : 0 ≤ Pyramid.D (point n (ps i)) ⟨0,hn⟩ := by
    rw [feeD_eq hn (hp i) (hd i)]
    positivity
  have hr := fun i => feeRoot_le hn (hp i) (hd i)
  rcases hc with ⟨rfl,rfl⟩ | he
  · simp only [zero_mul,zero_add]
    exact Pyramid.locus_coarse hn (fun i => point n (ps i)) (fun i => feeRoot (roots i))
      hg hv hD hr u X t h ρ hu hu0 hΔ hX hρ hh hfee hpow hHull
  · refine Pyramid.locus_plot hn (fun i => point n (ps i)) (fun i => feeRoot (roots i))
      A B hg hv hD hr ha hb ?_ u X t h ρ hu hu0 hΔ hX hρ hh hfee hpow hHull
    exact he.imp_right fun hnear =>
      ⟨fun i => feeD_near hn (hp i) (hd i) (feeNear_spec hnear.1 i), hnear.2⟩

open MeasureTheory
open scoped ENNReal

theorem fee_volume_cancel (m : ℕ) {W : ℝ≥0∞} {P R : ℝ}
    (hW : ((m+2).factorial:ℝ≥0∞) * W ≤ ENNReal.ofReal P)
    (hP : P ≤ ((m+1).factorial:ℝ) * R) :
    ((m+2:ℕ):ℝ≥0∞) * W ≤ ENNReal.ofReal R := by
  have hf : ((m+1).factorial:ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (m+1)).ne'
  apply (ENNReal.mul_le_mul_iff_right hf (by simp)).mp
  have h := hW.trans (ENNReal.ofReal_le_ofReal hP)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    Nat.factorial_succ (m+1), Nat.cast_mul, mul_comm ((↑(m+1+1:ℕ)):ℝ≥0∞),
    mul_assoc] at h
  exact h

theorem simplex_fee (hn : 0 < n) (ps roots : Fin (n+1) → ℕ) (det : ℕ)
    (hp : ∀ i, pointOK n (ps i) = true)
    (hd : ∀ i, dataOK n (ps i) (roots i) = true)
    (hv : |(Volume.affine (fun i => point n (ps i))).det| ≤
      (det:ℝ) / ∏ i, (denom n (ps i):ℝ)) :
    ((n+2:ℕ):ℝ≥0∞) * volume (locus n ps) ≤
      ENNReal.ofReal ((feeWord n ps roots det:ℝ) / 10^18) := by
  let x := feeSumTop n ps roots feeX
  let y := feeSumTop n ps roots feeY
  let b := feeNear n ps
  have hy : 0 < y := feeY_pos hp hd
  obtain ⟨A,B,ha,hb,hc,he⟩ := fee_choice b x y hy
  let price := fun i => A * Pyramid.D (point n (ps i)) ⟨0,hn⟩ +
      B * Pyramid.T (point n (ps i)) ⟨0,hn⟩
  have hprice (i) : 0 ≤ price i := by
    dsimp [price]
    rw [feeD_eq hn (hp i) (hd i), feeT_eq hn (hp i)]
    positivity
  have hg (i) := feeRoot_pos (hd i)
  have hvol := Pyramid.plot_volume (fun i => point n (ps i)) price
    (fun i => feeRoot (roots i)) hprice hg
  have hsub := measure_mono (μ:=volume) (fee_subset hn hp hd ha hb hc)
  have hv' := (mul_le_mul_of_nonneg_left hsub
    (bot_le : (0:ℝ≥0∞) ≤ (↑(n+2).factorial:ℝ≥0∞))).trans hvol
  have hbot := feeDen_pos b x y hy
  have hsum := fee_sum_exact hn hp hd A B (feeNum b x y) (feeDen b x y) he hbot
  have hbound := fee_reduce n det (feeMod n ps roots) (feeNum b x y) (feeDen b x y)
    (feeMod_pos hp hd) hbot (Finset.prod_pos fun i _ => denom_pos (hp i))
    (Finset.prod_pos fun i _ => hg i) hsum (feeMod_eq ps roots) hv
  exact fee_volume_cancel n hv' hbound

end EXBrick.SW613.Cones
end

