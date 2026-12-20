import Conjectures.Goldbach.SieveParity2cReflectedChowlaWindow.Strong
import Conjectures.Goldbach.SieveParity2cReflectedChowlaWindow.Reduction

/-
Adapted under Apache-2.0 from caciniep (CacinieP), CGandGameEngineLearner/goldbach-proofs.
lean/Conjectures/SieveParity/SignedTitchmarshGrhClosure.lean
Commit 9ceab88e854e5bfe7d77d07ac1ac39e82c2204fa.
This file also uses the subdivision method from the shifted prime window proof.
-/

/- Freeze a strict window test at a slice endpoint. A smooth factor
of the first coordinate can then be grouped with the other coordinates.
Both resulting variables are large away from a controlled exceptional set. -/
open scoped BigOperators Classical
open Finset
noncomputable section
namespace ReflectedWindow

open Filter
variable {k H u r d n m U w : ℕ} {x z σ ρ A E : ℝ} {c : ℕ → ℝ} {P : ℕ → Prop}

def station (x : ℝ) (U : ℕ) (c : ℕ → ℝ) := conv (gated x 2 U c) (parity false)

lemma station_eq (H : ℕ) (x : ℝ) (U : ℕ) (c : ℕ → ℝ) (n : ℕ) :
    station x U c n = frozen false 0 H 0 ∅ ∅ (gated x 2 U c) n := by
  have he (n) : picked 0 H 0 ∅ ∅ n := by simp [picked,smallestK,B_hit]
  unfold station conv frozen
  simp only [he,ite_true]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma coeff_station (Y : Fin (k+1) → ℝ) (i : Fin (k+1)) (hu : u ≤ H) :
    coeff (windows H Y 2) u = station (Y i) u (coeff (others (windows H Y 2) i)) u := by
  rw [coeff_at _ (windows_pos _ _ _) i,station,conv]
  refine sum_congr rfl fun d hd => ?_
  rw [atom,windows,gated]
  by_cases h : cutAt (Y i) 2 u d
  · rw [ite_eq_left ((cutAt_divisor hu hd).mpr h),ite_eq_left h,mul_comm]
    rfl
  · rw [ite_eq_right (mt (cutAt_divisor hu hd).mp h),ite_eq_right h,zero_mul,zero_mul]

lemma coeff_support (hk : 1 ≤ k) (Y : Fin (k+1) → ℝ) (i : Fin (k+1))
    (hy : ∀ i, (H : ℝ)^σ ≤ Y i) (n : ℕ) (hn : (n : ℝ) ≤ (H : ℝ)^σ) :
    coeff (others (windows H Y 2) i) n = 0 := by
  unfold coeff
  refine sum_eq_zero fun m hm => ?_
  obtain ⟨hm,hv⟩ := mem_fibre.mp hm
  let j : Fin k := ⟨0,hk⟩
  have hh := mem_window.mp (mem_choices.mp hm j)
  have hp := valT_pos (others_pos (windows_pos H Y 2) i) hm
  have h1 := Nat.le_of_dvd hp (dvd_valT m j)
  rw [hv] at h1
  exact (not_lt_of_ge ((Nat.cast_le.mpr h1).trans (hn.trans (hy (i.succAbove j)))) hh.2.1).elim

def regroup (z x : ℝ) (U : ℕ) (c : ℕ → ℝ) :=
  conv (gated x 2 U c) (conv (roughOne z) (parity false))

lemma regroup_exact (z x : ℝ) (U : ℕ) (c : ℕ → ℝ) :
    conv (roughMu z) (regroup z x U c) = station x U c := by
  have he : conv (roughMu z) (conv (roughOne z) (parity false)) = parity false := by
    ext n
    by_cases hn : n = 0
    · subst n; simp [conv,parity]
    exact rough_cancel z _ (Nat.pos_of_ne_zero hn)
  rw [regroup,conv_comm (gated _ _ _ _),← conv_assoc,he,station,conv_comm]

lemma regroup_tau (hc : ∀ d, |c d| ≤ (tauK k d : ℝ)) (z x : ℝ) (U n : ℕ) :
    |regroup z x U c n| ≤ (tauK (k+1) n : ℝ) := by
  refine conv_tau (i := k) (j := 1) (fun d _ => abs_gated hc x 2 U d) ?_ n
  intro d hd
  rw [rough_conv_parity z false hd.ne' (by simp)]
  split
  · exact parity_tau _ _
  · simp

lemma regroup_low (z x : ℝ) (U : ℕ)
    (hc : ∀ d : ℕ, (d : ℝ) ≤ (H : ℝ)^σ → c d = 0)
    (n : ℕ) (hn : (n : ℝ) ≤ (H : ℝ)^σ) : regroup z x U c n = 0 := by
  unfold regroup conv
  refine sum_eq_zero fun d hd => ?_
  have h0 := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
  have hle := Nat.le_of_dvd h0 (Nat.dvd_of_mem_divisors hd)
  simp [gated,hc d ((Nat.cast_le.mpr hle).trans hn)]

lemma trunc_mul (hm : m ≤ truncAt H σ) (hs : n ≤ truncAt H σ) :
    (m : ℝ) * (n : ℝ) ≤ (H : ℝ)^σ := by
  have hx : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have h1 := (Nat.cast_le (α := ℝ) |>.mpr hm).trans (Nat.floor_le (by positivity))
  have h2 := (Nat.cast_le (α := ℝ) |>.mpr hs).trans (Nat.floor_le (by positivity))
  exact (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)).trans_eq
    (by rw [← sq,← Real.rpow_two,← Real.rpow_mul hx,div_mul_cancel₀ _ two_ne_zero])

set_option maxHeartbeats 600000 in
lemma regroup_small (c : ℕ → ℝ) (hu : 0 < u) (hu' : U ≤ u) (hx : (H : ℝ)^σ ≤ x)
    (hs : smoothPart z u ≤ truncAt H σ) (hm : m ∈ u.divisors) (hmt : m ≤ truncAt H σ) :
    regroup z x U c (u/m) = 0 := by
  have hm0 := Nat.pos_of_mem_divisors hm
  have hmd := Nat.dvd_of_mem_divisors hm
  have hr0 := Nat.div_pos (Nat.le_of_dvd hu hmd) hm0
  unfold regroup
  rw [conv]
  refine sum_eq_zero fun d hd => ?_
  have hdv := Nat.dvd_of_mem_divisors hd
  have hd0 := Nat.pos_of_mem_divisors hd
  have hq := Nat.div_pos (Nat.le_of_dvd hr0 hdv) hd0
  rw [rough_conv_parity z false hq.ne' (by simp),gated]
  split_ifs with hc h
  · have he := smoothPart_mul_roughPart z (u/m/d)
    rw [h,mul_one] at he
    have hsd : u/m/d ∣ smoothPart z u := by
      refine (dvd_smoothPart_iff hu.ne').mpr
        ⟨(Nat.div_dvd_of_dvd hdv).trans (Nat.div_dvd_of_dvd hmd),?_⟩
      exact fun p hp hpd => smoothPart_prime_le hp (by rwa [he]) hq.ne'
    have hle := (Nat.le_of_dvd (smoothPart_pos hu.ne') hsd).trans hs
    have heq : (m : ℝ) * ((u/m/d : ℕ) : ℝ) * d = u := by
      exact_mod_cast (show m*(u/m/d)*d = u by rw [mul_assoc,Nat.div_mul_cancel hdv,
        Nat.mul_div_cancel' hmd])
    have hlt := hc.1.trans_le (Nat.cast_le.mpr hu')
    have hl := mul_le_mul_of_nonneg_right ((trunc_mul hmt hle).trans hx) (Nat.cast_nonneg d)
    rw [heq] at hl
    exact (not_lt_of_ge hl hlt).elim
  all_goals simp

abbrev packed (k H : ℕ) (ρ E : ℝ) (P : ℕ → Prop) (x : ℝ) (U : ℕ) (c : ℕ → ℝ) :=
  clip P (k+1) (logN H ^ E) (regroup (thin ρ H) x U c)

def modelSum (k H : ℕ) (σ ρ E : ℝ) (P : ℕ → Prop) (x : ℝ) (U : ℕ) (c : ℕ → ℝ) :=
  conv (far (truncAt H σ) (roughMu (thin ρ H))) (packed k H ρ E P x U c)

lemma model_eq (hp : Stable (thin ρ H) P) (hu : 0 < u) (hu' : U ≤ u) (hx : (H : ℝ)^σ ≤ x)
    (hs : smoothPart (thin ρ H) u ≤ truncAt H σ) (ht : (tauK (k+1) u : ℝ) ≤ logN H ^ E)
    (c : ℕ → ℝ) :
    modelSum k H σ ρ E P x U c u = mask P (station x U c) u := by
  unfold modelSum packed
  have hv := conv_clip (Nat.succ_pos k) hp hu ht (regroup (thin ρ H) x U c)
    (f := roughMu (thin ρ H)) (by
      intro m _ h
      by_contra h'
      exact h (ite_eq_right h'))
  rw [regroup_exact] at hv
  refine Eq.trans ?_ hv
  rw [conv,conv]
  refine sum_congr rfl fun m hm => ?_
  unfold far
  split
  · rfl
  · rename_i h
    rw [clip_of_zero _ _ _ (regroup_small c hu hu' hx hs hm (le_of_not_gt h)),mul_zero,mul_zero]

lemma model_tau (hc : ∀ d, |c d| ≤ (tauK k d : ℝ)) (H : ℕ) (σ ρ E : ℝ)
    (P : ℕ → Prop) (x : ℝ) (U u : ℕ) :
    |modelSum k H σ ρ E P x U c u| ≤ (tauK (k+2) u : ℝ) := by
  unfold modelSum
  rw [conv_comm]
  refine conv_tau (i := k+1) (j := 1) (fun n _ => (clip_abs _ _ _ _ _).trans
    (regroup_tau hc _ _ _ _)) ?_ u
  intro m hm
  refine le_trans ?_ (one_le_tau le_rfl hm)
  unfold far
  split
  · exact roughMu_abs _ _
  · simp

lemma station_tau (hc : ∀ d, |c d| ≤ (tauK k d : ℝ)) (H u U : ℕ) (x : ℝ) (hu : 0 < u) :
    |station x U c u| ≤ (tauK (k+2) u : ℝ) := by
  rw [station_eq H]
  refine (abs_frozen _ _ _ _ _ _ (abs_gated hc _ _ _) _).trans (Nat.cast_le.mpr ?_)
  rw [tauK_succ (k+1)]
  simpa only [Nat.div_one] using (single_le_sum (f := fun d => tauK (k+1) (u/d))
    (fun _ _ => Nat.zero_le _) (Nat.one_mem_divisors.mpr hu.ne'))

end ReflectedWindow

/- On every slice, use the difference of two initial interval estimates with
one fixed coefficient. The two exceptional sets are bounded uniformly
before choosing the slice, the pattern, or the windows. -/
namespace ReflectedWindow

open Filter
variable {k H U V K X : ℕ} {ρ σ E A x : ℝ} {P : ℕ → Prop} {c : ℕ → ℝ} {J : Finset ℕ}

def pairWeight (H : ℕ) (ρ : ℝ) (J : Finset ℕ) (b : Bool) (u : ℕ) :=
  mask (patBlock ρ H J) (parity b) (H-u)

lemma pairWeight_le (H : ℕ) (ρ : ℝ) (J : Finset ℕ) (b : Bool) (u : ℕ) :
    |pairWeight H ρ J b u| ≤ 1 := (mask_abs _ _ _).trans (parity_abs _ _)

lemma part_as_sum (H X : ℕ) (ρ : ℝ) (J : Finset ℕ) (b : Bool) (f : ℕ → ℝ) :
    partSum H X ρ J f (parity b) = ∑ u ∈ Ioo 0 X, f u * pairWeight H ρ J b u := by
  simp only [partSum,sum_filter,pairWeight,mask,mul_ite,mul_zero]

lemma model_interval (hH : 4 ≤ H)
    (hc : ∀ d, |c d| ≤ (tauK k d : ℝ)) (hc0 : ∀ d : ℕ, (d : ℝ) ≤ (H : ℝ)^σ → c d = 0)
    (hb : Strong H K ρ σ E A) (hj : J ∈ patterns ρ H K) (P : ℕ → Prop)
    (hU : U ≤ V) (hV : V < H) (x : ℝ) (b : Bool) :
    |∑ u ∈ Ioc U V, modelSum k H σ ρ E P x U c u * pairWeight H ρ J b u| ≤
      5380 * saved H A := by
  let β := packed k H ρ E P x U c
  have hβ : ∀ n, |β n| ≤ logN H ^ E := clip_bound (Real.rpow_pos_of_pos (logN_pos hH) E).le
    P (regroup_tau hc (thin ρ H) x U)
  have h0 : ∀ n : ℕ, (n : ℝ) ≤ (H : ℝ)^σ → β n = 0 := fun n hn =>
    clip_of_zero _ _ _ (regroup_low _ _ _ hc0 n hn)
  have h (Y) (hy : Y < H) :
      |∑ u ∈ Ioc 0 Y, modelSum k H σ ρ E P x U c u * pairWeight H ρ J b u| ≤
        2690 * saved H A := by
    have ht := hb (Y+1) hy J hj b β hβ h0
    rw [part_as_sum,show Ioo 0 (Y+1) = Ioc 0 Y by ext; simp] at ht
    exact ht
  rw [interval_sub (Nat.zero_le _) hU]
  exact (abs_sub _ _).trans ((add_le_add (h V hV) (h U (hU.trans_lt hV))).trans_eq (by ring))

def packExp (k : ℕ) (A : ℝ) := sparseExp ((k+2)^2-1) A + 2*((k+1 : ℕ) : ℝ)

lemma packExp_pos (k : ℕ) (hA : 0 < A) : 0 < packExp k A := by
  unfold packExp sparseExp
  positivity

def packBad (k H : ℕ) (σ ρ A : ℝ) : Finset ℕ :=
  (Ioo 0 H).filter fun u => truncAt H σ < smoothPart (thin ρ H) u ∨
    logN H ^ packExp k A < (tauK (k+1) u : ℝ)

lemma packBad_bound (k : ℕ) (hσ : 0 < σ) (hρ : 0 < ρ) (hA : 0 < A) :
    ∀ᶠ H : ℕ in atTop, ∑ n ∈ packBad k H σ ρ A, (tauK (k+2) n : ℝ) ≤ 2 * saved H A := by
  let D := sparseExp ((k+2)^2-1) A
  have hd : 0 < D := by unfold D sparseExp; positivity
  filter_upwards [eventually_ge_atTop 4,logN_large 2,
    smooth_tail (2/σ) D (by positivity) hd] with H hH hl hs
  have h1 := hs _ (thin_le_thick hH hρ)
  rw [show 1/(2/σ) = σ/2 by field_simp] at h1
  have h2 := large_tau_card hH hl (Nat.succ_pos k) D
  refine sparse_tau hH (by omega) hl (filter_subset _ _) ?_
  unfold packBad
  rw [filter_or]
  have hle := (Nat.cast_le (α := ℝ) |>.mpr (card_union_le
    ((Ioo 0 H).filter fun u => truncAt H σ < smoothPart (thin ρ H) u)
    ((Ioo 0 H).filter fun u => logN H ^ packExp k A < (tauK (k+1) u : ℝ))))
  rw [Nat.cast_add] at hle
  exact hle.trans ((add_le_add h1 h2).trans (by linarith [saved_nonneg hH D]))

set_option maxHeartbeats 700000 in
lemma freeze_error (hp : Stable (thin ρ H) P) (hx : (H : ℝ)^σ ≤ x)
    (hc : ∀ d, |c d| ≤ (tauK k d : ℝ))
    (hs : ∑ n ∈ packBad k H σ ρ A, (tauK (k+2) n : ℝ) ≤ 2 * saved H A)
    (hV : V < H) (U : ℕ) (J : Finset ℕ) (b : Bool) :
    |(∑ u ∈ Ioc U V, mask P (station x U c) u * pairWeight H ρ J b u) -
      (∑ u ∈ Ioc U V, modelSum k H σ ρ (packExp k A) P x U c u * pairWeight H ρ J b u)| ≤
        4 * saved H A := by
  let B := packBad k H σ ρ A
  let f := mask P (station x U c)
  let g := modelSum k H σ ρ (packExp k A) P x U c
  let w := pairWeight H ρ J b
  have he : ∑ u ∈ Ioc U V, (f u - g u) * w u =
      ∑ u ∈ Ioc U V ∩ B, (f u - g u) * w u := by
    symm
    refine sum_subset inter_subset_left fun u hu hn => ?_
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hu
    have hu0 := (Nat.zero_le _).trans_lt hlo
    have hb : ¬ (truncAt H σ < smoothPart (thin ρ H) u ∨
        logN H ^ packExp k A < (tauK (k+1) u : ℝ)) := fun h =>
      hn (mem_inter.mpr ⟨hu,mem_filter.mpr ⟨mem_Ioo.mpr ⟨hu0,hhi.trans_lt hV⟩,h⟩⟩)
    obtain ⟨hs',ht'⟩ := not_or.mp hb
    have hgu : g u = f u := model_eq hp hu0 hlo.le hx (le_of_not_gt hs') (le_of_not_gt ht') c
    rw [hgu,sub_self,zero_mul]
  rw [← sum_sub_distrib]
  simp_rw [← sub_mul]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ u ∈ Ioc U V ∩ B, 2 * (tauK (k+2) u : ℝ) := by
      refine sum_le_sum fun u hu => ?_
      have hu0 := (Nat.zero_le _).trans_lt (mem_Ioc.mp (mem_inter.mp hu).1).1
      have hf : |f u| ≤ (tauK (k+2) u : ℝ) :=
        (mask_abs _ _ _).trans (station_tau hc H _ _ _ hu0)
      have hg : |g u| ≤ (tauK (k+2) u : ℝ) := model_tau hc _ _ _ _ _ _ _ _
      rw [abs_mul]
      exact (mul_le_mul ((abs_sub _ _).trans (add_le_add hf hg)) (pairWeight_le _ _ _ _ _)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    _ ≤ 2 * (2 * saved H A) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg inter_subset_right
        (fun _ _ _ => Nat.cast_nonneg _)).trans hs) (by norm_num)
    _ = _ := by ring

lemma station_bound (hH : 4 ≤ H) (hp : Stable (thin ρ H) P) (hx : (H : ℝ)^σ ≤ x)
    (hc : ∀ d, |c d| ≤ (tauK k d : ℝ)) (hc0 : ∀ d : ℕ, (d : ℝ) ≤ (H : ℝ)^σ → c d = 0)
    (hs : ∑ n ∈ packBad k H σ ρ A, (tauK (k+2) n : ℝ) ≤ 2 * saved H A)
    (hb : Strong H K ρ σ (packExp k A) A) (hj : J ∈ patterns ρ H K)
    (hU : U ≤ V) (hV : V < H) (b : Bool) :
    |∑ u ∈ Ioc U V, mask P (station x U c) u * pairWeight H ρ J b u| ≤ 5384 * saved H A :=
  (abs_via _ _).trans ((add_le_add (freeze_error hp hx hc hs hV U J b)
    (model_interval hH hc hc0 hb hj P hU hV x b)).trans_eq (by ring))


def slicePower (k : ℕ) (A : ℝ) := A+2*(k : ℝ)

lemma endpoints (hH : 4 ≤ H) (hl : 2 ≤ logN H) (k w : ℕ) (x A : ℝ)
    (hw : (w : ℝ) ≤ 2*(H : ℝ) / logN H ^ slicePower k A) :
    ∑ u ∈ Ioo 0 H, (edge k w x u + edge k w (x*2) u) ≤ 8 * saved H A := by
  rw [sum_add_distrib]
  have h1 : 1 ≤ H := by omega
  refine (add_le_add (sum_edge k w H h1 x) (sum_edge k w H h1 (x*2))).trans ?_
  have h0 := logN_pos hH
  rw [mul_div_assoc] at hw
  have hh := mul_le_mul hw (log_plus_pow hl k) (by positivity)
    (by positivity : 0 ≤ 2*((H : ℝ) / logN H ^ slicePower k A))
  have h2 : (w : ℝ) * (logN H+1)^k ≤ 2 * saved H A := by
    refine hh.trans_eq ?_
    rw [mul_assoc,mul_comm (_ / _),slicePower,scale_div h0]
  linarith only [h2]

set_option maxHeartbeats 1000000 in
lemma moving_bound (hH : 4 ≤ H) (hl : 2 ≤ logN H) (hk : 1 ≤ k) (_hσ : 0 < σ)
    (hA : 0 < A) (hp : Stable (thin ρ H) P)
    (hwidth : 2 * logN H ^ slicePower k A ≤ (H : ℝ)^σ)
    (hsize : 2 * logN H ^ slicePower k A ≤ (H : ℝ))
    (hs : ∑ n ∈ packBad k H σ ρ (A + slicePower k A), (tauK (k+2) n : ℝ) ≤
      2 * saved H (A + slicePower k A))
    (hb : Strong H K ρ σ (packExp k (A + slicePower k A)) (A + slicePower k A))
    (hj : J ∈ patterns ρ H K)
    (Y : Fin (k+1) → ℝ) (hy : ∀ i, (H : ℝ)^σ ≤ Y i) (b : Bool) :
    |partSum H H ρ J (mask P (coeff (windows H Y 2))) (parity b)| ≤ 10776 * saved H A := by
  let i : Fin (k+1) := 0
  let x := Y i
  let c := coeff (others (windows H Y 2) i)
  have hc : ∀ d, |c d| ≤ (tauK k d : ℝ) := abs_coeff_le (others_pos (windows_pos _ _ _) i)
  have hc0 := coeff_support hk Y i hy
  have hHH : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hx : 0 < x := (Real.rpow_pos_of_pos hHH σ).trans_le (hy i)
  let D := slicePower k A
  let N := ⌈logN H ^ D⌉₊
  let w := H/N+1
  let U := fun j : ℕ => min (H-1) (0+j*w)
  let e := fun u => edge k w x u + edge k w (x*2) u
  let f := fun u => mask P (coeff (windows H Y 2)) u * pairWeight H ρ J b u
  have hd : 0 ≤ D := by unfold D slicePower; positivity
  obtain ⟨hN,hN',hw,hmin⟩ := subdivision hH hd σ hwidth hsize
  have hpart (g : ℕ → ℝ) :
      ∑ u ∈ Ioc 0 (H-1), g u = ∑ j ∈ range N, ∑ u ∈ Ioc (U j) (U (j+1)), g u :=
    u_slice_partition_Ioc hH (Nat.zero_le _) hN g
  have hper (j : ℕ) : |∑ u ∈ Ioc (U j) (U (j+1)), f u| ≤
      5384 * saved H (A + D) + ∑ u ∈ Ioc (U j) (U (j+1)), e u := by
    have hU : U j ≤ U (j+1) := min_le_min le_rfl (by gcongr; omega)
    have hV : U (j+1) < H := lt_of_le_of_lt (min_le_left _ _) (by omega)
    have hstep : U (j+1) ≤ U j + w := by
      simp only [U,zero_add,Nat.succ_mul]
      by_cases h : H-1 ≤ j*w
      · rw [min_eq_left h]
        exact (min_le_left _ _).trans (Nat.le_add_right _ _)
      · rw [min_eq_right (le_of_not_ge h)]
        exact min_le_right _ _
    have hmain := station_bound hH hp (hy i) hc hc0 hs hb hj hU hV b
    let a := fun u => mask P (station x (U j) c) u * pairWeight H ρ J b u
    have he : |(∑ u ∈ Ioc (U j) (U (j+1)), f u) - ∑ u ∈ Ioc (U j) (U (j+1)), a u| ≤
        ∑ u ∈ Ioc (U j) (U (j+1)), e u := by
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu => ?_)
      obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hu
      have huH := hhi.trans_lt hV
      have he0 : 0 ≤ e u := add_nonneg (edge_nonneg _ _ _ _) (edge_nonneg _ _ _ _)
      unfold f a
      rw [← sub_mul,abs_mul]
      refine (mul_le_mul ?_ (pairWeight_le H ρ J b u) (abs_nonneg _) he0).trans_eq (mul_one _)
      by_cases h : P u
      · rw [mask,mask,ite_eq_left h,ite_eq_left h,coeff_station Y i huH.le,station_eq H,station_eq H]
        exact frozen_change hc 0 H 0 ∅ ∅ huH.le hlo.le (hhi.trans hstep) (hmin _ (hy i)) hx
      · rw [mask,mask,ite_eq_right h,ite_eq_right h,sub_self,abs_zero]
        exact he0
    exact (abs_via _ _).trans ((add_le_add he hmain).trans_eq (add_comm _ _))
  have hset : Ioo 0 H = Ioc 0 (H-1) := by ext; rw [mem_Ioo,mem_Ioc]; omega
  rw [part_as_sum,hset,hpart]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hper j).trans ?_)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← hpart e,← hset]
  have hcost : (N : ℝ) * (5384 * saved H (A+D)) ≤ 10768 * saved H A := by
    refine (mul_le_mul_of_nonneg_right hN'
      (mul_nonneg (by norm_num) (saved_nonneg hH _))).trans_eq ?_
    have hh := scale_save hH A D
    change 2 * logN H ^ D * _ = _
    rw [← hh]
    ring
  exact (add_le_add hcost (endpoints hH hl k w x A hw)).trans_eq (by ring)

lemma secondary_many (hGRH : GoldbachQuasiRh.q7f (1/2)) (hk : 1 ≤ k) (K₁ : ℕ)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hA : 0 < A) :
    Secondary (k+1) K₁ σ ρ A := by
  let D := slicePower k (A+1)
  let B := A+1+D
  have hD : 0 < D := by unfold D slicePower; positivity
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨K,hK,h⟩ := strong_bound hGRH hσ hσ1 hρ hρ1 (packExp_pos k hB).le hB
  refine ⟨K,hK,patConst K * 10776,mul_pos (patConst_pos K) (by norm_num),?_⟩
  filter_upwards [h,packBad_bound k hσ hρ hB,eventually_ge_atTop 16,logN_large 2,
    eventually_log_power D σ hσ,eventually_log_power D 1 zero_lt_one]
    with H hb hs h16 hl hw hu
  intro _ Y b hy
  rw [Real.rpow_one] at hu
  have hp := stable_exclusion K₁ h16 hρ hρ1 (le_refl (thin ρ H))
  have h4 : 4 ≤ H := by omega
  refine typical_of_parts h4 hρ hρ1 (by norm_num) fun J hj => ?_
  exact moving_bound h4 hl hk hσ (by linarith : 0 < A+1) hp hw hu hs hb hj Y hy b

lemma finish (hGRH : GoldbachQuasiRh.q7f (1/2)) (k : ℕ) (δ ε : ℝ)
    (hk : 1 ≤ k) (hδ : 0 < δ) (hδ' : δ ≤ 1 / (k : ℝ)) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, Even H →
      ∀ (Y : Fin k → ℝ) (b : Bool), (∀ i, (H : ℝ) ^ δ ≤ Y i) → (∏ i, Y i) < (H : ℝ) →
        |∑ u ∈ Ioo 0 H, coeff (windows H Y 2) u * parity b (H-u)| ≤
          C * saved H (((k : ℝ)+1)/2-ε) := by
  refine reduction hGRH hk hδ hε hε1 ?_
  intro K₁ ρ A hρ hρ1 hA
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ1 : δ ≤ 1 :=
    hδ'.trans ((div_le_iff₀ (zero_lt_one.trans_le hk')).mpr (by simpa using hk'))
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => exact secondary_single hGRH K₁ δ hρ hρ1 hA
    | succ k => exact secondary_many hGRH (Nat.succ_pos k) K₁ hδ hδ1 hρ hρ1 hA

end ReflectedWindow
