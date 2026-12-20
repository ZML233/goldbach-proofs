import Conjectures.Goldbach.SieveParity2cReflectedChowlaWindow.Boxes

/-
Adapted under Apache-2.0 from xilin3 (Xilin3), CGandGameEngineLearner/goldbach-proofs.
lean/Conjectures/Goldbach/ChowlaTypicalLiouvilleCancellation.lean
Commit 3f6f61a26a5a8a6e840963ca676be046ffff9290.
-/
/- Halving each of two upper endpoints changes a dyadic estimate into
one on an arbitrary interval. The odd endpoints and the short last block
are controlled using the lower bound on the other variable. -/
open scoped BigOperators Classical
open Finset
noncomputable section
namespace ReflectedWindow

variable {H h R T U N V Y : ℕ} {E D : ℝ} {α β F : ℕ → ℝ}

lemma halving (R U : ℕ) (hR : 1 ≤ R) (f : ℕ → ℝ) :
    let u : ℕ → ℕ := fun t => U / 2 ^ t
    let J : ℕ := if R ≤ U then Nat.log 2 (U / R) else 0
    (∀ t < J, R ≤ u (t + 1) ∧ 2 * u (t + 1) ≤ U) ∧
    (R ≤ U → R ≤ u J ∧ u J < 2 * R) ∧
    ∑ m ∈ Ioc R U, f m =
      (∑ t ∈ range J, ∑ m ∈ Ioc (u (t + 1)) (2 * u (t + 1)), f m) +
      (∑ t ∈ range J, if Odd (u t) then f (u t) else 0) +
      ∑ m ∈ Ioc R (u J), f m := by
  have hh := ChowlaLiouvilleTop.dyadic_halving_decomp R U hR (fun m => (f m : ℂ))
  refine ⟨hh.1,hh.2.1,?_⟩
  have he := congrArg Complex.re hh.2.2
  simpa only [Complex.re_sum,Complex.add_re,Complex.ofReal_re,apply_ite Complex.re,
    Complex.zero_re] using he

lemma interval_sub (h₁ : R ≤ T) (h₂ : T ≤ U) (f : ℕ → ℝ) :
    ∑ m ∈ Ioc T U, f m = (∑ m ∈ Ioc R U, f m) - ∑ m ∈ Ioc R T, f m := by
  have hs : Ioc R T ⊆ Ioc R U := Ioc_subset_Ioc le_rfl h₂
  have he : Ioc T U = Ioc R U \ Ioc R T := by ext; simp only [mem_sdiff,mem_Ioc]; omega
  rw [he]
  exact eq_sub_of_add_eq (sum_sdiff hs)

lemma abs_sum_bound {ι : Type*} {s : Finset ι} {f : ι → ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, |f i| ≤ x) : |∑ i ∈ s, f i| ≤ (s.card : ℝ) * x := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hf).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]

lemma triple_bound {x : ℝ} (hα : ∀ m, |α m| ≤ 1) (hF : ∀ v, |F v| ≤ 1)
    {n : ℕ} (hb : |β n| ≤ x) (m v : ℕ) : |α m * β n * F v| ≤ x := by
  rw [abs_mul,abs_mul]
  exact (mul_le_mul (mul_le_mul (hα m) hb (abs_nonneg _) zero_le_one)
    (hF v) (abs_nonneg _) (mul_nonneg zero_le_one ((abs_nonneg _).trans hb))).trans_eq
    (by ring)

lemma restrict_box (hb : BoxBound H h R E D α F) {S : Finset ℕ}
    (hs : S ⊆ Ioc N (2*N)) (hn : R ≤ N) (hcap : U*N ≤ h)
    (hcut : ∀ n ∈ S, U*n < h) (hβ : ∀ n, |β n| ≤ logN H ^ E)
    (hc : ∀ n, β n ≠ 0 → n.Coprime h) (M : ℕ) (hm : R ≤ M) (hm' : 2*M ≤ U) :
    |∑ m ∈ Ioc M (2*M), ∑ n ∈ S, α m * β n * F (h-m*n)| ≤ reduced H h D := by
  let b := fun n => if n ∈ S then β n else 0
  have hbp (n) (_ : n ∈ Ioc N (2*N)) : |b n| ≤ logN H ^ E := by
    unfold b
    split
    · exact hβ n
    · rw [abs_zero]; exact (abs_nonneg _).trans (hβ n)
  have hbc (n) (_ : n ∈ Ioc N (2*N)) (hne : b n ≠ 0) : n.Coprime h :=
    hc n (fun he => hne (by simp [b,he]))
  have hbm (m) (hm : m ∈ Ioc M (2*M)) (n) (_ : n ∈ Ioc N (2*N)) (hb : b n ≠ 0) : m*n < h :=
    lt_of_le_of_lt (Nat.mul_le_mul_right n ((mem_Ioc.mp hm).2.trans hm'))
      (hcut n (by by_contra ha; exact hb (ite_eq_right ha)))
  have hMN := (Nat.mul_le_mul_right N (show M ≤ U by omega)).trans hcap
  refine le_trans (le_of_eq ?_) (hb M N hm hn hMN b hbp hbc hbm)
  apply congrArg abs
  refine sum_congr rfl fun m _ => ?_
  refine sum_subset_zero_on_sdiff hs ?_ ?_
  · intro n hn'
    simp [b,(mem_sdiff.mp hn').2]
  · intro n hn'
    simp [b,hn']

set_option maxHeartbeats 600000 in
lemma prefix_box (hH : 4 ≤ H) (hh : h ≤ H) (hR : 1 ≤ R)
    (hα : ∀ m, |α m| ≤ 1) (hF : ∀ v, |F v| ≤ 1)
    (hb : BoxBound H h R E D α F) {S : Finset ℕ}
    (hs : S ⊆ Ioc N (2*N)) (hn : R ≤ N)
    (ht : (R : ℝ) * logN H ^ (E+D) ≤ (T : ℝ)) (htn : T*N ≤ h)
    (hβ : ∀ n, |β n| ≤ logN H ^ E) (hc : ∀ n, β n ≠ 0 → n.Coprime h)
    (hu : R ≤ U) (hcap : U*N ≤ h) (hcut : ∀ n ∈ S, U*n < h) :
    |∑ m ∈ Ioc R U, ∑ n ∈ S, α m * β n * F (h-m*n)| ≤
      5 * logN H * reduced H h D := by
  let L := logN H
  let f := fun m => ∑ n ∈ S, α m * β n * F (h-m*n)
  let u := fun t : ℕ => U / 2^t
  let J := if R ≤ U then Nat.log 2 (U/R) else 0
  have hl : 0 < L := logN_pos hH
  have hl1 : 1 ≤ L := (one_lt_log_of_four_le hH).le
  have hr : 0 ≤ reduced H h D := reduced_nn hH _ _
  have hj : (J : ℝ) ≤ 2*L := by
    have hu' : U ≤ h := (Nat.le_mul_of_pos_right U (hR.trans hn)).trans hcap
    rw [show J = Nat.log 2 (U/R) from ite_eq_left hu]
    exact dyadic_log_le hH ((Nat.div_le_self _ _).trans (hu'.trans hh))
  have hcost : (R : ℝ) * ((N : ℝ) * L ^ E) ≤ reduced H h D := by
    refine (le_div_iff₀ (Real.rpow_pos_of_pos hl D)).mpr ?_
    calc
      _ = (R : ℝ) * L ^ (E+D) * N := by rw [Real.rpow_add hl]; ring
      _ ≤ (T : ℝ)*N := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)
      _ ≤ _ := by exact_mod_cast htn
  have hf (m) : |f m| ≤ (N : ℝ) * L ^ E := by
    have hsn : S.card ≤ N := (card_le_card hs).trans (by rw [Nat.card_Ioc]; omega)
    exact (abs_sum_bound (s := S) (fun n _ => triple_bound hα hF (hβ n) m (h-m*n))).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsn) (by positivity))
  obtain ⟨hi,hj',he⟩ := halving R U hR f
  have h1 : |∑ t ∈ range J, ∑ m ∈ Ioc (u (t+1)) (2*u (t+1)), f m| ≤
      2 * L * reduced H h D := by
    refine (abs_sum_bound (x := reduced H h D) ?_).trans ?_
    · intro t ht'
      obtain ⟨hlo,hhi⟩ := hi t (mem_range.mp ht')
      exact restrict_box hb hs hn hcap hcut hβ hc _ hlo hhi
    · rw [card_range]
      exact mul_le_mul_of_nonneg_right hj hr
  have h2 : |∑ t ∈ range J, if Odd (u t) then f (u t) else 0| ≤
      2 * L * reduced H h D := by
    refine (abs_sum_bound (x := reduced H h D) ?_).trans ?_
    · intro t _
      split
      · refine (hf _).trans (le_trans ?_ hcost)
        exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hR)
      · rwa [abs_zero]
    · rw [card_range]
      exact mul_le_mul_of_nonneg_right hj hr
  have h3 : |∑ m ∈ Ioc R (u J), f m| ≤ L * reduced H h D := by
    have hc' : (Ioc R (u J)).card ≤ R := by
      have hh' : u J < 2 * R := (hj' hu).2
      rw [Nat.card_Ioc]
      omega
    exact (abs_sum_bound (fun m _ => hf m)).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc') (by positivity)).trans
        (hcost.trans (le_mul_of_one_le_left hr hl1)))
  change |∑ m ∈ Ioc R U, f m| ≤ _
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add h1 h2)) h3).trans_eq (by unfold L; ring))

lemma rectangle (hH : 4 ≤ H) (hh : h ≤ H) (hR : 1 ≤ R) (hrt : R ≤ T)
    (hα : ∀ m, |α m| ≤ 1) (hF : ∀ v, |F v| ≤ 1)
    (hb : BoxBound H h R E D α F) {S : Finset ℕ}
    (hs : S ⊆ Ioc N (2*N)) (hn : T ≤ N)
    (ht : (R : ℝ) * logN H ^ (E+D) ≤ (T : ℝ))
    (hβ : ∀ n, |β n| ≤ logN H ^ E) (hc : ∀ n, β n ≠ 0 → n.Coprime h)
    (hcap : U*N ≤ h) (hcut : ∀ n ∈ S, U*n < h) :
    |∑ m ∈ Ioc T U, ∑ n ∈ S, α m * β n * F (h-m*n)| ≤
      10 * logN H * reduced H h D := by
  by_cases hu : T ≤ U
  · have hd (V : ℕ) := prefix_box (U := V) hH hh hR hα hF hb hs (hrt.trans hn) ht
      ((Nat.mul_le_mul_right N hu).trans hcap) hβ hc
    rw [interval_sub hrt hu]
    exact (abs_sub _ _).trans ((add_le_add (hd U (hrt.trans hu) hcap hcut)
      (hd T hrt ((Nat.mul_le_mul_right N hu).trans hcap)
        (fun n ha => (Nat.mul_le_mul_right n hu).trans_lt (hcut n ha)))).trans_eq (by ring))
  · rw [Ioc_eq_empty_of_le (le_of_not_ge hu),sum_empty,abs_zero]
    have := logN_pos hH
    have := reduced_nn hH h D
    positivity

end ReflectedWindow

/- Approximate the end of the inner interval on each geometric band.
Only one endpoint per band is frozen. Summing the error by the harmonic
series avoids a loss proportional to the number of bands. -/
namespace ReflectedWindow

open ChowlaBoxRamare
variable {H h R T U N V Y n : ℕ} {E D A κ x : ℝ} {α β F : ℕ → ℝ}

abbrev band (T h : ℕ) (κ : ℝ) (i : ℕ) :=
  (Ioc (geomPt T κ i) (geomPt T κ (i+1))).filter (fun n => n ≤ h)

lemma geometric_sum {J : ℕ} (hκ : 0 ≤ κ) (hcov : h ≤ geomPt T κ J) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc T h, f n = ∑ i ∈ range J, ∑ n ∈ band T h κ i, f n := by
  have he := Ioc_partition_geomPt hκ hcov (fun n => (f n : ℂ))
  simpa only [Complex.re_sum,Complex.ofReal_re] using congrArg Complex.re he

lemma geometric_cover (hH : 4 ≤ H) (hh : h ≤ H) (hT : 1 ≤ T) (hk : 0 < κ)
    (hk1 : κ ≤ 1) :
    ∃ J : ℕ, h ≤ geomPt T κ J ∧ (J : ℝ) ≤ 3 * logN H / κ := by
  have hl := logN_pos hH
  have hL : 1 ≤ logN H := (one_lt_log_of_four_le hH).le
  have hlog : κ/2 ≤ Real.log (1+κ) := by
    have he : 1 - (1+κ)⁻¹ = κ/(1+κ) := by field_simp; ring
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by linarith))
    rw [he]
    exact div_le_div_of_nonneg_left hk.le (by positivity) (by linarith)
  let J := ⌈2 * logN H / κ⌉₊
  have hj : 2 * logN H / κ ≤ (J : ℝ) := Nat.le_ceil _
  refine ⟨J,hh.trans (Nat.le_floor ?_),?_⟩
  · have h1 : Real.log (H : ℝ) ≤ (J : ℝ) * Real.log (1+κ) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
      linarith only [(div_le_iff₀ hk).mp hj]
    have hh' := Real.exp_le_exp.mpr h1
    have hp : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
    rw [Real.exp_log hp,← Real.log_pow,Real.exp_log (by positivity)] at hh'
    exact hh'.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hT))
  · have hlt : (J : ℝ) < 2 * logN H / κ + 1 := Nat.ceil_lt_add_one (by positivity)
    refine hlt.le.trans ?_
    rw [div_add_one hk.ne']
    exact div_le_div_of_nonneg_right (by linarith) hk.le

lemma cut_gap (hk : 0 < κ) (ht : 2 / (T : ℝ) ≤ κ) (ht0 : 0 < T)
    (hn : 0 < n) (hnv : n ≤ V) (hv : (V : ℝ) ≤ (1 + 3*κ) * n)
    (hy : Y < h) (ha : T < Y/n) :
    (((Y/n-Y/V : ℕ)) : ℝ) ≤ 4 * κ * ((h : ℝ) / n) := by
  let a := Y/n
  let u := Y/V
  have hnp : (0 : ℝ) < n := by positivity
  have htp : (0 : ℝ) < T := by positivity
  have hva : u ≤ a := Nat.div_le_div_left hnv hn
  have h1 : (a : ℝ) ≤ (h : ℝ) / n :=
    (Nat.cast_div_le (m := Y) (n := n)).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hy.le) hnp.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
  rw [Nat.cast_sub hva]
  rcases eq_or_lt_of_le hva with he|hneq
  · rw [he,sub_self]; positivity
  have h2 : (a : ℝ) < ((u : ℝ) + 1) * (1+3*κ) := by
    apply (mul_lt_mul_iff_left₀ hnp).mp
    rw [mul_assoc]
    have h₁ : (a : ℝ) * n ≤ (Y : ℝ) := by exact_mod_cast Nat.div_mul_le_self Y n
    have h₂ : (Y : ℝ) < ((u : ℝ)+1)*V := by
      have hh : Y < (u+1)*V := (Nat.div_lt_iff_lt_mul (hn.trans_le hnv)).mp (Nat.lt_succ_self _)
      exact_mod_cast hh
    exact (h₁.trans_lt h₂).trans_le (mul_le_mul_of_nonneg_left hv (by positivity))
  have h3 : (u : ℝ) + 1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt hneq
  have h4 : 2 ≤ κ * a := ((div_le_iff₀ htp).mp ht).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast ha.le) hk.le)
  nlinarith only [h2,h4,mul_le_mul_of_nonneg_right h3 hk.le]

lemma strip_error (hk : 0 < κ) (ht : 2 / (T : ℝ) ≤ κ) (ht0 : 0 < T)
    (hn : 0 < n) (hnv : n ≤ V) (hv : (V : ℝ) ≤ (1+3*κ) * n)
    (hy : Y < h) {f : ℕ → ℝ} (hf : ∀ m, |f m| ≤ x) :
    |(∑ m ∈ Ioc T (Y/n), f m) - ∑ m ∈ Ioc T (Y/V), f m| ≤
      (4*κ*h*x) * (1/(n : ℝ)) := by
  have hx := (abs_nonneg _).trans (hf 0)
  have hlu : Y/V ≤ Y/n := Nat.div_le_div_left hnv hn
  have hs : Ioc T (Y/V) ⊆ Ioc T (Y/n) := Ioc_subset_Ioc le_rfl hlu
  rw [← eq_sub_of_add_eq (sum_sdiff hs (f := f))]
  by_cases ha : T < Y/n
  · have hsub : Ioc T (Y/n) \ Ioc T (Y/V) ⊆ Ioc (Y/V) (Y/n) := by
      intro m hm; simp only [mem_sdiff,mem_Ioc] at *; omega
    have hc := card_le_card hsub
    rw [Nat.card_Ioc] at hc
    exact (abs_sum_bound fun m _ => hf m).trans
      ((mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans
        (cut_gap hk ht ht0 hn hnv hv hy ha)) hx).trans_eq (by ring))
  · rw [Ioc_eq_empty_of_le (le_of_not_gt ha),empty_sdiff,sum_empty,abs_zero]
    positivity

abbrev hypSum (h Y T : ℕ) (α β F : ℕ → ℝ) :=
  ∑ n ∈ Ioc T h, ∑ m ∈ Ioc T (Y/n), α m * β n * F (h-m*n)

set_option maxHeartbeats 1000000 in
lemma hyp_estimate (hH : 4 ≤ H) (hh : h ≤ H) (hy : Y < h) (hR : 1 ≤ R) (hrt : R ≤ T)
    (ht : 4 ≤ T) (hk : 0 < κ) (hk1 : κ ≤ 1/4) (hkt : 2/(T : ℝ) ≤ κ)
    (hα : ∀ m, |α m| ≤ 1) (hF : ∀ v, |F v| ≤ 1)
    (hb : BoxBound H h R E D α F)
    (hscale : (R : ℝ) * logN H ^ (E+D) ≤ (T : ℝ))
    (hβ : ∀ n, |β n| ≤ logN H ^ E) (hc : ∀ n, β n ≠ 0 → n.Coprime h) :
    |hypSum h Y T α β F| ≤
      (3*logN H/κ) * (10*logN H*reduced H h D) +
      (4*κ*h*logN H ^ E) * (1+logN H) := by
  have hl := logN_pos hH
  have ht0 : 0 < T := by omega
  obtain ⟨J,hcov,hJ⟩ := geometric_cover hH hh ht0 hk (by linarith : κ ≤ 1)
  let L := logN H
  let p := geomPt T κ
  let f := fun n m => α m * β n * F (h-m*n)
  let c := 4*κ*h*L ^ E
  let main := 10*L*reduced H h D
  have hn (i : ℕ) : T ≤ p i := by
    simpa only [geomPt_zero] using geomPt_mono (W := T) hk.le (Nat.zero_le i)
  have hpiece (i : ℕ) :
      |∑ n ∈ band T h κ i, ∑ m ∈ Ioc T (Y/n), f n m| ≤
        main + ∑ n ∈ band T h κ i, c * (1/(n : ℝ)) := by
    let N := p i
    let V := p (i+1)
    let S := band T h κ i
    let U := Y/V
    have hnV : N ≤ V := geomPt_mono hk.le (Nat.le_succ _)
    have hV : V ≤ 2 * N := geomPt_succ_le_two_mul ht hk.le (by linarith) _
    have hcap : U*V ≤ Y := Nat.div_mul_le_self Y V
    have hs : S ⊆ Ioc N (2*N) := (filter_subset _ _).trans (Ioc_subset_Ioc le_rfl hV)
    have hcut (n) (hn : n ∈ S) : U*n < h :=
      (Nat.mul_le_mul_left U (mem_Ioc.mp (mem_filter.mp hn).1).2).trans_lt (hcap.trans_lt hy)
    have hmain : |∑ n ∈ S, ∑ m ∈ Ioc T U, f n m| ≤ main := by
      rw [sum_comm]
      exact rectangle hH hh hR hrt hα hF hb hs (hn i) hscale hβ hc
        ((Nat.mul_le_mul_left U hnV).trans (hcap.trans hy.le)) hcut
    have herr : |(∑ n ∈ S, ∑ m ∈ Ioc T (Y/n), f n m) -
        ∑ n ∈ S, ∑ m ∈ Ioc T U, f n m| ≤ ∑ n ∈ S, c * (1/(n : ℝ)) := by
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hm => ?_)
      obtain ⟨hlo,hhi⟩ := mem_Ioc.mp (mem_filter.mp hm).1
      have hv := (geomPt_succ_le_three_mul ht hk hk1 hkt i).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hlo.le) (by positivity))
      exact strip_error hk hkt ht0 ((ht0.trans_le (hn i)).trans hlo) hhi hv hy
        (fun m => triple_bound hα hF (hβ n) m _)
    have ha := abs_add_le (∑ n ∈ S, ∑ m ∈ Ioc T U, f n m)
      ((∑ n ∈ S, ∑ m ∈ Ioc T (Y/n), f n m) - ∑ n ∈ S, ∑ m ∈ Ioc T U, f n m)
    rw [add_sub_cancel] at ha
    exact ha.trans (add_le_add hmain herr)
  unfold hypSum
  rw [geometric_sum hk.le hcov]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hpiece i)).trans ?_)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← geometric_sum hk.le hcov,
    ← mul_sum]
  have hrr := reduced_nn hH h D
  have hm : 0 ≤ main := by unfold main L; positivity
  refine add_le_add (mul_le_mul_of_nonneg_right hJ hm)
    (mul_le_mul_of_nonneg_left ?_ (by unfold c L; positivity))
  have hs : Ioc T h ⊆ Icc 1 H := fun n hn =>
    mem_Icc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2.trans hh⟩
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    (ChowlaCore.harmonic_sum_le H (by omega))


open Filter
variable {σ ρ : ℝ}

lemma length_room (hσ : 0 < σ) (P : ℝ) :
    ∀ᶠ H : ℕ in atTop, 1 ≤ boxStart H σ ∧
      2 * (boxStart H σ : ℝ) * logN H ^ P ≤ (truncAt H σ : ℝ) := by
  filter_upwards [eventually_ge_atTop 4,logN_large 8,
    eventually_log_power (P+1) (σ/4) (by positivity),
    eventually_log_power 0 (σ/2) (by positivity)] with H hH hL h1 h2
  have hh : (1 : ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hl := logN_pos hH
  have hx := Real.one_le_rpow hh (show 0 ≤ σ/50 by positivity)
  have hR : (1 : ℝ) ≤ (boxStart H σ : ℝ) := hx.trans (Nat.le_ceil _)
  have hu : (boxStart H σ : ℝ) ≤ 2*(H : ℝ)^(σ/50) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (H : ℝ)^(σ/50) by positivity)
    unfold boxStart
    linarith
  have hT : (H : ℝ)^(σ/2) ≤ 2*(truncAt H σ : ℝ) := by
    rw [Real.rpow_zero,mul_one] at h2
    have h := Nat.lt_floor_add_one ((H : ℝ)^(σ/2))
    unfold truncAt
    linarith
  rw [Real.rpow_add hl,Real.rpow_one] at h1
  have hr : 8*logN H ^ P ≤ (H : ℝ)^(σ/4) := by
    have ht := mul_le_mul_of_nonneg_left hL (Real.rpow_pos_of_pos hl P).le
    linarith [Real.rpow_pos_of_pos hl P]
  refine ⟨by exact_mod_cast hR,?_⟩
  have hx' : (H : ℝ)^(σ/50) * (H : ℝ)^(σ/4) ≤ (H : ℝ)^(σ/2) := by
    rw [← Real.rpow_add (by linarith : (0:ℝ) < H)]
    exact Real.rpow_le_rpow_of_exponent_le hh (by linarith)
  linarith only [hT,hx',mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (H : ℝ)^(σ/50)),
    mul_le_mul_of_nonneg_right hu (Real.rpow_pos_of_pos hl P).le]

lemma hyp_algebra {L x : ℝ} (hl : 1 ≤ L) (hx : 0 ≤ x) (A E : ℝ) :
    let P := A+E+1
    let κ := 1 / L ^ P
    let D := A+(P+2)
    3*L/κ * (10*L*(x/L^D)) + 4*κ*x*L^E*(1+L) ≤ 38*(x/L^A) := by
  intro P κ D
  have h0 : 0 < L := by linarith
  have h1 : 3*L/κ * (10*L*(x/L^D)) = 30*(x/L^A) := by
    calc
      _ = 30 * (L ^ (P+2) * (x/L^D)) := by
        rw [Real.rpow_add h0 P 2,Real.rpow_two]
        unfold κ
        rw [div_div_eq_mul_div,div_one]
        ring
      _ = _ := by rw [show D = A+(P+2) from rfl,scale_div h0]
  have h2 : 4*κ*x*L^E*(1+L) ≤ 8*(x/L^A) := by
    have hκ : 0 ≤ κ := by unfold κ; positivity
    refine (mul_le_mul_of_nonneg_left (show 1+L ≤ 2*L by linarith)
      (by positivity : 0 ≤ 4*κ*x*L^E)).trans_eq ?_
    unfold κ P
    rw [Real.rpow_add h0 (A+E) 1,Real.rpow_one,Real.rpow_add h0 A E]
    have := (Real.rpow_pos_of_pos h0 E).ne'
    field_simp
    ring
  linarith only [h1,h2]

lemma local_hyperbola (hGRH : GoldbachQuasiRh.q7f (1/2)) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hE : 0 ≤ E) (hA : 0 < A) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ᶠ H : ℕ in atTop, ∀ h g : ℕ, g * h = H → g ≤ gcdLimit H →
      ∀ J ∈ patterns ρ H K, ∀ (b : Bool) (β : ℕ → ℝ), (∀ n, |β n| ≤ logN H ^ E) →
      (∀ n, β n ≠ 0 → n.Coprime h) → ∀ Y < h,
        |hypSum h Y (truncAt H σ) (firstFactor h (thin ρ H)) β (marked ρ H J b g)| ≤
          38 * reduced H h A := by
  let P := A+E+1
  let D := A+(P+2)
  have hd : 0 < D := by unfold D P; linarith
  have hp : 1 ≤ P := by unfold P; linarith
  obtain ⟨K,hK,h⟩ := boxes hGRH hσ hσ1 hρ hρ1 hE hd
  refine ⟨K,hK,?_⟩
  filter_upwards [h,eventually_ge_atTop 4,logN_large 4, length_room hσ (E+D),
    length_room hσ P] with H hb hH h4 h1 h2
  intro h g he hG J hj b β hβ hc Y hy
  let L := logN H
  let T := truncAt H σ
  let R := boxStart H σ
  let κ := 1 / L ^ P
  have hl := logN_pos hH
  have hl1 : 1 ≤ L := (one_lt_log_of_four_le hH).le
  have hlp := Real.rpow_pos_of_pos hl P
  have hk : 0 < κ := one_div_pos.mpr hlp
  have hLP : 4 ≤ L ^ P := h4.trans ((Real.rpow_one L).symm.le.trans
    (Real.rpow_le_rpow_of_exponent_le hl1 hp))
  have hk1 : κ ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hLP
  have hr : (1 : ℝ) ≤ R := by exact_mod_cast h1.1
  have hrt : (R : ℝ) * L ^ (E+D) ≤ (T : ℝ) := by
    have hh : 0 ≤ (R : ℝ)* L^(E+D) := mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_pos_of_pos hl _).le
    linarith only [h1.2,hh]
  have hrt' : R ≤ T := Nat.cast_le (α := ℝ) |>.mp
    ((le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Real.one_le_rpow hl1 (show 0 ≤ E+D by linarith))).trans hrt)
  have h2t : 2* L^P ≤ (T : ℝ) := by
    linarith only [h2.2,mul_le_mul_of_nonneg_right hr hlp.le]
  have ht : 4 ≤ T := by exact_mod_cast (show (4:ℝ) ≤ T by linarith)
  have htp : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hkt : 2/(T : ℝ) ≤ κ := (div_le_div_iff₀ htp hlp).mpr (by rwa [one_mul])
  have hh : h ≤ H := Nat.le_of_dvd (by omega) ⟨g,by rw [mul_comm,he]⟩
  exact (hyp_estimate hH hh hy h1.1 hrt' ht hk hk1 hkt (firstFactor_abs _ _)
    (marked_bound _ _ _ _ _) (hb h g he hG J hj b) hrt hβ hc).trans
      (hyp_algebra hl1 (Nat.cast_nonneg h) A E)

end ReflectedWindow

/- A prime that spoils coprimality in the first variable must be larger
than the roughness cutoff and divide the height. Count its multiples
before performing the harmonic sum in the second variable. -/
namespace ReflectedWindow

open Filter
variable {H h U T Y n : ℕ} {z E A ρ σ c : ℝ} {α β F : ℕ → ℝ}

lemma hyp_trivial (hH : 4 ≤ H) (hh : h ≤ H) (hy : Y < h) (hc : 0 ≤ c)
    (hf : ∀ n U : ℕ, |∑ m ∈ Ioc T U, α m * β n * F (h-m*n)| ≤ c * U) :
    |hypSum h Y T α β F| ≤ c * h * (1+logN H) := by
  unfold hypSum
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ Ioc T h, c * h * (1/(n : ℝ)) := by
      refine sum_le_sum fun n _ => ?_
      have hd : ((Y/n : ℕ) : ℝ) ≤ (h : ℝ)/n := Nat.cast_div_le.trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hy.le) (Nat.cast_nonneg _))
      exact ((hf n _).trans (mul_le_mul_of_nonneg_left hd hc)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      have hs : Ioc T h ⊆ Icc 1 H := fun n hn =>
        mem_Icc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2.trans hh⟩
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
          (ChowlaCore.harmonic_sum_le H (by omega))) (by positivity)

lemma hyp_size (hH : 4 ≤ H) (hh : h ≤ H) (hy : Y < h)
    (hα : ∀ m, |α m| ≤ 1) (hβ : ∀ n, |β n| ≤ logN H ^ E)
    (hF : ∀ n, |F n| ≤ 1) (T : ℕ) :
    |hypSum h Y T α β F| ≤ logN H ^ E * h * (1+logN H) := by
  have hl := logN_pos hH
  refine hyp_trivial hH hh hy (by positivity) fun n U => ?_
  refine (abs_sum_bound fun m _ => triple_bound hα hF (hβ n) m (h-m*n)).trans ?_
  rw [Nat.card_Ioc,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)

lemma count_Ioc_mult (T U p : ℕ) (hp : 0 < p) :
    (((Ioc T U).filter (fun m => p ∣ m)).card : ℝ) ≤ (U : ℝ) / p := by
  have hc : ((Ioc T U).filter (fun m => p ∣ m)).card ≤ (Icc 1 (U/p)).card := by
    refine card_le_card_of_injOn (fun n => n/p) ?_ ?_
    · intro n hn
      obtain ⟨hn,hdv⟩ := mem_filter.mp hn
      obtain ⟨hn,hlt⟩ := mem_Ioc.mp hn
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdv) hp,
        Nat.div_le_div_right hlt⟩
    · intro m hm n hn he
      change m/p = n/p at he
      rw [← Nat.mul_div_cancel' (mem_filter.mp hm).2,he,Nat.mul_div_cancel' (mem_filter.mp hn).2]
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr hc).trans Nat.cast_div_le

lemma rough_nonunit_card (hH : 4 ≤ H) (hh : h ∣ H) (hz : 0 < z) (T U : ℕ) :
    (((Ioc T U).filter (fun m => Rough z m ∧ ¬ m.Coprime h)).card : ℝ) ≤
      (2 * logN H) * ((U : ℝ) / z) := by
  let P := H.primeFactors.filter (fun p : ℕ => z < (p : ℝ))
  let S := fun p => (Ioc T U).filter (fun m => p ∣ m)
  have hs : (Ioc T U).filter (fun m => Rough z m ∧ ¬ m.Coprime h) ⊆ P.biUnion S := by
    intro m hm
    obtain ⟨hm,hr,hc⟩ := mem_filter.mp hm
    by_contra he
    apply hc
    apply Nat.coprime_of_dvd
    intro p hp hpm hph
    have hm0 : 0 < m := (Nat.zero_le _).trans_lt (mem_Ioc.mp hm).1
    have hg := (rough_primes hz.le hm0).mp hr p (Nat.mem_primeFactors.mpr ⟨hp,hpm,hm0.ne'⟩)
    apply he
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp,hph.trans hh,by omega⟩,(Nat.floor_lt hz.le).mp hg⟩,mem_filter.mpr ⟨hm,hpm⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  have hper (p) (hp : p ∈ P) : ((S p).card : ℝ) ≤ (U : ℝ) / z :=
    (count_Ioc_mult _ _ _ (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hz (mem_filter.mp hp).2.le)
  refine (sum_le_sum hper).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_filter_le _ _)).trans
    (ChowlaCore.card_primeFactors_le_two_log H hH)) (by positivity)

lemma hyp_remove_coprime (hH : 4 ≤ H) (hh : h ∣ H) (hy : Y < h) (hz : 0 < z)
    (hβ : ∀ n, |β n| ≤ logN H ^ E) (hF : ∀ n, |F n| ≤ 1) (T : ℕ) :
    |hypSum h Y T (roughMu z) β F - hypSum h Y T (firstFactor h z) β F| ≤
      (2 * logN H * logN H ^ E / z) * h * (1+logN H) := by
  let a := fun m => roughMu z m - firstFactor h z m
  have he : hypSum h Y T (roughMu z) β F - hypSum h Y T (firstFactor h z) β F =
      hypSum h Y T a β F := by simp only [hypSum,a,sub_mul,sum_sub_distrib]
  rw [he]
  have hl := logN_pos hH
  refine hyp_trivial hH (Nat.le_of_dvd (by omega) hh) hy (by positivity) fun n U => ?_
  let S := (Ioc T U).filter (fun m => Rough z m ∧ ¬ m.Coprime h)
  have heq : ∑ m ∈ Ioc T U, a m * β n * F (h-m*n) =
      ∑ m ∈ S, a m * β n * F (h-m*n) := by
    symm
    refine sum_subset (filter_subset _ _) fun m hm h' => ?_
    have h0 : a m = 0 := by
      by_cases hc : m.Coprime h
      · unfold a firstFactor
        rw [ite_eq_left hc,sub_self]
      · have hr : ¬ Rough z m := fun h => h' (mem_filter.mpr ⟨hm,h,hc⟩)
        simp [a,firstFactor,hc,roughMu,hr]
    rw [h0,zero_mul,zero_mul]
  have ha (m) : |a m| ≤ 1 := by
    unfold a firstFactor
    split
    · simp
    · rw [sub_zero]; exact roughMu_abs _ _
  rw [heq]
  exact (abs_sum_bound (fun m _ => triple_bound ha hF (hβ n) m (h-m*n))).trans
    ((mul_le_mul_of_nonneg_right (rough_nonunit_card hH hh hz T U)
      (Real.rpow_pos_of_pos hl E).le).trans_eq (by ring))

lemma remove_cost (hρ1 : ρ < 1) (hE : 0 ≤ E) (hA : 0 < A) :
    ∀ᶠ H : ℕ in atTop, ∀ h : ℕ,
      2 * logN H * logN H ^ E / thin ρ H * h * (1+logN H) ≤ 4 * reduced H h A := by
  filter_upwards [eventually_ge_atTop 4,
    exp_large (1/2-ρ/16) (A+(2+E)) (by linarith) (by linarith)] with H hH he
  intro h
  have hl := logN_pos hH
  have ht : 0 < thin ρ H := Real.exp_pos _
  have h₁ : 1 + logN H ≤ 2 * logN H := by linarith [one_lt_log_of_four_le hH]
  calc
    _ ≤ 2 * logN H * logN H ^ E / logN H ^ (A+(2+E)) * h * (2 * logN H) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) h₁
        (by positivity) (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) he
    _ = 4 * (logN H ^ (2+E) * reduced H h (A+(2+E))) := by
      unfold reduced
      rw [Real.rpow_add hl 2 E,Real.rpow_two]
      ring
    _ = _ := by unfold reduced; rw [scale_div hl]

lemma abs_via (x y : ℝ) : |x| ≤ |x-y| + |y| := by
  simpa only [sub_add_cancel] using abs_add_le (x-y) y

lemma local_rough (hGRH : GoldbachQuasiRh.q7f (1/2)) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hE : 0 ≤ E) (hA : 0 < A) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ᶠ H : ℕ in atTop, ∀ h g : ℕ, g * h = H → g ≤ gcdLimit H →
      ∀ J ∈ patterns ρ H K, ∀ (b : Bool) (β : ℕ → ℝ), (∀ n, |β n| ≤ logN H ^ E) →
      (∀ n, β n ≠ 0 → n.Coprime h) → ∀ Y < h,
        |hypSum h Y (truncAt H σ) (roughMu (thin ρ H)) β (marked ρ H J b g)| ≤
          42 * reduced H h A := by
  obtain ⟨K,hK,h⟩ := local_hyperbola hGRH hσ hσ1 hρ hρ1 hE hA
  refine ⟨K,hK,?_⟩
  filter_upwards [h,remove_cost hρ1 hE hA,eventually_ge_atTop 4] with H hk herr hH
  intro h g he hG J hj b β hβ hc Y hy
  have hh : h ∣ H := ⟨g,by rw [mul_comm,he]⟩
  have hmain := hk h g he hG J hj b β hβ hc Y hy
  have hd := (hyp_remove_coprime hH hh hy (show 0 < thin ρ H from Real.exp_pos _)
    hβ (marked_bound ρ H J b g) (truncAt H σ)).trans (herr h)
  exact (abs_via _ _).trans ((add_le_add hd hmain).trans_eq (by ring))

end ReflectedWindow
