import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.Shared
import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.Prime
import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.Conv

noncomputable section
open Finset Filter
open scoped Classical
namespace QSgn

open QCov
variable {N q l r H a t b : ℕ} {ξ η : ℝ} {w : ℕ → ℕ → ℝ}

theorem zpos (N n : ℕ) (ξ : ℝ) (w : ℕ → ℕ → ℝ) : 0 ≤ Z N ξ (pos w) n :=
  (abs_nonneg _).trans (z_abs _ _ _ _)

theorem interval_eq (N q : ℕ) (ξ : ℝ) (w : ℕ → ℕ → ℝ) (hl : 1 ≤ l) (hlr : l ≤ r) :
    Zap N l r q ξ w = hit N q r ξ w - hit N q l ξ w ∧
    Zsum N l r ξ w = pref N r ξ w - pref N l ξ w := by
  constructor
  · exact (eq_sub_iff_add_eq'.mpr (sum_Ico_consecutive _ hl hlr))
  · exact (eq_sub_iff_add_eq'.mpr (sum_Ico_consecutive _ hl hlr))

theorem sum_abs (N l r : ℕ) (ξ : ℝ) (w : ℕ → ℕ → ℝ) :
    |Zsum N l r ξ w| ≤ Zsum N l r ξ (pos w) :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => z_abs _ n _ _)

theorem sum_sub (ξ : ℝ) (w : ℕ → ℕ → ℝ) (hl : 1 ≤ l) (hr : r ≤ N) :
    |Zsum N l r ξ w| ≤ pref N N ξ (pos w) :=
  (sum_abs N l r ξ w).trans (sum_le_sum_of_subset_of_nonneg
    (Ico_subset_Ico hl hr) (fun _ _ _ => zpos _ _ _ _))

private lemma short_mean (hw : rows N ξ w) (ha : 1 ≤ a) (ht : t ≤ N) (hh : t ≤ a+H) :
    |Zsum N a t ξ w| ≤ 8 * L N * H := by
  have hc : ((Ico a t).card:ℝ) ≤ H := by
    rw [Nat.card_Ico]
    exact_mod_cast (show t - a ≤ H by omega)
  calc
    _ ≤ ∑ _n ∈ Ico a t, 8 * L N :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ hn => z_bound hw (Ico_subset_Ico ha ht hn))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num) (Real.log_natCast_nonneg N))

private lemma interp (hw : rows N ξ w) (ha : 1 ≤ a) (hat : a ≤ t) (htb : t ≤ b)
    (hb : b ≤ N) (hh : b ≤ a+H) :
    devP N q t ξ w ≤ devP N q a ξ w + devP N q b ξ (pos w) +
      devP N q a ξ (pos w) + 16 * L N * H / q.totient := by
  have h : |Zap N a t q ξ w| ≤ Zap N a b q ξ (pos w) := by
    unfold Zap
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg
      (Ico_subset_Ico le_rfl htb) (fun _ _ _ => abs_nonneg _)).trans (sum_le_sum fun n _ => ?_))
    split
    · exact z_abs _ _ _ _
    · simp
  have h₁ := div_le_div_of_nonneg_right
    (short_mean hw ha (htb.trans hb) (htb.trans hh)) (Nat.cast_nonneg (α:=ℝ) q.totient)
  have h₂ := div_le_div_of_nonneg_right
    ((le_abs_self _).trans (short_mean (pos_rows hw) ha hb hh)) (Nat.cast_nonneg (α:=ℝ) q.totient)
  rw [← Nat.abs_cast (R:=ℝ) q.totient,← abs_div,Nat.abs_cast] at h₁
  rw [(interval_eq N q ξ w ha hat).1,(interval_eq N q ξ (pos w) ha (hat.trans htb)).1] at h
  rw [(interval_eq N q ξ w ha hat).2,sub_div] at h₁
  rw [(interval_eq N q ξ (pos w) ha (hat.trans htb)).2,sub_div] at h₂
  unfold devP
  rw [show 16 * L N * H / q.totient = 2 * (8 * L N * H / q.totient) by ring]
  apply abs_le.mpr
  obtain ⟨hp,hm⟩ := abs_le.mp h
  obtain ⟨h₃,h₄⟩ := abs_le.mp h₁
  have aux₁ := le_abs_self (hit N q b ξ (pos w) - pref N b ξ (pos w) / q.totient)
  have aux₂ := neg_le_abs (hit N q a ξ (pos w) - pref N a ξ (pos w) / q.totient)
  constructor
  · linarith [neg_le_abs (hit N q a ξ w - pref N a ξ w / q.totient)]
  · linarith [le_abs_self (hit N q a ξ w - pref N a ξ w / q.totient)]

private def pt (N H i : ℕ) := min N (1+i*H)
private def weight (N q H : ℕ) (ξ : ℝ) (w : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range (N/H+2), (devP N q (pt N H i) ξ w + devP N q (pt N H i) ξ (pos w))

private lemma node {i : ℕ} (hi : i < N/H+2) :
    devP N q (pt N H i) ξ w ≤ weight N q H ξ w ∧
    devP N q (pt N H i) ξ (pos w) ≤ weight N q H ξ w := by
  have hs := single_le_sum (s:=range (N/H+2))
    (f:=fun j => devP N q (pt N H j) ξ w + devP N q (pt N H j) ξ (pos w))
    (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (mem_range.mpr hi)
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hs,
    (le_add_of_nonneg_left (abs_nonneg _)).trans hs⟩

private def env (N q H : ℕ) (ξ : ℝ) (w : ℕ → ℕ → ℝ) :=
  3 * weight N q H ξ w + 16 * L N * H / q.totient

private lemma grid (hw : rows N ξ w) (hH : 0 < H) (ht : 1 ≤ t) (ht' : t ≤ N) :
    devP N q t ξ w ≤ env N q H ξ w ∧ devP N q t ξ (pos w) ≤ env N q H ξ w := by
  let i := (t-1)/H
  have hi : i ≤ N/H := Nat.div_le_div_right (by omega)
  have ha : 1 ≤ pt N H i := le_min (by omega) (by omega)
  have hat : pt N H i ≤ t := by
    have : i*H ≤ t-1 := Nat.div_mul_le_self _ _
    exact (min_le_right _ _).trans (by omega)
  have htb : t ≤ pt N H (i+1) := by
    have : t-1 < i*H+H := Nat.lt_div_mul_add hH
    unfold pt
    rw [add_mul,one_mul]
    exact le_min ht' (by omega)
  have hb : pt N H (i+1) ≤ N := min_le_left _ _
  have hh : pt N H (i+1) ≤ pt N H i + H := by
    unfold pt
    rw [add_mul,one_mul]
    omega
  have h₁ := node (N:=N) (q:=q) (ξ:=ξ) (w:=w) (show i < N/H+2 by omega)
  have h₂ := node (N:=N) (q:=q) (ξ:=ξ) (w:=w) (show i+1 < N/H+2 by omega)
  unfold env
  constructor
  · exact (interp hw ha hat htb hb hh).trans (by linarith [h₁.1,h₁.2,h₂.2])
  · have hp := interp (q:=q) (pos_rows hw) ha hat htb hb hh
    rw [show pos (pos w) = pos w by funext p m; simp [pos]] at hp
    exact hp.trans (by linarith [h₁.2,h₂.2])

private lemma to_interval (hl : 1 ≤ l) (hlr : l ≤ r) {B : ℝ}
    (h₁ : devP N q l ξ w ≤ B) (h₂ : devP N q r ξ w ≤ B) :
    |Zap N l r q ξ w - Zsum N l r ξ w / q.totient| ≤ 2*B := by
  rw [(interval_eq N q ξ w hl hlr).1,(interval_eq N q ξ w hl hlr).2,sub_div,
    show ∀ a b c d : ℝ, a-b-(c-d) = (a-c)-(b-d) by intros; ring,two_mul]
  exact (abs_sub _ _).trans (add_le_add h₂ h₁)

private def tau3 (q : ℕ) := (q.divisors.card:ℝ)^3

private lemma weight_total {s : ℝ} (hw : rows N ξ w)
    (hc : ∀ (u : ℕ → ℕ → ℝ), rows N ξ u → ∀ t, cost N s ξ (rowPart t u) ≤ N / L N ^ 40)
    (hp : ∀ (u : ℕ → ℕ → ℝ), rows N ξ u → ∀ t, cost N s ξ (primePart t u) ≤ N / L N ^ 40) :
    (∑ q ∈ mods N s, tau3 q * weight N q H ξ w) ≤ ((N/H:ℕ)+2:ℝ) * (4 * (N / L N^40)) := by
  have bd (u : ℕ → ℕ → ℝ) (hu : rows N ξ u) (t : ℕ) (ht : t ≤ N) :
      ∑ q ∈ mods N s, tau3 q * devP N q t ξ u ≤ 2 * (N / L N^40) := by
    calc
      _ ≤ ∑ q ∈ mods N s, tau3 q * fee N q t ξ u :=
        sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (prefix_cost ht) (by unfold tau3; positivity)
      _ ≤ _ := by
        simp only [fee,mul_add,sum_add_distrib,two_mul]
        exact add_le_add (hc u hu t) (hp u hu t)
  simp only [weight,mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ range (N/H+2), 4 * (N / L N^40) := by
      refine sum_le_sum fun i _ => ?_
      simp only [mul_add,sum_add_distrib]
      change _ ≤ (4:ℝ) * _
      rw [show (4:ℝ) = 2+2 by norm_num,add_mul]
      exact add_le_add (bd w hw _ (min_le_left _ _)) (bd (pos w) (pos_rows hw) _ (min_le_left _ _))
    _ = _ := by simp

private lemma grid_phi {s : ℝ} (hs : s < 1/2) (hN : 1 ≤ N) (hl : 1 ≤ L N) :
    ∑ q ∈ mods N s, tau3 q / q.totient ≤ 1024 * L N^9 := by
  have hsub : mods N s ⊆ Icc 1 N := (filter_subset _ _).trans (Icc_subset_Icc_right
    (Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (by exact_mod_cast hN) (by linarith))))
  calc
    _ ≤ ∑ q ∈ Icc 1 N, tau3 q / q.totient :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold tau3; positivity)
    _ ≤ 2 * (1+L N)^9 := by
      simpa [tau3,L] using ExceptionalModuli.sum_divisors_pow_div_totient_le 3 N hN
    _ ≤ 1024 * L N^9 := by
      have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1+L N) (show 1+L N ≤ 2*L N by linarith) 9
      rw [mul_pow] at h
      norm_num at h
      linarith

private lemma grid_arith {x y k v : ℝ} (hx : 0 < x) (hy : 1000 ≤ y)
    (hk : k ≤ y^20) (hv : v ≤ 2 * (x/y^20)) :
    6 * ((k+2) * (4 * (x/y^40))) + 32 * y * v * (1024 * y^9) ≤ x/y^8 := by
  have hp : 0 < y := by linarith
  have h1 : 1 ≤ y := by linarith
  have h20 := one_le_pow₀ h1 (n:=20)
  have hh : k+2 ≤ 3*y^20 := by linarith
  calc
    _ ≤ 6 * ((3*y^20) * (4 * (x/y^40))) + 32 * y * (2 * (x/y^20)) * (1024 * y^9) :=
      (add_le_add) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by positivity))
        (by norm_num)) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hv (by positivity)) (by positivity))
    _ = 72 * (x/y^20) + 65536 * (x/y^10) := by field_simp; ring
    _ ≤ 72 * (x/y^10) + 65536 * (x/y^10) :=
      (add_le_add_left) (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hx.le (by positivity) (pow_le_pow_right₀ h1 (by decide))) (by norm_num)) _
    _ ≤ y^2 * (x/y^10) := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by field_simp

theorem log_small (k : ℕ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, L N ^ k ≤ (N:ℝ)^e := by
  have h := (isLittleO_log_rpow_rpow_atTop k he).bound (by norm_num : (0:ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with N hb
  simpa [L,Real.norm_of_nonneg (show 0 ≤ (N:ℝ)^e by positivity)] using
    (le_trans (le_abs_self _) (show |Real.log N ^ (k:ℝ)| ≤ 1 * ‖(N:ℝ)^e‖ from hb))

theorem log_lim : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem obtain_control (hη : 0 < η) (hη' : η ≤ 1/10000) (hξ : 0 < ξ) :
    ∀ᶠ N : ℕ in atTop, ∀ (w : ℕ → ℕ → ℝ), rows N ξ w → ∃ e, controlled N η ξ w e := by
  have hs : 0 < σ η := by
    unfold σ
    nlinarith [Real.sq_sqrt hη.le]
  have hs' : σ η < 1/2 := sub_lt_self _ (Real.sqrt_pos.2 hη)
  filter_upwards [conv_cost ξ (σ η) hξ hs hs',prime_cost ξ (σ η) hξ hs hs',
    log_lim.eventually (eventually_ge_atTop 1000), log_small 20 (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop 1] with N hc hp hl hN hn
  intro w hw
  rw [Real.rpow_one] at hN
  have hl' : 1 ≤ L N := by linarith
  have hlp : 0 < L N := by linarith
  have hnr : (0:ℝ) < N := by exact_mod_cast hn
  let H := ⌈(N:ℝ)/L N^20⌉₊
  have h₁ : 1 ≤ (N:ℝ)/L N^20 := (one_le_div (by positivity)).2 hN
  have h₂ : (N:ℝ)/L N^20 ≤ H := Nat.le_ceil _
  have hH : 0 < H := Nat.cast_pos.mp ((by positivity : 0 < (N:ℝ)/L N^20).trans_le h₂)
  have hv : (H:ℝ) ≤ 2 * ((N:ℝ)/L N^20) := by
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ (N:ℝ)/L N^20)).le.trans (by linarith)
  have hk : ((N/H:ℕ):ℝ) ≤ L N^20 := by
    apply Nat.cast_div_le.trans
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ (by positivity)).mp h₂
  refine ⟨fun q => 2 * env N q H ξ w,?_,?_,?_⟩
  · intro q
    have he : 0 ≤ weight N q H ξ w :=
      sum_nonneg (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
    unfold env
    positivity
  · calc
      _ = 6 * (∑ q ∈ mods N (σ η), tau3 q * weight N q H ξ w) +
          32 * L N * H * (∑ q ∈ mods N (σ η), tau3 q / q.totient) := by
        rw [mul_sum,mul_sum,← sum_add_distrib]
        refine sum_congr rfl fun q _ => ?_
        unfold tau3 env
        ring
      _ ≤ _ := (add_le_add
        (mul_le_mul_of_nonneg_left (weight_total (H:=H) hw hc hp) (by norm_num : (0:ℝ) ≤ 6))
        (mul_le_mul_of_nonneg_left (grid_phi hs' hn hl') (by positivity : (0:ℝ) ≤ 32*L N*H))).trans
        (grid_arith hnr hl hk hv)
  · intro q _ l r h1 h2 h3
    have gl := grid (q:=q) hw hH h1 (h2.trans h3)
    have gr := grid (q:=q) hw hH (h1.trans h2) h3
    exact ⟨to_interval h1 h2 gl.1 gr.1,to_interval h1 h2 gl.2 gr.2⟩

end QSgn
