import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.A17First
import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.A17Sums

section SourceBridge
open Finset
open scoped Classical
noncomputable section
namespace V17

def bins (α : ℝ) : Finset ℤ :=
  let n := ⌊(α - Real.pi/2) / Real.pi⌋
  Icc (n-1) (n+2)

lemma bins_card (α : ℝ) : (bins α).card = 4 := by
  unfold bins
  dsimp only
  rw [Int.card_Icc]
  omega

lemma cosXi_ratio (α : ℝ) (k : ℤ) :
    |cosXi α k| / Real.pi = |(α - Real.pi/2) / Real.pi - k| := by
  have H : (α - Real.pi/2) / Real.pi - k = -cosXi α k / Real.pi := by
    unfold cosXi
    field_simp
    ring
  rw [H,abs_div,abs_neg,abs_of_pos Real.pi_pos]

lemma bins_sum (α : ℝ) : ∑ k ∈ bins α, hat (cosXi α k) = 1 := by
  simp only [hat, cosXi_ratio]
  apply hat_unit_partition
  · simp only [bins,mem_Icc]; omega
  · simp only [bins,mem_Icc]; omega

lemma in_bins {α : ℝ} {k : ℤ} (hk : |cosXi α k| ≤ Real.pi + 1) : k ∈ bins α := by
  have hq := (div_le_iff₀ Real.pi_pos).mpr
    (show |cosXi α k| ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
  rw [cosXi_ratio,abs_le] at hq
  let y := (α - Real.pi/2) / Real.pi
  have hl := Int.floor_le y
  have hu := Int.lt_floor_add_one y
  change -2 ≤ y - k ∧ y - k ≤ 2 at hq
  change k ∈ Icc (⌊y⌋-1) (⌊y⌋+2)
  rw [mem_Icc]
  have h₁ : ⌊y⌋ - 2 ≤ k := by
    exact_mod_cast (show (⌊y⌋:ℝ) - 2 ≤ (k:ℝ) by linarith)
  have h₂ : k < ⌊y⌋ + 3 := by
    exact_mod_cast (show (k:ℝ) < (⌊y⌋:ℝ) + 3 by linarith)
  have hq' : |y - k| < 2 := by
    unfold y
    rw [← cosXi_ratio, div_lt_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_three]
  have h₀ : ⌊y⌋ - 2 < k := by
    exact_mod_cast (show (⌊y⌋:ℝ) - 2 < (k:ℝ) by linarith [(abs_lt.mp hq').2])
  omega

lemma hat_change {x y δ : ℝ} (hd : |x-y| < δ) : |hat x - hat y| ≤ δ := by
  have h := abs_le.mp ((abs_abs_sub_abs_le_abs_sub x y).trans hd.le)
  have hd' := (abs_nonneg _).trans hd.le
  have hb : δ / Real.pi ≤ δ := by
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  have hh : abs (|x| / Real.pi - |y| / Real.pi) ≤ δ := by
    rw [← sub_div,abs_div,abs_of_pos Real.pi_pos]
    exact (div_le_div_of_nonneg_right (abs_le.mpr h) Real.pi_pos.le).trans hb
  rw [abs_le] at hh
  unfold hat
  rw [abs_le]
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

lemma bins_estimate {ι : Type*} {s : Finset ι} {b : ι → ℤ} {v : ι → ℝ}
    {α δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/100)
    (hb : ∀ z ∈ s, |cosXi α (b z)| ≤ Real.pi + δ)
    (hv : ∀ z ∈ s, |v z - cosXi α (b z)| < δ)
    (hi : Set.InjOn b ↑s)
    (hf : ∀ k, |cosXi α k| ≤ Real.pi - δ → k ∈ s.image b) :
    s.card ≤ 4 ∧ |(∑ z ∈ s, hat (v z)) - 1| ≤ 8*δ := by
  have hs : s.image b ⊆ bins α := by
    intro k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    exact in_bins (by linarith [hb z hz])
  have hcard := card_le_card hs
  rw [card_image_of_injOn hi,bins_card] at hcard
  have h4 : (s.card:ℝ) ≤ 4 := by exact_mod_cast hcard
  have hsum : |(∑ z ∈ s, hat (v z)) - ∑ k ∈ s.image b, hat (cosXi α k)| ≤ 4 * δ := by
    rw [sum_image hi,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have ht := sum_le_card_nsmul s (fun z => |hat (v z) - hat (cosXi α (b z))|) δ
      (fun z hz => hat_change (hv z hz))
    rw [nsmul_eq_mul] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right h4 hd.le)
  have hrest : |(∑ k ∈ s.image b, hat (cosXi α k)) - 1| ≤ 4*δ := by
    rw [abs_sub_comm,← bins_sum α,← sum_sdiff_eq_sub hs]
    have hm : ∀ k ∈ bins α \ s.image b, |hat (cosXi α k)| ≤ δ := by
      intro k hk
      have hl := lt_of_not_ge (fun h => (mem_sdiff.mp hk).2 (hf k h))
      rw [abs_of_nonneg (show 0 ≤ hat _ from le_max_left _ _)]
      refine max_le hd.le ?_
      rw [sub_le_comm,le_div_iff₀ Real.pi_pos]
      nlinarith [Real.pi_gt_three]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have ht := sum_le_card_nsmul _ _ _ hm
    rw [nsmul_eq_mul] at ht
    have hc : (bins α \ s.image b).card ≤ 4 :=
      (card_le_card sdiff_subset).trans (bins_card α).le
    exact ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hd.le)
  exact ⟨hcard,(abs_sub_le _ _ _).trans ((add_le_add hsum hrest).trans (by linarith))⟩
end V17
end
-- BEGIN A17Bridge
noncomputable section
open Finset
open scoped Classical
namespace V17

set_option maxHeartbeats 800000 in
private theorem avb_order {f : ℂ → ℂ} {b H V : ℝ} {w : ℂ}
    (hf : AnalyticAt ℂ f (b + w / (H : ℂ)))
    (hz : f (b + w / (H : ℂ)) = 0)
    (hd : deriv (fun u : ℂ => f (b + u / (H : ℂ)) / (V : ℂ)) w ≠ 0) :
    analyticOrderNatAt f (b + w / (H : ℂ)) = 1 := by
  have hg : HasDerivAt (fun u : ℂ => (b : ℂ) + u / (H : ℂ)) (1 / (H : ℂ)) w :=
    ((hasDerivAt_id' w).div_const (H : ℂ)).const_add (b : ℂ)
  have ht := (hf.differentiableAt.hasDerivAt.comp w hg).div_const (V : ℂ)
  have hn : deriv f (b + w / (H : ℂ)) ≠ 0 := by
    intro he
    apply hd
    exact ht.deriv.trans (by rw [he, zero_mul, zero_div])
  rw [analyticOrderNatAt, hf.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz hn]
  simp

private theorem avb_same {α δ r : ℝ} {i j : ℤ} (hsmall : δ ≤ 1/100)
    (hi : |r - cosXi α i| < δ) (hj : |r - cosXi α j| < δ) : i = j := by
  have gap (k l : ℤ) (hlt : k < l) : cosXi α k + Real.pi ≤ cosXi α l := by
    have hkl : (k : ℝ) + 1 ≤ l := by exact_mod_cast (show k + 1 ≤ l by omega)
    unfold cosXi
    linarith [mul_le_mul_of_nonneg_right hkl Real.pi_pos.le]
  rw [abs_lt] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · linarith [gap i j h, Real.pi_gt_three]
  · exact h
  · linarith [gap j i h, Real.pi_gt_three]

variable {G : ℂ → ℂ} {K : ℕ} {x : X K} {s : Finset ℂ} {b δ : ℝ} {v : ℂ}

private theorem avb_strip (hh : 100 ≤ h K) (hs : covers G K x s)
    {z : ℂ} (hz : z ∈ cell s K b) :
    |h K * (z.re - b)| ≤ Real.pi ∧ |h K * z.im| ≤ 1 ∧ F G K x z = 0 := by
  obtain ⟨hzs, hzr⟩ := mem_filter.mp hz
  obtain ⟨_, _, hzi, hz0⟩ := (hs z).mp hzs
  refine ⟨hzr, ?_, hz0⟩
  rw [abs_mul, abs_of_pos (by linarith : 0 < h K)]
  rw [abs_mul, abs_of_pos (by unfold baseL; linarith : 0 < baseL K)] at hzi
  unfold baseL at hzi
  linarith [abs_nonneg z.im]

private theorem avb_back (hh : 100 ≤ h K) (hl : t K + 1 ≤ b)
    (hu : b ≤ t K + len K - 1) (hs : covers G K x s) {r : ℝ}
    (hr : |r| ≤ Real.pi) (hz : F G K x ((b : ℂ) + r / (h K : ℂ)) = 0) :
    ∃ z ∈ cell s K b, h K * (z.re - b) = r := by
  have hp : 0 < h K := by linarith
  have hsml : |r / h K| < 1 := by
    rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp]
    linarith [Real.pi_lt_four]
  let z : ℂ := ((b + r / h K : ℝ) : ℂ)
  have hre : z.re = b + r / h K := Complex.ofReal_re _
  have him : z.im = 0 := Complex.ofReal_im _
  have he : h K * (z.re - b) = r := by
    rw [hre, add_sub_cancel_left, mul_div_cancel₀ _ hp.ne']
  refine ⟨z, mem_filter.mpr ⟨(hs z).mpr ?_, by rw [he]; exact hr⟩, he⟩
  rw [abs_lt] at hsml
  refine ⟨by linarith, by linarith, by rw [him, mul_zero, abs_zero]; norm_num, ?_⟩
  simpa only [z, Complex.ofReal_add, Complex.ofReal_div] using hz

set_option maxHeartbeats 1200000 in
theorem near_cell_labels (hh : 100 ≤ h K) (hl : t K + 1 ≤ b)
    (hu : b ≤ t K + len K - 1) (hd : 0 < δ) (hsmall : δ ≤ 1/100)
    (hs : covers G K x s) (hv : v ≠ 0) (ha : near G K x b v δ)
    (hf : ∀ w : ℂ, ‖w‖ ≤ 6 → AnalyticAt ℂ (F G K x) ((b : ℂ) + w / (h K : ℂ)))
    (hr : ∀ w : ℂ, ‖w‖ ≤ 6 → w.im = 0 → (F G K x ((b : ℂ) + w / (h K : ℂ))).im = 0) :
    let α := (theta G b).re + Complex.arg v
    ∃ m : ℂ → ℤ,
      (∀ z ∈ cell s K b, z.im = 0 ∧ ordZ G K x z = 1 ∧
        |cosXi α (m z)| ≤ Real.pi + δ ∧ |h K * (z.re - b) - cosXi α (m z)| < δ) ∧
      Set.InjOn m ↑(cell s K b) ∧
      ∀ k : ℤ, |cosXi α k| ≤ Real.pi - δ → k ∈ (cell s K b).image m := by
  intro α
  let f : ℂ → ℂ := fun w => F G K x ((b : ℂ) + w / (h K : ℂ)) / (‖v‖ : ℂ)
  let W : ℂ → ℂ := fun z => (h K : ℂ) * (z - b)
  have hp : 0 < h K := by linarith
  have hH : (h K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hV : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
  have hw (z : ℂ) : (b : ℂ) + W z / (h K : ℂ) = z := by
    unfold W
    rw [mul_div_cancel_left₀ _ hH, add_sub_cancel]
  have hwre (z : ℂ) : (W z).re = h K * (z.re - b) := by simp [W]
  have hwim (z : ℂ) : (W z).im = h K * z.im := by simp [W]
  have hdiff : ∀ w : ℂ, ‖w‖ ≤ 6 → DifferentiableAt ℂ f w := by
    intro w hw'
    have hg : DifferentiableAt ℂ (fun u : ℂ => (b : ℂ) + u / (h K : ℂ)) w :=
      (differentiableAt_const _).add (differentiableAt_id.div_const _)
    exact ((hf w hw').differentiableAt.comp w hg).div_const _
  have hreal : ∀ r : ℝ, |r| ≤ 6 → (f r).im = 0 := by
    intro r hr'
    have him := hr r (by simpa using hr') (Complex.ofReal_im _)
    simp [f, Complex.div_im, him]
  have hnear : ∀ w : ℂ, ‖w‖ ≤ 6 → ‖f w - 2 * Complex.cos (w + α)‖ ≤ δ^2 := ha
  have hzero (z : ℂ) (hz : z ∈ cell s K b) : f (W z) = 0 := by
    unfold f
    rw [hw, (avb_strip hh hs hz).2.2, zero_div]
  have hc : ∀ z ∈ cell s K b, ∃ k : ℤ, |cosXi α k| ≤ Real.pi + δ ∧
      ‖W z - cosXi α k‖ < δ := by
    intro z hz
    obtain ⟨h₁, h₂, _⟩ := avb_strip hh hs hz
    exact cosPerturb_cover hd hsmall hnear (by rwa [hwre]) (by rwa [hwim]) (hzero z hz)
  choose! m hm using hc
  have hclose (z : ℂ) (hz : z ∈ cell s K b) :
      |h K * (z.re - b) - cosXi α (m z)| < δ := by
    have he := (Complex.abs_re_le_norm _).trans_lt (hm z hz).2
    rwa [Complex.sub_re, hwre, Complex.ofReal_re] at he
  refine ⟨m, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨r, _, _, hdv, huniq⟩ := cosPerturb_one hd hsmall hdiff hreal hnear (m z) (hm z hz).1
    have he := huniq (W z) (hm z hz).2.le (hzero z hz)
    have hzi : z.im = 0 := by
      have hi := congrArg Complex.im he
      rw [hwim, Complex.ofReal_im] at hi
      exact (mul_eq_zero.mp hi).resolve_left hp.ne'
    refine ⟨hzi, ?_, (hm z hz).1, hclose z hz⟩
    obtain ⟨hre, him, hz0⟩ := avb_strip hh hs hz
    have hw6 : ‖W z‖ ≤ 6 := by
      apply (Complex.norm_le_abs_re_add_abs_im (W z)).trans
      rw [hwre, hwim]
      linarith [Real.pi_lt_four]
    have hdz : deriv f (W z) ≠ 0 := by rw [he]; exact hdv
    have hord := avb_order (hf (W z) hw6) (by rw [hw]; exact hz0) (V := ‖v‖) hdz
    rw [hw] at hord
    exact hord
  · intro z hz y hy he
    obtain ⟨r, _, _, _, huniq⟩ := cosPerturb_one hd hsmall hdiff hreal hnear (m z) (hm z hz).1
    have ez := huniq (W z) (hm z hz).2.le (hzero z hz)
    have ey := huniq (W y) (by rw [he]; exact (hm y hy).2.le) (hzero y hy)
    calc
      z = (b : ℂ) + W z / (h K : ℂ) := (hw z).symm
      _ = (b : ℂ) + W y / (h K : ℂ) := by rw [ez, ey]
      _ = y := hw y
  · intro k hk
    obtain ⟨r, hprox, hroot, _, _⟩ := cosPerturb_one hd hsmall hdiff hreal hnear k (by linarith)
    have hrpi : |r| ≤ Real.pi := by
      have htri := abs_add_le (r - cosXi α k) (cosXi α k)
      rw [sub_add_cancel] at htri
      linarith
    have hz0 : F G K x ((b : ℂ) + r / (h K : ℂ)) = 0 :=
      (div_eq_zero_iff.mp hroot).resolve_right hV
    obtain ⟨z, hz, he⟩ := avb_back hh hl hu hs hrpi hz0
    exact mem_image.mpr ⟨z, hz, avb_same hsmall (hclose z hz) (by rwa [he])⟩

theorem near_cell_estimate (hh : 100 ≤ h K) (hl : t K + 1 ≤ b)
    (hu : b ≤ t K + len K - 1) (hd : 0 < δ) (hsmall : δ ≤ 1/100)
    (hs : covers G K x s) (hv : v ≠ 0) (ha : near G K x b v δ)
    (hf : ∀ w : ℂ, ‖w‖ ≤ 6 → AnalyticAt ℂ (F G K x) ((b : ℂ) + w / (h K : ℂ)))
    (hr : ∀ w : ℂ, ‖w‖ ≤ 6 → w.im = 0 → (F G K x ((b : ℂ) + w / (h K : ℂ))).im = 0) :
    (cell s K b).card ≤ 4 ∧ |(∑ z ∈ cell s K b, hw K b z) - 1| ≤ 10 * δ ∧
    ∀ z ∈ cell s K b, z.im = 0 ∧ ordZ G K x z = 1 ∧
      ∃ k : ℤ, |h K * (z.re - b) - cosXi ((theta G b).re + Complex.arg v) k| < δ := by
  obtain ⟨m, hm, hi, hfull⟩ := near_cell_labels hh hl hu hd hsmall hs hv ha hf hr
  obtain ⟨hc, hsum⟩ := bins_estimate (s := cell s K b) (b := m)
    (v := fun z => h K * (z.re - b)) (α := (theta G b).re + Complex.arg v) hd hsmall
    (fun z hz => (hm z hz).2.2.1) (fun z hz => (hm z hz).2.2.2) hi hfull
  refine ⟨hc, hsum.trans (by linarith), ?_⟩
  intro z hz
  obtain ⟨him, hord, _, he⟩ := hm z hz
  exact ⟨him, hord, m z, he⟩

end V17
end
-- BEGIN A17BridgeLocal
noncomputable section
open Finset Filter
open scoped Classical
namespace V17

theorem near_cell_estimate_eventually {G : ℂ → ℂ} (hG : LG G) :
    ∀ᶠ K : ℕ in atTop, ∀ {b δ : ℝ} {x : X K} {s : Finset ℂ} {v : ℂ},
    t K + 1 ≤ b → b ≤ t K + len K - 1 → b ≤ t K + K / 4 →
    0 < δ → δ ≤ 1/100 → covers G K x s → v ≠ 0 → near G K x b v δ →
    (cell s K b).card ≤ 4 ∧ |(∑ z ∈ cell s K b, hw K b z) - 1| ≤ 10 * δ ∧
    ∀ z ∈ cell s K b, z.im = 0 ∧ ordZ G K x z = 1 ∧
      ∃ k : ℤ, |h K * (z.re - b) - cosXi ((theta G b).re + Complex.arg v) k| < δ := by
  have hh : Tendsto h atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hh.eventually (eventually_ge_atTop 100), F_local, theta_local G hG]
    with K hK hF hθ
  intro b δ x s v hl hu hb hd hsmall hs hv ha
  have hlo : t K - 100 ≤ b := by linarith
  refine near_cell_estimate hK hl hu hd hsmall hs hv ha ?_ ?_
  · intro w hw
    have hw' : ‖w‖ ≤ 7 := by linarith
    exact ((hF b hlo hb w hw' G x).1 (hθ b hlo hb w hw').1).1
  · intro w hw hi
    apply ((hF b hlo hb w (by linarith) G x).2 hi).2
    have he : w = (w.re : ℂ) := Complex.ext rfl hi
    rw [he, ← Complex.ofReal_div, ← Complex.ofReal_add]
    exact theta_ofReal_im G hG _

end V17
end
end SourceBridge

section Sourcerot
noncomputable section
open Finset
open scoped Classical
namespace V17

private lemma avrot_add (x y : ℝ) : e (x+y) = e x * e y := by
  rw [e, e, e, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma avrot_lip (x y : ℝ) : ‖e x - e y‖ ≤ |x-y| := by
  have he : e x - e y = (e (x-y) - 1) * e y := by
    rw [sub_mul, one_mul, ← avrot_add, sub_add_cancel]
  rw [he, norm_mul, e, e, Complex.norm_exp_I_mul_ofReal, mul_one, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private lemma avrot_arg {v : ℂ} (hv : v ≠ 0) :
    e (-2 * Complex.arg v) = star v / v := by
  have hp : (‖v‖ : ℂ) * e (Complex.arg v) = v := by
    rw [e, mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I]
  have hc : (‖v‖ : ℂ) * e (-Complex.arg v) = star v := by
    have h := congrArg (fun w : ℂ => star w) hp
    simpa only [Complex.star_def, map_mul, Complex.conj_ofReal, e,
      ← Complex.exp_conj, Complex.conj_I, neg_mul, Complex.ofReal_neg, mul_neg] using h
  apply (eq_div_iff hv).mpr
  calc
    _ = e (-2 * Complex.arg v) * ((‖v‖ : ℂ) * e (Complex.arg v)) := by rw [hp]
    _ = star v := by
      rw [mul_left_comm, ← avrot_add, show -2 * Complex.arg v + Complex.arg v =
        -Complex.arg v by ring, hc]

lemma avrot_ideal (G : ℂ → ℂ) (K : ℕ) (c : ℝ) {v : ℂ} (hv : v ≠ 0) (k : ℤ) :
    e (2*h K*c - 2*(theta G c).re + 2*(Real.pi/2 - Complex.arg v + k*Real.pi)) =
      ideal G K c v := by
  have hp : e Real.pi = -1 := by rw [e, mul_comm, Complex.exp_pi_mul_I]
  have hk : e (k * (2*Real.pi)) = 1 := by
    unfold e
    rw [show Complex.I * (((k : ℝ) * (2*Real.pi) : ℝ) : ℂ) =
      k * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [show 2*(Real.pi/2 - Complex.arg v + k*Real.pi) =
    Real.pi + (-2 * Complex.arg v) + k*(2*Real.pi) by ring,
    avrot_add, avrot_add, avrot_add, hp, avrot_arg hv, hk, ideal]
  ring

lemma avrot_phase {G : ℂ → ℂ} {K : ℕ} {b c d y : ℝ} {v : ℂ} (hv : v ≠ 0)
    (ht : |(theta G b).re - (theta G c).re - h K*(b-c)| ≤ d)
    (k : ℤ) (hr : |h K*(y-b) - cosXi ((theta G b).re + Complex.arg v) k| < d) :
    ‖e (2*h K*y) - ideal G K c v‖ ≤ 4*d := by
  rw [← avrot_ideal G K c hv k]
  apply (avrot_lip _ _).trans
  rw [abs_le] at ht ⊢
  rw [cosXi, abs_lt] at hr
  constructor <;> linarith

lemma avrot_bump {K j : ℕ} {b d : ℝ} {z : ℂ} {s : Finset ℂ}
    (hh : 0 < h K) (hd : 0 < d) (hs : d ≤ 1/100)
    (hb : |b - center K j| ≤ d) (hscale : 4 / h K ≤ d) (hl : 4 ≤ lam K)
    (hz : z ∈ cell s K b) : |bump K j z - 1| ≤ d := by
  have hz' : |h K * (z.re-b)| ≤ Real.pi := (mem_filter.mp hz).2
  rw [abs_mul, abs_of_pos hh, mul_comm] at hz'
  have hzb : |z.re - b| ≤ d :=
    ((le_div_iff₀ hh).mpr (hz'.trans Real.pi_lt_four.le)).trans hscale
  have hzc : |z.re - center K j| ≤ 2*d := by
    linarith [abs_sub_le z.re b (center K j)]
  have hl0 : 0 < lam K := by linarith
  have hratio : |(z.re - center K j) / lam K| ≤ d / 2 := by
    rw [abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
    nlinarith
  have hany : |(z.re - center K j) / lam K| < 1 := by linarith
  have ha : |Real.pi * ((z.re - center K j) / lam K) / 2| ≤ d := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [mul_le_mul Real.pi_lt_four.le hratio (abs_nonneg _) (by norm_num)]
  dsimp only [bump]
  rw [ite_eq_left hany, Real.cos_sq', sub_right_comm, sub_self, zero_sub, abs_neg,
    abs_of_nonneg (sq_nonneg _)]
  refine Real.sin_sq_le_sq.trans ?_
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) ha 2).trans (by nlinarith)

private lemma avrot_atom {G : ℂ → ℂ} {K j : ℕ} {x : X K} {b d : ℝ}
    {z W : ℂ} (hi : z.im = 0) (ho : ordZ G K x z = 1)
    (hb : |bump K j z - 1| ≤ d) (he : ‖e (2*h K*z.re) - W‖ ≤ 4*d) :
    ‖((ordZ G K x z : ℝ) * hw K b z * bump K j z * damp (2*h K*z.im) : ℝ) *
      e (2*h K*z.re) - (hw K b z : ℂ) * W‖ ≤ hw K b z * (5*d) := by
  have h0 : damp 0 = 1 := by simp [damp, cut]
  have hn : 0 ≤ hw K b z := le_max_left _ _
  rw [hi, mul_zero, h0, mul_one, ho, Nat.cast_one, one_mul, Complex.ofReal_mul,
    mul_assoc, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
  apply mul_le_mul_of_nonneg_left _ hn
  have ha : ‖(bump K j z : ℂ) * e (2*h K*z.re) - e (2*h K*z.re)‖ ≤ d := by
    rw [← sub_one_mul, norm_mul, e, Complex.norm_exp_I_mul_ofReal, mul_one,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hb
  exact (norm_sub_le_norm_sub_add_norm_sub _ (e (2*h K*z.re)) _).trans
    ((add_le_add ha he).trans (by linarith))

private lemma avrot_sum {s : Finset ℂ} {f : ℂ → ℂ} {w : ℂ → ℝ} {W : ℂ} {d : ℝ}
    (hd : 0 < d) (hs : d ≤ 1/100) (hW : ‖W‖ = 1)
    (hw : |(∑ z ∈ s, w z) - 1| ≤ 10*d)
    (hf : ∀ z ∈ s, ‖f z - (w z : ℂ) * W‖ ≤ w z * (5*d)) :
    ‖(∑ z ∈ s, f z) - W‖ ≤ 20*d := by
  have h1 : ‖(∑ z ∈ s, f z) - ((∑ z ∈ s, w z : ℝ) : ℂ) * W‖ ≤ 10*d := by
    rw [Complex.ofReal_sum, sum_mul, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum hf).trans ?_)
    rw [← sum_mul]
    have h2 : ∑ z ∈ s, w z ≤ 2 := by linarith [(abs_le.mp hw).2]
    exact (mul_le_mul_of_nonneg_right h2 (show 0 ≤ 5*d by positivity)).trans (by linarith)
  have h2 : ‖((∑ z ∈ s, w z : ℝ) : ℂ) * W - W‖ ≤ 10*d := by
    rw [← sub_one_mul, norm_mul, hW, mul_one, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hw
  exact (norm_sub_le_norm_sub_add_norm_sub _ (((∑ z ∈ s, w z : ℝ) : ℂ) * W) _).trans
    ((add_le_add h1 h2).trans (by linarith))

lemma wave_ideal_of_cell {G : ℂ → ℂ} {K j : ℕ} {x : X K} {s : Finset ℂ}
    {b c d : ℝ} {v : ℂ} (hh : 0 < h K) (hd : 0 < d) (hs : d ≤ 1/100)
    (hv : v ≠ 0) (hc : c = center K j) (hb : |b - c| ≤ d)
    (hscale : 4 / h K ≤ d) (hl : 4 ≤ lam K)
    (ht : |(theta G b).re - (theta G c).re - h K*(b-c)| ≤ d)
    (hz : ∀ z ∈ cell s K b, z.im = 0 ∧ ordZ G K x z = 1 ∧
      ∃ k : ℤ, |h K*(z.re-b) - cosXi ((theta G b).re + Complex.arg v) k| < d)
    (hwgt : |(∑ z ∈ cell s K b, hw K b z) - 1| ≤ 10*d) :
    ‖wave G K j x s b - ideal G K c v‖ ≤ 20*d := by
  have hu : ‖ideal G K c v‖ = 1 := by
    rw [← avrot_ideal G K c hv 0, e, Complex.norm_exp_I_mul_ofReal]
  unfold wave
  refine avrot_sum hd hs hu hwgt ?_
  intro z hmem
  obtain ⟨hi, ho, k, hk⟩ := hz z hmem
  exact avrot_atom hi ho (avrot_bump hh hd hs (hc ▸ hb) hscale hl hmem)
    (avrot_phase hv ht k hk)

lemma wave_ideal_le {G : ℂ → ℂ} {K j : ℕ} {x : X K} {s : Finset ℂ}
    {b c d : ℝ} {v : ℂ} (hK : 2 ≤ K) (hd : 0 < d) (hs : d ≤ 1/100)
    (hv : v ≠ 0) (hc : c = center K j) (hb : |b - c| ≤ d)
    (hscale : 4 / h K ≤ d) (hl : 4 ≤ lam K)
    (ht : |(theta G b).re - (theta G c).re - h K*(b-c)| ≤ d)
    (hz : ∀ z ∈ cell s K b, z.im = 0 ∧ ordZ G K x z = 1 ∧
      ∃ k : ℤ, |h K*(z.re-b) - cosXi ((theta G b).re + Complex.arg v) k| < d)
    (hwgt : |(∑ z ∈ cell s K b, hw K b z) - 1| ≤ 10*d) :
    ‖wave G K j x s b - ideal G K c v‖ ≤ 100*d := by
  have hh : 0 < h K := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  exact (wave_ideal_of_cell hh hd hs hv hc hb hscale hl ht hz hwgt).trans (by linarith)

end V17
end
end Sourcerot

section SourceWaveJoin
noncomputable section
open Filter Finset
open scoped Classical
namespace V17

private lemma avwj_theta {G : ℂ → ℂ} (hG : LG G) {K : ℕ} (hk : 1000 ≤ K)
    {b c : ℝ} (hb : inZone K b) (hc : inZone K c) (hbc : |b-c| ≤ tol) :
    |(theta G b).re - (theta G c).re - h K * (b-c)| ≤ tol := by
  have hk' : (1000 : ℝ) ≤ K := by exact_mod_cast hk
  have hlin := theta_real_linear G hG K (by linarith) b c hb.1 hb.2 hc.1 hc.2
  have hre := (Complex.abs_re_le_norm _).trans hlin
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hre
  have hfac : 10 / (K : ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < K)]
    linarith
  exact hre.trans ((mul_le_of_le_one_left (abs_nonneg _) hfac).trans hbc)

private lemma avwj_band {K : ℕ} {ε c : ℝ} (p : ParamBounds K ε)
    {y : Ω K} (hy : y ∈ bandEvent K ε c) (r : ℤ) : bandValue K ε c r y ≠ 0 := by
  have hr : 0 < R K ε := lt_of_lt_of_le (by norm_num) p.R_ge
  have hb : 0 < Real.sqrt (B K ε) / 4 := by unfold B; positivity
  exact norm_pos_iff.mp (hb.trans_le (amp_norm_add_div_zed hy r))

theorem eventually_waveGoal (G : ℂ → ℂ) (hG : LG G) {ε : ℝ}
    (he : 0 < ε) (he' : ε < 1/2) :
    ∀ᶠ K : ℕ in atTop, ∀ j : ℕ, inner K j → ∀ r ∈ grid (P K),
      central K ε r → WaveGoal G K ε j r := by
  have hd : 0 < tol := by norm_num [tol]
  have hs : tol ≤ 1/100 := by norm_num [tol]
  filter_upwards [eventually_params he he', eventually_geo_central he hd,
    near_cell_estimate_eventually hG] with K p hgeo hcell
  intro j hj r hr hcentral y hy s hcover hnear
  obtain ⟨hc, hb, _⟩ := p.geo_grid hj hr
  obtain ⟨hbc, hscale, hlo, hhi⟩ := hgeo j hj r hcentral
  have ht := avwj_theta hG p.geo_K_ge hb hc hbc
  have hv := avwj_band p hy r
  obtain ⟨_, hwt, hz⟩ := hcell hlo hhi hb.2 hd hs hcover hv hnear
  have hh : 0 < h K := lt_of_lt_of_le (by norm_num) p.h_ge
  exact (wave_ideal_of_cell (j := j) hh hd hs hv rfl hbc hscale p.geo_lam.1 ht hz hwt).trans
    (by norm_num [tol])

end V17
end
end SourceWaveJoin
