import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Diag
import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Power

noncomputable section
open V17 Finset Filter MeasureTheory
open scoped Classical
namespace V16

def BaselineWindow : Prop :=
  ∀ {G : ℂ → ℂ} {K j m : ℕ} {x : X K} {s : Finset ℂ},
    1000 ≤ K → j < K → 10 ≤ h K →
    9/100 ≤ delta K → delta K ≤ 1/10 →
    0 < m → 9*m < Q K → m^3 ≤ Q K^2 →
    (Q K : ℝ) ≤ h K → covers G K x s →
    ∑ l ∈ (range m).filter (fun l : ℕ => 10 ≤ (l:ℝ)*delta K),
      ‖Am17.window G K (2*h K + l*delta K) j x‖^2 ≤
    10^10 * (Q K : ℝ) * ∑ r ∈ grid (Q K),
      (∑ z ∈ s with |z.re - (center K j + 2*Real.pi*r/(delta K*Q K))| ≤ 100*d K,
        (ordZ G K x z:ℝ))^2

lemma baseline_center_interval {K j : ℕ} {r : ℤ}
    (hk : 0 < K) (hj : j < K) (hq : 0 < Q K) (hd : 9/100 ≤ delta K)
    (hr : r ∈ grid (Q K)) :
    interval K (center K j + 2*Real.pi*r/(delta K*Q K)) := by
  have hr' : 2 * |(r : ℝ)| ≤ (Q K : ℝ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    have hn : 2 * r.natAbs ≤ Q K := by
      rw [grid, mem_Ico] at hr
      omega
    exact_mod_cast hn
  have hd' : 0 < delta K := by linarith
  have hq' : 0 < (Q K : ℝ) := by positivity
  have hb : |2*Real.pi*r/(delta K*Q K)| ≤ 50 := by
    rw [abs_div, abs_of_pos (mul_pos hd' hq'), abs_mul, abs_of_pos (by positivity :
      0 < 2*Real.pi), div_le_iff₀ (mul_pos hd' hq')]
    calc
      _ = Real.pi * (2 * |(r:ℝ)|) := by ring
      _ ≤ Real.pi * (Q K : ℝ) := mul_le_mul_of_nonneg_left hr' Real.pi_pos.le
      _ ≤ (50 * delta K) * Q K :=
        mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) hq'.le
      _ = _ := mul_assoc _ _ _
  obtain ⟨hc₁,hc₂⟩ := center_range hk hj
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  unfold interval
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) K]

theorem baseline_major (hw : BaselineWindow) {G : ℂ → ℂ} :
    ∀ᶠ K : ℕ in atTop, Count G K → (∀ x, (roots G K x (baseL K)).Finite) →
      Major (μ K) (fun x => ∑ l ∈ (range (cap K)).filter (fun l : ℕ => 10 ≤ (l:ℝ)*delta K),
        energy G K (2*h K+l*delta K) (xg K x 0)) (10^22*K*(h K)^2) := by
  filter_upwards [eventually_ge_atTop 1000, h_tendsto.eventually_ge_atTop 10,
    eventually_cap_Q] with K hk hh hp
  intro hc hf
  obtain ⟨hm,hq,hscale,hqh,hbig⟩ := hp
  have hq₀ : 0 < Q K := by omega
  obtain ⟨hp₁,_,hd,_⟩ := params_P_delta (K := K) (by linarith)
  have hd₁ : 9/100 ≤ delta K := by linarith
  have hd₂ : delta K ≤ 1/10 := by
    unfold delta
    rw [div_le_iff₀ (by linarith : (0:ℝ) < P K)]
    linarith
  let s := fun x => (hf (xg K x 0)).toFinset
  have hs (x) : covers G K (xg K x 0) (s x) := fun z => by simp [s]
  let u := fun (j : ℕ) (r : ℤ) (x : X K) =>
    (∑ z ∈ s x with |z.re - (center K j + 2*Real.pi*r/(delta K*Q K))| ≤ 100*d K,
      (ordZ G K (xg K x 0) z:ℝ))^2
  have hu (j) (hj : j ∈ range K) (r) (hr : r ∈ grid (Q K)) :
      Major (μ K) (u j r) (10^12 * (rad K)^2) := by
    obtain ⟨J,_,hJ₂,he,hb⟩ := hc 0 _ (baseline_center_interval
      (by omega) (mem_range.mp hj) hq₀ hd₁ hr)
    refine ⟨fun x => J x ^ 2,hJ₂,he,?_⟩
    filter_upwards [hb] with x hx
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => Nat.cast_nonneg _) (hx (s x) (hs x)) 2
  have hjm (j) (hj : j ∈ range K) := major_mul (major_sum _ (u j) (hu j hj))
    (by positivity : (0:ℝ) ≤ 10^10 * (Q K : ℝ))
  refine major_le (major_sum (range K) _ hjm) ?_ ?_
  · intro x
    unfold energy
    rw [sum_comm]
    exact sum_le_sum fun j hj =>
      hw hk (mem_range.mp hj) hh hd₁ hd₂ hm hq hscale hqh (hs x)
  · rw [card_range, grid_card, rad, d]
    have hq' : (Q K:ℝ) ≠ 0 := by positivity
    exact le_of_eq (by field_simp)

end V16
end
