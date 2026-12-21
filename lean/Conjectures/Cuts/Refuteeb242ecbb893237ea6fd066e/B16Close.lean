import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Reduce
import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Power
import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Diag
import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.B16Band

noncomputable section
open V17 Finset Filter MeasureTheory
open scoped Classical
namespace V16

def CloseCount : Prop :=
  ∀ G, LG G → ∀ᶠ K in atTop, Count G K

def CloseMajor : Prop :=
  ∀ G, ∀ᶠ K in atTop, Count G K → (∀ x, (roots G K x (baseL K)).Finite) →
    Major (μ K) (fun x => ∑ l ∈ (range (cap K)).filter (fun l : ℕ => 10 ≤ (l : ℝ) * delta K),
      energy G K (2 * h K + l * delta K) (xg K x 0)) (10^22 * K * (h K)^2)

def CloseLower : Prop :=
  ∀ G, LG G → ∀ C, 0 < C → Compare G C → ∀ ε : ℝ, 0 < ε → ε < 1/2 →
    ∀ᶠ K in atTop, Count G K →
      (K : ℝ) * (h K)^2 / 10^31 ≤
        (∑ l ∈ pairs K ε, (∫ x, val G K (L K ε l.1 l.2) 0 x ∂μ K)) / (M K ε : ℝ)

private lemma close_integral {K : ℕ} {E : Finset ℝ}
    (V : ℝ → ℕ × ℕ → X K → ℝ)
    (hi : ∀ ε ∈ E, ∀ l ∈ pairs K ε, Integrable (V ε l) (μ K))
    {A : X K → ℝ} {B : ℝ} (hb : Major (μ K) A B)
    (hp : ∀ x, (∑ ε ∈ E, (∑ l ∈ pairs K ε, V ε l x) / (M K ε : ℝ)) ≤ A x) :
    (∑ ε ∈ E, (∑ l ∈ pairs K ε, ∫ x, V ε l x ∂μ K) / (M K ε : ℝ)) ≤ B := by
  let W := fun (ε : ℝ) (x : X K) => (∑ l ∈ pairs K ε, V ε l x) / (M K ε : ℝ)
  have hw : ∀ ε ∈ E, Integrable (W ε) (μ K) := fun ε he =>
    (integrable_finsetSum _ (hi ε he)).div_const _
  obtain ⟨U, hu, he, hU⟩ := hb
  calc
    _ = ∑ ε ∈ E, ∫ x, W ε x ∂μ K := by
      refine sum_congr rfl fun ε hε => ?_
      unfold W
      rw [integral_div, integral_finsetSum _ (hi ε hε)]
    _ = ∫ x, ∑ ε ∈ E, W ε x ∂μ K := (integral_finsetSum _ hw).symm
    _ ≤ ∫ x, U x ∂μ K := by
      apply integral_mono_ae (integrable_finsetSum _ hw) hu
      filter_upwards [hU] with x hx
      exact (hp x).trans hx
    _ ≤ B := he

private lemma close_params {G : ℂ → ℂ} {C : ℝ} (hcmp : Compare G C)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) :
    ∀ᶠ K in atTop, (0 < M K ε ∧ 5 * M K ε < cap K ∧
      10 ≤ 3 * (M K ε : ℝ) * delta K) ∧
      ∀ l ∈ pairs K ε, Integrable (val G K (L K ε l.1 l.2) 0) (μ K) := by
  filter_upwards [eventually_ge_atTop 2, h_tendsto.eventually_ge_atTop 100,
    (R_tendsto he).eventually_ge_atTop 2, eventually_M_lt_cap he he',
    eventually_mul_M_le_h (C := 1) zero_lt_one he he'] with K hk hh hr hmcap hmh
  rw [one_mul] at hmh
  have hm := (params_M_floor hr).1
  obtain ⟨hd,hd'⟩ := (params_P_delta (K := K) (by linarith)).2.2
  have hlow : 10 ≤ 3 * (M K ε : ℝ) * delta K := by
    calc
      (10 : ℝ) ≤ 3 * 100 * 0.09 := by norm_num
      _ ≤ _ := by gcongr
  have hpos : 0 < (M K ε : ℝ) := by linarith
  refine ⟨⟨by exact_mod_cast hpos, hmcap, hlow⟩, ?_⟩
  intro l hl
  obtain ⟨hi,hj⟩ := mem_product.mp hl
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have hu := (params_u hh hm hmh hd hd' _ _ hi' hj').2.2
  have hlo : 10 ≤ u K ε l.1 l.2 := by
    have hjr : (l.2 : ℝ) < M K ε := by exact_mod_cast hj'
    unfold u
    exact hlow.trans (mul_le_mul_of_nonneg_right
      (by linarith [Nat.cast_nonneg (α := ℝ) l.1]) (by linarith))
  have hgood : Good G C K (L K ε l.1 l.2) := by
    apply hcmp K hk
    · simpa only [L, add_sub_cancel_left] using hlo
    · simpa only [L, add_sub_cancel_left] using hu
  exact hgood.2.1 0

private lemma close_sep (E : Finset ℝ) (hE : (E : Set ℝ) ⊆ Set.Ioo 0 (1/2)) :
    ∀ᶠ K in atTop, ∀ ε ∈ E, ∀ η ∈ E, ε < η → 5 * M K ε < 3 * M K η := by
  rw [eventually_all_finset]
  intro ε hε
  rw [eventually_all_finset]
  intro η hη
  by_cases hlt : ε < η
  · exact (eventually_M_sep (hE hε).1 hlt (hE hη).2).mono fun _ h _ => h
  · exact Eventually.of_forall fun _ h => (hlt h).elim

private lemma close_pointwise (G : ℂ → ℂ) (K : ℕ) (E : Finset ℝ)
    (hE : ∀ ε ∈ E, 0 < M K ε ∧ 5 * M K ε < cap K ∧
      10 ≤ 3 * (M K ε : ℝ) * delta K)
    (hsep : ∀ ε ∈ E, ∀ η ∈ E, ε < η → 5 * M K ε < 3 * M K η) (x : X K) :
    (∑ ε ∈ E, (∑ l ∈ pairs K ε, val G K (L K ε l.1 l.2) 0 x) / (M K ε : ℝ)) ≤
      ∑ n ∈ (range (cap K)).filter (fun n : ℕ => 10 ≤ (n : ℝ) * delta K),
        energy G K (2 * h K + n * delta K) (xg K x 0) := by
  let U := fun (n : ℕ) => energy G K (2 * h K + n * delta K) (xg K x 0)
  have hU : ∀ n, 0 ≤ U n := by
    intro n
    unfold U energy
    exact sum_nonneg fun j _ => sq_nonneg _
  refine le_trans ?_ (sum_bandIndex_le K E (cap K) U hU hE hsep)
  refine sum_le_sum fun ε _ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine sum_le_sum fun l hl => ?_
  rw [L_eq_bandIndex hl]
  exact off_le G K _ (xg K x 0)

private lemma close_size {N K : ℕ} (hn : N = 10^53 + 1) (hk : 2 ≤ K) (hh : 100 ≤ h K) :
    10^22 * (K : ℝ) * (h K)^2 < (N : ℝ) * ((K : ℝ) * (h K)^2 / 10^31) := by
  have ht : 0 < (K : ℝ) * (h K)^2 := by
    have hk' : 0 < K := by omega
    have hh' : 0 < h K := by linarith
    positivity
  rw [hn]
  push_cast
  linarith only [ht]

theorem close_impossible (hc : CloseCount) (hb : CloseMajor) (hl : CloseLower) :
    Impossible := by
  intro G hG C hC hcmp
  obtain ⟨E, hE, hn⟩ :=
    (Set.Ioo_infinite (show (0 : ℝ) < 1/2 by norm_num)).exists_subset_card_eq (10^53 + 1)
  have hpar : ∀ᶠ K in atTop, ∀ ε ∈ E,
      (0 < M K ε ∧ 5 * M K ε < cap K ∧ 10 ≤ 3 * (M K ε : ℝ) * delta K) ∧
      ∀ l ∈ pairs K ε, Integrable (val G K (L K ε l.1 l.2) 0) (μ K) := by
    rw [eventually_all_finset]
    exact fun ε he => close_params hcmp (hE he).1 (hE he).2
  have hlow : ∀ᶠ K in atTop, ∀ ε ∈ E, Count G K →
      (K : ℝ) * (h K)^2 / 10^31 ≤
        (∑ l ∈ pairs K ε, (∫ x, val G K (L K ε l.1 l.2) 0 x ∂μ K)) / (M K ε : ℝ) := by
    rw [eventually_all_finset]
    exact fun ε he => hl G hG C hC hcmp ε (hE he).1 (hE he).2
  have hfalse : ∀ᶠ _K : ℕ in atTop, False := by
    filter_upwards [eventually_ge_atTop 2, h_tendsto.eventually_ge_atTop 100,
      hc G hG, hb G, close_sep E hE, hpar, hlow] with K hk hh hcount hmajor hsep hp hlower
    have hbase : Good G C K (baseL K) := by
      apply hcmp K hk
      · simp only [baseL, add_sub_cancel_left, le_refl]
      · unfold baseL
        linarith only [hh, Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num)]
    have hu := close_integral (E := E)
      (fun ε l => val G K (L K ε l.1 l.2) 0)
      (fun ε he => (hp ε he).2) (hmajor hcount hbase.1)
      (close_pointwise G K E (fun ε he => (hp ε he).1) hsep)
    apply (close_size hn hk hh).not_ge
    calc
      _ = ∑ _ε ∈ E, (K : ℝ) * (h K)^2 / 10^31 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := (sum_le_sum fun ε he => hlower ε he hcount).trans hu
  exact hfalse.exists.choose_spec

end V16
end
