import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.Rect
import Conjectures.TwinPrimes.OddtwinBoxUnsignedSwitch.Emp
import Conjectures.Goldbach.DswCubic.Prop26Bridge

namespace SubCompress

open Hat SubRectSelected Finset
open DswCubicOT DswCubicOT.RoughDiscrepancy DswCubicOT.Char3ConcreteUnsigned
open DswCubicOT.Char3UnsignedClosure Conjectures.Goldbach.DswCubic.ModelDecay
open scoped Classical

private lemma sel_eq_mark_gen (ψ : ℝ → ℝ) (n : ℕ) :
    sel ψ (19/40) n = unsignedMarkType n (19/40) ψ := by
  funext m
  unfold sel unsignedMarkType
  refine sum_congr rfl fun S _ => ?_
  exact if_congr Iff.rfl rfl rfl

private lemma rect_eq_raw (c : ℝ) (J : Set ℝ) (n : ℕ) :
    B c J n = ZRawType n J (w c) := by
  funext m
  unfold B raw ZRawType DswCubicOT.Char3ClosureAssembly.ZRaw
  refine sum_congr rfl fun S _ => ?_
  exact if_congr Iff.rfl rfl rfl

private lemma sel_model_bound_gen (ψ : ℝ → ℝ) (hp : ∀ t, |ψ t| ≤ 1) {κ : ℝ}
    (hk : 0 < κ) (hk1 : κ < 1) {n : ℕ} (hn : 0 < n) :
    |modelMeasure κ n (sel ψ (19/40) n)| ≤ 3 / κ^2 := by
  have hle : |modelMeasure κ n (sel ψ (19/40) n)| ≤
      modelMeasure κ n (fun m => (2 : ℝ)^m.card) := by
    unfold modelMeasure
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
    have hw : 0 ≤ lambdaWeight n p :=
      mul_nonneg (Nat.cast_nonneg n) (partitionWeight_nonneg p.parts)
    rw [abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (sel_bound ψ hp _ n p.parts) hw
  refine (hle.trans (modelMeasure_two_pow_le hk hk1 hn)).trans ?_
  have hle' : 2 / κ ≤ 2 / κ^2 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_of_le_one hk.le hk1.le (by decide : (2:ℕ) ≠ 0))
  rw [show (3:ℝ) / κ^2 = 2 / κ^2 + 1 / κ^2 by ring]
  exact add_le_add hle' le_rfl

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
lemma swap_rect (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (c : ℝ) (hc : 0 < c) (J : Set ℝ) (hj : Inside J) (ψ : ℝ → ℝ) (hp : ∀ t, |ψ t| ≤ 1) :
    Vanish (F := F) (fun κ n s h => emp κ n s h (sel ψ (19/40) n) (B c J n)) := by
  have hq : 3 ≤ Fintype.card F := by
    have h21 : (2 : F) ≠ 1 := by
      intro he
      have h : (1 : F) + 1 = 1 + 0 := by rw [one_add_one_eq_two, add_zero, he]
      exact one_ne_zero (add_left_cancel h)
    have hs : ({(2 : F), 1, 0} : Finset F).card = 3 := by simp [h2, h21]
    rw [← hs]
    exact Finset.card_le_univ _
  have hw : ∀ t ∈ J, |w c t| ≤ 1 := by
    intro t ht
    apply w_bound c hc t
    have h1 : 6/25 ≤ t := (hj t ht).1
    have h2 : t ≤ 42/100 := (hj t ht).2
    exact ⟨by linarith only [h1], by linarith only [h2]⟩
  have hb : ∀ t ∈ J, t ≤ 1 - 1/2 := fun t ht =>
    (hj t ht).2.trans (by norm_num)
  have hv := vanishesUniformly_unsignedMark_of_bounded hq (c := 19/40) (M_φ := 1)
    (C₁ := 0) (C₂ := 1) (by norm_num) (by norm_num) zero_le_one le_rfl zero_le_one
    ψ hp (B c J) (fun n _ m _ _ => by
      rw [zero_add, one_mul]
      exact raw_bound J (w c) hw n m)
  intro ε hε
  obtain ⟨k₁, hk₁, hv⟩ := hv _ (half_pos hε)
  obtain ⟨C, hC, k₂, hk₂, hm⟩ :=
    abs_modelMeasure_ZRawType_le (by norm_num : (0:ℝ) < 1/2) J (w c) hb hw 3
  refine ⟨min (min k₁ k₂) (min (1/2) ((ε/2)/(3*C))),
    lt_min (lt_min hk₁ hk₂) (lt_min (by norm_num) (by positivity)), fun κ hk hκ => ?_⟩
  obtain ⟨h12, h34⟩ := le_min_iff.mp hκ
  obtain ⟨h1, h2'⟩ := le_min_iff.mp h12
  obtain ⟨h3, h4⟩ := le_min_iff.mp h34
  filter_upwards [hv κ hk h1, hm κ hk h2', Filter.eventually_ge_atTop 1] with n hd hm' hn
  intro s h hh
  have hd' := hd s h ((BoxUnsigned.good_iff n s h).mp hh)
  unfold directedRoughDiscrepancy at hd'
  rw [← sel_eq_mark_gen] at hd'
  rw [← rect_eq_raw] at hm'
  have hprod : |modelMeasure κ n (sel ψ (19/40) n) * modelMeasure κ n (B c J n)| ≤ ε/2 := by
    rw [abs_mul]
    refine (mul_le_mul (sel_model_bound_gen ψ hp hk (by linarith only [h3]) hn) hm'
      (abs_nonneg _) (by positivity)).trans ?_
    rw [show 3 / κ^2 * (C * κ^3) = 3*C*κ by field_simp]
    exact (le_div_iff₀' (by positivity : 0 < 3*C)).mp h4
  have he : emp κ n s h (sel ψ (19/40) n) (B c J n) =
      empiricalPairMeasure F κ n s h (sel ψ (19/40) n) (B c J n) :=
    BoxUnsigned.emp_eq _ _ _ _ _ _
  rw [he]
  rw [abs_le] at hd' hprod ⊢
  constructor <;> linarith only [hd', hprod]

private lemma band_small_gen (c : ℝ) (hc : 0 < c) (I : Set ℝ) (hi : Inside I)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, |model κ n (B c I n)| ≤ ε := by
  have hw : ∀ t ∈ I, |w c t| ≤ 1 := fun t ht =>
    w_bound c hc t ⟨le_trans (by norm_num : (0:ℝ) ≤ 6/25) (hi t ht).1,
      (hi t ht).2.trans (by norm_num)⟩
  obtain ⟨C, hC, k, hk, hm⟩ := abs_modelMeasure_ZRawType_le
    (by norm_num : (0 : ℝ) < 1 / 2) I (w c)
    (fun t ht => (hi t ht).2.trans (by norm_num)) hw 1
  refine ⟨min k (ε / C), lt_min hk (div_pos hε hC), fun κ hκ hκk => ?_⟩
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hκk
  filter_upwards [hm κ hκ h₁] with n hn
  have he : model κ n (B c I n) = modelMeasure κ n (ZRawType n I (w c)) := by
    rw [rect_eq_raw]
    unfold model modelMeasure lambdaWeight
    refine sum_congr ?_ fun _ _ => rfl
    ext a
    simp [roughPartitions, Nat.Partition.restricted, Hat.y, roughCutoff]
  rw [he]
  rw [pow_one] at hn
  exact hn.trans ((le_div_iff₀' hC).mp h₂)

set_option maxHeartbeats 800000 in
lemma pair_of_emp (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) (c : ℝ) (hc : 0 < c)
    (I J : Set ℝ) (hi : Inside I) (hj : Inside J)
    (hv : Vanish (F := F) (fun κ n s h => emp κ n s h (B c I n) (B c J n))) :
    Vanish (F := F) (pair c I J) := by
  have hv' := van_flip F h2 (B c I) (B c J) hv
  intro ε hε
  obtain ⟨u, hu, hsum⟩ := van_add hv hv' ε hε
  obtain ⟨v, hv₀, hlo⟩ := band_small_gen c hc I hi _ (half_pos hε)
  obtain ⟨w', hw, hhi⟩ := band_small_gen c hc J hj 1 one_pos
  refine ⟨min u (min v w'), lt_min hu (lt_min hv₀ hw), fun κ hκ hk => ?_⟩
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hk
  obtain ⟨h₃, h₄⟩ := le_min_iff.mp h₂
  filter_upwards [hsum κ hκ h₁, hlo κ hκ h₃, hhi κ hκ h₄] with n hs hl hh
  intro s h hgood
  have hpair := hs s h hgood
  have hprod : |model κ n (B c I n) * model κ n (B c J n)| ≤ ε / 2 := by
    rw [abs_mul]
    exact (mul_le_mul hl hh (abs_nonneg _) (half_pos hε).le).trans_eq (mul_one _)
  unfold pair Hat.D Hat.dir
  rw [mul_comm (model κ n (B c J n)) (model κ n (B c I n))]
  rw [abs_le] at hpair hprod ⊢
  constructor <;> linarith only [hpair, hprod]

end SubCompress
