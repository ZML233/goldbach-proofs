import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Bill
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Cell

/- The two ranges meet at the same integer. Their estimates are both
   normalized at 2^k, before passage to the prime-weight normalization. -/
noncomputable section
namespace L4Edge
open Finset Filter WangSieve Dyadic2k.RI
open L2cCurve (Weight cutR)
open Goldbach.Dyadic2k.HighModulus
open WangS7 (r7High r7Above hbMax)

def totalError (N k : ℕ) (m : ℝ) (w : Weight) :=
  weightedError (oddModuli (hbMax k)) w (FIGold.apSum N (W N m))

def remBound (m a b η e : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, Even N → ∀ A : Weight, Seed η N A →
    Real.log N * |totalError N (Nat.clog 2 N) m
      (line N η (0.5709-b) (marked N a b) A)| ≤ e * base N

def lowBound (m : ℝ) : Prop :=
  ∀ (J : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2^k ≤ 2*L → L ≤ 2^k →
    ∀ w : Weight, (∀ r ∈ oddInterval 0 (hbT k), |w r| ≤ ((J:ℝ)+1)*(r.divisors.card : ℝ)^J) →
    |weightedError (oddInterval 0 (hbT k)) w (FIGold.apSum L (W L m))| ≤
      ε * ((2^k:ℕ):ℝ)/(Real.log (2^k:ℕ))^2

def highBound (m : ℝ) : Prop :=
  ∀ (J : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2^k ≤ 2*L → L ≤ 2^k →
    ∀ w : Weight, (∀ r ∈ r7High k, |w r| ≤ ((J:ℝ)+1)*(r.divisors.card : ℝ)^J) →
    Ready m J k w →
    |weightedError (r7Above (49999/100000) k) w (FIGold.apSum L (W L m))| ≤
      ε * ((2^k:ℕ):ℝ)/(Real.log (2^k:ℕ))^2

def admissibleLine (m a b η : ℝ) : Prop :=
  ∃ J : ℕ, ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Even N → 1 < N → 2^k ≤ 2*N → N ≤ 2^k →
  ∀ A : Weight, Seed η N A → Ready m J k (line N η (0.5709-b) (marked N a b) A)

private theorem split_ranges (k : ℕ) (w f : ℕ → ℝ) :
    weightedError (oddModuli (hbMax k)) w f =
      weightedError (oddInterval 0 (hbT k)) w f +
      weightedError (r7Above (49999/100000) k) w f := by
  have h := (WangS7.r7_modulus_ranges k).2.1
  have hs : oddModuli (hbMax k) =
      oddInterval 0 (hbT k) ∪ oddInterval (hbT k) (hbMax k) := by
    ext r
    simp only [oddModuli,oddInterval,mem_filter,mem_union,mem_Icc,mem_Ioc]
    constructor
    · rintro ⟨⟨hr,hr'⟩,ho⟩
      rcases le_or_gt r (hbT k) with hl|hu
      · exact .inl ⟨⟨hr,hl⟩,ho⟩
      · exact .inr ⟨⟨hu,hr'⟩,ho⟩
    · rintro (⟨⟨hr,hr'⟩,ho⟩|⟨⟨hr,hr'⟩,ho⟩)
      · exact ⟨⟨hr,hr'.trans h⟩,ho⟩
      · exact ⟨⟨by omega,hr'⟩,ho⟩
  have hd : Disjoint (oddInterval 0 (hbT k)) (oddInterval (hbT k) (hbMax k)) := by
    refine disjoint_left.mpr fun r hr hr' => ?_
    exact (mem_Ioc.mp (mem_filter.mp hr').1).1.not_ge (mem_Ioc.mp (mem_filter.mp hr).1).2
  unfold weightedError
  rw [hs,sum_union hd]; rfl

private theorem scale_joint {e x y l s N H : ℝ} (he : 0 < e) (hl : 0 < l)
    (hs : l ≤ s) (hN : 0 ≤ N) (hH : H ≤ 2*N) (hp : 1/2 ≤ x)
    (hy : |y| ≤ e/8 * H/s^2 + e/8 * H/s^2) :
    l * |y| ≤ e * (x * N / l) := by
  have hs' := hl.trans_le hs
  have h₁ : |y| ≤ e * (1/2) * N / l^2 := by
    refine hy.trans ?_
    rw [← add_div]
    refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ hl.le hs 2)
    linarith only [mul_le_mul_of_nonneg_left hH he.le]
  refine (mul_le_mul_of_nonneg_left h₁ hl.le).trans ?_
  calc
    _ = e * ((1/2) * N / l) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp hN) hl.le) he.le

theorem join_errors {m a b η e : ℝ} (ha : 0.3328 ≤ a)
    (hη : η ≤ cutR (0.5709-b)) (he : 0 < e)
    (hL : lowBound m) (hH : highBound m) (hR : admissibleLine m a b η) :
    remBound m a b η e := by
  obtain ⟨J,hR⟩ := hR
  have he' : 0 < e/8 := by positivity
  filter_upwards [FIGold.upper_clog_tendsto.eventually hR,
    FIGold.upper_clog_tendsto.eventually (hL J _ he'),
    FIGold.upper_clog_tendsto.eventually (hH J _ he'),
    eventually_gt_atTop 1] with N hR' hL' hH' hN hev A hs
  obtain ⟨hl,hu⟩ := FIGold.upper_clog_bounds hN
  let k := Nat.clog 2 N
  let w := line N η (0.5709-b) (marked N a b) A
  have hw (r : ℕ) (hr : 0 < r) : |w r| ≤ ((J:ℝ)+1)*(r.divisors.card : ℝ)^J := by
    have hcard : (1:ℝ) ≤ r.divisors.card := by
      exact_mod_cast (card_pos.mpr (show r.divisors.Nonempty from
        ⟨r,Nat.mem_divisors.mpr ⟨dvd_refl _,hr.ne'⟩⟩))
    exact (line_bound hN ha Subset.rfl hs hη r).trans
      (one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ hcard))
  have h1 := hL' N hev hl hu w (fun r hr => hw r (mem_Ioc.mp (mem_filter.mp hr).1).1)
  have h2 := hH' N hev hl hu w (fun r hr => hw r
    (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (mem_filter.mp hr).1).1)) (hR' N hev hN hl hu A hs)
  have hp : (1:ℝ) < N := by exact_mod_cast hN
  refine scale_joint (H:=((2^k:ℕ):ℝ)) he (Real.log_pos hp)
    (Real.log_le_log (zero_lt_one.trans hp) (Nat.cast_le.mpr hu))
    (Nat.cast_nonneg N) (by exact_mod_cast hl) (sing_half N) ?_
  rw [totalError,split_ranges]
  exact (abs_add_le ..).trans (add_le_add h1 h2)

end L4Edge
end
