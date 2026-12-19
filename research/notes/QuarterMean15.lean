import QuarterCredit15
namespace QuarterFifth.Dyadic11
open Finset
open scoped Classical
noncomputable section

def band15 (Y : ℕ) := (Ico Y (2*Y)).filter Even
def sums15 (Y : ℕ) := ((Icc 1 (2*Y)) ×ˢ (Icc 1 (2*Y))).filter
  fun x => x.2.Prime ∧ x.1+x.2 ∈ band15 Y

/-- Exact average before freezing the N-dependent cutoffs. -/
theorem swap15 (Y : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ N ∈ band15 Y, actual15 N (f N)) =
      ∑ x ∈ sums15 Y, f (x.1+x.2) x.1 * Real.log x.2 := by
  unfold actual15
  rw [sum_sigma']
  refine sum_bij (fun x _ => (x.2,x.1-x.2)) ?_ ?_ ?_ ?_
  · rintro ⟨N,n⟩ h
    obtain ⟨hh,hm⟩ := mem_sigma.mp h
    obtain ⟨hi,hp⟩ := mem_filter.mp hm
    obtain ⟨hn,hu⟩ := mem_Icc.mp hi
    have hx : N < 2*Y := (mem_Ico.mp (mem_filter.mp hh).1).2
    change (N-n).Prime at hp
    change 1 ≤ n at hn
    change n ≤ N at hu
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hn,hu.trans hx.le⟩,
      mem_Icc.mpr ⟨hp.one_le,(Nat.sub_le N n).trans hx.le⟩⟩,
      hp,by simpa only [Nat.add_sub_of_le hu] using hh⟩
  · rintro ⟨N,n⟩ hx ⟨M,m⟩ hy he
    have hu : n ≤ N := (mem_Icc.mp (mem_filter.mp (mem_sigma.mp hx).2).1).2
    have hv : m ≤ M := (mem_Icc.mp (mem_filter.mp (mem_sigma.mp hy).2).1).2
    change (n,N-n) = (m,M-m) at he
    obtain ⟨rfl,h⟩ := Prod.mk.inj he
    have : N = M := by omega
    rw [this]
  · rintro ⟨n,p⟩ h
    obtain ⟨hi,hp,hh⟩ := mem_filter.mp h
    have hn : 1 ≤ n := (mem_Icc.mp (mem_product.mp hi).1).1
    refine ⟨⟨n+p,n⟩,mem_sigma.mpr ⟨hh,mem_filter.mpr ⟨mem_Icc.mpr
      ⟨hn,Nat.le_add_right _ _⟩,?_⟩⟩,?_⟩
    · change (n+p-n).Prime
      simpa using (show p.Prime from hp)
    · simp
  · rintro ⟨N,n⟩ h
    have hu : n ≤ N := (mem_Icc.mp (mem_filter.mp (mem_sigma.mp h).2).1).2
    simp only [Nat.add_sub_of_le hu]

/-- Enclose a Buchstab step by the common value at the left endpoint. -/
theorem contract15 {k t a b c w : ℝ} (hk : 0 < k) (ht : 0 ≤ t) (hu : t ≤ 1)
    (ha : a ≤ c) (hb : c ≤ b)
    (hl : k*c+t*a ≤ (k+t)*w) (hh : (k+t)*w ≤ k*c+t*b) :
    (k*c+a)/(k+1) ≤ w ∧ w ≤ (k*c+b)/(k+1) := by
  have hp : 0 < k+t := by linarith
  constructor
  · rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ k+1 by positivity),
      mul_nonneg hk.le (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ha))]
  · rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ k+1 by positivity),
      mul_nonneg hk.le (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hb))]

theorem width15 {u c : ℝ} (hc : 0.5602 ≤ c)
    (h : |u-c| ≤ (0.57-0.5)/4/5/6) :
    |u-c| < 0.0011*c := by
  linarith

/-- Necessary rate if the same positive-part price is used throughout a band
    and the full negative part is credited exactly. -/
theorem rate15 (J : Finset ℕ) (M₃ M₄ b T : ℕ → ℝ) (rate budget : ℝ)
    (hb : 0 < ∑ n ∈ J, b n)
    (hm : 0.03069 * ∑ n ∈ J, b n ≤ ∑ n ∈ J, M₃ n)
    (ht : 0.587 * ∑ n ∈ J, M₃ n ≤ ∑ n ∈ J, T n)
    (hc : (∑ n ∈ J, (aRest15 n - M₄ n)) < 0.000085 * ∑ n ∈ J, b n)
    (h : ∀ n ∈ J, rate*T n - M₃ n + M₄ n - aRest15 n ≤ budget*b n) :
    (budget = 0.01203679 → rate < 2.37645) ∧
    (budget = 0.00736699 → rate < 2.11724) := by
  have hx := sum_le_sum h
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hx hc
  have hT : 0 ≤ ∑ n ∈ J, T n := by linarith
  constructor <;> intro he <;> by_contra! hr <;> subst budget <;>
    linarith only [mul_le_mul_of_nonneg_right hr hT, hb,hm,ht,hc,hx]

end
end QuarterFifth.Dyadic11
