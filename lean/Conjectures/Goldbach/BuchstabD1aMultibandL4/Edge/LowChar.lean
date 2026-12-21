import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.LowGrid
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.Basic

/- A logarithmic cell in either prime band is an interval of primes.
   The product of its three upper endpoints is bounded by the height.
   Thus the square-root factors from the three character bounds combine. -/
noncomputable section
namespace L4Edge.Low
open Finset
open scoped Classical
variable {H L M p q r i j k d : ℕ} {m C : ℝ} {s t u : Finset ℕ}

def Twist (C : ℝ) :=
  ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ ≠ 1 →
    ∀ a b : ℕ, 2 ≤ a → a ≤ b →
      ‖∑ p ∈ (Ioc a b).filter Nat.Prime, χ (p : ZMod d)‖ ≤
        C * Real.sqrt b * Real.log (2 * (d:ℝ) * b)^2

def scale (H : ℕ) (C : ℝ) := 1 + 16*C*Real.log H^2

theorem side_prime (hs : s = lower L m ∨ s = upper L m) (hp : p ∈ s) :
    p.Prime ∧ Odd p := by
  rcases hs with rfl|rfl
  · exact ⟨(lower_spec hp).1,(lower_spec hp).2.1⟩
  exact ⟨(upper_spec hp).1,(upper_spec hp).2.1⟩

theorem fill (hl : 1 < L) (hs : s = lower L m ∨ s = upper L m)
    (hp : p ∈ bin L M s i) (hq : q ∈ bin L M s i)
    (hr : r.Prime) (ha : p ≤ r) (hb : r ≤ q) : r ∈ bin L M s i := by
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  have hp₀ := (side_prime hs hp).1.pos
  have hp₁ := (side_prime hs hp).1.two_le
  have hp₂ := (side_prime hs hp).2
  have hr₁ : r < L := hb.trans_lt (side_mem hl (.inr hs) hq).2.1
  have hr₂ : Odd r := hr.odd_of_ne_two (by obtain ⟨a,ha⟩ := hp₂; omega)
  have he := expo_mono L hp₀ ha
  have hf := expo_mono L hr.pos hb
  apply mem_filter.mpr
  constructor
  · rcases hs with rfl|rfl
    · exact in_lower ⟨hr,hr₂,(lower_spec hp).2.2.1.trans he,
        hf.trans_lt (lower_spec hq).2.2.2⟩ hr₁
    exact in_upper ⟨hr,hr₂,(upper_spec hp).2.2.trans he⟩ hr₁
  exact le_antisymm ((Nat.floor_mono (mul_le_mul_of_nonneg_right hf
    (Nat.cast_nonneg M))).trans_eq hq') (hp'.symm.trans_le
      (Nat.floor_mono (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg M))))

theorem log_bound (hd : 0 < d) (hdH : d ≤ H) (hp : 2 ≤ p) (hpH : p ≤ H) :
    Real.log (2 * (d:ℝ) * p)^2 ≤ (4 * Real.log H)^2 := by
  have hH : 2 ≤ (H:ℝ) := by exact_mod_cast hp.trans hpH
  have hm : 1 ≤ 2*(d:ℝ)*p :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast hd))
      (by exact_mod_cast (show 1 ≤ p by omega))
  have hu : 2*(d:ℝ)*p ≤ (H:ℝ)^3 := by
    rw [show (H:ℝ)^3 = H*(H:ℝ)*H by ring]
    gcongr
  have hu' := Real.log_le_log (zero_lt_one.trans_le hm) hu
  rw [Real.log_pow,Nat.cast_ofNat] at hu'
  exact pow_le_pow_left₀ (Real.log_nonneg hm)
    (show Real.log (2*(d:ℝ)*p) ≤ 4 * Real.log H by linarith [Real.log_natCast_nonneg H]) _

theorem bin_twist (hl : 1 < L) (hu : L ≤ H) (hC : 0 < C) (htw : Twist C)
    (hs : Side L m s) (h : (bin L M s i).Nonempty) [NeZero d] (hd : d ≤ H)
    (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) :
    ‖∑ p ∈ bin L M s i, χ (p : ZMod d)‖ ≤
      scale H C * Real.sqrt ((bin L M s i).max' h) := by
  set S := bin L M s i
  let a := S.min' h
  let b := S.max' h
  have ha : a ∈ S := min'_mem S h
  have hb : b ∈ S := max'_mem S h
  change ‖∑ p ∈ S, χ (p : ZMod d)‖ ≤ scale H C * Real.sqrt b
  rcases hs with hs|hs
  · have he : S = {1} := by
      have hb₁ : b = 1 := mem_singleton.mp (hs ▸ (mem_filter.mp hb).1 : b ∈ ({1}:Finset ℕ))
      refine Subset.antisymm (fun p hp => ?_) (singleton_subset_iff.mpr (hb₁ ▸ hb))
      exact hs ▸ (mem_filter.mp hp).1
    have h₁ : 1 ≤ scale H C := le_add_of_nonneg_right (by positivity)
    have hbe : b = 1 := mem_singleton.mp (he ▸ hb : b ∈ ({1}:Finset ℕ))
    simpa [he,hbe] using h₁
  have hap := side_prime hs (mem_filter.mp ha).1
  have hbp := (side_prime hs (mem_filter.mp hb).1).1
  have ha₂ : 2 ≤ a-1 := by
    obtain ⟨hp,⟨j,hj⟩⟩ := hap
    have := hp.two_le
    omega
  have hab : a ≤ b := min'_le S b hb
  have hbu := (side_mem hl (.inr hs) (mem_filter.mp hb).1).2.1.le.trans hu
  have hs' : S = (Ioc (a-1) b).filter Nat.Prime := by
    ext r
    rw [mem_filter,mem_Ioc]
    constructor
    · intro hr
      have h₁ : a ≤ r := min'_le S r hr
      exact ⟨⟨by omega,le_max' S r hr⟩,(side_prime hs (mem_filter.mp hr).1).1⟩
    rintro ⟨⟨h₁,h₂⟩,hr⟩
    exact fill hl hs ha hb hr (by omega) h₂
  change _ ≤ scale H C * Real.sqrt b
  rw [hs']
  apply (htw d χ hχ (a-1) b ha₂ (by omega)).trans
  apply (mul_le_mul_of_nonneg_left (log_bound (NeZero.pos d) hd hbp.two_le hbu)
    (by positivity : 0 ≤ C * Real.sqrt b)).trans
  unfold scale
  linarith only [Real.sqrt_nonneg (b:ℝ)]

theorem rect_twist (hl : 1 < L) (hu : L ≤ H) (hC : 0 < C) (htw : Twist C)
    (hs : Side L m s) (ht : Side L m t) (hu' : Side L m u)
    (he : i+j+k+3 ≤ M) [NeZero d] (hd : d ≤ H)
    (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) :
    ‖∑ x ∈ rect (bin L M s i) (bin L M t j) (bin L M u k), χ (prod x : ZMod d)‖ ≤
      scale H C ^ 3 * Real.sqrt H := by
  have h₀ : 0 ≤ scale H C := by unfold scale; positivity
  rcases (bin L M s i).eq_empty_or_nonempty with h|ha
  · simp [rect,h]; positivity
  rcases (bin L M t j).eq_empty_or_nonempty with h|hb
  · simp [rect,h]; positivity
  rcases (bin L M u k).eq_empty_or_nonempty with h|hc
  · simp [rect,h]; positivity
  let a := (bin L M s i).max' ha
  let b := (bin L M t j).max' hb
  let c := (bin L M u k).max' hc
  have h₁ : a ∈ bin L M s i := max'_mem _ ha
  have h₂ : b ∈ bin L M t j := max'_mem _ hb
  have h₃ : c ∈ bin L M u k := max'_mem _ hc
  have hp : a*b*c ≤ H := by
    obtain ⟨h₁,h₁'⟩ := mem_filter.mp h₁
    obtain ⟨h₂,h₂'⟩ := mem_filter.mp h₂
    obtain ⟨h₃,h₃'⟩ := mem_filter.mp h₃
    exact (live_lt (M:=M) hl (side_mem hl hs h₁).1 (side_mem hl ht h₂).1
      (side_mem hl hu' h₃).1 (by simpa only [total,tag,h₁',h₂',h₃'] using he)).le.trans hu
  have heq : (∑ x ∈ rect (bin L M s i) (bin L M t j) (bin L M u k), χ (prod x : ZMod d)) =
      (∑ p ∈ bin L M s i, χ (p : ZMod d)) * (∑ q ∈ bin L M t j, χ (q : ZMod d)) *
      ∑ r ∈ bin L M u k, χ (r : ZMod d) := by
    rw [sum_mul,sum_mul]
    simp only [rect,sum_product,prod,Nat.cast_mul,map_mul,mul_sum,sum_mul]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [heq,norm_mul,norm_mul]
  apply (mul_le_mul (mul_le_mul (bin_twist hl hu hC htw hs ha hd χ hχ)
    (bin_twist hl hu hC htw ht hb hd χ hχ) (norm_nonneg _) (by positivity))
      (bin_twist hl hu hC htw hu' hc hd χ hχ) (norm_nonneg _) (by positivity)).trans
  have hprod := Real.sqrt_le_sqrt (Nat.cast_le (α:=ℝ) |>.mpr hp)
  rw [Nat.cast_mul,Nat.cast_mul,Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity)] at hprod
  apply le_trans _ (mul_le_mul_of_nonneg_left hprod (pow_nonneg h₀ 3))
  change scale H C * Real.sqrt a * (scale H C * Real.sqrt b) * (scale H C * Real.sqrt c) ≤ _
  exact le_of_eq (by ring)

end L4Edge.Low
end
