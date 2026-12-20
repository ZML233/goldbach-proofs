import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.EdgeCorrelation
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ResidueMask

/-! Outside a single small set of endpoint differences, every
residue class of every modulus up to k^20 has the expected
two-weight correlation to within N/k^21. No upper sieve input. -/

namespace GN06.EdgeCorrelation

open Finset GN06.EdgeFourier GN06.ResidueMask
noncomputable section
open scoped Classical

variable {I J H : Finset ℤ} {k N M q : ℕ} {F G f₁ f₂ g₁ g₂ : ℤ → ℝ} {δ : ℝ}

def overflow (I J H : Finset ℤ) (f₁ f₂ g₁ g₂ : ℤ → ℝ) (k N : ℕ) :=
  H.filter fun t =>
    (N:ℝ) < |corr I J f₁ f₂ t - corr I J g₁ g₂ t| * (k:ℝ)^21

private theorem power_sum (hf : ∀ x ∈ I, 0 ≤ f₁ x ∧ f₁ x ≤ (k:ℝ)^2) :
    ∑ x ∈ I, (f₁ x)^2 ≤ I.card * (k:ℝ)^4 := by
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => ?_
  apply (pow_le_pow_left₀ (hf x hx).1 (hf x hx).2 2).trans
  rw [← pow_mul]

theorem overflow_sq (hw : I.card + J.card ≤ N * k)
    (hf : ∀ y ∈ J, 0 ≤ f₂ y ∧ f₂ y ≤ (k:ℝ)^2)
    (hg : ∀ x ∈ I, 0 ≤ g₁ x ∧ g₁ x ≤ (k:ℝ)^2)
    (h₁ : ∀ ξ : ℝ, ‖fourier I f₁ ξ - fourier I g₁ ξ‖ ≤ δ)
    (h₂ : ∀ ξ : ℝ, ‖fourier J f₂ ξ - fourier J g₂ ξ‖ ≤ δ) :
    ((overflow I J H f₁ f₂ g₁ g₂ k N).card:ℝ) * (N:ℝ)^2 ≤
      2 * δ^2 * N * (k:ℝ)^47 := by
  let A := overflow I J H f₁ f₂ g₁ g₂ k N
  have he := correlation_sq A h₁ h₂
  have hW : (J.card:ℝ) + I.card ≤ (N:ℝ)*k := by rw [add_comm]; exact_mod_cast hw
  calc
    _ ≤ (∑ t ∈ A, (corr I J f₁ f₂ t - corr I J g₁ g₂ t)^2) * ((k:ℝ)^21)^2 := by
      rw [← nsmul_eq_mul,← sum_const,sum_mul]
      refine sum_le_sum fun t ht => ?_
      have h := (mem_filter.mp ht).2
      exact (pow_le_pow_left₀ (Nat.cast_nonneg N) h.le 2).trans_eq (by rw [mul_pow,sq_abs])
    _ ≤ 2*δ^2*((J.card:ℝ)*(k:ℝ)^4 + I.card*(k:ℝ)^4) * ((k:ℝ)^21)^2 := by
      exact mul_le_mul_of_nonneg_right (he.trans (mul_le_mul_of_nonneg_left
        (add_le_add (power_sum hf) (power_sum hg)) (by positivity))) (by positivity)
    _ ≤ 2*δ^2*(N*(k:ℝ)*(k:ℝ)^4) * ((k:ℝ)^21)^2 := by
      rw [← add_mul]
      gcongr
    _ = _ := by ring

set_option maxRecDepth 8192 in
theorem overflow_budget {n : ℕ} (hk : 2 ≤ k) (hn : 0 < N)
    (hd : 0 ≤ δ) (hδ : δ * (k:ℝ)^132 ≤ N)
    (h : (n:ℝ) * (N:ℝ)^2 ≤ 2 * δ^2 * N * (k:ℝ)^47) :
    n * k^174 ≤ N := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hw : 2 * (k:ℝ)^221 ≤ (k:ℝ)^(132*2) := by
    apply (mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ (k:ℝ)^221)).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by linarith only [hk']) (by decide)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_pow]
  apply le_of_mul_le_mul_right _ (pow_pos (Nat.cast_pos.mpr hn : (0:ℝ) < N) 2)
  calc
    _ = (n:ℝ)* (N:ℝ)^2 * (k:ℝ)^174 := by ring
    _ ≤ 2 * δ^2 * N * (k:ℝ)^47 * (k:ℝ)^174 :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = δ^2 * N * (2 * (k:ℝ)^221) := by ring
    _ ≤ δ^2 * N * (k:ℝ)^(132*2) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = (N:ℝ) * (δ * (k:ℝ)^132)^2 := by rw [pow_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hδ 2) (by positivity)

namespace Pair
variable {T : Pair}

def highError (T : Pair) (M k N : ℕ) (F G : ℤ → ℝ) (q : ℕ) (r : ℤ) :=
  overflow T.I T.J T.H (keep q r (progression M T.r₁ F)) (progression M T.r₂ F)
    (keep q r (progression M T.r₁ G)) (progression M T.r₂ G) k N

theorem Good.highError_budget (h : T.Good M k N F G δ) (hk : 2 ≤ k)
    (hn : 0 < N) (hδ : δ * (k:ℝ)^132 ≤ N) (q : ℕ) [NeZero q] (r : ℤ) :
    (T.highError M k N F G q r).card * k^174 ≤ N :=
  overflow_budget hk hn ((norm_nonneg _).trans (h.freq₁ 0)) hδ
    (overflow_sq h.width h.true₂ (keep_bound r h.model₁)
      (comparison q r h.freq₁) h.freq₂)

def irregular (T : Pair) (M k N : ℕ) (F G : ℤ → ℝ) :=
  (range (k^20)).biUnion fun q =>
    (range (k^20)).biUnion fun r => T.highError M k N F G (q+1) r

theorem Good.irregular_budget (h : T.Good M k N F G δ) (hk : 2 ≤ k)
    (hn : 0 < N) (hδ : δ * (k:ℝ)^132 ≤ N) :
    (T.irregular M k N F G).card * k^134 ≤ N := by
  let t := N / k^174
  have hx : (T.irregular M k N F G).card ≤ k^20 * (k^20 * t) := by
    unfold irregular
    have hz : (range (k^20)).card = k^20 := card_range _
    refine (card_biUnion_le_card_mul _ _ (k^20*t) ?_).trans (by rw [hz])
    intro q _
    refine (card_biUnion_le_card_mul _ _ t ?_).trans (by rw [hz])
    intro r _
    exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega : 0 < k))).mpr
      (h.highError_budget hk hn hδ (q+1) r)
  apply (Nat.mul_le_mul_right _ hx).trans
  calc
    _ = t * k^174 := by ring
    _ ≤ _ := Nat.div_mul_le_self _ _

end Pair
end
end GN06.EdgeCorrelation
