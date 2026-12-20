import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.Geometry
import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.Circle

namespace Winding
open Real Finset
noncomputable section

def area (X ω : ℝ) := ∫ y : ℝ, W X ω y
def sample (X L ω : ℝ) (k : ℕ) :=
  ∫ y : ℝ, (W X ω y:ℂ) * e (B X L ω y + y * log k)
def beta (X L ω : ℝ) (k : ℕ) := Complex.arg (sample X L ω k)
def mass (X L ω : ℝ) (k : ℕ) := ‖sample X L ω k‖ / √(k:ℝ)
def weight (X L ω : ℝ) (k : ℕ) := ‖sample X L ω k‖ / (area X ω * √(k:ℝ))
def discrepancy (X L ω : ℝ) (k : ℕ) := ‖twist ω k - e (beta X L ω k)‖
def deviation (X L ω : ℝ) (k : ℕ) :=
  ‖e (beta X L ω k) - e (theta X L ω k - π/4)‖

def full (N : ℕ) := Icc 1 (4*N)
def total (N : ℕ) (L ω : ℝ) := ∑ k ∈ full N, weight N L ω k
def mismatch (N : ℕ) (L ω : ℝ) :=
  (∑ k ∈ full N, weight N L ω k * discrepancy N L ω k ^ 2) / total N L ω

lemma mass_nn (X L ω : ℝ) (k : ℕ) : 0 ≤ mass X L ω k := by unfold mass; positivity

lemma weight_eq (X L ω : ℝ) (k : ℕ) : weight X L ω k = mass X L ω k / area X ω := by
  unfold mass weight
  rw [div_div,mul_comm (area X ω)]

lemma discrepancy_cap (X L ω : ℝ) (k : ℕ) : discrepancy X L ω k ≤ 2 := chord_cap _ _

lemma discrepancy_nn (X L ω : ℝ) (k : ℕ) : 0 ≤ discrepancy X L ω k := norm_nonneg _

lemma deviation_nn (X L ω : ℝ) (k : ℕ) : 0 ≤ deviation X L ω k := norm_nonneg _

/- Keep the error multiplied by the mass even near the edges, where
the leading term can vanish. -/
structure Estimates (X L ω : ℝ) : Prop where
  area_pos : 0 < area X ω
  upper : ∀ k : ℕ, 1 ≤ k → mass X L ω k ≤ 34
  lower : ∀ k ∈ core X, 1/16 ≤ mass X L ω k
  phase : ∀ k : ℕ, (k:ℝ) ∈ scan X →
    mass X L ω k * deviation X L ω k ≤ 1/(1000*L)
  tail : ∀ k : ℕ, 1 ≤ k → (k:ℝ) ∉ scan X → mass X L ω k ≤ 1/L

variable {X L ω r : ℝ} {k : ℕ}

lemma Estimates.small (est : Estimates X L ω) (s : Size X L ω r) (hk : k ∈ core X) :
    deviation X L ω k ≤ (1/L)/4 := by
  have lp := s.lp
  have h := est.phase k (core_scan s.xp hk)
  have hl := mul_le_mul_of_nonneg_right (est.lower k hk) (deviation_nn X L ω k)
  have hmul : 1/(1000*L) = (1/L)/1000 := by ring
  rw [hmul] at h
  linarith [show 0 < 1/L by positivity]

lemma Estimates.angle (est : Estimates X L ω) (s : Size X L ω r) (k : ℕ) (hk : k ∈ core X) :
    0 < weight X L ω k ∧ |Complex.arg (e (beta X L ω k - theta X L ω k + π/4))| ≤ r := by
  constructor
  · rw [weight_eq]
    exact div_pos (lt_of_lt_of_le (by norm_num) (est.lower k hk)) est.area_pos
  rw [show beta X L ω k - theta X L ω k + π/4 =
    beta X L ω k - (theta X L ω k - π/4) by ring]
  apply (arg_chord _ _).trans
  change 2*deviation X L ω k ≤ r
  linarith [est.small s hk,s.margin,s.rp]

end
end Winding
