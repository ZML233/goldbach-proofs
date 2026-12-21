import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.LowKernel
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019

/- The logarithmic mesh H^(-.000001) costs H^.000003 rectangles.
   There is room for this loss below the cutoff H^.49999. -/
noncomputable section
namespace L4Edge.Low
open Finset Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical

def bins (H : ℕ) := ⌈(H:ℝ)^(0.000001:ℝ)⌉₊
def lowSet (H : ℕ) := oddInterval 0 ⌊(H:ℝ)^(0.49999:ℝ)⌋₊

structure Budget (H J : ℕ) (C : ℝ) : Prop where
  twist : R6Up H C r6ι
  log : R6Up H (Real.log H) r6ι
  j : R6Up H ((J:ℝ)+1) r6ι
  fixed : R6Up H 600000 r6ι
  tau : R6Up H ((r3Tau H:ℝ)^J) r6ι
  loss₀ : R6Up H ((1+Real.log H)^r3Loss J 0) r6ι
  loss₃ : R6Up H ((1+Real.log H)^r3Loss J 3) r6ι

variable {H J L : ℕ} {C m : ℝ}

theorem height (H : ℕ) : R6Up H H 1 := ⟨by positivity,by simp⟩
theorem bins_low (H : ℕ) : (H:ℝ)^(0.000001:ℝ) ≤ bins H := Nat.le_ceil _

theorem mem_low {r : ℕ} (hr : r ∈ lowSet H) :
    0 < r ∧ (r:ℝ) ≤ (H:ℝ)^(0.49999:ℝ) := by
  obtain ⟨hr,hr'⟩ := mem_Ioc.mp (mem_filter.mp hr).1
  exact ⟨hr,(Nat.cast_le.mpr hr').trans (Nat.floor_le (by positivity))⟩

theorem card_low (H : ℕ) : R6Up H (lowSet H).card 0.49999 := by
  refine ⟨by positivity,?_⟩
  apply (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
  rw [Nat.card_Ioc,Nat.sub_zero]
  exact Nat.floor_le (by positivity)

section
variable [hh : R6Large H]
include hh

theorem bins_pos : 0 < bins H :=
  Nat.ceil_pos.mpr (Real.rpow_pos_of_pos r6_pos _)

theorem bins_up : R6Up H (bins H) 0.00000101 := by
  have he := (r6_exact H 0.000001).plus (r6_unit H) le_rfl (by norm_num)
  exact (he.raise (by norm_num [r6ι])).of_le (by positivity) (Nat.ceil_lt_add_one
    (by positivity : 0 ≤ (H:ℝ)^(0.000001:ℝ))).le

theorem low_cover (hlo : H ≤ 2*L) : lowSet H ⊆ Ioc 0 L := by
  intro r hr
  obtain ⟨hr,hr'⟩ := mem_low hr
  have he := ((r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times
    (r6_exact H 0.49999)).raise (b:=1) (by norm_num [r6ι])
  have ht := he.le
  rw [Real.rpow_one] at ht
  exact mem_Ioc.mpr ⟨hr,by
    exact_mod_cast (show (r:ℝ) ≤ L by linarith [show (H:ℝ) ≤ 2*L by exact_mod_cast hlo])⟩

theorem card_lost (h : Level L m) (hu : L ≤ H) (hlog : R6Up H (Real.log H) r6ι) :
    R6Up H (lost L m (bins H)).card 0.9999991 := by
  have h₀ := r6_exact H (1 - delta)
  have h₁ := (((r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 3) (by norm_num)).times
    (height H)).times hlog).over (bins_low H)
  have h₂ := (r6_exact H 0.5).times (r6_exact H 0.446)
  have h₃ := h₀.plus h₁ (c:=0.99999901) (by norm_num [delta]) (by norm_num [r6ι])
  have h₄ := h₃.plus h₂ (c:=0.99999902) (by norm_num [r6ι]) (by norm_num)
  exact (h₄.raise (by norm_num [r6ι])).of_le (by positivity) (lost_card h hu bins_pos)

theorem model_up (bud : Budget H J C) (htw : Twist C) (hC : 0 < C)
    (hl : 1 < L) (hu : L ≤ H) {d : ℕ} (hd₀ : 0 < d) (hd : d ≤ H) :
    R6Up H |FIGold.apSum L (model L m (bins H)) d| 0.5000031 := by
  have h₁ := ((r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 16) (by norm_num)).times
    bud.twist).times (bud.log.power 2)
  have h₂ : R6Up H (Low.scale H C) (0.000000005+r6ι) :=
    (r6_unit H).plus h₁ (by norm_num) (by norm_num [r6ι])
  have h₃ := ((r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 6) (by norm_num)).times
    (bins_up.power 3)).times ((h₂.power 3).times (height H).root)
  exact (h₃.raise (by norm_num [r6ι])).of_le (abs_nonneg _) (model_bound hl hu bins_pos hC htw hd₀ hd)

theorem model_sum (bud : Budget H J C) (htw : Twist C) (hC : 0 < C)
    (hl : 1 < L) (hu : L ≤ H) (hlo : H ≤ 2*L) {w : ℕ → ℝ}
    (hw : ∀ r ∈ lowSet H, |w r| ≤ ((J:ℝ)+1)*(r.divisors.card:ℝ)^J) :
    R6Up H |weightedError (lowSet H) w (FIGold.apSum L (model L m (bins H)))| 0.999994 := by
  have hsum : ∀ d ∈ lowSet H, R6Up H |w d * FIGold.apSum L (model L m (bins H)) d|
      (r6ι+r6ι+0.5000031) := by
    intro d hd
    obtain ⟨hd₀,hd'⟩ := mem_Ioc.mp (low_cover hlo hd)
    have hdH := hd'.trans hu
    have hτ : R6Up H ((d.divisors.card:ℝ)^J) r6ι := by
      exact bud.tau.of_le (by positivity) (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr (r3Tau_bound hd₀ hdH)) _)
    rw [abs_mul]
    exact ((bud.j.times hτ).of_le (abs_nonneg _) (hw d hd)).times
      (model_up bud htw hC hl hu hd₀ hdH)
  exact ((r6_sum_up (card_low H) hsum).raise (by norm_num [r6ι])).of_le
    (abs_nonneg _) (abs_sum_le_sum_abs ..)

end
end L4Edge.Low
end
