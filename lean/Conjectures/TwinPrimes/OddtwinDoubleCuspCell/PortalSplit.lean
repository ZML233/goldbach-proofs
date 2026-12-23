import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.PortalBilinear
import Conjectures.TwinPrimes.OddtwinSignedSieveProducts.Marks

/-! Exact endpoint handling for the desk transfer. -/
open scoped Classical Polynomial
open DswCubicOT.RoughDiscrepancy
noncomputable section
namespace FruitG1.Cartier
open PrimeBand
variable {F : Type} [Field F] [Fintype F]

def form (F : Type) [Field F] [Fintype F] (a b l e c d : ℝ) : Prop :=
  Hat.Vanish (F:=F) (fun κ n s h =>
    Hat.D κ n s h (Zc n c (Set.Ico a b)) (Zc n d (Set.Ico l e)))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9000 in
theorem split (z : ℝ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (n : ℕ) :
    Zc n z (Set.Ico a c) = fun m => Zc n z (Set.Ico a b) m + Zc n z (Set.Ico b c) m := by
  funext m
  unfold Zc
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  let t := ∑ x ∈ S, partWeight n m x
  by_cases ht : t < b
  · have e : t ∈ Set.Ico a c ↔ t ∈ Set.Ico a b :=
      ⟨fun h => ⟨h.1,ht⟩,fun h => ⟨h.1,ht.trans_le hbc⟩⟩
    have hno : t ∉ Set.Ico b c := fun h => ht.not_ge h.1
    dsimp only
    rw [ite_eq_right hno,add_zero]
    by_cases h : t ∈ Set.Ico a c
    · rw [ite_eq_left h,ite_eq_left (e.mp h)]
    · rw [ite_eq_right h,ite_eq_right (e.not.mp h)]
  · have e : t ∈ Set.Ico a c ↔ t ∈ Set.Ico b c :=
      ⟨fun h => ⟨le_of_not_gt ht,h.2⟩,fun h => ⟨hab.trans h.1,h.2⟩⟩
    have hno : t ∉ Set.Ico a b := fun h => ht h.2
    dsimp only
    rw [ite_eq_right hno,zero_add]
    by_cases h : t ∈ Set.Ico a c
    · rw [ite_eq_left h,ite_eq_left (e.mp h)]
    · rw [ite_eq_right h,ite_eq_right (e.not.mp h)]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9000 in
theorem flip {a b l e c d : ℝ} (h : form F a b l e c d) : form F l e a b d c :=
  vanish_congr (fun _ _ _ _ => D_symm _ _ _ _ _ _) h

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9000 in
theorem append_left {a b m l e c d : ℝ} (ha : a ≤ m) (hb : m ≤ b)
    (h₁ : form F a m l e c d) (h₂ : form F m b l e c d) : form F a b l e c d := by
  unfold form at *
  refine vanish_congr ?_ (Hat.van_add h₁ h₂)
  intro κ n s h
  rw [split c ha hb,D_add_left]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9000 in
theorem append_right {a b m l e c d : ℝ} (hl : l ≤ m) (he : m ≤ e)
    (h₁ : form F a b l m c d) (h₂ : form F a b m e c d) : form F a b l e c d :=
  flip (append_left hl he (flip h₁) (flip h₂))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9000 in
theorem center_eq (n : ℕ) (I : Set ℝ) (c : ℝ) :
    Zc n c I = mix (1-c) c (Zc n 0 I) (Zc n 1 I) := by
  funext m
  unfold mix Zc
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  dsimp only
  split_ifs <;> ring

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9000 in
theorem center_left {a b l e d : ℝ} (h₀ : form F a b l e 0 d) (h₁ : form F a b l e 1 d)
    (c : ℝ) : form F a b l e c d := by
  unfold form at *
  refine vanish_congr ?_ (Hat.van_add (Hat.van_mul (1-c) h₀) (Hat.van_mul c h₁))
  intro κ n s h
  rw [center_eq n (Set.Ico a b) c,D_mix_left]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9000 in
theorem centers {a b l e : ℝ}
    (h₀₀ : form F a b l e 0 0) (h₀₁ : form F a b l e 0 1)
    (h₁₀ : form F a b l e 1 0) (h₁₁ : form F a b l e 1 1)
    (c d : ℝ) : form F a b l e c d :=
  flip (center_left (flip (center_left h₀₀ h₁₀ c)) (flip (center_left h₀₁ h₁₁ c)) d)

end FruitG1.Cartier
end
