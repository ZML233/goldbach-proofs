import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.PortalSplit
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.PortalPolar

/-! Cartier cancellation over every fixed finite field of odd characteristic.
All endpoints and both centres are real, with the upper endpoints excluded. -/
open scoped Classical Polynomial
open DswCubicOT.RoughDiscrepancy
noncomputable section
namespace FruitG1.Cartier
open PrimeBand
variable {F : Type} [Field F] [Fintype F]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9000 in
theorem enclosed (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    {I J : Set ℝ} {a r : ℝ} (ha : 0<a) (hr : r ≤ 19/40)
    (hI : ∀ x ∈ I, x ∈ Set.Ico a r) (hJ : ∀ x ∈ J, x ∈ Set.Ico a r)
    (hm : (ringChar F:ℝ)*r < 1+((ringChar F:ℝ)-2)*a)
    {c d : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1) :
    Hat.Vanish (F:=F) (fun κ n s h => Hat.D κ n s h (Zc n c I) (Zc n d J)) := by
  have hp : 3 ≤ ringChar F := by
    have hp₂ := (CharP.char_is_prime F (ringChar F)).two_le
    have hn : ringChar F ≠ 2 := by
      intro heq
      have h₂ := (FiniteField.even_card_iff_char_two (F:=F)).mp heq
      have h₁ := Nat.odd_iff.mp ho
      omega
    omega
  exact cross_raw (ringChar F) F hp ha hr hI hJ hm hc hd

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9000 in
theorem close (F : Type) [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    {a b l e : ℝ} (ha : 0 < a) (hal : a ≤ l) (hb : b ≤ 19/40) (he : e ≤ 19/40)
    (hm : (ringChar F:ℝ)*max e b < 1+((ringChar F:ℝ)-2)*a) (c d : ℝ) :
    form F l e a b c d := by
  have hI : ∀ x ∈ Set.Ico l e, x ∈ Set.Ico a (max e b) :=
    fun _ h => ⟨hal.trans h.1,h.2.trans_le (le_max_left ..)⟩
  have hJ : ∀ x ∈ Set.Ico a b, x ∈ Set.Ico a (max e b) :=
    fun _ h => ⟨h.1,h.2.trans_le (le_max_right ..)⟩
  have h (x y : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
      form F l e a b x y :=
    enclosed F ho ha (max_le he hb) hI hJ hm hx hy
  have h₀ : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  exact centers (h 0 0 h₀ h₀) (h 0 1 h₀ h₁) (h 1 0 h₁ h₀) (h 1 1 h₁ h₁) c d

end FruitG1.Cartier
end
