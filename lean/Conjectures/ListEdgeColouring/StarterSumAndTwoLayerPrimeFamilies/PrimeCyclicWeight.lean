import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.WeightedBurnside
open Finset
open scoped BigOperators Classical

namespace StarterBurnside

theorem prime_fixed_iff {p : ℕ} [Fact (Nat.Prime p)] {X : Type*}
    [AddAction (ZMod p) X] {a : ZMod p} (ha : a ≠ 0) (x : X) :
    a +ᵥ x = x ↔ (1 : ZMod p) +ᵥ x = x := by
  classical
  have hAll {a : ZMod p} (ha : a ≠ 0) (h : a +ᵥ x = x) (g : ZMod p) :
      g +ᵥ x = x := by
    have hN (n : ℕ) : (n • a) +ᵥ x = x := by
      induction n with
      | zero => simp
      | succ n ih => rw [succ_nsmul,add_vadd,h,ih]
    have hE : (g/a).val • a = g := by
      rw [nsmul_eq_mul,ZMod.natCast_zmod_val,div_mul_cancel₀ _ ha]
    exact hE ▸ hN (g/a).val
  exact ⟨fun h => hAll ha h 1, fun h => hAll one_ne_zero h a⟩

theorem prime_cyclic_mod {p : ℕ} [Fact (Nat.Prime p)] {X : Type*}
    [Fintype X] [AddAction (ZMod p) X] (w : X → ZMod p)
    (hw : ∀ (g : ZMod p) (x : X), w (g +ᵥ x) = w x) :
    ∑ x : X, w x = fixedWeight w (1 : ZMod p) := by
  classical
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  have hz : ∑ g : ZMod p, fixedWeight w g = 0 := by
    rw [weighted_burnside w hw, ZMod.card,ZMod.natCast_self,zero_mul]
  have hz0 : fixedWeight w (0 : ZMod p) = ∑ x : X, w x := by simp [fixedWeight]
  have hsort (g : ZMod p) (hg : g ∈ (univ : Finset (ZMod p)).erase 0) :
      fixedWeight w g = fixedWeight w (1 : ZMod p) := by
    unfold fixedWeight
    exact Finset.sum_congr rfl (fun x _ => if_congr (prime_fixed_iff (mem_erase.mp hg).1 x) rfl rfl)
  have hr : (∑ g ∈ (univ : Finset (ZMod p)).erase 0, fixedWeight w g) =
      -fixedWeight w (1 : ZMod p) := by
    rw [Finset.sum_congr rfl hsort,Finset.sum_const,card_erase_of_mem (mem_univ (0 : ZMod p)),
      card_univ,ZMod.card,nsmul_eq_mul]
    have hC : ((p-1 : ℕ) : ZMod p) = -1 := by
      apply eq_neg_of_add_eq_zero_left
      calc
        _ = ((p-1+1 : ℕ) : ZMod p) := by simp
        _ = 0 := by rw [Nat.sub_add_cancel (by omega),ZMod.natCast_self]
    rw [hC,neg_one_mul]
  rw [← sum_erase_add (univ : Finset (ZMod p)) (fixedWeight w) (mem_univ (0 : ZMod p)),
    hr,hz0] at hz
  exact (neg_add_eq_zero.mp hz).symm

end StarterBurnside
