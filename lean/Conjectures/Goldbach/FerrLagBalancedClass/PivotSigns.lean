import Conjectures.Goldbach.FerrLagBalancedClass.PivotGlue

noncomputable section
open Finset Five.Aux Five.Contract
open scoped BigOperators Classical
namespace LagBalanced.Pivot
open LagBalanced.Moment LagBalanced.Cross

variable {Q A B d e f : ℕ} {K : ℝ} {P P' : ℕ}

def orient (eps b : Bool) := if b then eps else !eps
def digit (eps b : Bool) : ZMod 3 := 2^(orient eps b).toNat

theorem orient_not (eps b : Bool) : orient eps (!b) = !(orient eps b) := by
  cases b <;> simp [orient]

theorem digit_pair (eps b : Bool) : digit eps b + digit eps (!b) = 0 := by
  cases eps <;> cases b <;> decide

def residue (eps zero : Bool) : ZMod 3 := if zero then 0 else 2^eps.toNat

theorem choose_signs : ∀ u p : ZMod 3, ∃ eps zero : Bool, u = p+p+residue eps zero := by
  decide +kernel

theorem digit_three (eps zero r b c : Bool) (h : triple zero r b c) :
    digit eps r + digit eps b + digit eps c = residue eps zero := by
  cases zero <;> cases r <;> cases b <;> cases c <;>
    simp [triple] at h <;> cases eps <;> decide

theorem digit_five (eps zero l r a b c : Bool) (h : paired zero l r a b c) :
    digit eps l + digit eps r + digit eps a + digit eps b + digit eps c = residue eps zero := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · rw [show digit eps l + digit eps r + digit eps (!l) =
        digit eps l + digit eps (!l) + digit eps r by abel, digit_pair,zero_add]
    exact digit_three _ _ _ _ _ h
  · rw [add_assoc (digit eps l),digit_pair,add_zero]
    exact digit_three _ _ _ _ _ h

theorem pos3 (b : Bool) (i : Fin d) :
    (2:ZMod 3)^(index d b i).val = 2^b.toNat := by
  rw [index_val,pow_add,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow,mul_one]

theorem lift_balance (h : Nat.Coprime 3 Q) (p : ZMod 3) (n : ZMod (3*Q))
    (eps zero : Bool) (l r a b c : Bool) (x y : ZMod Q) (i j k : Fin d)
    (hz : (ZMod.chineseRemainder h n).1 = p+p+residue eps zero)
    (hw : paired zero l r a b c)
    (hs : x + y + pos Q d (orient eps a) i + pos Q d (orient eps b) j +
      pos Q d (orient eps c) k = (ZMod.chineseRemainder h n).2) :
    lift h p (orient eps l) x + lift h p (orient eps r) y +
      2^(index d (orient eps a) i).val + 2^(index d (orient eps b) j).val +
      2^(index d (orient eps c) k).val = n := by
  apply (ZMod.chineseRemainder h).injective
  simp only [map_add,lift,RingEquiv.apply_symm_apply,map_pow,map_ofNat]
  apply Prod.ext
  · change p + digit eps l + (p + digit eps r) +
        (2:ZMod 3)^(index d (orient eps a) i).val + 2^(index d (orient eps b) j).val +
        2^(index d (orient eps c) k).val = _
    rw [pos3,pos3,pos3,hz,← digit_five eps zero l r a b c hw]
    unfold digit
    abel
  · change x + y + (2:ZMod Q)^(index d (orient eps a) i).val +
      2^(index d (orient eps b) j).val + 2^(index d (orient eps c) k).val = _
    rwa [pow_index,pow_index,pow_index]

end LagBalanced.Pivot
