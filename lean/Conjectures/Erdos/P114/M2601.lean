import Conjectures.Erdos.P114.M2599
namespace EHP.Certificates.SepticCriticalPairs.SmallTop
open CriticalPair
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
def caps : ℕ → ℚ
  | 1 => 470/1000
  | 2 => 425/1000
  | 3 => 271/1000
  | 4 => 660/1000
  | 5 => 755/1000
  | _ => 0
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
abbrev Limit : ℚ := 1999/1000
set_option maxRecDepth 48000 in
set_option maxHeartbeats 90000000 in
abbrev BoxCovered (box : IntRectangle) := Covered 7 caps Limit box
end EHP.Certificates.SepticCriticalPairs.SmallTop


/- Based on the EHP certificates of Teng Zhang, f40d41fa. -/
namespace EHP.Certificates.SepticCriticalPairs.SmallTop
open CriticalPair

def steps (n : ℕ) : ℕ → ℕ
  | 0 => 1 <<< (n.log2 / 2 + 1)
  | k+1 => let x := steps n k; (x + n / x) / 2

def rootNat (n : ℕ) : ℕ :=
  let s := steps n 8
  if s * s ≤ n ∧ n < (s+1) * (s+1) then s else n.sqrt

set_option maxHeartbeats 4000000 in
theorem rootNat_eq (n : ℕ) : rootNat n = n.sqrt := by
  unfold rootNat
  dsimp only
  split
  · exact Nat.eq_sqrt.mpr (by assumption)
  · rfl

def upperFast (I : IntRectangle) : ℕ := rootNat I.normSq.hi.toNat + 1

open CriticalPair.Septic

def fast (I : IntRectangle) (w : Witness) : Bool :=
  let J := Rect.ofBox I
  let r := w.radius
  let D := fun j => rootNat (diff j J w).normSq + 1
  let V := fun j => rootNat (vals j J w).normSq + 1
  decide (0 < r ∧
    470 * D 0 * base^6 + 850 * D 1 * r * base^5 + 813 * D 2 * r^2 * base^4 +
    2640 * D 3 * r^3 * base^3 + 3775 * D 4 * r^4 * base^2 < 7000 * r^6 * base^8 ∧
    470 * V 0 * r * base^5 + 425 * V 1 * r^2 * base^4 + 271 * V 2 * r^3 * base^3 +
    660 * V 3 * r^4 * base^2 + 755 * V 4 * r^5 * base ≤ 13993 * base^14)

set_option maxHeartbeats 4000000 in
theorem fast_sound (I : IntRectangle) (w : Witness) (h : fast I w = true) :
    Valid 7 caps Limit I w := by
  unfold fast at h
  simp only [decide_eq_true_eq, Rect.z_normSq, z_diff, z_vals, Rect.z_ofBox, rootNat_eq] at h
  obtain ⟨h₀,h₁,h₂⟩ := h
  have hc₁ := Nat.cast_lt (α := ℚ) |>.mpr h₁
  have hc₂ := Nat.cast_le (α := ℚ) |>.mpr h₂
  norm_num [base] at hc₁ hc₂
  unfold Valid
  simp only [show 7 - 1 = (6:ℕ) from rfl, Finset.sum_range_succ, Finset.sum_range_zero]
  refine ⟨by exact div_pos (by exact_mod_cast h₀) (by norm_num [base]), ?_, ?_⟩
  · norm_num [caps, normBound, upperNorm, base]
    linarith only [hc₁]
  · norm_num [caps, normBound, upperNorm, base, Limit]
    linarith only [hc₂]

def fastTree (I : IntRectangle) : Tree → Bool
  | .outside => decide ((base:ℤ)^2<I.normSq.lo)
  | .leaf w => fast I w
  | .branch a b c d => fastTree (quadrant I false false) a &&
      fastTree (quadrant I true false) b && fastTree (quadrant I false true) c &&
      fastTree (quadrant I true true) d

set_option maxHeartbeats 4000000 in
theorem tree_sound (I : IntRectangle) (t : Tree) (h : fastTree I t = true) :
    BoxCovered I := by
  induction t generalizing I with
  | outside => exact ⟨.outside, by simpa only [Tree.check,fastTree] using h⟩
  | leaf w => exact ⟨.leaf w, by simpa only [Tree.check,decide_eq_true_eq] using fast_sound I w h⟩
  | branch a b c d ha hb hc hd =>
    simp only [fastTree, Bool.and_eq_true] at h
    exact covered_branch (ha _ h.1.1.1) (hb _ h.1.1.2) (hc _ h.1.2) (hd _ h.2)
end EHP.Certificates.SepticCriticalPairs.SmallTop
