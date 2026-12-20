import Conjectures.Erdos.P114.M0477
import Conjectures.Erdos.P114.M0069
namespace EHP.Certificates
def nonicStripCaps : ℕ → ℚ
  | 2 => 115/1000 | 3 => 20/1000 | 4 => 96/1000
  | 5 => 352/1000 | 6 => 600/1000 | 7 => 830/1000
  | 9 => 1 | _ => 0
def NonicGridHeight (caps : ℕ → ℚ) (linear : ℚ) (den x y b : ℕ) : Prop :=
  0 < b → nonicStripTest caps ((b:ℚ)/den)
    (stripSineLower 16 x) (linear*stripSineLower 144 (2*y))
instance (caps : ℕ → ℚ) (linear : ℚ) (den x y b : ℕ) :
    Decidable (NonicGridHeight caps linear den x y b) := by
  unfold NonicGridHeight nonicStripTest
  infer_instance
abbrev CheckedStripHeight := NonicGridHeight nonicStripCaps (1/3) 256
private theorem cast_sliceHeightTail (B : ℕ → ℚ) (m j : ℕ) (H : ℚ) :
    ((sliceHeightTail m j B H : ℚ):ℝ) =
      sliceHeightTail m j (fun k => (B k : ℝ)) (H:ℝ) := by
  simp [sliceHeightTail, Rat.cast_sum]
theorem nonicStripTest_cast (caps : ℕ → ℚ) (H X S : ℚ) (ht : nonicStripTest caps H X S) :
    nonicStripTest (fun j => (caps j : ℝ)) (H:ℝ) (X:ℝ) (S:ℝ) := by
  have hc : (fun j => ((nonicDerivativeCaps caps j : ℚ):ℝ)) =
      nonicDerivativeCaps (fun j => (caps j : ℝ)) := by
    funext j
    simp [nonicDerivativeCaps]
  unfold nonicStripTest at ht ⊢
  dsimp only at ht ⊢
  rw [←hc]
  simp only [←cast_sliceHeightTail]
  obtain ⟨hx, hd, h₁ | h₂⟩ := ht
  · refine ⟨by exact_mod_cast hx, by exact_mod_cast hd, Or.inl ?_⟩
    have h := (Rat.cast_lt (K:=ℝ)).mpr h₁
    push_cast at h
    exact h
  · refine ⟨by exact_mod_cast hx, by exact_mod_cast hd, Or.inr ?_⟩
    have h := (Rat.cast_lt (K:=ℝ)).mpr h₂
    push_cast at h
    exact h
def stripGridX (i : ℕ) : ℕ := stripAngleMargin 16 i 1
def stripGridY (phase i : ℕ) : ℕ := stripAngleMargin 144 (i+4*phase) 5 / 2
theorem stripGridX_lt (i : ℕ) : stripGridX i < 8 := by
  have he := Nat.mod_lt i (by decide : 0 < 16)
  dsimp [stripGridX,stripAngleMargin]
  omega
theorem stripGridY_lt (k i : ℕ) : stripGridY k i < 37 := by
  have he := Nat.mod_lt (i+4*k) (by decide : 0 < 144)
  dsimp [stripGridY,stripAngleMargin]
  omega
end EHP.Certificates
