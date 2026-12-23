import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

/- Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
   Original file: lean/OAI/NumberTheory/RankCircuits/Frames/Size.lean
   Original module: OAI.NumberTheory.RankCircuits.Frames.Size -/
section

namespace OAI.NumberTheory.RankCircuits.Frames

def radius (d : ℕ) : ℕ := ((8*d^4)^Nat.clog 2 d) * (2048 * (2*d+6))

theorem radius_pos {d} (hd : 0 < d) : 0 < radius d := by unfold radius; positivity

def bins (d : ℕ) : ℕ := 2 * radius d * 256 ^ d + 1

def length (d : ℕ) : ℕ :=
  (bins d ^ (d*d)) ^ 2 * 256 ^ d

theorem length_pos (d : ℕ) : 0 < length d := by unfold length bins; positivity

end OAI.NumberTheory.RankCircuits.Frames
