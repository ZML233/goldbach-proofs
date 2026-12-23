import Conjectures.TriangleLogSaving.Je09.Five

namespace JR13
open Puncture (V)
open TLS09 (Clear rate shift system4 tailValue)

structure PacketCase where
  a : V
  b : V
  c : V
  d : V
  global : V
  p : ℤ
  q : ℤ
  r : ℤ
  t : ℤ
  initial : ℚ
  terminal : ℚ

def PacketCase.stable (g : PacketCase) (K : ℕ) : Prop :=
  ∀ i j : ℕ, i ≤ K → j ≤ K → Clear g.a g.b g.c g.d i j →
    ∀ x y z t s : ℝ,
      system4 (shift g.a (rate ^ i)) (shift g.b (rate ^ i)) (shift g.c (rate ^ i))
        (shift g.d (rate ^ j)) (shift g.global (tailValue g.initial g.terminal K))
        x y z t s →
      (g.p : ℝ) * x + g.q * y + g.r * z + g.t * t = (136 * (K : ℝ) - 2) * s →
      x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0

end JR13
