import Conjectures.Goldbach.Ogp16DarmonIndex.TraceProj
import Conjectures.Goldbach.Ogp16DarmonIndex.DoubleCentralizer

namespace RM

theorem trace_of_pair {κ : Type} [Fintype κ] [DecidableEq κ]
    {L : Type} [Field L] [NumberField L] (φ : L →ₐ[ℚ] Matrix κ κ ℚ)
    (card : Fintype.card κ = 2 * Module.finrank ℚ L) {a b x : Matrix κ κ ℚ}
    (ha : ∀ t, Commute a (φ t)) (hb : ∀ t, Commute b (φ t)) (ne : ¬ Commute a b)
    (xa : Commute x a) (xb : Commute x b)
    {j : Matrix κ κ ℝ} (hj : ∀ t, Commute j (real (φ t)))
    (vanish : ∀ t, (j * real (φ t)).trace = 0) : (j * real x).trace = 0 :=
  trace_of_pair_aux φ ha hb (fun _ => double_centralizer φ card ha hb ne) xa xb hj vanish

end RM
