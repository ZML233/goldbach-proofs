import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomApproxCommuteIdem : (by classical exact ∀ {R : Type*} [Ring R] {a b : R}, IsIdempotentElem a → IsIdempotentElem b → Commute a b → IsIdempotentElem (a * b)) := by
  classical
  intro R _ a b ha hb hc
  show (a * b) * (a * b) = a * b
  calc (a * b) * (a * b) = a * (b * a) * b := by noncomm_ring
    _ = a * (a * b) * b := by rw [← hc.eq]
    _ = (a * a) * (b * b) := by noncomm_ring
    _ = a * b := by rw [ha, hb]
