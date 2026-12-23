import Mathlib

/- Goldbach BSD closure, OpenAI math family 386. Statement from
   OAI/NumberTheory/RankCircuits/Analytic/PNT.lean, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

open Filter Real
namespace LogWindows

theorem scaled {F : ℝ → ℝ} (h : (fun x => F x - exp x) =o[atTop] exp) (a : ℝ) :
    Tendsto (fun t => F (t+a) / exp t) atTop (nhds (exp a)) := by
  have hs : Tendsto (fun t : ℝ => t+a) atTop atTop :=
    tendsto_atTop_add_const_right _ a tendsto_id
  have hl := ((h.tendsto_div_nhds_zero.comp hs).add_const 1).mul_const (exp a)
  rw [zero_add, one_mul] at hl
  refine hl.congr' (Eventually.of_forall (fun t => ?_))
  change ((F (t+a) - exp (t+a)) / exp (t+a) + 1) * exp a = _
  rw [exp_add]
  field_simp
  ring

/-- Arbitrary weighted threshold sums with exponential growth meet every
    sufficiently late translate of a fixed open interval. -/
theorem hits {ι : Type*} (v w : ι → ℝ)
    (h : (fun t => (∑' i, if v i ≤ t then w i else 0) - exp t) =o[atTop] exp)
    {x y : ℝ} (hxy : x < y) :
    ∀ᶠ t : ℝ in atTop, ∃ i, t+x < v i ∧ v i < t+y := by
  obtain ⟨z,hxz,hzy⟩ := exists_between hxy
  let F := fun t : ℝ => ∑' i, if v i ≤ t then w i else 0
  have ht := (scaled (F := F) h x).eventually_lt (scaled (F := F) h z) (exp_lt_exp.mpr hxz)
  filter_upwards [ht] with t hlt
  by_contra! hn
  apply hlt.ne
  suffices F (t+x) = F (t+z) by rw [this]
  apply tsum_congr
  intro i
  by_cases hi : v i ≤ t+x
  · rw [if_pos hi, if_pos (hi.trans (by linarith))]
  · rw [if_neg hi, if_neg (not_le.mpr ((add_lt_add_right hzy t).trans_le (hn i (not_le.mp hi))))]

end LogWindows

theorem Conjectures.Goldbach.BsdClosurePntBasicPrime : (by classical exact ∀ (h : (fun x : ℝ => (∑' p : Nat.Primes, if Real.log p.val ≤ x then Real.log p.val else 0) - Real.exp x) =o[Filter.atTop] Real.exp) {x y : ℝ}, x < y → ∀ᶠ t : ℝ in Filter.atTop, ∃ p : Nat.Primes, t + x < Real.log p.val ∧ Real.log p.val < t + y) := by
  intro h x y hxy
  exact LogWindows.hits (fun p : Nat.Primes => Real.log p.val)
    (fun p => Real.log p.val) h hxy
