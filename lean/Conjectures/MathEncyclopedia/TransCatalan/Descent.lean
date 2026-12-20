import Conjectures.MathEncyclopedia.TransCatalan.Comparison
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part044SpanMap
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part075Rect

-- SPDX-License-Identifier: Apache-2.0
/-!
If the two periods specialize with shifts kT and dT², respectively,
the combination 2J − T log(1+i) has shift (2d−k)T². Nonvanishing
of this 2-adic coefficient follows by reducing modulo two.
-/
noncomputable section
namespace CatalanProof
open Matrix
open OAI.NumberTheory.Transcendence Arith.Local

lemma tate_trans (h : Transcendental ℚ (Real.pi : ℂ)) :
    Transcendental ℚ tatePeriod := by
  intro ha
  apply h
  have h2 : IsAlgebraic ℚ (2 : ℂ) := by simpa using (isAlgebraic_natCast (R := ℚ) (A := ℂ) 2)
  apply IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (by norm_num :
    2 * Complex.I ≠ 0)) (h2.mul algI)
  rwa [show 2 * Complex.I * (Real.pi : ℂ) = tatePeriod by unfold tatePeriod; ring]

/-- Varying the embedding eliminates all nonzero coefficients, including
ones which are transcendental in the initial embedding. -/
theorem descent (ht : Transcendental ℚ tatePeriod) (z : ℤ_[2])
    (h : ∀ e : ℤ_[2] →+* ℂ, IsAlgebraic ℚ (tatePeriod ^ 2 * e z)) : z = 0 := by
  let e := stdEmbInt 2
  by_contra hz
  apply ht
  refine IsAlgebraic.of_pow (n := 2) (by decide) ?_
  by_cases ha : IsAlgebraic ℚ (e z)
  · have hn : e z ≠ 0 := fun h' => hz (stdEmbInt_injective 2 (h'.trans (map_zero e).symm))
    exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hn) ha
      (by rw [mul_comm]; exact h e)
  · have hb : Transcendental ℚ (e z + 1) :=
      fun h' => ha (by simpa using h'.sub isAlgebraic_one)
    obtain ⟨u, hu⟩ := Fields.exists_auto_transcendental (show Transcendental ℚ (e z) from ha) hb
    have hdiff := (h (u.toRingHom.comp e)).sub (h e)
    change IsAlgebraic ℚ (tatePeriod ^ 2 * u (e z) - tatePeriod ^ 2 * e z) at hdiff
    rwa [hu, mul_add, mul_one, add_sub_cancel_left] at hdiff

lemma parity (k d : ℤ_[2]) (hk : PadicInt.toZMod k ≠ 0) : 2*d - k ≠ 0 := by
  intro h
  apply hk
  rw [← sub_eq_zero.mp h, map_mul, map_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- A triangular comparison matrix acts by its scalar leading term on
the first nonzero layer of any column. -/
lemma Comparison.layer {P : Matrix W W ℂ} {v : W → ℤ} (h : Comparison P v)
    (x : W → ℂ) (i : W) (hx : ∀ j : W, j.val.length < i.val.length → x j = 0) :
    (P *ᵥ x) i = tatePeriod ^ i.val.length * x i := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
  · rw [h.triangular i i le_rfl, ite_eq_left rfl]
  · intro j _ hji
    rcases lt_or_ge j.val.length i.val.length with hj|hj
    · rw [hx j hj, mul_zero]
    · rw [h.triangular i j hj, ite_eq_right (Ne.symm hji), zero_mul]
  · simp

lemma Comparison.last {P : Matrix W W ℂ} {v : W → ℤ} (h : Comparison P v)
    (x : W → ℂ) (hn : (P *ᵥ x) nilW = 0)
    (hs : ∀ b, (P *ᵥ x) (singleW b) = 0) :
    (P *ᵥ x) pairW = tatePeriod ^ 2 * x pairW := by
  have he : x nilW = 0 := by
    rw [h.layer x nilW (by simp [nilW])] at hn
    simpa [nilW] using hn
  have hu (b : Bool) : x (singleW b) = 0 := by
    have hb := hs b
    rw [h.layer x _ (by
      intro j hj
      have e : j = nilW := Curves.BWord.ext (by simpa [singleW, nilW] using hj)
      rwa [e])] at hb
    exact (mul_eq_zero.mp hb).resolve_left (pow_ne_zero _ tatePeriod_ne_zero)
  apply h.layer
  rintro ⟨_|⟨b,_|⟨a,l⟩⟩,_⟩ hj
  · exact he
  · exact hu b
  · simp [pairW] at hj

end CatalanProof
