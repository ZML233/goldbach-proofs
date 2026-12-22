import Mathlib
import Conjectures.Goldbach.FerrNextLogTracePair
import Conjectures.Goldbach.FerrNextLogCountCertificate

open Finset

theorem Conjectures.Goldbach.FerrNextLogLargeCoefficient : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let w := fun a : (ZMod N)ˣ => if (a : ZMod N).val.Prime then Real.log ((a : ZMod N).val : ℝ) else 0
    let F := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (w a : ℂ) * χ (a : ZMod N)
    let T := fun η : DirichletCharacter ℂ N => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F χ) * F (χ * η)
    let d := (N.totient : ℝ)
    let E := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun η => η ≠ 1 ∧ η (-1) = 1)
    let h := fun a : (ZMod N)ˣ => w a * w (-a)
    let B := (Finset.univ : Finset (ZMod N)ˣ).filter (fun a => 0 < h a)
    0 < B.card → 2 * B.card ≤ N.totient →
    ∃ η ∈ E, ((T 1).re)^2 ≤ 2 * (B.card:ℝ) * ‖T η‖^2) := by
  classical
  intro N _ hn he w F T d E h B hB hsmall
  -- The principal trace is real and is positive on nonempty support.
  have principal : T 1 = ((d * ∑ a, h a : ℝ) : ℂ) := by
    have tr : T 1 = (d : ℂ) * ∑ a : (ZMod N)ˣ,
        (h a : ℂ) * (1 : DirichletCharacter ℂ N) (a : ZMod N) :=
      Conjectures.Goldbach.FerrNextLogTracePair N hn he 1
    rw [tr]
    simp [MulChar.one_apply]
  have hw (a : (ZMod N)ˣ) : 0 ≤ w a := by
    dsimp only [w]
    split
    · rename_i hp
      exact Real.log_nonneg (by exact_mod_cast hp.one_le)
    · exact le_rfl
  have hsum : 0 < ∑ a, h a := by
    obtain ⟨a, ha⟩ := card_pos.mp hB
    exact sum_pos' (fun b _ => mul_nonneg (hw b) (hw (-b)))
      ⟨a, mem_univ _, (mem_filter.mp ha).2⟩
  have hd : 0 < d := by
    unfold d
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos N)
  have hpos : 0 < (T 1).re ^ 2 := by
    rw [principal, Complex.ofReal_re]
    exact pow_pos (mul_pos hd hsum) 2
  have hnorm : ‖T 1‖ ^ 2 = (T 1).re ^ 2 := by
    rw [principal, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  -- The support bound absorbs the principal term of the energy estimate.
  have cert : d * (T 1).re ^ 2 ≤
      (B.card : ℝ) * (‖T 1‖ ^ 2 + ∑ η ∈ E, ‖T η‖ ^ 2) :=
    Conjectures.Goldbach.FerrNextLogCountCertificate N hn he
  rw [hnorm] at cert
  have hhalf : 2 * (B.card : ℝ) ≤ d := by
    unfold d
    exact_mod_cast hsmall
  have energy : d * (T 1).re ^ 2 ≤
      2 * (B.card : ℝ) * ∑ η ∈ E, ‖T η‖ ^ 2 := by
    linarith only [cert, mul_le_mul_of_nonneg_right hhalf hpos.le]
  -- Omitting the principal character makes the comparison strict.
  have hcard : (E.card : ℝ) < d := by
    have hsub : E ⊂ (univ : Finset (DirichletCharacter ℂ N)) :=
      filter_ssubset.mpr ⟨1, mem_univ _, by simp⟩
    have hc := card_lt_card hsub
    rw [card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at hc
    unfold d
    exact_mod_cast hc
  have hlt : (∑ _η ∈ E, (T 1).re ^ 2) <
      ∑ η ∈ E, 2 * (B.card : ℝ) * ‖T η‖ ^ 2 := by
    rw [sum_const, nsmul_eq_mul, ← mul_sum]
    exact (mul_lt_mul_of_pos_right hcard hpos).trans_le energy
  obtain ⟨η, hη, hlarge⟩ := exists_lt_of_sum_lt hlt
  exact ⟨η, hη, hlarge.le⟩
