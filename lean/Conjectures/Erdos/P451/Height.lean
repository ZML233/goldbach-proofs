import Conjectures.Erdos.P943.Part052
import Conjectures.Erdos.P451.Local

/-!
A height bound for a common collection of small modular representatives.
The selection of coordinates precedes the choice of the set of primes.

The application is motivated by Adam Henriksson, Short intervals for the
prime avoidance problem of Erdős, Zenodo 25166155, Lemmas 3 and 4.
We derive the required estimate directly from the uniform linear forms
bound in the P943 library.
-/

noncomputable section
namespace Erdos451

open Real MvPolynomial
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.LinearForms

private theorem basis_bound {ι β : Type}
    [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [Fintype β] [DecidableEq β] [Nontrivial β]
    (M : β → Change ι) (b : β) (hb : M b = 1) :
    ∃ (P : MvPolynomial ι ℚ) (C : ℝ), P ≠ 0 ∧
      ∀ (z : ι → ℤ), aeval (fun i => (z i : ℚ)) P ≠ 0 →
      ∀ (S : Finset ℕ) (H : ℝ), 1 ≤ H → (∀ i, ‖z i‖ ≤ H) →
        (∀ p ∈ S, Nat.Prime p) →
        (∀ p ∈ S, ∃ (a : β) (i : ι), ∀ j, j ≠ i → (p : ℤ) ∣ values M z (a,j)) →
        ((Fintype.card ι : ℝ) - 2) * log (∏ p ∈ S, (p : ℝ)) ≤
          ((Fintype.card ι : ℝ) + 1) * log H + C := by
  let n := Fintype.card ι
  let d := Fintype.card (β × ι)
  let E := 100 * n ^ 2 * d + 10 * n + 1
  have hE : 10 * Fintype.card ι ≤ E := by
    change 10 * n ≤ E
    unfold E
    omega
  have hfac : factor ι (β × ι) E ≤ (Fintype.card ι : ℝ) + 1 := by
    unfold factor
    apply add_le_add le_rfl
    rw [div_le_iff₀ (show (0 : ℝ) < E by unfold E; positivity), one_mul]
    exact_mod_cast (show 100 * n ^ 2 * d ≤ E by unfold E; omega)
  obtain ⟨P, hp, _, h⟩ := (uniformFormsBound ι β).2 (β × ι) Prod.mk b
    (fun a => (M a)⁻¹) E hE
  obtain ⟨A, hA⟩ := h 1 one_pos
  refine ⟨enlarge M P, A * cost 1 ℚ + ((Fintype.card ι : ℝ) + 1) * log (stretch M),
    enlarge_ne M hp, ?_⟩
  intro z he S H hH hz hs hgood
  obtain ⟨he', ha⟩ := enlarge_eval M he
  have heval : aeval (point M z ∘ Prod.mk b) P ≠ 0 := by
    rw [point_base M hb]
    exact he'
  have hpos : 0 < H := zero_lt_one.trans_le hH
  obtain ⟨sel, hl⟩ := local_mean M z ha S hs hgood (stretch M * H)
    (mul_pos (stretch_pos M) hpos) (norm_values M hpos.le hz)
  have hu := hA ℚ (point M z) heval ha (matching M hb z) sel
  have hh := mul_le_mul_of_nonneg_right hfac (projectiveHeight_nonneg (point M z))
  rw [log_mul (stretch_pos M).ne' hpos.ne'] at hl
  linarith only [hu, hl, hh]

private lemma grid {m : ℕ} {P : MvPolynomial (Fin m) ℚ} (hp : P ≠ 0)
    (T : Finset ℤ) (ht : P.totalDegree < T.card) :
    ∃ z : Fin m → ℤ, (∀ i, z i ∈ T) ∧ aeval (fun i => (z i : ℚ)) P ≠ 0 := by
  have hinj : Function.Injective (fun t : ℤ => (t : ℚ)) := Int.cast_injective
  have hc : P.totalDegree < (T.image fun t : ℤ => (t : ℚ)).card := by
    rwa [Finset.card_image_of_injective T hinj]
  obtain ⟨x, hx, he⟩ := ShortDivisors.avoid hp _ hc
  choose z hz hzx using fun i => Finset.mem_image.mp (hx i)
  exact ⟨z, hz, by rwa [show (fun i => (z i : ℚ)) = x from funext hzx]⟩

theorem height_bound (m : ℕ) (hm : 3 ≤ m) (B : ℕ) :
    ∃ C : ℝ, ∃ r : ℕ, ∀ T : Finset ℤ, r < T.card →
      ∃ z : Fin m → ℤ, (∀ i, z i ∈ T) ∧
        ∀ (S : Finset ℕ) (H : ℝ), 1 ≤ H → (∀ i, ‖z i‖ ≤ H) →
          (∀ p ∈ S, Nat.Prime p) →
          (∀ p ∈ S, ∃ c : ℤ, ∀ i, ∃ y : ℤ, ‖y‖ ≤ (B : ℝ) ∧ (p : ℤ) ∣ z i - c * y) →
          ((m : ℝ) - 2) * Real.log (∏ p ∈ S, (p : ℝ)) ≤
            ((m : ℝ) + 1) * Real.log H + C := by
  classical
  have : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_fin]
    omega)
  let Y := Fintype.piFinset (fun _ : Fin m => Finset.Icc (-(B : ℤ)) (B : ℤ))
  have hbox (y : Fin m → ℤ) (hy : ∀ i, ‖y i‖ ≤ (B : ℝ)) : y ∈ Y := by
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
    have h := hy i
    rw [Int.norm_eq_abs, abs_le] at h
    exact_mod_cast h
  have : Nonempty Y := ⟨⟨fun _ => 0, hbox _ (by simp)⟩⟩
  obtain ⟨M, hb, hM⟩ := finite_bases Y
  obtain ⟨P, C, hp, h⟩ := basis_bound M none hb
  refine ⟨C, P.totalDegree, ?_⟩
  intro T ht
  obtain ⟨z, hz, he⟩ := grid hp T ht
  refine ⟨z, hz, ?_⟩
  intro S H hH hbound hs hgood
  have hh := h z he S H hH hbound hs
  rw [Fintype.card_fin] at hh
  refine hh fun p hps => hM z p ?_
  obtain ⟨c, hc⟩ := hgood p hps
  choose y hy hd using hc
  exact ⟨y, hbox y hy, c, hd⟩

end Erdos451
