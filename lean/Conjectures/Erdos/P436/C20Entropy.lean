import Mathlib
import Conjectures.Erdos.P436.C08Direct

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- Chowla.Entropy.RowFamily
/-! # Finite prime-row experiments

The sample space carries arbitrary real nonnegative probabilities. The
residue moduli can be any pairwise coprime integers at most twice the scale.
Word entries use natural number indices. A finite word can be extended by
zero outside its indexing interval. Only indices of the form `n / q i`
for `n < N` are read in the block calculations.
-/

noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Entropy.Row

/-- Prime rows on a block, with weight, entropy and word bounds. -/
structure Family (Ω I : Type*) where
  N : ℕ
  P : ℕ
  q : I → ℕ
  p : Ω → ℝ
  w : I → ℝ
  b : ∀ i, Ω → Fin (q i)
  a : I → Ω → ℕ → ℂ
  K : ℝ
  D : ℝ
  W : ℝ
  χ : ℝ

namespace Family

variable {Ω I R : Type*} (F : Family Ω I)

/-- The single-row word in the actual experiment. -/
def row (i : I) (x : Ω) (n : Fin F.N) : ℂ := response (F.b i) (F.a i) x n

/-- The observed alphabet plus a zero-word message for each residue. -/
abbrev Msg (i : I) := Set.range (joint (F.b i) (F.a i)) ⊕ Fin (F.q i)

/-- Encoding of the residue and the entire word. -/
def message (i : I) (x : Ω) : F.Msg i :=
  Sum.inl (Set.rangeFactorization (joint (F.b i) (F.a i)) x)

/-- Read the residue, including for the fallback word. -/
def read (i : I) : F.Msg i → Fin (F.q i) := Sum.elim (fun z => z.val.1) id

/-- Read the word, with zeros on the extra messages. -/
def word (i : I) : F.Msg i → ℕ → ℂ := Sum.elim (fun z => z.val.2) (fun _ _ => 0)

/-- Row including the divisibility multiplier, as a function of the message. -/
def value (i : I) : F.Msg i → Fin F.N → ℂ := response (F.read i) (F.word i)

/-- Divisibility multiplier, as a function of the message. -/
def mark (i : I) : F.Msg i → Fin F.N → ℂ := response (F.read i) (fun _ _ => 1)

variable [Fintype I]

/-- Error parameter with the number of rows and the actual overlap cap. -/
def ε : ℝ := rowError (Fintype.card I) (overlapCap F.N F.P) F.D F.χ

/-- Mixture of rows. -/
def B (x : Ω) (n : Fin F.N) : ℂ := cav F.w fun i => F.row i x n

/-- Mixture of normalized divisibility indicators, viewed as a complex word. -/
def ν (x : Ω) (n : Fin F.N) : ℂ := cav F.w fun i => (spike (F.b i x) n : ℂ)

variable [Fintype Ω] [DecidableEq R]

/-- Row evaluated by conditional expectation, zero on null events. -/
def CRow (G : Ω → R) (i : I) (x : Ω) (n : Fin F.N) : ℂ :=
  conditionalWord F.p G (F.b i) (F.a i) x n

/-- Mixture of the conditional rows. -/
def C (G : Ω → R) (x : Ω) (n : Fin F.N) : ℂ := cav F.w fun i => F.CRow G i x n

variable [DecidableEq I]

/-- Off-diagonal term in the row-pair identity. -/
def off : ℂ :=
  cav F.w fun j => cav F.w fun i => cav F.p fun x =>
    if i = j then 0 else pair (F.row i x) (F.row j x)

/-- The finite-message model of this experiment. -/
def model : Model Ω I F.Msg (fun i => Fin (F.q i)) where
  p := F.p
  w := F.w
  Y := F.message
  b := F.read
  d := fun _ => Sum.inr
  L := rowOverlap F.N F.q
  m := Fintype.card I
  A := overlapCap F.N F.P
  D := F.D
  χ := F.χ
  C := F.W

/-- Input assumptions. Only the upper half of the residue density bound is used. -/
structure Hyp : Prop where
  geo : Geometry F.N F.P F.q
  hp : ∀ x, 0 ≤ F.p x
  hp1 : ∑ x, F.p x = 1
  hw : ∀ i, 0 ≤ F.w i
  hw1 : ∑ i, F.w i = 1
  hwW : ∀ i, F.w i ≤ F.W / Fintype.card I
  hD : 1 ≤ F.D
  hχ : 0 ≤ F.χ
  hW : 0 ≤ F.W
  hK : 0 ≤ F.K
  he : F.ε ≤ 1
  ha : ∀ i x k, ‖F.a i x k‖ ≤ F.K
  hY : ∀ i, entropy F.p (joint (F.b i) (F.a i)) ≤ F.D
  hc : ∀ b, atom F.p (fun x i => F.b i x) b ≤ (1 + F.χ) / Fintype.card (∀ i, Fin (F.q i))

omit [Fintype Ω] in
lemma observed_values : F.model.observed F.value = F.B := rfl

omit [Fintype Ω] in
lemma observed_marks : F.model.observed F.mark = F.ν := by
  funext x n
  refine cav_congr fun i => ?_
  change response (F.read i) (fun _ _ => 1) (F.message i x) n = (spike (F.b i x) n : ℂ)
  rw [response, mul_one]
  rfl

lemma offDiag_eq : F.model.offDiag F.value = F.off := rfl

variable {F}

namespace Hyp

lemma model_hyp (h : F.Hyp) : F.model.Hyp := by
  have hI : Nonempty I := by
    by_contra! h₀
    have h₁ := h.hw1
    simp [sum_of_isEmpty] at h₁
  have hm : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  refine ⟨h.hp, h.hp1, h.hw, h.hw1, h.hwW, hm, one_le_overlapCap .., h.hD, h.hχ,
    h.hW, h.he, ?_, h.hc, (fun _ _ => rfl), rowOverlap_diag F.N F.q, rowOverlap_symm F.N F.q,
    rowOverlap_nonneg F.N F.q, h.geo.bound, h.geo.mean⟩
  intro i
  refine le_trans (le_of_eq ?_) (h.hY i)
  apply entropy_congr
  intro x y
  change F.message i x = F.message i y ↔ _
  simp [message]

lemma word_bound (h : F.Hyp) (i : I) (y : F.Msg i) (k : ℕ) : ‖F.word i y k‖ ≤ F.K := by
  cases y with
  | inl z =>
    obtain ⟨x, hx⟩ := z.property
    change ‖z.val.2 k‖ ≤ _
    rw [← hx]
    exact h.ha i x k
  | inr _ => simpa [word] using h.hK

lemma conditional_values (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) :
    F.model.meanRow G F.value i x = F.CRow G i x := by
  funext n
  exact aux_response_conditional h.hp G (F.message i) (b := F.read i) (d := Sum.inr)
    (a := F.word i) (h.geo.hq i) (fun _ _ => rfl) x n

lemma predicted_values (h : F.Hyp) (G : Ω → R) :
    F.model.predicted G F.value = F.C G := by
  funext x n
  exact cav_congr fun i => congrFun (h.conditional_values G i x) n

lemma conditional_bound (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) (n : Fin F.N) :
    ‖F.CRow G i x n‖ ≤ F.K := by
  rw [← h.conditional_values]
  exact aux_response_le (h.geo.hq i) (b := F.read i) (d := Sum.inr)
    (fun _ => rfl) (prob_nonneg (A := F.message i) (G := G) h.hp x) (h.word_bound i) n

lemma predicted_marks (h : F.Hyp) (G : Ω → R) :
    F.model.predicted G F.mark = fun _ _ => 1 := by
  funext x n
  refine (cav_congr (g := fun _ => 1) fun i => ?_).trans (cav_const h.hw1 _)
  change cav (replaceLaw (prob F.p G (F.message i) x) (F.read i) Sum.inr (uniformLaw _))
    (fun y => response (F.read i) (fun _ _ => 1) y n) = 1
  simp only [response, mul_one, cav_ofReal]
  rw [aux_spike (h.geo.hq i) (fun _ => rfl), Complex.ofReal_one]

lemma distinct_bound (h : F.Hyp) (i j : I) (z : F.Msg i × F.Msg j) :
    ‖Model.distinctPair F.value i j z‖ ≤ F.K ^ 2 * F.model.K i j z := by
  change ‖if i = j then (0 : ℂ) else pair (F.value i z.1) (F.value j z.2)‖ ≤
    F.K ^ 2 * rowOverlap F.N F.q i j (F.read i z.1) (F.read j z.2)
  by_cases hij : i = j
  · simp [rowOverlap, hij]
  simp only [rowOverlap, ite_eq_right hij]
  exact response_pair_le (b := F.read i) (b' := F.read j) (h.word_bound i)
    (h.word_bound j) z.1 z.2

end Hyp
end Family
end Chowla.Entropy.Row
end
end

-- Chowla.Entropy.PrimeRows
/-! # Conditioning a family of prime rows (Appendix A.4)

`Family.Hyp.exists_conditioned` gives the three simultaneous estimates of
the row lemma for a common finite partition. The error in the off-diagonal
comparison is bounded by a constant times the square root of the error
parameter. `Family.Conditioned.energy_quarter` gives the stated fourth-root
bound as a consequence. All constants are explicit.
-/

noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Entropy

section Observations

variable {Ω R S : Type*} [Fintype Ω] [DecidableEq R] [DecidableEq S]
  {p : Ω → ℝ} {G : Ω → R} {Z : Ω → S}

/-- The range of an observation on the finite sample space is finite, even
when the ambient alphabet is infinite. -/
lemma ent_le_entropy_of_finite_sample (hp : ∀ x, 0 ≤ p x) : ent p G Z ≤ entropy p Z := by
  have he : ∀ x y, Z x = Z y ↔ Set.rangeFactorization Z x = Set.rangeFactorization Z y :=
    fun x y => by simp
  rw [ent_congr_letter he, entropy_congr he]
  exact ent_le_entropy hp

lemma ent_zero_of_determined (hp : ∀ x, 0 ≤ p x)
    (h : ∀ x y, G x = G y → Z x = Z y) : ent p G Z = 0 := by
  rw [ent_eq_sum_log_mass hp]
  exact sum_eq_zero fun x _ => by
    rw [mass_congr (G := joint G Z) (G' := G) (fun i j => by
      rw [joint_eq_iff]
      exact ⟨And.left, fun hg => ⟨hg, h i j hg⟩⟩) x]
    simp

end Observations

namespace Row.Family

variable {Ω I R : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq R]
  {F : Family Ω I} {G : Ω → R}

omit [DecidableEq I] in
lemma C_eq_of_eq (F : Family Ω I) {x y : Ω} (hxy : G x = G y) : F.C G x = F.C G y := by
  funext n
  simp only [C, CRow, conditionalWord, conditionalWeights, cav, hxy]

/-- The three row estimates, all for the same conditioning label. The
conditional word is the explicit fibre average `conditionalWord`. -/
structure Conditioned (F : Family Ω I) (G : Ω → R) : Prop where
  row_bound : ∀ i x n, ‖F.CRow G i x n‖ ≤ F.K
  energy_bound :
    ‖(avg F.p (fun x => energy (F.C G x)) : ℂ) - F.off‖ ≤
      F.K ^ 2 * ((pairFactor F.W + F.W) * Real.sqrt F.ε)
  test : ∀ (Z : Ω → Fin F.N → ℂ) (T : ℝ), 0 ≤ T → (∀ x n, ‖Z x n‖ ≤ T) →
    ent F.p G Z ≤ F.D →
    ‖cav F.p (fun x => pair (F.B x - F.C G x) (Z x))‖ ≤
      3 * (F.K * T) * (testFactor F.W * Real.sqrt F.ε)
  mark : ∀ (Z : Ω → Fin F.N → ℂ) (T : ℝ), 0 ≤ T → (∀ x n, ‖Z x n‖ ≤ T) →
    ent F.p G Z ≤ F.D →
    ‖cav F.p (fun x => pair (F.ν x - 1) (Z x))‖ ≤
      3 * T * (testFactor F.W * Real.sqrt F.ε)

namespace Hyp

lemma energy_bound (h : F.Hyp) (hG : F.model.Min G) :
    ‖(avg F.p (fun x => energy (F.C G x)) : ℂ) - F.off‖ ≤
      F.K ^ 2 * ((pairFactor F.W + F.W) * Real.sqrt F.ε) := by
  rw [← h.predicted_values, ← F.offDiag_eq]
  refine h.model_hyp.block_energy hG F.value (sq_nonneg F.K) h.distinct_bound ?_
  intro i x
  rw [h.conditional_values, sq]
  exact norm_pair_le_mul h.geo.hN (h.conditional_bound G i x) (h.conditional_bound G i x)

lemma test_bound (h : F.Hyp) (hG : F.model.Min G)
    (Z : Ω → Fin F.N → ℂ) (T : ℝ) (hT : 0 ≤ T) (hZ : ∀ x n, ‖Z x n‖ ≤ T)
    (he : ent F.p G Z ≤ F.D) :
    ‖cav F.p (fun x => pair (F.B x - F.C G x) (Z x))‖ ≤
      3 * (F.K * T) * (testFactor F.W * Real.sqrt F.ε) := by
  rw [← h.predicted_values, ← F.observed_values]
  refine h.model_hyp.block_test hG F.value he
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (mul_nonneg h.hK hT)) ?_
  exact fun i y x => response_test_le (b := F.read i) h.geo.hN (h.geo.small i)
    h.hK hT (h.word_bound i) y (hZ x)

lemma mark_bound (h : F.Hyp) (hG : F.model.Min G)
    (Z : Ω → Fin F.N → ℂ) (T : ℝ) (hT : 0 ≤ T) (hZ : ∀ x n, ‖Z x n‖ ≤ T)
    (he : ent F.p G Z ≤ F.D) :
    ‖cav F.p (fun x => pair (F.ν x - 1) (Z x))‖ ≤
      3 * T * (testFactor F.W * Real.sqrt F.ε) := by
  have hb : ∀ i y x, ‖pair (F.mark i y) (Z x)‖ ≤ 3 * T := by
    intro i y x
    simpa only [one_mul, mark] using response_test_le (b := F.read i) (a := fun _ _ => 1)
      h.geo.hN (h.geo.small i) zero_le_one hT (fun _ _ => by simp) y (hZ x)
  have ht := h.model_hyp.block_test hG F.mark he (mul_nonneg (by norm_num) hT) hb
  rw [F.observed_marks, h.predicted_marks] at ht
  exact ht

/-- The estimates hold for every minimizer, with no dependence on a test. -/
theorem conditioned_of_min (h : F.Hyp) (hG : F.model.Min G) : F.Conditioned G :=
  ⟨h.conditional_bound G, h.energy_bound hG, h.test_bound hG, h.mark_bound hG⟩

/-- Appendix A.4, with an explicit square-root error in all three bounds. -/
theorem exists_conditioned (h : F.Hyp) : ∃ G : Ω → Label Ω, F.Conditioned G := by
  obtain ⟨G, hG⟩ := exists_minLabel F.model.p F.model.Y F.model.w
    (rowPenalty F.model.m F.model.A)
  exact ⟨G, h.conditioned_of_min hG⟩

end Hyp

/-- The fourth-root formulation in the statement of the row lemma. -/
lemma Conditioned.energy_quarter (hG : F.Conditioned G) (h : F.Hyp) :
    ‖(avg F.p (fun x => energy (F.C G x)) : ℂ) - F.off‖ ≤
      F.K ^ 2 * ((pairFactor F.W + F.W) * Real.sqrt (Real.sqrt F.ε)) := by
  have hW := h.hW
  have hs : Real.sqrt F.ε ≤ 1 := by
    simpa using Real.sqrt_le_sqrt h.he
  have hr : Real.sqrt F.ε ≤ Real.sqrt (Real.sqrt F.ε) :=
    Real.le_sqrt_of_sq_le (by nlinarith [Real.sqrt_nonneg F.ε])
  refine hG.energy_bound.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hr ?_) (sq_nonneg _))
  unfold pairFactor
  positivity

omit [Fintype I] [DecidableEq I] in
lemma CRow_eq_of_eq (F : Family Ω I) {x y : Ω} (hxy : G x = G y) (i : I) :
    F.CRow G i x = F.CRow G i y := by
  funext n
  simp only [CRow, conditionalWord, conditionalWeights, cav, hxy]

lemma Hyp.entropy_of_label_test (h : F.Hyp) {Z : Ω → Fin F.N → ℂ}
    (hz : ∀ x y, G x = G y → Z x = Z y) : ent F.p G Z ≤ F.D := by
  rw [ent_zero_of_determined h.hp hz]
  exact zero_le_one.trans h.hD

lemma Hyp.entropy_of_bounded_test (h : F.Hyp) {Z : Ω → Fin F.N → ℂ}
    (hz : entropy F.p Z ≤ F.D) : ent F.p G Z ≤ F.D :=
  (ent_le_entropy_of_finite_sample h.hp).trans hz

end Row.Family
end Chowla.Entropy
end
end

-- Chowla.Entropy.Haar
/-! # Residue averages over a complete period -/

noncomputable section
noncomputable section
open Finset Chowla.Erase
open scoped BigOperators
namespace Chowla.Entropy.Haar

/-- The value depends only on the residue class modulo q. -/
def Depends (q : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ x y, x ≡ y [MOD q] → f x = f y

variable {ι : Type*} {m n : ℕ} {f g : ℕ → ℝ}

theorem Depends.of_dvd (h : Depends m f) (hd : m ∣ n) : Depends n f :=
  fun x y he => h x y (he.of_dvd hd)

theorem Depends.const (q : ℕ) (c : ℝ) : Depends q (fun _ => c) :=
  fun _ _ _ => rfl

theorem Depends.mul (h : Depends m f) (h' : Depends m g) :
    Depends m (fun z => f z * g z) := by
  intro x y he
  exact congrArg₂ (· * ·) (h x y he) (h' x y he)

theorem Depends.map (h : Depends m f) (F : ℝ → ℝ) :
    Depends m (fun z => F (f z)) := fun x y he => congrArg F (h x y he)

theorem Depends.shift (h : Depends m f) (v : ℕ) : Depends m (fun z => f (z + v)) :=
  fun _ _ he => h _ _ (he.add_right v)

theorem Depends.prod (S : Finset ι) {q : ι → ℕ} {F : ι → ℕ → ℝ}
    (h : ∀ i ∈ S, Depends (q i) (F i)) : Depends (∏ i ∈ S, q i) (fun z => ∏ i ∈ S, F i z) :=
  fun x y he => prod_congr rfl fun i hi => h i hi x y (he.of_dvd (dvd_prod_of_mem _ hi))

theorem Depends.mark (q : ℕ) : Depends q (Erase.mark q) := by
  intro x y he
  simp only [Erase.mark, Nat.dvd_iff_mod_eq_zero, show x % q = y % q from he]

theorem Depends.exclusion (q : ℕ) : Depends q (Entropy.exclusion q) := by
  intro x y he
  simp only [Entropy.exclusion, Nat.dvd_iff_mod_eq_zero, show x % q = y % q from he]

/-- Uniform residue average at a positive period. -/
def mean (M : ℕ) [NeZero M] (F : ℕ → ℝ) : ℝ := 𝔼 z : ZMod M, F z.val

variable (M : ℕ) [NeZero M]

@[simp] theorem mean_const (c : ℝ) : mean M (fun _ => c) = c :=
  Fintype.expect_const _

theorem mean_add (f g : ℕ → ℝ) :
    mean M (fun z => f z + g z) = mean M f + mean M g := expect_add_distrib _ _ _

theorem mean_sub (f g : ℕ → ℝ) :
    mean M (fun z => f z - g z) = mean M f - mean M g := expect_sub_distrib _ _ _

theorem mean_mul_const (f : ℕ → ℝ) (c : ℝ) :
    mean M (fun z => f z * c) = mean M f * c := (expect_mul _ _ _).symm

theorem mean_const_mul (c : ℝ) (f : ℕ → ℝ) :
    mean M (fun z => c * f z) = c * mean M f := (mul_expect _ _ _).symm

theorem mean_sum (S : Finset ι) (F : ι → ℕ → ℝ) :
    mean M (fun z => ∑ i ∈ S, F i z) = ∑ i ∈ S, mean M (F i) :=
  expect_sum_comm _ _ _

theorem mean_mono (h : ∀ z, f z ≤ g z) : mean M f ≤ mean M g :=
  expect_le_expect (fun z _ => h z.val)

theorem mean_nonneg (h : ∀ z, 0 ≤ f z) : 0 ≤ mean M f :=
  (mean_const M 0).symm.le.trans (mean_mono M h)

theorem mean_shift (h : Depends M f) (v : ℕ) :
    mean M (fun z => f (z + v)) = mean M f := by
  apply Fintype.expect_equiv (Equiv.addRight (v : ZMod M))
  intro z
  refine h _ _ ((ZMod.natCast_eq_natCast_iff _ _ _).mp ?_)
  simp

theorem mean_mark {p : ℕ} (hd : p ∣ M) : mean M (mark p) = 1 := by
  have hp : 0 < p := Nat.pos_of_dvd_of_pos hd (NeZero.pos _)
  let : NeZero p := ⟨hp.ne'⟩
  let L := (ZMod.castHom hd (ZMod p)).toAddMonoidHom
  have hm (z : ZMod M) : mark p z.val = (if L z = 0 then (1 : ℝ) else 0) * p := by
    have he : p ∣ z.val ↔ L z = 0 := by
      rw [← ZMod.natCast_eq_zero_iff]
      change ((z.val : ZMod p) = 0) ↔ (ZMod.castHom hd (ZMod p) z = 0)
      simp only [ZMod.castHom_apply, ZMod.cast_eq_val]
    simp only [mark, he, ite_mul, one_mul, zero_mul]
  simp only [mean, hm, ← expect_mul, Sieve.expect_hom_value L (ZMod.castHom_surjective hd)
    (0 : ZMod p), ZMod.card]
  exact inv_mul_cancel₀ (by positivity)

theorem mean_exclusion {p : ℕ} (hp : p.Prime) (hd : p ∣ M) :
    mean M (exclusion p) = 1 := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpos : (0 : ℝ) < p := by positivity
  have hm : exclusion p = fun z =>
      (1 - mark p z * (p : ℝ)⁻¹) * (1 - (p : ℝ)⁻¹)⁻¹ := by
    funext z
    by_cases h : p ∣ z <;> simp [exclusion, mark, h, hpos.ne']
  rw [hm, mean_mul_const, mean_sub, mean_const, mean_mul_const, mean_mark M hd, one_mul]
  exact mul_inv_cancel₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp')).ne'

private theorem cast_agree {p : ℕ} (hd : p ∣ M) {x y : ZMod M}
    (he : ZMod.castHom hd (ZMod p) x = ZMod.castHom hd (ZMod p) y) :
    x.val ≡ y.val [MOD p] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa only [ZMod.castHom_apply, ZMod.cast_eq_val] using he

/-- Use the CRT idempotent to translate just one block of residues. -/
theorem mean_mul (hm : m ∣ M) (hn : n ∣ M) (hc : m.Coprime n)
    (hf : Depends m f) (hg : Depends n g) :
    mean M (fun z => f z * g z) = mean M f * mean M g := by
  obtain ⟨d, h1, h0⟩ := Nat.chineseRemainder hc 1 0
  have h1' : (d : ZMod m) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1
  have h0' : (d : ZMod n) = 0 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h0
  have hf' (x y : ZMod M) : f (x + d • y).val = f (x + y).val := by
    apply hf
    apply cast_agree M hm
    simp only [nsmul_eq_mul, map_add, map_mul, map_natCast, h1', one_mul]
  have hg' (x y : ZMod M) : g (x + d • y).val = g x.val := by
    apply hg
    apply cast_agree M hn
    simp only [nsmul_eq_mul, map_add, map_mul, map_natCast, h0', zero_mul, add_zero]
  have h (y : ZMod M) :
      (𝔼 x, f (x+y).val * g x.val) = 𝔼 x : ZMod M, f x.val * g x.val := by
    simpa only [hf', hg'] using
      Sieve.expect_translate (fun x : ZMod M => f x.val * g x.val) (d • y)
  unfold mean
  calc
    _ = 𝔼 y : ZMod M, 𝔼 x, f (x+y).val * g x.val := by simp only [h, Fintype.expect_const]
    _ = 𝔼 x : ZMod M, 𝔼 y, f (x+y).val * g x.val := expect_comm _ _ _
    _ = _ := by
      have ht (x : ZMod M) : (𝔼 y, f (x+y).val) = 𝔼 y : ZMod M, f y.val :=
        Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
      simp only [← expect_mul, ht, ← mul_expect]

omit [NeZero M] in
theorem prod_dvd {q : ι → ℕ} (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hd : ∀ i, q i ∣ M) (S : Finset ι) : (∏ i ∈ S, q i) ∣ M := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi]
    have hcop : (q i).Coprime (∏ j ∈ S, q j) :=
      Nat.Coprime.prod_right (fun j hj => hc (fun he => hi (he ▸ hj)))
    exact hcop.mul_dvd_of_dvd_of_dvd (hd i) ih

theorem mean_prod {q : ι → ℕ} {F : ι → ℕ → ℝ}
    (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hd : ∀ i, q i ∣ M) (hf : ∀ i, Depends (q i) (F i)) (S : Finset ι) :
    mean M (fun z => ∏ i ∈ S, F i z) = ∏ i ∈ S, mean M (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hcop : (q i).Coprime (∏ j ∈ S, q j) :=
      Nat.Coprime.prod_right (fun j hj => hc (fun he => hi (he ▸ hj)))
    simp only [prod_insert hi]
    rw [mean_mul M (hd i) (prod_dvd M hc hd S) hcop (hf i)
      (Depends.prod S (fun j _ => hf j)), ih]

end Chowla.Entropy.Haar
end
end

-- Chowla.Entropy.Density
/-! # Weighted mixtures and products of independent residue densities -/

noncomputable section
noncomputable section
open Finset Chowla.Erase
open scoped BigOperators
namespace Chowla.Entropy.Haar

variable {M : ℕ} [NeZero M] {ι : Type*} [Fintype ι]

/-- A nonnegative function of a residue class with integral one. -/
structure Density (M q : ℕ) [NeZero M] (f : ℕ → ℝ) : Prop where
  divides : q ∣ M
  depends : Depends q f
  nonneg : ∀ z, 0 ≤ f z
  integral : mean M f = 1

/-- Second moment on the complete period M. -/
def second (M : ℕ) [NeZero M] (f : ℕ → ℝ) : ℝ :=
  mean M (fun z => (f z)^2)

theorem second_nonneg (M : ℕ) [NeZero M] (f : ℕ → ℝ) : 0 ≤ second M f :=
  mean_nonneg M (fun _ => sq_nonneg _)

theorem mark_density {p : ℕ} (hd : p ∣ M) : Density M p (mark p) :=
  ⟨hd, Depends.mark p, mark_nonneg p, mean_mark M hd⟩

theorem Density.second_le {q : ℕ} {f : ℕ → ℝ} (h : Density M q f)
    {R : ℝ} (hR : ∀ z, f z ≤ R) : second M f ≤ R := by
  have hs (z : ℕ) : (f z)^2 ≤ f z * R := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hR z) (h.nonneg z)
  exact (mean_mono M hs).trans_eq (by rw [mean_mul_const, h.integral, one_mul])

/-- An arbitrary convex combination of residue densities. -/
def mixture (w : ι → ℝ) (F : ι → ℕ → ℝ) (z : ℕ) : ℝ :=
  ∑ i, w i * F i z

theorem mean_mixture (M : ℕ) [NeZero M] (w : ι → ℝ) (F : ι → ℕ → ℝ) :
    mean M (mixture w F) = ∑ i, w i * mean M (F i) := by
  unfold mixture
  rw [mean_sum M _ (fun i z => w i * F i z)]
  simp only [mean_const_mul]

variable {q : ι → ℕ} {F : ι → ℕ → ℝ} {w : ι → ℝ}

theorem density_mixture {m : ℕ} (hd : m ∣ M) (hqm : ∀ i, q i ∣ m)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (hf : ∀ i, Density M (q i) (F i)) :
    Density M m (mixture w F) := by
  refine ⟨hd, ?_, fun z => sum_nonneg (fun i _ => mul_nonneg (hw i) ((hf i).nonneg z)), ?_⟩
  · intro x y he
    exact sum_congr rfl (fun i _ => congrArg (w i * ·) ((hf i).depends x y (he.of_dvd (hqm i))))
  · rw [mean_mixture]
    simp only [(hf _).integral, mul_one, hn]

private theorem mean_row (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hn : ∑ i, w i = 1) (hf : ∀ i, Density M (q i) (F i)) (j : ι) :
    mean M (fun z => F j z * mixture w F z) = 1 + w j * (second M (F j) - 1) := by
  classical
  have hx (i : ι) (hi : i ≠ j) : mean M (fun z => F j z * F i z) = 1 := by
    rw [mean_mul M (hf j).divides (hf i).divides (hc (Ne.symm hi))
      (hf j).depends (hf i).depends, (hf j).integral, (hf i).integral, one_mul]
  have hprod : (fun z => F j z * mixture w F z) =
      mixture w (fun i z => F j z * F i z) := by
    funext z
    simp only [mixture, mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [hprod, mean_mixture, ← sum_erase_add _ _ (mem_univ j)]
  have he : ∑ i ∈ univ.erase j, w i * mean M (fun z => F j z * F i z) =
      ∑ i ∈ univ.erase j, w i := sum_congr rfl fun i hi => by rw [hx i (mem_erase.mp hi).1, mul_one]
  rw [he]
  rw [← sum_erase_add _ _ (mem_univ j)] at hn
  simp only [second, sq]
  linarith

/-- The excess second moment of the mixture only sees the diagonal.
This also allows the moduli to involve different sets of primes. -/
theorem second_mixture_le (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (hf : ∀ i, Density M (q i) (F i))
    {δ : ℝ} (hδ : ∀ i, w i * (second M (F i) - 1) ≤ δ) :
    second M (mixture w F) ≤ 1 + δ := by
  have hprod : (fun z => (mixture w F z)^2) =
      mixture w (fun i z => F i z * mixture w F z) := by
    funext z
    simp only [mixture, sq, ← mul_assoc, ← sum_mul]
  rw [second, hprod, mean_mixture]
  calc
    _ ≤ ∑ i, w i * (1 + δ) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
      rw [mean_row hc hn hf i]
      exact add_le_add le_rfl (hδ i)
    _ = _ := by rw [← sum_mul, hn, one_mul]

theorem density_prod (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hf : ∀ i, Density M (q i) (F i)) :
    Density M (∏ i, q i) (fun z => ∏ i, F i z) := by
  refine ⟨prod_dvd M hc (fun i => (hf i).divides) _,
    Depends.prod _ (fun i _ => (hf i).depends),
    (fun z => prod_nonneg fun i _ => (hf i).nonneg z), ?_⟩
  rw [mean_prod M hc (fun i => (hf i).divides) (fun i => (hf i).depends)]
  exact prod_eq_one fun i _ => (hf i).integral

theorem second_prod (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hf : ∀ i, Density M (q i) (F i)) :
    second M (fun z => ∏ i, F i z) = ∏ i, second M (F i) := by
  simp only [second, ← prod_pow]
  exact mean_prod M hc (fun i => (hf i).divides)
    (fun i => (hf i).depends.map (fun a => a^2)) univ

theorem Density.variance {k : ℕ} {f : ℕ → ℝ} (h : Density M k f) :
    mean M (fun z => (f z - 1)^2) = second M f - 1 := by
  simp only [sub_sq, one_pow, mul_one]
  rw [mean_add, mean_sub, mean_const, mean_const_mul, h.integral, second]
  ring

theorem variance_prod_le (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (hf : ∀ i, Density M (q i) (F i))
    {δ : ι → ℝ} (hδ : ∀ i, second M (F i) ≤ 1 + δ i) :
    mean M (fun z => ((∏ i, F i z) - 1)^2) ≤ Real.exp (∑ i, δ i) - 1 := by
  rw [(density_prod hc hf).variance, second_prod hc hf, Real.exp_sum]
  refine sub_le_sub ?_ le_rfl
  exact prod_le_prod₀ (fun i _ => second_nonneg _ _)
    (fun i _ => (hδ i).trans (by rw [add_comm]; exact Real.add_one_le_exp _))

end Chowla.Entropy.Haar
end
end

-- Chowla.Entropy.Caps
/-! # Explicit bounds on the extra marks and bin weight

For primes at most 2x, reciprocal sum at most one half and bin size
m at least two, the extra marks are bounded by 8x/m. This bound also
controls the second moment of the bin average of the extra marks.
-/

noncomputable section
noncomputable section
open Finset Chowla.Erase
namespace Chowla.Entropy

variable {T : Type*}

private theorem one_sub_le_prod {a : T → ℝ}
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, a t ≤ 1) (S : Finset T) :
    1 - ∑ t ∈ S, a t ≤ ∏ t ∈ S, (1 - a t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert t S ht ih =>
    rw [sum_insert ht, prod_insert ht]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hb t)))
    linarith [mul_nonneg (ha t) (sum_nonneg (s := S) fun j _ => ha j)]

/-- A uniform upper bound on the exclusion factor at any subset. -/
theorem exclusion_prod_le [Fintype T] {r : T → ℕ}
    (hp : ∀ t, (r t).Prime) (hsum : ∑ t, (r t : ℝ)⁻¹ ≤ 1/2)
    (z : ℕ) (S : Finset T) :
    ∏ t ∈ S, exclusion (r t) z ≤ 2 := by
  have hp' (t : T) : (r t : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (hp t).one_lt.le)
  have hs := (sum_le_sum_of_subset_of_nonneg (s := S) (t := univ)
    (f := fun t => (r t : ℝ)⁻¹) (subset_univ S) (fun _ _ _ => by positivity)).trans hsum
  have hprod : 1/2 ≤ ∏ t ∈ S, (1 - (r t : ℝ)⁻¹) :=
    le_trans (by linarith : 1/2 ≤ 1 - ∑ t ∈ S, (r t : ℝ)⁻¹)
      (one_sub_le_prod (fun t => by positivity) hp' S)
  calc
    _ ≤ ∏ t ∈ S, (1 - (r t : ℝ)⁻¹)⁻¹ := by
      refine prod_le_prod₀ (fun t _ => exclusion_nonneg (hp t) z) fun t _ => ?_
      unfold exclusion
      split
      · exact inv_nonneg.mpr (sub_nonneg.mpr (hp' t))
      · exact le_rfl
    _ ≤ 2 := by
      rw [prod_inv_distrib, inv_le_iff_one_le_mul₀ (lt_of_lt_of_le (by norm_num) hprod)]
      linarith

variable [Fintype T] [DecidableEq T] {r : T → ℕ}

/-- A nonzero extra mark singles out a unique other prime divisor. -/
theorem extra_support {z : ℕ} {t : T} (h : extra r z t ≠ 0) :
    ∃ s, s ≠ t ∧ r s ∣ z ∧ ∀ u, u ≠ t → r u ∣ z → u = s := by
  unfold extra extraMark at h
  obtain ⟨s, hs, hne⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  have hd : r s ∣ z := by
    by_contra hn
    exact hne (by simp [mark, hn])
  refine ⟨s, (mem_erase.mp hs).1, hd, fun u hut hu => ?_⟩
  by_contra hus
  have hmem := mem_erase.mpr ⟨hus, mem_erase.mpr ⟨hut, mem_univ u⟩⟩
  exact (right_ne_zero_of_mul hne) (prod_eq_zero hmem (by simp [exclusion, hu]))

/-- Uniform cap for a bin with sufficiently small reciprocal sum. -/
theorem extra_le {x : ℝ} (hx : 0 ≤ x) (hm : 2 ≤ Fintype.card T)
    (hp : ∀ t, (r t).Prime) (hr : ∀ t, (r t : ℝ) ≤ 2*x)
    (hsum : ∑ t, (r t : ℝ)⁻¹ ≤ 1/2) (z : ℕ) (t : T) :
    extra r z t ≤ 8*x / Fintype.card T := by
  by_cases h : extra r z t = 0
  · rw [h]
    positivity
  obtain ⟨s, hst, _, huniq⟩ := extra_support h
  have hcard : (2 : ℝ) ≤ Fintype.card T := by exact_mod_cast hm
  have hpos : 0 < (Fintype.card T : ℝ) - 1 := by linarith
  have hpos' : 0 < (Fintype.card T : ℝ) := by linarith
  unfold extra extraMark
  rw [sum_eq_single_of_mem s (mem_erase.mpr ⟨hst, mem_univ _⟩)]
  · have he := exclusion_prod_le hp hsum z ((univ.erase t).erase s)
    have hprod := prod_nonneg (s := (univ.erase t).erase s) (fun j _ => exclusion_nonneg (hp j) z)
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul ((mark_le _ _).trans (hr s)) he hprod (by positivity))
      (inv_nonneg.mpr hpos.le)) ?_
    field_simp
    nlinarith
  intro u hu hus
  have hd : ¬ r u ∣ z := fun hd => hus (huniq u (mem_erase.mp hu).1 hd)
  simp [mark, hd]

/-- The bin average of the two-mark product has at most two nonzero terms. -/
theorem binWeight_le_of_cap {x R : ℝ}
    (hx : 0 ≤ x) (hR : 0 ≤ R) (hp : ∀ t, (r t).Prime)
    (hr : ∀ t, (r t : ℝ) ≤ 2*x)
    (hcap : ∀ t z, extra r z t ≤ R) (z : ℕ) :
    binWeight r z ≤ (Fintype.card T : ℝ)⁻¹ * (2 * (2*x*R)) := by
  unfold binWeight
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases h : ∑ t, mark (r t) z * extra r z t = 0
  · rw [h]
    positivity
  obtain ⟨t, _, ht⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨s, hst, _, huniq⟩ := extra_support (right_ne_zero_of_mul ht)
  have hle (u : T) : mark (r u) z * extra r z u ≤ 2*x*R :=
    mul_le_mul ((mark_le _ _).trans (hr u)) (hcap u z) (extra_nonneg hp z u) (by positivity)
  rw [← sum_subset (subset_univ ({s,t} : Finset T)) ?_, sum_pair hst, two_mul]
  · exact add_le_add (hle s) (hle t)
  intro u _ hu
  have hd : ¬ r u ∣ z := by
    intro hd
    have hut : u ≠ t := fun he => hu (by simp [he])
    exact hu (by simp [huniq u hut hd])
  simp [mark, hd]

theorem binWeight_le {x : ℝ} (hx : 0 ≤ x) (hm : 2 ≤ Fintype.card T)
    (hp : ∀ t, (r t).Prime) (hr : ∀ t, (r t : ℝ) ≤ 2*x)
    (hsum : ∑ t, (r t : ℝ)⁻¹ ≤ 1/2) (z : ℕ) :
    binWeight r z ≤ (8*x / Fintype.card T)^2 := by
  refine le_trans (binWeight_le_of_cap hx (by positivity) hp hr
    (fun t y => extra_le hx hm hp hr hsum y t) z) ?_
  rw [div_eq_mul_inv]
  nlinarith [sq_nonneg (x * (Fintype.card T : ℝ)⁻¹)]

end Chowla.Entropy
end
end

-- Chowla.Gram.Period
/-! # Arithmetic of a complete period

Separate an arbitrary second period from a prime band, so that all
other residues can be held fixed while applying a maximal inequality.
-/

noncomputable section
noncomputable section
open Finset Function

namespace Chowla.Gram
open Erase

variable {p q : ℕ} {f g : ℕ → ℝ}

lemma pm_nonneg (hf : ∀ i, 0 ≤ f i) : 0 ≤ periodMean q f :=
  div_nonneg (sum_nonneg fun i _ => hf i) (Nat.cast_nonneg _)

lemma pm_mono (h : ∀ i, f i ≤ g i) : periodMean q f ≤ periodMean q g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

lemma pm_add (q : ℕ) (f g : ℕ → ℝ) :
    periodMean q (fun i => f i + g i) = periodMean q f + periodMean q g := by
  simp only [periodMean,sum_add_distrib,add_div]

lemma pm_mul (q : ℕ) (x : ℝ) (f : ℕ → ℝ) :
    periodMean q (fun i => x * f i) = x * periodMean q f := by
  simp only [periodMean,← mul_sum,mul_div_assoc]

lemma pm_mul' (q : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    periodMean q (fun i => f i * x) = periodMean q f * x := by
  simp only [periodMean,← sum_mul,div_mul_eq_mul_div]

lemma pm_const (hq : 0 < q) (x : ℝ) : periodMean q (fun _ => x) = x := by
  rw [periodMean,sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀]
  positivity

lemma pm_sum {ι : Type*} (q : ℕ) (s : Finset ι) (F : ι → ℕ → ℝ) :
    periodMean q (fun z => ∑ i ∈ s, F i z) = ∑ i ∈ s, periodMean q (F i) := by
  unfold periodMean
  rw [sum_comm,sum_div]

lemma pm_shift (hf : Periodic f q) (v : ℕ) :
    periodMean q (fun z => f (z+v)) = periodMean q f := by
  induction v with
  | zero => rfl
  | succ v ih =>
    have hper : Periodic (fun z => f (z+v)) q := by
      intro n
      dsimp only
      rw [Nat.add_right_comm, hf]
    have he := period_sum_shift hper
    change ∑ z ∈ range q, f (z+1+v) = ∑ z ∈ range q, f (z+v) at he
    simp only [Nat.add_assoc, Nat.add_comm 1 v] at he
    rw [← ih,periodMean,periodMean,he]

lemma pm_multiple (hq : 0 < q) (hpq : p ∣ q) (hf : Periodic f p) :
    periodMean q f = periodMean p f := by
  obtain ⟨k,rfl⟩ := hpq
  have hk : 0 < k := Nat.pos_of_mul_pos_left hq
  have hh (l : ℕ) : ∑ z ∈ range (p*l), f z = l * ∑ z ∈ range p, f z := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.mul_succ, Nat.add_comm, sum_range_add]
      have h (i : ℕ) : f (p+i) = f i := by rw [Nat.add_comm,hf]
      simp_rw [h]
      rw [ih,Nat.cast_succ]
      ring
  rw [periodMean,periodMean,hh,Nat.cast_mul,mul_comm (p:ℝ),mul_div_mul_left]
  positivity

lemma range_bound (hq : 0 < q) (hf : Periodic f q) (hn : ∀ i, 0 ≤ f i) (H : ℕ) :
    ∑ z ∈ range H, f z ≤ ((H:ℝ) + q) * periodMean q f := by
  induction H using Nat.strong_induction_on with
  | ind H ih =>
    have he : (q:ℝ) * periodMean q f = ∑ z ∈ range q, f z := by
      rw [periodMean,mul_div_cancel₀ _ (by positivity)]
    by_cases hh : H ≤ q
    · apply le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hh) (fun i _ _ => hn i))
      rw [← he]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) (pm_nonneg hn)
    · have ht := ih (H-q) (by omega)
      have hadd : H = q+(H-q) := by omega
      conv_lhs => rw [hadd, sum_range_add]
      have h (i : ℕ) : f (q+i) = f i := by rw [Nat.add_comm,hf]
      simp_rw [h]
      rw [Nat.cast_sub (by omega : q ≤ H)] at ht
      linarith only [ht,he]

/-- The product law, including events depending jointly on the two residues. -/
lemma pm_split (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) (F : ℕ → ℕ → ℝ)
    (hp' : ∀ y, Periodic (fun x => F x y) p) (hq' : ∀ x, Periodic (F x) q) :
    periodMean (p*q) (fun z => F z z) =
      periodMean q (fun y => periodMean p (fun x => F x y)) := by
  let r : Fin (p*q) → Fin q × Fin p := fun z =>
    (⟨z.val % q, Nat.mod_lt _ hq⟩, ⟨z.val % p, Nat.mod_lt _ hp⟩)
  have hr : Bijective r := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [Nat.mul_comm]⟩
    intro a b h
    have he : a.val ≡ b.val [MOD p*q] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨congrArg (fun x : Fin q × Fin p => x.2.val) h,
          congrArg (fun x : Fin q × Fin p => x.1.val) h⟩
    exact Fin.ext (he.eq_of_lt_of_lt a.isLt b.isLt)
  have he : ∑ z ∈ range (p*q), F z z = ∑ y ∈ range q, ∑ x ∈ range p, F x y := by
    rw [← Fin.sum_univ_eq_sum_range (fun z => F z z)]
    calc
      _ = ∑ w : Fin q × Fin p, F w.2.val w.1.val := by
        refine Fintype.sum_bijective _ hr _ _ (fun z => ?_)
        change F z.val z.val = F (z.val % p) (z.val % q)
        exact ((hp' z.val).map_mod_nat z.val).symm.trans
          ((hq' (z.val % p)).map_mod_nat z.val).symm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        rw [← Fin.sum_univ_eq_sum_range (fun y => ∑ x ∈ range p, F x y)]
        exact sum_congr rfl fun y _ => Fin.sum_univ_eq_sum_range (fun x => F x y.val) p
  rw [periodMean,he,Nat.cast_mul]
  simp only [periodMean, ← sum_div]
  field_simp

lemma pm_independent (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hf : Periodic f p) (hg : Periodic g q) :
    periodMean (p*q) (fun z => f z * g z) = periodMean p f * periodMean q g := by
  rw [pm_split hp hq hc (fun x y => f x * g y)
    (fun y x => congrArg (fun t => t*g y) (hf x))
    (fun x y => congrArg (fun t => f x*t) (hg y))]
  simp only [pm_mul', pm_mul]

lemma coprime_moduli {P Q : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hd : Disjoint P Q) :
    (modulus P).Coprime (modulus Q) := by
  refine Nat.Coprime.prod_left fun p h => Nat.Coprime.prod_right fun q h' => ?_
  exact (Nat.coprime_primes (hp p h) (hq q h')).mpr
    (fun he => disjoint_left.mp hd h (he.symm ▸ h'))

end Chowla.Gram
end
end

-- Chowla.Sample.Word
/-! # A sparse description for a fixed exterior prediction

Only complete sets of sampled sites contribute to a word. Thus the decoder
needs the sampled sites and their signs, and does not need the full list of
eligible sites. The error guarantee holds for every pair of input integers.
-/

noncomputable section
open Finset Chowla.Law Chowla.Divisors
noncomputable section
namespace Chowla.Sample

structure Setup (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (Q H : ℕ) : Prop where
  hQ : 0 < Q
  hH : 2*Q ≤ H
  hD : 0 < D
  hJ : 0 ∉ J
  hk : J.Nonempty
  hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q
  hd : ∀ d ∈ A, D ∣ d
  hm : 0 < mass A
  hc : Clears J D
  hs : ∀ d ∈ A, ∀ s ∈ J, |(d:ℚ)*s| ≤ H

variable {A : Finset ℕ} {J : Finset ℚ} {D Q H : ℕ} {U V θ : ℝ}
  {g : Obs} {X n i : ℕ}

theorem Setup.pos (h : Setup A D J Q H) : 0 < H := by have := h.hQ; have := h.hH; omega

theorem Setup.divpos (h : Setup A D J Q H) {d : ℕ} (hd : d ∈ A) : 0 < d :=
  h.hQ.trans_le (h.hA d hd).1

theorem Setup.clear (h : Setup A D J Q H) {d : ℕ} (hd : d ∈ A) : Clears J d :=
  h.hc.of_dvd (h.hd d hd)

def value (g : Obs) (X m d : ℕ) : ℝ := L d * g X (m / d)

theorem abs_value (hg : UnitBound g) (X m d : ℕ) : |value g X m d| ≤ 1 := by
  rw [value, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_L _)).trans (hg X _)

def clean (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U : ℝ) (g : Obs) : Obs :=
  fun X m => (∑ d ∈ kept A D J U m, value g X m d) / w A m

theorem unit_clean (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U : ℝ)
    (hg : UnitBound g) : UnitBound (clean A D J U g) :=
  fun X m => abs_average_le (kept_card_le ..) fun d _ => abs_value hg X m d

def word (A : Finset ℕ) (J : Finset ℚ) (θ : ℝ) (g : Obs) (X n : ℕ)
    (M : Finset ℤ) (i : ℕ) : ℝ :=
  clip ((∑ d ∈ divisors A (n+i), value g X (n+i) d * probe θ J.card (queries J i d) M)
      / w A (n+i:ℕ))

theorem abs_word (A : Finset ℕ) (J : Finset ℚ) (θ : ℝ) (g : Obs)
    (X n : ℕ) (M : Finset ℤ) (i : ℕ) : |word A J θ g X n M i| ≤ 1 := abs_clip _

theorem word_eq {M : Finset ℤ} (hM : M ⊆ eligible A D H U n)
    (J : Finset ℚ) (θ : ℝ) (g : Obs) (X i : ℕ) :
    word A J θ g X n M i =
      clip ((∑ d ∈ kept A D J U (n+i), value g X (n+i) d * probe θ J.card (queries J i d) M)
        / w A (n+i:ℕ)) := by
  unfold word
  congr 2
  symm
  apply sum_subset (filter_subset _ _)
  intro d hd hk
  have hn : ¬ queries J i d ⊆ M := fun he => hk (kept_of_eligible hd hM he)
  simp only [probe, hit, ite_eq_right hn, zero_div, mul_zero]

theorem avg_word_le (h : Setup A D J Q H) (hg : UnitBound g)
    (hU : 0 < U) (hθ : 0 < θ) (hθ' : θ < 1)
    (hi : i < H) (hw : U ≤ w A (n+i:ℕ)) (X : ℕ) :
    avg θ (eligible A D H U n) (fun M =>
      (clean A D J U g X (n+i) - word A J θ g X n M i)^2) ≤
      (J.card:ℝ)^2 / (U * θ^J.card) := by
  let R := kept A D J U (n+i)
  have sub : R ⊆ A := kept_subset ..
  have hq : ∀ d ∈ R, queries J i d ⊆ eligible A D H U n :=
    fun _ hd => kept_eligible hd (h.clear (sub hd)) (h.hs _ (sub hd)) hi
  have hk : ∀ d ∈ R, (queries J i d).card = J.card :=
    fun _ hd => queries_card (h.clear (sub hd)) (h.divpos (sub hd)) i
  have hd : ∀ d ∈ R,
      (R.filter (fun e => ¬ Disjoint (queries J i d) (queries J i e))).card ≤ J.card^2 :=
    fun _ hd => overlap_bound h.hJ (h.clear (sub hd)) (fun _ he => h.clear (sub he)) i
  refine le_trans (le_of_eq ?_) (avg_clipped_le hθ hθ'.le hq hk hd
    (fun d _ => abs_value hg X (n+i) d) (kept_card_le ..) hU hw)
  apply sum_congr rfl
  intro M hM
  dsimp only [clean, R]
  rw [word_eq (mem_powerset.mp hM)]

def cost (A : Finset ℕ) (D : ℕ) (J : Finset ℚ) (U V θ : ℝ)
    (g : Obs) (H X n : ℕ) (M : Finset ℤ) : ℝ :=
  ∑ i ∈ range H, W A U V (n+i:ℕ) *
      (clean A D J U g X (n+i) - word A J θ g X n M i)^2

theorem avg_cost (h : Setup A D J Q H) (hg : UnitBound g)
    (hU : 0 < U) (hθ : 0 < θ) (hθ' : θ < 1) (V : ℝ) (X n : ℕ) :
    avg θ (eligible A D H U n) (cost A D J U V θ g H X n) ≤
      2*H * ((J.card:ℝ)^2 / (U * θ^J.card)) := by
  unfold cost
  rw [avg_sum _ _ _ (fun i M => W A U V (n+i:ℕ) *
      (clean A D J U g X (n+i) - word A J θ g X n M i)^2)]
  have hw : (∑ i ∈ range H, W A U V (n+i:ℕ)) ≤ 2*H := by
    simp only [Int.natCast_add]
    refine (sum_W_le A U V n H h.hQ h.hA h.hm).trans ?_
    have hc : 2*(Q:ℝ) ≤ H := by exact_mod_cast h.hH
    linarith only [hc]
  apply le_trans _ (mul_le_mul_of_nonneg_right hw (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [avg_mul]
  by_cases hi' : U ≤ w A (n+i:ℕ)
  · exact mul_le_mul_of_nonneg_left (avg_word_le h hg hU hθ hθ' (mem_range.mp hi) hi' X)
      (W_nonneg ..)
  · rw [W, ite_eq_right (fun he => hi' he.1), zero_mul, zero_mul]

def slots (A : Finset ℕ) (D H : ℕ) (U θ : ℝ) : ℕ :=
  ⌊2 * ((3*D+1:ℝ) * H * mass A / U * θ)⌋₊

theorem sparse_choice (h : Setup A D J Q H) (hg : UnitBound g)
    (hU : 0 < U) (hθ : 0 < θ) (hθ' : θ < 1) (V : ℝ) (X n : ℕ) :
    ∃ M ⊆ sites H, M.card ≤ slots A D H U θ ∧
      cost A D J U V θ g H X n M ≤ 4*H * ((J.card:ℝ)^2 / (U * θ^J.card)) := by
  have hK := card_pos.mpr h.hk
  have hM := h.hm
  have hH := h.pos
  obtain ⟨M,hm,hc,hs⟩ := exists_mask hθ hθ' _ (fun M _ =>
    sum_nonneg fun i _ => mul_nonneg (W_nonneg ..) (sq_nonneg _)) (by positivity)
    (by positivity) (avg_cost h hg hU hθ hθ' V X n)
    (mul_le_mul_of_nonneg_right (eligible_card_le h.hQ h.hA h.hD h.hd hU h.hH n) hθ.le)
  exact ⟨M, hm.trans (filter_subset _ _), Nat.le_floor hs, hc.trans_eq (by ring)⟩

end Chowla.Sample
end
end

-- Chowla.Sample.Public
noncomputable section
open Filter Finset Chowla.Law
noncomputable section
namespace Chowla.Sample

def signAt {K : ℕ} (code : ℕ → ℕ → Fin K) (X n : ℕ) (j : ℤ) : Fin K :=
  code X ((n:ℤ) + j).toNat

def PublicAt {K : ℕ} (code : ℕ → ℕ → Fin K) (J : Finset ℚ) (g : Obs) (r : ℕ) : Prop :=
  ∀ H d : ℕ, 0 < d → d ≤ H → Clears J d →
    ∃ N : ℕ, ∃ label : ℕ → ℕ → Fin ((H+1)^r),
      ∀ X n Y m i : ℕ, N ≤ X → N ≤ Y → i < H → d ∣ n+i → d ∣ m+i →
        label X n = label Y m →
        (∀ j ∈ queries J i d, signAt code X n j = signAt code Y m j) →
          g X ((n+i)/d) = g Y ((m+i)/d)

def Public (J : Finset ℚ) (g : Obs) (r : ℕ) : Prop :=
  ∃ K : ℕ, ∃ code : ℕ → ℕ → Fin K, PublicAt code J g r

variable {J : Finset ℚ} {g : Obs}

private theorem cut_mem {H i : ℕ} {P : ℕ → Prop} [DecidablePred P] (hi : i < H)
    (h : ∀ i j, i ≤ j → P j → P i) :
    P i ↔ i < ((range H).filter P).card := by
  constructor
  · intro hp
    have sub : range (i+1) ⊆ (range H).filter P := fun j hj =>
      mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_lt_succ (mem_range.mp hj)).trans_lt hi),
        h j i (Nat.le_of_lt_succ (mem_range.mp hj)) hp⟩
    simpa only [card_range, Nat.succ_le_iff] using card_le_card sub
  · contrapose!
    intro hp
    have sub : (range H).filter P ⊆ range i := by
      intro j hj
      exact mem_range.mpr (lt_of_not_ge fun he => hp (h i j he (mem_filter.mp hj).2))
    simpa using card_le_card sub

private theorem threshold_public (J : Finset ℚ) (a b : ℕ) (c : ℤ) :
    Public J (fun X n => if (a:ℤ)*n ≤ (b:ℤ)*X+c then 1 else 0) 1 := by
  refine ⟨1, fun _ _ => 0, ?_⟩
  intro H d _ _ _
  let P := fun (X n i : ℕ) => (a:ℤ)*((n+i)/d : ℕ) ≤ (b:ℤ)*X+c
  have down (X n i j : ℕ) (h : i ≤ j) (hp : P X n j) : P X n i := by
    apply le_trans _ hp
    exact mul_le_mul_of_nonneg_left
      (Int.ofNat_le.mpr (Nat.div_le_div_right (Nat.add_le_add_left h n))) (by omega)
  let C := fun X n => ((range H).filter (P X n)).card
  have hc (X n : ℕ) : C X n < (H+1)^1 := by
    rw [pow_one]
    exact Nat.lt_succ_of_le ((card_filter_le ..).trans_eq (card_range H))
  refine ⟨0, fun X n => ⟨C X n, hc X n⟩, ?_⟩
  intro X n Y m i _ _ hi _ _ he _
  have e : C X n = C Y m := congrArg Fin.val he
  have e' : P X n i ↔ P Y m i :=
    (cut_mem hi (down X n)).trans ((iff_of_eq (congrArg (i < ·) e)).trans
      (cut_mem hi (down Y m)).symm)
  exact if_congr e' rfl rfl

private theorem residue_public (J : Finset ℚ) (q : ℕ) (hq : 0 < q) (F : ℕ → ℝ) :
    Public J (fun _ n => F (n % q)) (q+1) := by
  refine ⟨1, fun _ _ => 0, ?_⟩
  intro H d hd hdH _
  have hb : d*q ≤ (H+1)^(q+1) := by
    have hq' : q ≤ (H+1)^q := Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ, Nat.mul_comm d]
    exact Nat.mul_le_mul hq' (by omega)
  refine ⟨0, fun _ n => ⟨n % (d*q), (Nat.mod_lt _ (Nat.mul_pos hd hq)).trans_le hb⟩, ?_⟩
  intro _ n _ m i _ _ _ _ _ he _
  have e : n % (d*q) = m % (d*q) := congrArg Fin.val he
  apply congrArg F
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self,
    ← Nat.mod_add_mod, e, Nat.mod_add_mod]

private theorem nat_mul_toNat (d : ℕ) (u : ℤ) :
    ((d : ℤ) * u).toNat = d * u.toNat := by
  rcases le_total 0 u with hu | hu
  · rw [Int.toNat_mul (Int.natCast_nonneg _) hu, Int.toNat_natCast]
  · rw [Int.toNat_of_nonpos hu, Nat.mul_zero,
        Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hu)]

private theorem sign_expand {d i n a : ℕ} {c : ℤ} {y : ℕ → ℝ}
    (hd' : ∀ n, y (d*n) = L d * y n) (ha' : ∀ n, y (a*n) = L a * y n)
    (hc : (c:ℚ)/a ∈ J) (ha : 0 < a) (h : Clears J d) (hd : d ∣ n+i) :
    L d * y ((a:ℤ) * ((n+i)/d : ℕ) + c).toNat =
      L a * y ((n:ℤ) + ((i:ℤ) + offset d ((c:ℚ)/a))).toNat := by
  have e : (d:ℤ)*c = (a:ℤ)*offset d ((c:ℚ)/a) := by
    have hq : (d:ℚ)*c = (a:ℚ)*(offset d ((c:ℚ)/a):ℚ) := by
      rw [h _ hc, mul_left_comm, mul_div_cancel₀ _ (by positivity : (a:ℚ) ≠ 0)]
    exact_mod_cast hq
  have eq : (d:ℤ) * ((a:ℤ)*((n+i)/d : ℕ) + c) =
      (a:ℤ) * ((n:ℤ) + (i + offset d ((c:ℚ)/a))) := by
    rw [mul_add, mul_left_comm (d:ℤ), ← Int.natCast_mul, Nat.mul_div_cancel' hd,
      Int.natCast_add, e]
    ring
  rw [← hd', ← ha', ← nat_mul_toNat, ← nat_mul_toNat, eq]

theorem public_of_reads (hg : Reads J g) : ∃ r, Public J g r := by
  induction hg with
  | const a =>
    refine ⟨0, 1, fun _ _ => 0, fun _ _ _ _ _ => ⟨0, fun _ _ => ⟨0, by simp⟩, ?_⟩⟩
    intros
    rfl
  | residue q hq F => exact ⟨_, residue_public J q hq F⟩
  | threshold a b c => exact ⟨_, threshold_public J a b c⟩
  | sign y hy a c ha hc =>
    classical
    let S := hy.finite.toFinset
    have mem (X n : ℕ) : y X n ∈ S :=
      (hy.finite.mem_toFinset).mpr ⟨(X,n),rfl⟩
    let code := fun X n => S.equivFin ⟨y X n,mem X n⟩
    refine ⟨0,S.card,code, fun H d hd _ hs => ?_⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((hy.scale d hd).and (hy.scale a ha))
    refine ⟨N,fun _ _ => ⟨0, by simp⟩,?_⟩
    intro X n Y m i hX hY _ hn hm _ he
    have hL : L d ≠ 0 := Int.cast_ne_zero.mpr (ArithmeticFunction.liouville_ne_zero hd.ne')
    apply mul_left_cancel₀ hL
    rw [sign_expand (hN X hX).1 (hN X hX).2 hc ha hs hn,
      sign_expand (hN Y hY).1 (hN Y hY).2 hc ha hs hm]
    exact congrArg (L a * ·) (congrArg Subtype.val
      (S.equivFin.injective (he _ (mem_image.mpr ⟨_,hc,rfl⟩))))
  | map _ F ih =>
    obtain ⟨r,K,c,hr⟩ := ih
    refine ⟨r,K,c, fun H d hd hH hc => ?_⟩
    obtain ⟨N,p,hp⟩ := hr H d hd hH hc
    exact ⟨N,p, fun X n Y m i hx hy hi hn hm he hs =>
      congrArg F (hp X n Y m i hx hy hi hn hm he hs)⟩
  | map₂ _ _ F ih ig =>
    obtain ⟨r,K,c,hr⟩ := ih
    obtain ⟨s,K',c',hs⟩ := ig
    let w := Fintype.equivFin (Fin K × Fin K')
    refine ⟨r+s, _, fun X n => w (c X n, c' X n), fun H d hd hH hc => ?_⟩
    obtain ⟨N,p,hp⟩ := hr H d hd hH hc
    obtain ⟨N',q,hq⟩ := hs H d hd hH hc
    let e : (Fin ((H+1)^r) × Fin ((H+1)^s)) ≃ Fin ((H+1)^(r+s)) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_add])
    refine ⟨max N N',fun X n => e (p X n, q X n), ?_⟩
    intro X n Y m i hx hy hi hn hm he hsign
    have h₁ := congrArg Prod.fst (e.injective he)
    have h₂ := congrArg Prod.snd (e.injective he)
    exact congrArg₂ F
      (hp X n Y m i (max_le_iff.mp hx).1 (max_le_iff.mp hy).1 hi hn hm h₁
        fun j hj => congrArg Prod.fst (w.injective (hsign j hj)))
      (hq X n Y m i (max_le_iff.mp hx).2 (max_le_iff.mp hy).2 hi hn hm h₂
        fun j hj => congrArg Prod.snd (w.injective (hsign j hj)))

end Chowla.Sample
end
end

-- Chowla.Sample.Record
noncomputable section
open Filter Finset Chowla.Law Chowla.Divisors
noncomputable section
namespace Chowla.Sample

private abbrev ListCode (K H N : ℕ) := Fin N → Option (↥(sites H) × Fin K)

private theorem listCode_card {H K N : ℕ} (hk : K ≤ H) :
    Fintype.card (ListCode K H N) ≤ (9*H+1)^(2*N) := by
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_prod,
    Fintype.card_coe, sites_card, Fintype.card_fin, Fintype.card_fin, pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) _

variable {K : ℕ} {code : ℕ → ℕ → Fin K}

private def Listed {H N : ℕ} (a : ℤ → Fin K) (M : Finset ℤ) (l : ListCode K H N) : Prop :=
  ∀ j ∈ M, ∃ t : Fin N, ∃ p : ↥(sites H) × Fin K,
    l t = some p ∧ p.1.val = j ∧ p.2 = a j

private def Honest {H N : ℕ} (a : ℤ → Fin K) (M : Finset ℤ) (l : ListCode K H N) : Prop :=
  ∀ (t : Fin N) p, l t = some p → p.1.val ∈ M ∧ p.2 = a p.1.val

private theorem exists_list {M : Finset ℤ} {H N : ℕ} (hM : M ⊆ sites H)
    (hN : M.card ≤ N) (a : ℤ → Fin K) :
    ∃ l : ListCode K H N, Listed a M l ∧ Honest a M l := by
  let entry : M → ↥(sites H) × Fin K :=
    fun j => (⟨j.val,hM j.property⟩, a j.val)
  let l : ListCode K H N := fun t => if ht : t.val < M.card then
    some (entry (M.equivFin.symm ⟨t.val,ht⟩)) else none
  refine ⟨l, ?_, ?_⟩
  · intro j hj
    let z : M := ⟨j,hj⟩
    let t := M.equivFin z
    refine ⟨⟨t.val,t.isLt.trans_le hN⟩, entry z, ?_,rfl,rfl⟩
    dsimp only [l]
    rw [dite_eq_left t.isLt]
    exact congrArg (fun j => some (entry j)) (M.equivFin.symm_apply_apply z)
  · intro t p he
    unfold l at he
    split at he
    next ht =>
      have e := Option.some.inj he
      subst p
      exact ⟨(M.equivFin.symm ⟨t.val,ht⟩).property, rfl⟩
    next => contradiction

private theorem list_subset {H N : ℕ} {a b : ℤ → Fin K}
    {l : ListCode K H N} {M M' : Finset ℤ} (h : Listed a M l) (h' : Honest b M' l) :
    ∀ j ∈ M, j ∈ M' ∧ a j = b j := by
  intro j hj
  obtain ⟨t,p,hp,hj',hs⟩ := h j hj
  obtain ⟨ha,hb⟩ := h' t p hp
  exact ⟨hj' ▸ ha, hs.symm.trans (hb.trans (congrArg b hj'))⟩

private abbrev Table (A : Finset ℕ) (H r : ℕ) :=
  ↥A → Fin (H+1) × Fin ((H+1)^r)

private theorem table_card (A : Finset ℕ) (H r : ℕ) :
    Fintype.card (Table A H r) = (H+1)^((r+1)*A.card) := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe, pow_mul, pow_succ']

private theorem small_range {κ α : Type*} [Fintype κ]
    (p : ℕ → ℕ → κ) (f : ℕ → ℕ → α)
    (h : ∀ X n Y m, p X n = p Y m → f X n = f Y m) :
    ∃ B : Finset α, (∀ X n, f X n ∈ B) ∧ (∀ a ∈ B, ∃ X n, f X n = a) ∧
      B.card ≤ Fintype.card κ := by
  classical
  have rep (j : κ) : ∃ y : ℕ × ℕ, (∃ X n, p X n = j) → p y.1 y.2 = j := by
    by_cases hj : ∃ X n, p X n = j
    · obtain ⟨X,n,e⟩ := hj
      exact ⟨(X,n), fun _ => e⟩
    exact ⟨(0,0), fun he => (hj he).elim⟩
  choose y hy using rep
  refine ⟨univ.image (fun j => f (y j).1 (y j).2), ?_, ?_, card_image_le.trans_eq card_univ⟩
  · intro X n
    exact mem_image.mpr ⟨p X n, mem_univ _, h _ _ X n (hy _ ⟨X,n,rfl⟩)⟩
  · intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact ⟨_,_,rfl⟩

variable {A : Finset ℕ} {J : Finset ℚ} {D Q H N r : ℕ}
    {g : Obs} {θ U V : ℝ}

private theorem table_exists (h : Setup A D J Q H) (hp : PublicAt code J g r) :
    ∃ T : ℕ, ∃ p : ℕ → ℕ → Table A H r, ∀ X n Y m, T ≤ X → T ≤ Y → p X n = p Y m →
      ∀ i < H, divisors A (n+i) = divisors A (m+i) ∧
      ∀ d ∈ divisors A (n+i), (∀ j ∈ queries J i d, signAt code X n j = signAt code Y m j) →
        value g X (n+i) d = value g Y (m+i) d := by
  have le (d : A) : d.val ≤ H := (h.hA _ d.property).2.le.trans h.hH
  choose N l hl using fun d : A =>
    hp H d.val (h.divpos d.property) (le d) (h.clear d.property)
  let p : ℕ → ℕ → Table A H r := fun X n d =>
    (⟨n % d.val, (Nat.mod_lt _ (h.divpos d.property)).trans_le ((le d).trans (Nat.le_succ _))⟩,
      l d X n)
  let T := ∑ d : A, N d
  have hT (d : A) : N d ≤ T := single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (mem_univ d)
  refine ⟨T,p, ?_⟩
  intro X n Y m hX hY he i hi
  have e (d : ℕ) (hd : d ∈ A) : d ∣ n+i ↔ d ∣ m+i := by
    have ep : n % d = m % d :=
      congrArg (fun z => z.1.val) (congrFun he ⟨d,hd⟩)
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
      ← Nat.mod_add_mod, ep, Nat.mod_add_mod]
  refine ⟨filter_congr e, ?_⟩
  intro d hd hj
  obtain ⟨hdA,hdn⟩ := mem_filter.mp hd
  have ee := hl ⟨d,hdA⟩ X n Y m i ((hT _).trans hX) ((hT _).trans hY) hi hdn ((e d hdA).mp hdn)
    (congrArg Prod.snd (congrFun he ⟨d,hdA⟩)) hj
  exact congrArg (L d * ·) ee

private theorem word_range (h : Setup A D J Q H) (hp : PublicAt code J g r) (hk : K ≤ H) (θ : ℝ)
    (M : ℕ → ℕ → Finset ℤ) (hM : ∀ X n, M X n ⊆ sites H ∧ (M X n).card ≤ N) :
    ∃ T : ℕ, ∃ B : Finset (Fin H → ℝ),
      (∀ X n, (fun i : Fin H => word A J θ g (max T X) n (M (max T X) n) i) ∈ B) ∧
      (∀ v ∈ B, ∀ i, |v i| ≤ 1) ∧
      B.card ≤ (H+1)^((r+1)*(2*Q)) * (9*H+1)^(2*N) := by
  obtain ⟨T,p,hp'⟩ := table_exists h hp
  choose l hl hh using fun X n => exists_list (hM X n).1 (hM X n).2 (signAt code X n)
  let P := fun X n => (p X n, l X n)
  let f := fun X n (i : Fin H) => word A J θ g X n (M X n) i
  have hc (X n Y m : ℕ) (hx : T ≤ X) (hy : T ≤ Y) (he : P X n = P Y m) : f X n = f Y m := by
    have el : l X n = l Y m := congrArg Prod.snd he
    have hs := list_subset (hl X n) (el.symm ▸ hh Y m)
    have hs' := list_subset (hl Y m) (el ▸ hh X n)
    have eM : M X n = M Y m :=
      Subset.antisymm (fun j hj => (hs j hj).1) (fun j hj => (hs' j hj).1)
    funext i
    obtain ⟨e,ev⟩ := hp' X n Y m hx hy (congrArg Prod.fst he) i i.isLt
    dsimp only [f, word]
    rw [← divisors_card, ← divisors_card, ← e, ← eM]
    congr 2
    refine sum_congr rfl fun d hd => ?_
    by_cases eq : queries J i d ⊆ M X n
    · rw [ev d hd (fun j hj => (hs j (eq hj)).2)]
    · simp only [probe, hit, ite_eq_right eq, zero_div, mul_zero]
  obtain ⟨B,hB,hv,hc'⟩ := small_range (fun X => P (max T X))
    (fun X => f (max T X)) (fun X n Y m => hc _ _ _ _ (le_max_left ..) (le_max_left ..))
  refine ⟨T,B,hB,?_,hc'.trans ?_⟩
  · intro v hmem i
    obtain ⟨X,n,rfl⟩ := hv _ hmem
    exact abs_word ..
  · have ha : A ⊆ range (2*Q) := fun _ hd => mem_range.mpr (h.hA _ hd).2
    rw [Fintype.card_prod, table_card]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left _
      ((card_le_card ha).trans_eq (card_range _)))) (listCode_card hk)

theorem sparse_dictionary (h : Setup A D J Q H) (hg : UnitBound g)
    (hp : PublicAt code J g r) (hk : K ≤ H)
    (hU : 0 < U) (hθ : 0 < θ) (hθ' : θ < 1) (V : ℝ) :
    ∃ B : Finset (Fin H → ℝ), ∃ a : ℕ → ℕ → Fin H → ℝ,
      (∀ X n, a X n ∈ B) ∧ (∀ v ∈ B, ∀ i, |v i| ≤ 1) ∧
      B.card ≤ (H+1)^((r+1)*(2*Q)) * (9*H+1)^(2*slots A D H U θ) ∧
      ∀ᶠ X in atTop, ∀ n, (∑ i : Fin H, W A U V (n+i:ℕ) *
        (clean A D J U g X (n+i) - a X n i)^2) ≤
          4*H * ((J.card:ℝ)^2 / (U * θ^J.card)) := by
  choose M hM hN he using sparse_choice h hg hU hθ hθ' V
  obtain ⟨T,B,hB,hv,hc⟩ := word_range h hp hk θ M (fun X n => ⟨hM X n,hN X n⟩)
  refine ⟨B,fun X n i => word A J θ g (max T X) n (M (max T X) n) i,hB,hv,hc,?_⟩
  filter_upwards [eventually_ge_atTop T] with X hX n
  rw [max_eq_right hX]
  have e := he X n
  unfold cost at e
  rw [← Fin.sum_univ_eq_sum_range] at e
  exact e

end Chowla.Sample
end
end

-- Chowla.Law.Products
noncomputable section
open Finset
noncomputable section
namespace Chowla.Law

variable {u : Cut} {b : ℕ} {f g : Obs} {t : ℝ}

theorem Exterior.shift_of_differences {s : Finset ℕ}
    (hf : Exterior ((s ×ˢ s).image (fun p => (p.1 : ℚ) - p.2)) f) :
    ∀ a ∈ s, ∀ i ∈ s, Exterior {↑a} (fun X n => f X (n+i)) := by
  intro a ha i hi
  apply (hf.shift i).mono
  refine singleton_subset_iff.mpr (mem_image.mpr ⟨(a : ℚ) - i, ?_, sub_add_cancel _ _⟩)
  exact mem_image.mpr ⟨(a, i), mem_product.mpr ⟨ha, hi⟩, rfl⟩

theorem UnitBound.prod_shifts (hf : UnitBound f) (s : Finset ℕ) :
    UnitBound (fun X n => ∏ i ∈ s, f X (n+i)) := by
  intro X n
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hf X _)

private theorem unit_mul (hf : UnitBound f) (hg : UnitBound g) :
    UnitBound (fun X n => f X n * g X n) := by
  intro X n
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hg X n)).trans (hf X n)

theorem Fit.test_with_product (hf : Fit u b f (t^2)) (ht : 0 < t) (a : ℕ) (s : Finset ℕ)
    (ha : a ∉ s) (hg : UnitBound g) (hG : Exterior {↑a} g) :
    |I u b (fun X n => (u.y X (n+a) - f X (n+a)) * ((∏ i ∈ s, u.y X (n+i)) * g X n))| ≤
    t * (b + 1) / 2 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ : ℝ := ε/(2*(b:ℝ)*s.card+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨q,hq,hqu,hqe⟩ := u.rounded hδ
  let W : Obs := fun X n => (∏ i ∈ s, q X (n+i)) * g X n
  have hW : UnitBound W := unit_mul (hqu.prod_shifts s) hg
  have hWE : Exterior {↑a} W := by
    apply Exterior.mul _ hG
    refine Exterior.prod s (F := fun i X n => q X (n+i)) ?_
    intro i hi
    have hia : i ≠ a := by rintro rfl; exact ha hi
    exact Exterior.signNat hq i (by simp [hia])
  let R : Obs := fun X n => u.y X (n+a) - f X (n+a)
  have hR : Bdd R := (u.bdd_y.comp (· + a)).sub (hf.bound.bdd.comp (· + a))
  have hU := unit_mul (u.unit_y.prod_shifts s) hg
  have h := hf.unit_test a hWE hW ht
  refine le_trans (b := _ + |I u b (fun X n => R X n * ((∏ i ∈ s, u.y X (n+i)) * g X n))
      - I u b (fun X n => R X n * W X n)|) ?_ (add_le_add h ?_)
  · rw [add_comm]
    exact sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)
  rw [← I_sub u b (hR.mul hU.bdd) (hR.mul hW.bdd)]
  refine (I_abs_bound u b (C := 2 * (s.card * δ)) ?_).trans ?_
  · intro X n
    dsimp only [W]
    rw [← mul_sub,← sub_mul,abs_mul,abs_mul]
    have h₂ : |R X n| ≤ 2 :=
      (abs_sub _ _).trans ((add_le_add (u.unit X _) (hf.bound X _)).trans (by norm_num))
    exact mul_le_mul h₂ ((mul_le_of_le_one_right (abs_nonneg _) (hg X n)).trans
      (prod_approx (s := s) (x := fun i => u.y X (n+i)) (y := fun i => q X (n+i))
        (fun _ => u.unit _ _) (fun _ => hqu _ _) (fun _ => hqe _ _))) (by positivity) (by norm_num)
  · have hδ' : δ * (2*(b:ℝ)*s.card+1) = ε := div_mul_cancel₀ ε (by positivity)
    linarith only [hδ',hδ]

theorem Fit.weighted_products (hf : Fit u b f (t^2)) (ht : 0 < t) (s : Finset ℕ)
    (hE : ∀ a ∈ s, ∀ i ∈ s, Exterior {↑a} (fun X n => f X (n+i)))
    (hg : UnitBound g) (hG : ∀ a ∈ s, Exterior {↑a} g) :
    |I u b (fun X n => ((∏ a ∈ s, u.y X (n+a)) - (∏ a ∈ s, f X (n+a))) * g X n)| ≤
      s.card * (t * (b + 1) / 2) := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp
  | @insert a s ha ih =>
    let W : Obs := fun X n => (∏ i ∈ s, u.y X (n+i)) * g X n
    let G : Obs := fun X n => f X (n+a) * g X n
    have hW : UnitBound W := unit_mul (u.unit_y.prod_shifts s) hg
    have hG' : UnitBound G := unit_mul (f := fun X n => f X (n+a)) (fun X _ => hf.bound X _) hg
    have hGE : ∀ i ∈ s, Exterior {↑i} G := fun i hi =>
      (hE i (mem_insert_of_mem hi) a (mem_insert_self ..)).mul (hG i (mem_insert_of_mem hi))
    have hsub := ih (fun i hi j hj => hE i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)) hG' hGE
    have h₁ := ((u.bdd_y.comp (· + a)).sub (hf.bound.bdd.comp (· + a))).mul hW.bdd
    have h₂ := ((u.unit_y.prod_shifts s).bdd.sub (hf.bound.prod_shifts s).bdd).mul hG'.bdd
    have he :
        (fun X n => ((∏ i ∈ insert a s, u.y X (n+i)) - (∏ i ∈ insert a s, f X (n+i))) * g X n) =
        (fun X n => (u.y X (n+a) - f X (n+a)) * W X n +
          ((∏ i ∈ s, u.y X (n+i)) - (∏ i ∈ s, f X (n+i))) * G X n) := by
      funext X n
      simp only [prod_insert ha, W, G]
      ring
    rw [he, I_add u b h₁ h₂, card_insert_of_notMem ha, Nat.cast_succ, add_mul, one_mul, add_comm
      ((s.card : ℝ) * _)]
    exact (abs_add_le _ _).trans (add_le_add (hf.test_with_product ht a s ha hg (hG a (mem_insert_self ..))) hsub)

theorem Fit.products (hf : Fit u b f (t^2)) (ht : 0 < t) (s : Finset ℕ)
    (hE : ∀ a ∈ s, ∀ i ∈ s, Exterior {↑a} (fun X n => f X (n+i))) :
    |I u b (fun X n => ∏ a ∈ s, u.y X (n+a)) - I u b (fun X n => ∏ a ∈ s, f X (n+a))| ≤
      s.card * (t * (b + 1) / 2) := by
  rw [← I_sub u b (u.unit_y.prod_shifts s).bdd (hf.bound.prod_shifts s).bdd]
  simpa only [mul_one] using hf.weighted_products ht s hE (g := fun _ _ => 1)
    (fun _ _ => by simp) (fun _ _ => Exterior.const 1)

end Chowla.Law
end
end
