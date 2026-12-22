import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A000Entropy
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A004Basic
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A006Entropy

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Entropy.Rows
/-! # Selecting a small set of conditional row messages

The public labels form a finite type B. A table p b i gives the joint masses
of labels and samples. It is allowed to have null fibres. The alphabet of
each row can depend on its public label. The final decoder uses only that
label and the messages indexed by a single retained set.
-/

noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.Entropy

section Conditioning

variable {Ω R R' M : Type*} [Fintype Ω] [DecidableEq R] [DecidableEq R']
  [Fintype M] [DecidableEq M]
  {p : Ω → ℝ} {G : Ω → R} {G' : Ω → R'} {a z : Ω → ℝ} {A : Ω → M}

/-- Conditional mean as a decoder on the full label alphabet. The value
is zero if the label has zero mass, including unattained labels. -/
def meanAt (p : Ω → ℝ) (G : Ω → R) (a : Ω → ℝ) (r : R) : ℝ :=
  (∑ i ∈ univ.filter (fun i => G i = r), p i * a i) /
    (∑ i ∈ univ.filter (fun i => G i = r), p i)

theorem meanAt_apply (i : Ω) : meanAt p G a (G i) = cond p G a i := rfl

theorem meanAt_abs_le_one (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, |a i| ≤ 1) (r : R) :
    |meanAt p G a r| ≤ 1 := by
  by_cases h : ∃ i, G i = r
  · obtain ⟨i, rfl⟩ := h
    exact cond_abs_le_one hp ha i
  · have hem : univ.filter (fun i => G i = r) = ∅ := by
      ext i
      simp [show G i ≠ r from fun hi => h ⟨i, hi⟩]
    simp [meanAt, hem]

/-- Replace a centered message by the change in its conditional mean,
then use Pinsker on that message. The test z is visible after refinement. -/
theorem covariance_le_drop {f : M → ℝ} (hp : ∀ i, 0 ≤ p i)
    (href : ∀ i j, G' i = G' j → G i = G j) (hf : ∀ m, |f m| ≤ 1)
    (hz : ∀ i j, G' i = G' j → z i = z j) (hz' : ∀ i, |z i| ≤ 2) (t : ℝ) :
    2*t * (∑ i, p i * ((f ∘ A) i - cond p G (f ∘ A) i) * z i) ≤
      4*t^2 * (∑ i, p i) + 2 * (ent p G A - ent p G' A) := by
  let a := f ∘ A
  have hproj : (∑ i, p i * (a i - cond p G a i) * z i) =
      ∑ i, p i * (cond p G' a i - cond p G a i) * z i := by
    simp only [mul_sub, sub_mul, sum_sub_distrib]
    rw [sum_mul_cond (a := a) hp hz]
  rw [hproj]
  refine le_trans ?_ (add_le_add le_rfl (cond_sq_le_ent_sub (A := A) hp href hf))
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have his : (z i)^2 ≤ 2^2 :=
    by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hz' i) 2
  have h1 := mul_le_mul_of_nonneg_left his (mul_nonneg (hp i) (sq_nonneg t))
  have h2 := mul_nonneg (hp i) (sq_nonneg ((cond p G' a i - cond p G a i) - t*z i))
  unfold a at *
  linarith only [h1, h2]

end Conditioning

section Labels

variable {D Ω : Type*} {M : D → Type*}

/-- The retained messages, indexed by the actual finite set of retained rows. -/
def selected (A : ∀ d, Ω → M d) (S : Finset D) (i : Ω) (d : S) : M d := A d i

theorem selected_refines [DecidableEq D] (A : ∀ d, Ω → M d) (S : Finset D) (e : D) :
    ∀ i j, selected A (insert e S) i = selected A (insert e S) j →
      selected A S i = selected A S j := by
  intro i j h
  funext d
  exact congrFun h ⟨d, mem_insert_of_mem d.property⟩

theorem selected_insert_eq [DecidableEq D] (A : ∀ d, Ω → M d) (S : Finset D) (e : D)
    (i j : Ω) (h : selected A (insert e S) i = selected A (insert e S) j) :
    A e i = A e j :=
  congrFun h ⟨e, mem_insert_self _ _⟩

end Labels

section Selection

variable {B D Ω V : Type*} [Fintype B] [Fintype D] [Fintype Ω] [Fintype V]
  [DecidableEq D] {M : B → D → Type*}
  [∀ b d, Fintype (M b d)] [∀ b d, DecidableEq (M b d)]

/-- Weighted information budget. The public label probability is already
included in p, so it appears exactly once. -/
def charge (p : B → Ω → ℝ) (μ : B → D → ℝ) (c : D → ℝ) (θ : ℝ) : ℝ :=
  (∑ b, (∑ i, p b i) * ∑ d, μ b d * c d) / θ

/-- Conditional entropy of one message at fixed public data, multiplied
by the mass of that public label. -/
def rowEnt (p : B → Ω → ℝ) (A : ∀ b d, Ω → M b d) (S : Finset D) (b : B) (d : D) : ℝ :=
  ent (p b) (selected (A b) S) (A b d)

/-- Weighted sum of row entropies after revealing the selected messages. -/
def potential (p : B → Ω → ℝ) (μ : B → D → ℝ) (A : ∀ b d, Ω → M b d)
    (S : Finset D) : ℝ :=
  ∑ b, ∑ d, μ b d * rowEnt p A S b d

/-- Conditional information between two rows at a fixed public label. -/
def rowInfo (p : B → Ω → ℝ) (A : ∀ b d, Ω → M b d) (S : Finset D)
    (b : B) (d e : D) : ℝ :=
  rowEnt p A S b d - rowEnt p A (insert e S) b d

variable {p : B → Ω → ℝ} {μ : B → D → ℝ}
  {A : ∀ b d, Ω → M b d} {c : D → ℝ} {β θ : ℝ}

omit [Fintype B] [Fintype D] in
theorem rowInfo_nonneg (hp : ∀ b i, 0 ≤ p b i) (A : ∀ b d, Ω → M b d)
    (S : Finset D) (b : B) (d e : D) : 0 ≤ rowInfo p A S b d e :=
  sub_nonneg.mpr (ent_le_of_refines (hp b) (selected_refines (A b) S e))

omit [∀ b d, Fintype (M b d)] in
theorem sum_rowInfo (p : B → Ω → ℝ) (μ : B → D → ℝ) (A : ∀ b d, Ω → M b d)
    (S : Finset D) :
    (∑ b, ∑ d, ∑ e, μ b d * rowInfo p A S b d e) =
      ∑ e, (potential p μ A S - potential p μ A (insert e S)) := by
  calc
    _ = ∑ b, ∑ e, ∑ d, μ b d * rowInfo p A S b d e := sum_congr rfl fun b _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      simp only [potential, rowInfo, mul_sub, sum_sub_distrib]

/-- The deterministic retained set. The public data are averaged inside the
potential before minimization. -/
theorem select_messages (hp : ∀ b i, 0 ≤ p b i) (hμ : ∀ b d, 0 ≤ μ b d)
    (hc : ∀ d, 0 ≤ c d) (hθ : 0 < θ) (A : ∀ b d, Ω → M b d)
    (hcard : ∀ b d, Real.log (Fintype.card (M b d)) ≤ c d) :
    ∃ S : Finset D, (∑ d ∈ S, c d) ≤ θ * ∑ d, c d ∧
      (∑ b, ∑ d, ∑ e, μ b d * rowInfo p A S b d e) ≤ charge p μ c θ := by
  have hn (S : Finset D) : 0 ≤ potential p μ A S :=
    sum_nonneg fun b _ => sum_nonneg fun d _ =>
      mul_nonneg (hμ b d) (ent_nonneg (hp b))
  have hbound : potential p μ A ∅ ≤ ∑ b, (∑ i, p b i) * ∑ d, μ b d * c d := by
    refine sum_le_sum fun b _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun d _ => ?_
    rw [mul_left_comm (∑ i, p b i)]
    exact mul_le_mul_of_nonneg_left
      ((ent_le_card (hp b)).trans
        (mul_le_mul_of_nonneg_left (hcard b d) (sum_nonneg fun i _ => hp b i))) (hμ b d)
  have hz (h : (∑ d, c d) = 0) : potential p μ A ∅ = 0 := by
    have hz' (d : D) := (sum_eq_zero_iff_of_nonneg (fun j _ => hc j)).mp h d (mem_univ _)
    exact le_antisymm (by simpa only [hz', mul_zero, sum_const_zero] using hbound) (hn _)
  obtain ⟨S, hcost, hdrops⟩ := select_rows (potential p μ A) c hθ hc hn hz
  refine ⟨S, hcost, ?_⟩
  rw [sum_rowInfo, charge, le_div_iff₀ hθ, mul_comm]
  exact hdrops.trans hbound

/-- Original row readings. -/
def readRows (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (b : B) (v : V) (d : D) : Ω → ℝ :=
  f b v d ∘ A b d

/-- Conditional means of all readings given only the selected rows. -/
def projectRows (p : B → Ω → ℝ) (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (S : Finset D) (b : B) (v : V) (d : D) : Ω → ℝ :=
  cond (p b) (selected (A b) S) (readRows A f b v d)

/-- The decoder is defined even on tuples of retained messages that have
zero probability. It is a function of the public data and retained letters. -/
def decodeRows (p : B → Ω → ℝ) (w : B → V → D → ℝ) (A : ∀ b d, Ω → M b d)
    (f : ∀ b, V → ∀ d, M b d → ℝ) (S : Finset D)
    (b : B) (r : ∀ d : S, M b d) (v : V) : ℝ :=
  blend (w b v) fun d => meanAt (p b) (selected (A b) S) (readRows A f b v d) r

variable {w : B → V → D → ℝ} {f : ∀ b, V → ∀ d, M b d → ℝ}

omit [Fintype B] [Fintype V] [DecidableEq D] [∀ b d, Fintype (M b d)] in
theorem decodeRows_abs_le_one (hp : ∀ b i, 0 ≤ p b i) (hw : ∀ b v d, 0 ≤ w b v d)
    (A : ∀ b d, Ω → M b d) (hf : ∀ b v d x, |f b v d x| ≤ 1)
    (S : Finset D) (b : B) (r : ∀ d : S, M b d) (v : V) :
    |decodeRows p w A f S b r v| ≤ 1 :=
  abs_blend_le_one (hw b v) fun d =>
    meanAt_abs_le_one (hp b) (fun i => hf b v d (A b d i)) r

omit [Fintype B] [Fintype V] [Fintype D] [DecidableEq D] [∀ b d, Fintype (M b d)] in
theorem abs_residual_le (hp : ∀ b i, 0 ≤ p b i) (A : ∀ b d, Ω → M b d)
    (hf : ∀ b v d x, |f b v d x| ≤ 1) (S : Finset D) (b : B) (v : V) (d : D) (i : Ω) :
    |readRows A f b v d i - projectRows p A f S b v d i| ≤ 2 := by
  have h (j : Ω) : |readRows A f b v d j| ≤ 1 := hf b v d _
  refine (abs_sub _ _).trans ?_
  have hc : |projectRows p A f S b v d i| ≤ 1 := cond_abs_le_one (hp b) h i
  linarith only [h i, hc]

omit [Fintype B] [Fintype D] [Fintype V] in
theorem row_covariance (hp : ∀ b i, 0 ≤ p b i) (A : ∀ b d, Ω → M b d)
    (hf : ∀ b v d x, |f b v d x| ≤ 1) (S : Finset D) (b : B) (d e : D) (v : V) (t : ℝ) :
    2*t * (∑ i, p b i * (readRows A f b v d i - projectRows p A f S b v d i) *
                           (readRows A f b v e i - projectRows p A f S b v e i)) ≤
      4*t^2 * (∑ i, p b i) + 2 * rowInfo p A S b d e := by
  refine covariance_le_drop (A := A b d) (hp b) (selected_refines (A b) S e)
    (hf b v d) ?_ (abs_residual_le hp A hf S b v e) t
  intro i j h
  refine congrArg₂ (· - ·) ?_ (cond_eq_of_eq (selected_refines (A b) S e i j h))
  exact congrArg (f b v e) (selected_insert_eq (A b) S e i j h)

/-- Decoder evaluated at the actual retained messages. -/
def decoded (p : B → Ω → ℝ) (w : B → V → D → ℝ) (A : ∀ b d, Ω → M b d)
    (f : ∀ b, V → ∀ d, M b d → ℝ) (S : Finset D) (b : B) (v : V) (i : Ω) : ℝ :=
  decodeRows p w A f S b (selected (A b) S i) v

/-- Lemma 10 with arbitrary upper bounds for the off-diagonal overlaps.
The same decoder works simultaneously for every target. -/
theorem contraction_with_overlap_bound
    (p : B → Ω → ℝ) (w : B → V → D → ℝ) (μ : B → D → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (c : D → ℝ) (θ β : ℝ)
    (hp : ∀ b i, 0 ≤ p b i) (hw : ∀ b v d, 0 ≤ w b v d) (hmass : totalWeight p w ≤ 1)
    (hb : 0 ≤ β) (hβ : ∀ b v e, post (w b v) e ≤ β)
    (hμ : ∀ b d, 0 ≤ μ b d)
    (hover : ∀ b d e, d ≠ e → (∑ v, w b v d * post (w b v) e) ≤ μ b d)
    (hc : ∀ d, 0 ≤ c d) (hθ : 0 < θ)
    (hcard : ∀ b d, Real.log (Fintype.card (M b d)) ≤ c d)
    (hf : ∀ b v d x, |f b v d x| ≤ 1) :
    ∃ S : Finset D, (∑ d ∈ S, c d) ≤ θ * ∑ d, c d ∧
      (∀ b r v, |decodeRows p w A f S b r v| ≤ 1) ∧
      ∀ x : B → V → Ω → ℝ, √(mse p w x (decoded p w A f S)) ≤
        √(rowMse p w x (readRows A f)) + 2*√β + √(√(8*charge p μ c θ)) := by
  obtain ⟨S, hcost, hJ⟩ := select_messages hp hμ hc hθ A hcard
  refine ⟨S, hcost, decodeRows_abs_le_one hp hw A hf S, fun x => ?_⟩
  exact contraction_of_pairs (x := x) (a := readRows A f) (c := projectRows p A f S)
    hp hw hmass hb hβ hμ hover (rowInfo_nonneg hp A S) hJ
    (abs_residual_le hp A hf S) (fun b d e _ v t _ => row_covariance hp A hf S b d e v t)

/-- Maximum overlap with a different row, with the maximum over no rows
defined as zero. -/
def overlap (w : B → V → D → ℝ) (b : B) (d : D) : ℝ :=
  if h : (univ.erase d).Nonempty then
    (univ.erase d).sup' h (fun e => ∑ v, w b v d * post (w b v) e)
  else 0

omit [Fintype B] in
theorem overlap_nonneg (hw : ∀ b v d, 0 ≤ w b v d) (b : B) (d : D) :
    0 ≤ overlap w b d := by
  unfold overlap
  split
  · rename_i h
    exact le_sup'_of_le _ h.choose_spec
      (sum_nonneg fun v _ => mul_nonneg (hw b v d) (post_nonneg (hw b v) _))
  · exact le_rfl

omit [Fintype B] in
theorem le_overlap (w : B → V → D → ℝ) (b : B) (d e : D) (h : d ≠ e) :
    (∑ v, w b v d * post (w b v) e) ≤ overlap w b d := by
  have he : e ∈ (univ.erase d) := mem_erase.mpr ⟨Ne.symm h, mem_univ _⟩
  unfold overlap
  rw [dite_eq_left (show (univ.erase d).Nonempty from ⟨e, he⟩)]
  exact le_sup' (fun e => ∑ v, w b v d * post (w b v) e) he

/-- Finite conditional row entropy contraction, Lemma 10. Public labels and
messages may be arbitrarily dependent. Only the total incidence mass is
normalized. The fourth root is written as two successive square roots. -/
theorem row_entropy_contraction
    (p : B → Ω → ℝ) (w : B → V → D → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (c : D → ℝ) (θ β : ℝ)
    (hp : ∀ b i, 0 ≤ p b i) (hw : ∀ b v d, 0 ≤ w b v d) (hmass : totalWeight p w ≤ 1)
    (hb : 0 ≤ β) (hβ : ∀ b v e, post (w b v) e ≤ β)
    (hc : ∀ d, 0 ≤ c d) (hθ : 0 < θ)
    (hcard : ∀ b d, (Fintype.card (M b d) : ℝ) ≤ Real.exp (c d))
    (hf : ∀ b v d x, |f b v d x| ≤ 1) :
    ∃ S : Finset D, (∑ d ∈ S, c d) ≤ θ * ∑ d, c d ∧
      (∀ b r v, |decodeRows p w A f S b r v| ≤ 1) ∧
      ∀ x : B → V → Ω → ℝ, √(mse p w x (decoded p w A f S)) ≤
        √(rowMse p w x (readRows A f)) + 2*√β + √(√(8*charge p (overlap w) c θ)) := by
  refine contraction_with_overlap_bound p w (overlap w) A f c θ β hp hw hmass hb hβ
    (overlap_nonneg hw) (le_overlap w) hc hθ ?_ hf
  intro b d
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card (M b d))).eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    exact hc d
  · exact (Real.log_le_iff_le_exp h).mpr (hcard b d)

end Selection
end ArrayChowla.Entropy
end
end

-- Chowla.Entropy.Dictionary
/-! # Counting the output words of a selected set

A public value and one letter for each retained row suffice to specify the
entire output word. This bound does not depend on the number of samples.
-/

noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.Entropy

variable {B D Ω V : Type*} [Fintype B] [Fintype D] [Fintype Ω] [Fintype V]
  [DecidableEq D] {M : B → D → Type*}
  [∀ b d, Fintype (M b d)] [∀ b d, DecidableEq (M b d)]

/-- A record consists of a public label and the messages in S. -/
abbrev Record (M : B → D → Type*) (S : Finset D) := Σ b, ∀ d : S, M b d

omit [Fintype D] in
theorem record_card_le (M : B → D → Type*) [∀ b d, Fintype (M b d)]
    (c : D → ℝ) (S : Finset D)
    (hcard : ∀ b d, (Fintype.card (M b d) : ℝ) ≤ Real.exp (c d)) :
    (Fintype.card (Record M S) : ℝ) ≤ Fintype.card B * Real.exp (∑ d ∈ S, c d) := by
  classical
  unfold Record
  rw [Fintype.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _b : B, Real.exp (∑ d ∈ S, c d) := by
      refine sum_le_sum fun b _ => ?_
      rw [Fintype.card_pi, Nat.cast_prod, Real.exp_sum]
      have he : (∏ d : S, Real.exp (c d)) = ∏ d ∈ S, Real.exp (c d) :=
        prod_attach S (fun d => Real.exp (c d))
      rw [← he]
      exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun d _ => hcard b d)
    _ = _ := by simp

/-- A deterministic finite dictionary for the output words. -/
def dictionary (p : B → Ω → ℝ) (w : B → V → D → ℝ) (A : ∀ b d, Ω → M b d)
    (f : ∀ b, V → ∀ d, M b d → ℝ) (S : Finset D) : Finset (V → ℝ) := by
  classical
  exact univ.image (fun r : Record M S => decodeRows p w A f S r.1 r.2)

variable {p : B → Ω → ℝ} {w : B → V → D → ℝ}
  {A : ∀ b d, Ω → M b d} {f : ∀ b, V → ∀ d, M b d → ℝ}

theorem decoded_mem_dictionary (p : B → Ω → ℝ) (w : B → V → D → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (S : Finset D) (b : B) (i : Ω) :
    (fun v => decoded p w A f S b v i) ∈ dictionary p w A f S := by
  classical
  exact mem_image.mpr ⟨⟨b, selected (A b) S i⟩, mem_univ _, rfl⟩

theorem abs_le_one_of_mem_dictionary (hp : ∀ b i, 0 ≤ p b i)
    (hw : ∀ b v d, 0 ≤ w b v d) (hf : ∀ b v d x, |f b v d x| ≤ 1)
    {S : Finset D} {a : V → ℝ} (ha : a ∈ dictionary p w A f S) (v : V) : |a v| ≤ 1 := by
  classical
  obtain ⟨r, _, rfl⟩ := mem_image.mp ha
  exact decodeRows_abs_le_one hp hw A hf S r.1 r.2 v

theorem dictionary_card_le {c : D → ℝ} {θ : ℝ} {S : Finset D}
    (hcard : ∀ b d, (Fintype.card (M b d) : ℝ) ≤ Real.exp (c d))
    (hcost : (∑ d ∈ S, c d) ≤ θ * ∑ d, c d) :
    ((dictionary p w A f S).card : ℝ) ≤ Fintype.card B * Real.exp (θ * ∑ d, c d) := by
  classical
  have h : (dictionary p w A f S).card ≤ Fintype.card (Record M S) := by
    unfold dictionary
    exact card_image_le.trans_eq card_univ
  exact (Nat.cast_le.mpr h).trans ((record_card_le M c S hcard).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcost) (Nat.cast_nonneg _)))

end ArrayChowla.Entropy
end
end

-- Chowla.Entropy.Sparse
/-! # Geometric inputs to the contraction for divisor rows

The bound on the posterior comes from pairs with equal weight in each
slot. A different step has a large factor coprime to the original step,
so two distinct rows meet at most once.
-/

noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.Entropy

section Slots

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {R : ι → Type*} [∀ i, Fintype (R i)]

/-- Every positive summand has a distinct partner with equal weight. -/
theorem double_le_sum_of_partners {T : Type*} [Fintype T] {g : T → ℝ}
    (hg : ∀ r, 0 ≤ g r)
    (hpair : ∀ r, g r ≠ 0 → ∃ s, s ≠ r ∧ g s = g r) (r : T) :
    2 * g r ≤ ∑ s, g s := by
  classical
  by_cases hr : g r = 0
  · rw [hr, mul_zero]
    exact sum_nonneg fun s _ => hg s
  obtain ⟨s, hsr, hs⟩ := hpair r hr
  have h := sum_le_sum_of_subset_of_nonneg (f := g)
    (show ({s,r} : Finset T) ⊆ univ from subset_univ _) (fun j _ _ => hg j)
  simpa only [sum_pair hsr, hs, two_mul] using h

/-- A nonnegative product of paired slot weights has no posterior atom
larger than two to the negative number of slots. -/
theorem post_le_of_doubled_slots (w : (∀ i, R i) → ℝ)
    (a : ℝ) (g : ∀ i, R i → ℝ) (ha : 0 ≤ a)
    (hg : ∀ i r, 0 ≤ g i r)
    (hpair : ∀ i r, 2 * g i r ≤ ∑ s, g i s)
    (hw : ∀ d, w d = a * ∏ i, g i (d i)) (d : ∀ i, R i) :
    post w d ≤ ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
  have hmass : rowMass w = a * ∏ i, ∑ r, g i r := by
    simp only [rowMass, hw, ← mul_sum, Fintype.prod_sum]
  have hd : 2 ^ Fintype.card ι * w d ≤ rowMass w := by
    rw [hw d, hmass, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ ha
    have h := prod_le_prod₀ (s := univ)
      (f := fun i => 2 * g i (d i)) (g := fun i => ∑ r, g i r)
      (fun i _ => mul_nonneg (by norm_num) (hg _ _))
      (fun i _ => hpair i (d i))
    simpa only [prod_mul_distrib, prod_const, card_univ] using h
  have hm : 0 ≤ rowMass w := by
    rw [hmass]
    exact mul_nonneg ha (prod_nonneg fun i _ => sum_nonneg fun r _ => hg i r)
  unfold post
  rcases hm.eq_or_lt with h | h
  · rw [← h, div_zero]
    positivity
  rw [div_le_iff₀ h, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  rwa [mul_comm]

/-- In particular, equal-weight partners in each slot suffice. -/
theorem post_le_of_paired_slots (w : (∀ i, R i) → ℝ)
    (a : ℝ) (g : ∀ i, R i → ℝ) (ha : 0 ≤ a)
    (hg : ∀ i r, 0 ≤ g i r)
    (hpair : ∀ i r, g i r ≠ 0 → ∃ s, s ≠ r ∧ g i s = g i r)
    (hw : ∀ d, w d = a * ∏ i, g i (d i)) (d : ∀ i, R i) :
    post w d ≤ ((2 : ℝ) ^ Fintype.card ι)⁻¹ :=
  post_le_of_doubled_slots w a g ha hg
    (fun i => double_le_sum_of_partners (hg i) (hpair i)) hw d

end Slots

/-- At each public label a pair of distinct rows can share at most one
position of positive weight. -/
def SingleIntersections {B V D : Type*} (w : B → V → D → ℝ) : Prop :=
  ∀ b d e, d ≠ e → ∀ v v', w b v d ≠ 0 → w b v e ≠ 0 →
    w b v' d ≠ 0 → w b v' e ≠ 0 → v = v'

variable {B V D : Type*} {N H : ℕ}

/-- Arithmetic sufficient condition for the incidence bound. We only need
the extra factor to be coprime to the first step and at least H. -/
theorem singleIntersections_of_steps {w : B → Fin N → D → ℝ}
    (step : D → ℕ) (start : B → D → ℕ)
    (hsize : ∀ d, N ≤ step d * H)
    (hsep : ∀ d e, d ≠ e → ∃ r, r ∣ step e ∧ (step d).Coprime r ∧ H ≤ r)
    (hhit : ∀ b v d, w b v d ≠ 0 → (v : ℕ) ≡ start b d [MOD step d]) :
    SingleIntersections w := by
  intro b d e hde v v' h₁ h₂ h₃ h₄
  obtain ⟨r, hr, hcop, hHr⟩ := hsep d e hde
  have hd : (v : ℕ) ≡ (v' : ℕ) [MOD step d] :=
    (hhit b v d h₁).trans (hhit b v' d h₃).symm
  have he : (v : ℕ) ≡ (v' : ℕ) [MOD step e] :=
    (hhit b v e h₂).trans (hhit b v' e h₄).symm
  have hboth := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hd, he.of_dvd hr⟩
  have hlen : N ≤ step d * r := (hsize d).trans (Nat.mul_le_mul_left _ hHr)
  exact Fin.ext (hboth.eq_of_lt_of_lt (v.isLt.trans_le hlen) (v'.isLt.trans_le hlen))

theorem SingleIntersections.overlap_le [Fintype V] [Fintype D] {w : B → V → D → ℝ}
    (hs : SingleIntersections w) {κ : D → ℝ} {β : ℝ}
    (hκ : ∀ d, 0 ≤ κ d) (hcap : ∀ b v d, w b v d ≤ κ d)
    (hw : ∀ b v d, 0 ≤ w b v d) (hb : 0 ≤ β) (hβ : ∀ b v d, post (w b v) d ≤ β)
    (b : B) (d e : D) (hde : d ≠ e) :
    (∑ v, w b v d * post (w b v) e) ≤ κ d * β := by
  classical
  by_cases h : ∃ v, w b v d ≠ 0 ∧ w b v e ≠ 0
  · obtain ⟨v, hd, he⟩ := h
    rw [sum_eq_single_of_mem v (mem_univ _)]
    · exact mul_le_mul (hcap b v d) (hβ b v e) (post_nonneg (hw b v) e) (hκ d)
    intro j _ hj
    by_cases hd' : w b j d = 0
    · rw [hd', zero_mul]
    have he' : w b j e = 0 := by
      by_contra he'
      exact hj (hs b d e hde j v hd' he' hd he)
    simp [post, he']
  · have hzero (v : V) : w b v d * post (w b v) e = 0 := by
      by_cases hd : w b v d = 0
      · rw [hd, zero_mul]
      have he : w b v e = 0 := by
        by_contra he
        exact h ⟨v, hd, he⟩
      simp [post, he]
    simp only [hzero, sum_const_zero]
    exact mul_nonneg (hκ d) hb

end ArrayChowla.Entropy
end
end

-- Chowla.Entropy.Paired
/-! # Paired incidences in disjoint prime slots

The doubling bound only uses nonnegativity and symmetry. Thus it also
applies to arbitrary nonnegative exclusion factors in the bins.
-/

noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.Entropy

section OneSlot

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- The extra mark from a second letter in the same bin, with exclusion
factors on all other letters. -/
def extraMark (K E : T → ℝ) (r : T) : ℝ :=
  ((Fintype.card T : ℝ) - 1)⁻¹ *
    ∑ s ∈ univ.erase r, K s * ∏ t ∈ (univ.erase r).erase s, E t

omit [DecidableEq T] in
private theorem coeff_nonneg (r : T) : 0 ≤ ((Fintype.card T : ℝ) - 1)⁻¹ := by
  have h : 1 ≤ Fintype.card T := Fintype.card_pos_iff.mpr ⟨r⟩
  exact inv_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast h))

theorem extraMark_nonneg {K E : T → ℝ} (hK : ∀ r, 0 ≤ K r) (hE : ∀ r, 0 ≤ E r)
    (r : T) : 0 ≤ extraMark K E r :=
  mul_nonneg (coeff_nonneg r) <| sum_nonneg fun s _ =>
    mul_nonneg (hK s) (prod_nonneg fun t _ => hE t)

/-- Each term with ordered pair (r,s) also occurs with the two letters
reversed. This bounds one letter by half of the mass of the whole bin. -/
theorem two_mul_mark_le_sum {K E : T → ℝ} (hK : ∀ r, 0 ≤ K r) (hE : ∀ r, 0 ≤ E r)
    (r : T) : 2 * (K r * extraMark K E r) ≤ ∑ s, K s * extraMark K E s := by
  let p (x y : T) := K x * (((Fintype.card T : ℝ) - 1)⁻¹ *
    (K y * ∏ t ∈ (univ.erase x).erase y, E t))
  have hs (x : T) : K x * extraMark K E x = ∑ y ∈ univ.erase x, p x y := by
    simp only [extraMark, p, mul_sum]
  have hsym (x y : T) : p x y = p y x := by
    unfold p
    rw [Finset.erase_right_comm]
    ring
  have hn (x y : T) : 0 ≤ p x y :=
    mul_nonneg (hK x) (mul_nonneg (coeff_nonneg x) (mul_nonneg (hK y)
      (prod_nonneg fun t _ => hE t)))
  rw [← sum_erase_add _ (fun s => K s * extraMark K E s) (mem_univ r), two_mul]
  refine add_le_add_left ?_ _
  rw [hs]
  refine sum_le_sum fun s hsr => ?_
  rw [hsym, hs]
  exact single_le_sum (fun y _ => hn s y)
    (mem_erase.mpr ⟨Ne.symm (mem_erase.mp hsr).1, mem_univ _⟩)

end OneSlot

section ManySlots

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]

/-- Posterior bound for the actual product of a mark and its extra mark. -/
theorem paired_posterior [∀ i, DecidableEq (R i)] {K E : ∀ i, R i → ℝ}
    {w : (∀ i, R i) → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hK : ∀ i r, 0 ≤ K i r) (hE : ∀ i r, 0 ≤ E i r)
    (hw : ∀ d, w d = a * ∏ i, (K i (d i) * extraMark (K i) (E i) (d i)))
    (d : ∀ i, R i) : post w d ≤ ((2 : ℝ)^Fintype.card ι)⁻¹ :=
  post_le_of_doubled_slots w a (fun i r => K i r * extraMark (K i) (E i) r) ha
    (fun i r => mul_nonneg (hK i r) (extraMark_nonneg (hK i) (hE i) r))
    (fun i => two_mul_mark_le_sum (hK i) (hE i)) hw d

omit [DecidableEq ι] [∀ i, Fintype (R i)] in
/-- Distinct tuples drawn from disjoint prime slots supply the large
coprime factor needed in the row intersection estimate. -/
theorem prime_slot_separation {H : ℕ} (r : ∀ i, R i → ℕ)
    (hp : ∀ i t, (r i t).Prime) (hH : ∀ i t, H ≤ r i t)
    (hinj : ∀ i, Function.Injective (r i))
    (hsep : ∀ i j t u, r i t = r j u → i = j)
    (d e : ∀ i, R i) (hne : d ≠ e) :
    ∃ q, q ∣ (∏ i, r i (e i)) ∧ (∏ i, r i (d i)).Coprime q ∧ H ≤ q := by
  have hdiff : ∃ i, d i ≠ e i := by
    by_contra hn
    exact hne (funext fun i => by by_contra h; exact hn ⟨i,h⟩)
  obtain ⟨i, hi⟩ := hdiff
  refine ⟨r i (e i), dvd_prod_of_mem _ (mem_univ i), ?_, hH _ _⟩
  refine Nat.Coprime.prod_left fun j _ => (Nat.coprime_primes (hp j (d j)) (hp i (e i))).mpr ?_
  intro he
  have hij := hsep j i (d j) (e i) he
  subst j
  exact hi (hinj i he)

end ManySlots
end ArrayChowla.Entropy
end
end

-- Chowla.Entropy.Incidence
/-! # The actual divisor row incidences

A tuple of prime choices gives one step. Its weight reads the old weight,
the divisibility mark of the step, and the product of the extra marks.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Erase
namespace ArrayChowla.Entropy

/-- Normalized exclusion of a prime. -/
def exclusion (p z : ℕ) : ℝ := if p ∣ z then 0 else (1 - (p : ℝ)⁻¹)⁻¹

theorem exclusion_nonneg {p : ℕ} (hp : p.Prime) (z : ℕ) : 0 ≤ exclusion p z := by
  unfold exclusion
  split
  · exact le_rfl
  · have h : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
    exact inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ h.le))

theorem mark_le (p z : ℕ) : mark p z ≤ p := by
  unfold mark
  split
  · exact le_rfl
  · exact Nat.cast_nonneg _

theorem mark_mul_of_coprime {p q : ℕ} (hpq : p.Coprime q) (z : ℕ) :
    mark (p*q) z = mark p z * mark q z := by
  by_cases hp : p ∣ z
  · by_cases hq : q ∣ z
    · simp [mark, hp, hq, hpq.mul_dvd_of_dvd_of_dvd hp hq]
    · have h : ¬ p*q ∣ z := fun h => hq (dvd_of_mul_left_dvd h)
      simp [mark, h, hq]
  · have h : ¬ p*q ∣ z := fun h => hp (dvd_of_mul_right_dvd h)
    simp [mark, h, hp]

theorem mark_prod_of_coprime {ι : Type*} {p : ι → ℕ}
    (hp : Pairwise (fun i j => (p i).Coprime (p j))) (z : ℕ) (S : Finset ι) :
    mark (∏ i ∈ S, p i) z = ∏ i ∈ S, mark (p i) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mark]
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, mark_mul_of_coprime, ih]
    exact Nat.Coprime.prod_right fun j hj => hp (fun he => hi (he ▸ hj))

section Bin

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- Extra mark in a prime bin. -/
def extra (r : T → ℕ) (z : ℕ) (t : T) : ℝ :=
  extraMark (fun s => mark (r s) z) (fun s => exclusion (r s) z) t

/-- The weight contributed by one complete bin. -/
def binWeight (r : T → ℕ) (z : ℕ) : ℝ :=
  (Fintype.card T : ℝ)⁻¹ * ∑ t, mark (r t) z * extra r z t

theorem extra_nonneg {r : T → ℕ} (hp : ∀ t, (r t).Prime) (z : ℕ) (t : T) :
    0 ≤ extra r z t :=
  extraMark_nonneg (fun s => mark_nonneg (r s) z) (fun s => exclusion_nonneg (hp s) z) t

theorem binWeight_nonneg {r : T → ℕ} (hp : ∀ t, (r t).Prime) (z : ℕ) :
    0 ≤ binWeight r z :=
  mul_nonneg (by positivity) (sum_nonneg fun t _ => mul_nonneg
    (mark_nonneg _ _) (extra_nonneg hp z t))

end Bin

section Rows

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → Type*} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
  {B : Type*} {N : ℕ}
  (r : ∀ i, T i → ℕ) (z : B → ℕ) (a : B → Fin N → ℝ)

/-- Product of the selected primes. -/
def step (r : ∀ i, T i → ℕ) (d : ∀ i, T i) : ℕ := ∏ i, r i (d i)

/-- Incidence of a step at a position of the new word. -/
def incidence (b : B) (v : Fin N) (d : ∀ i, T i) : ℝ :=
  (Fintype.card (∀ i, T i) : ℝ)⁻¹ / N * a b v *
    mark (step r d) (z b + v) * ∏ i, extra (r i) (z b + v) (d i)

variable (hp : ∀ i t, (r i t).Prime)
  (hsep : ∀ i j t u, r i t = r j u → i = j)

include hp hsep in
omit [DecidableEq ι] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] in
theorem mark_step (d : ∀ i, T i) (y : ℕ) :
    mark (step r d) y = ∏ i, mark (r i (d i)) y := by
  refine mark_prod_of_coprime (fun i j hij => ?_) y univ
  exact (Nat.coprime_primes (hp i (d i)) (hp j (d j))).mpr
    (fun he => hij (hsep _ _ _ _ he))

include hp hsep in
theorem incidence_factor (b : B) (v : Fin N) (d : ∀ i, T i) :
    incidence r z a b v d =
      (Fintype.card (∀ i, T i) : ℝ)⁻¹ / N * a b v *
      ∏ i, (mark (r i (d i)) (z b + v) * extra (r i) (z b + v) (d i)) := by
  rw [incidence, mark_step r hp hsep, prod_mul_distrib, ← mul_assoc]

include hp in
theorem incidence_nonneg (ha : ∀ b v, 0 ≤ a b v) (b : B) (v : Fin N) (d : ∀ i, T i) :
    0 ≤ incidence r z a b v d :=
  mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (ha b v))
    (mark_nonneg _ _)) (prod_nonneg fun i _ => extra_nonneg (hp i) _ _)

include hp hsep in
theorem incidence_post (ha : ∀ b v, 0 ≤ a b v) (b : B) (v : Fin N) (d : ∀ i, T i) :
    post (incidence r z a b v) d ≤ ((2 : ℝ)^Fintype.card ι)⁻¹ :=
  paired_posterior (K := fun i t => mark (r i t) (z b + v))
    (E := fun i t => exclusion (r i t) (z b + v))
    (mul_nonneg (by positivity) (ha b v)) (fun _ _ => mark_nonneg _ _)
    (fun i t => exclusion_nonneg (hp i t) _) (incidence_factor r z a hp hsep b v) d

include hp hsep in
theorem incidence_mass (b : B) (v : Fin N) :
    rowMass (incidence r z a b v) =
      (a b v * ∏ i, binWeight (r i) (z b + v)) / N := by
  simp only [rowMass, incidence_factor r z a hp hsep, ← mul_sum, Fintype.prod_sum,
    binWeight, prod_mul_distrib, Fintype.card_pi, Nat.cast_prod, prod_inv_distrib]
  ring

include hp in
theorem incidence_cap {B₀ : ℝ} {R : ι → ℝ}
    (ha : ∀ b v, 0 ≤ a b v) (hA : ∀ b v, a b v ≤ B₀)
    (hR : ∀ i t y, extra (r i) y t ≤ R i)
    (b : B) (v : Fin N) (d : ∀ i, T i) :
    incidence r z a b v d ≤
      (Fintype.card (∀ i, T i) : ℝ)⁻¹ * step r d / N * B₀ * ∏ i, R i := by
  have hB := (ha b v).trans (hA b v)
  have hE := prod_le_prod₀ (s := univ)
    (fun i _ => extra_nonneg (hp i) (z b + v) (d i))
    (fun i _ => hR i (d i) (z b + v))
  unfold incidence
  apply le_trans (mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left (hA b v) (by positivity))
      (mark_le (step r d) (z b + v)) (mark_nonneg _ _) (by positivity))
    hE (prod_nonneg fun i _ => extra_nonneg (hp i) _ _) (by positivity))
  exact le_of_eq (by ring)

include hp hsep in
theorem incidence_sparse {H : ℕ} (hH : ∀ i t, H ≤ r i t)
    (hinj : ∀ i, Function.Injective (r i))
    (hsize : ∀ d, N ≤ step r d * H) : SingleIntersections (incidence r z a) := by
  let start (b : B) (d : ∀ i, T i) := step r d - z b % step r d
  refine singleIntersections_of_steps (step r) start hsize
    (prime_slot_separation r hp hH hinj hsep) (fun b v d hw => ?_)
  have hd : step r d ∣ z b + (v : ℕ) := by
    by_contra hn
    exact hw (by simp [incidence, mark, hn])
  have hstep : 0 < step r d := prod_pos fun i _ => (hp i _).pos
  have hs : step r d ∣ z b + start b d := by
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod (z b) (step r d) (start b d)]
    simp only [start, Nat.add_sub_of_le (Nat.mod_lt (z b) hstep).le, Nat.mod_self]
  exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl (z b))
    ((Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr hs).symm)

end Rows
end ArrayChowla.Entropy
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
open Finset ArrayChowla.Erase
namespace ArrayChowla.Entropy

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

end ArrayChowla.Entropy
end
end

-- Chowla.Entropy.Bins
/-! # Prime bins and slots -/

noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.Entropy

/-- One prime bin. Finer bounds on the width will be imposed separately. -/
structure Bin where
  x : ℝ
  S : Finset ℕ
  hx : 1 ≤ x
  hm : 2 ≤ S.card
  hp : ∀ p ∈ S, Nat.Prime p
  lo : ∀ p ∈ S, x ≤ p
  hi : ∀ p ∈ S, (p : ℝ) ≤ 2*x
  small : ∑ p ∈ S, (p : ℝ)⁻¹ ≤ 1/2

namespace Bin

variable (b : Bin)
abbrev Letter := ↥b.S
def m : ℕ := b.S.card
def q : ℕ := Erase.modulus b.S
def cap : ℝ := 8*b.x / b.m
def mass : ℝ := b.m / b.x
end Bin

/-- A finite family of pairwise disjoint bins. -/
structure Slot where
  count : ℕ
  pos : 0 < count
  bin : Fin count → Bin
  disj : ∀ i j, i ≠ j → Disjoint (bin i).S (bin j).S

namespace Slot
variable (s : Slot)
abbrev Label := Fin s.count
def V : ℝ := ∑ i, (s.bin i).mass
def prior (i : s.Label) : ℝ := (s.bin i).mass / s.V
def S : Finset ℕ := univ.biUnion (fun i => (s.bin i).S)
def q : ℕ := ∏ i, (s.bin i).q
end Slot

end ArrayChowla.Entropy
end
end

-- Chowla.Entropy.CutMoments
/-! # Weighted label tables for the ordinary cutoff law

The finite conditional entropy argument only needs the masses of the
joint public and private labels. The target can be any bounded observation.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
namespace ArrayChowla.Entropy.Ordinary

variable (u : Cut) (k : ℕ)

section Moments

variable {W Y : Obs}

/-- The mean of a bounded observation with a nonnegative weight. -/
def wmean (W Y : Obs) : ℝ := I u k (fun X n => W X n * Y X n) / I u k W

theorem wmean_mul (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n) (hY : Bdd Y) :
    I u k W * wmean u k W Y = I u k (fun X n => W X n * Y X n) := by
  by_cases h : I u k W = 0
  · rw [h, zero_mul]
    obtain ⟨C, hC⟩ := hY
    have hle := (abs_I_le u k (hW.mul (show Bdd Y from ⟨C,hC⟩))).trans
      (I_mono u k (hW.mul (show Bdd Y from ⟨C,hC⟩)).abs (hW.mul (bdd_const C))
        (fun X n => by
          rw [abs_mul, abs_of_nonneg (hW₀ X n)]
          exact mul_le_mul_of_nonneg_left (hC X n) (hW₀ X n)))
    rw [I_mul_const u k hW, h, zero_mul] at hle
    exact (abs_nonpos_iff.mp hle).symm
  · exact mul_div_cancel₀ _ h

theorem weighted_shift_sq (hW : Bdd W) (hY : Bdd Y) (a : ℝ) :
    I u k (fun X n => W X n * (Y X n - a)^2) =
      I u k (fun X n => W X n * (Y X n)^2) -
        I u k (fun X n => W X n * Y X n) * (2*a) + I u k W * a^2 := by
  have h₁ := hW.mul hY.sq
  have h₂ := (hW.mul hY).mul (bdd_const (2*a))
  have h₃ := hW.mul (bdd_const (a^2))
  rw [← I_mul_const u k (hW.mul hY), ← I_mul_const u k hW,
    ← I_sub u k h₁ h₂, ← I_add u k (h₁.sub h₂) h₃]
  exact I_congr u k fun _ _ _ _ => by ring

theorem weighted_shift_mean (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (hY : Bdd Y) (a : ℝ) :
    I u k (fun X n => W X n * (Y X n - a)^2) =
      I u k W * (wmean u k W Y - a)^2 +
        I u k (fun X n => W X n * (Y X n - wmean u k W Y)^2) := by
  rw [weighted_shift_sq u k hW hY, weighted_shift_sq u k hW hY,
    ← wmean_mul u k hW hW₀ hY]
  ring

variable {K : Type*} [DecidableEq K]

/-- A bounded weight restricted to one joint label. -/
def onLabel (W : Obs) (s : ℕ → ℕ → K) (j : K) : Obs :=
  fun X n => if s X n = j then W X n else 0

theorem bdd_onLabel (hW : Bdd W) (s : ℕ → ℕ → K) (j : K) : Bdd (onLabel W s j) := by
  obtain ⟨C, hC⟩ := hW
  refine ⟨C, fun X n => ?_⟩
  unfold onLabel
  split
  · exact hC X n
  · simpa using (abs_nonneg (W X n)).trans (hC X n)

theorem onLabel_nonneg (hW₀ : ∀ X n, 0 ≤ W X n) (s : ℕ → ℕ → K) (j : K) (X n : ℕ) :
    0 ≤ onLabel W s j X n := by
  unfold onLabel
  split
  · exact hW₀ X n
  · exact le_rfl

theorem I_lookup [Fintype K] (hW : Bdd W) (s : ℕ → ℕ → K) (f : K → Obs)
    (hf : ∀ j, Bdd (f j)) :
    I u k (fun X n => W X n * f (s X n) X n) =
      ∑ j, I u k (fun X n => onLabel W s j X n * f j X n) := by
  rw [← I_sum u k univ (fun j X n => onLabel W s j X n * f j X n)
    (fun j _ => (bdd_onLabel hW s j).mul (hf j))]
  refine I_congr u k fun X n _ _ => ?_
  simp [onLabel, ite_mul]

end Moments

section Labels

variable {B Ω D V : Type*} [Fintype B] [Fintype Ω] [Fintype D] [Fintype V]
  [DecidableEq B] [DecidableEq Ω]

/-- Joint masses in the ordinary cutoff law. -/
def labelMass (W : Obs) (s : ℕ → ℕ → B × Ω) (b : B) (i : Ω) : ℝ :=
  I u k (onLabel W s (b,i))

/-- The target mean within each joint label. -/
def targetMean (W : Obs) (s : ℕ → ℕ → B × Ω) (Y : V → Obs) (b : B) (v : V) (i : Ω) : ℝ :=
  wmean u k (onLabel W s (b,i)) (Y v)

/-- The part of the error common to all readings determined by the two labels. -/
def residualRisk (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) (Y : V → Obs) : ℝ :=
  ∑ b, ∑ v, ∑ i, rowMass (w b v) *
    I u k (fun X n => onLabel W s (b,i) X n * (Y v X n - targetMean u k W s Y b v i)^2)

/-- Integrated squared error across all rows. -/
def risk (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) (Y : V → Obs)
    (a : B → V → D → Ω → ℝ) : ℝ :=
  I u k (fun X n => W X n * ∑ v, ∑ d,
    w (s X n).1 v d * (Y v X n - a (s X n).1 v d (s X n).2)^2)

/-- Integrated squared error of the decoder. -/
def singleRisk (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) (Y : V → Obs)
    (z : B → V → Ω → ℝ) : ℝ :=
  I u k (fun X n => W X n * ∑ v,
    rowMass (w (s X n).1 v) * (Y v X n - z (s X n).1 v (s X n).2)^2)

variable {W : Obs} {Y : V → Obs} {w : B → V → D → ℝ}

omit [Fintype B] [Fintype Ω] in
theorem labelMass_nonneg (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (s : ℕ → ℕ → B × Ω) (b : B) (i : Ω) : 0 ≤ labelMass u k W s b i :=
  I_nonneg u k (bdd_onLabel hW s (b,i)) (onLabel_nonneg hW₀ s (b,i))

theorem residualRisk_nonneg (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (s : ℕ → ℕ → B × Ω) (hw : ∀ b v d, 0 ≤ w b v d)
    (hY : ∀ v, Bdd (Y v)) : 0 ≤ residualRisk u k W s w Y :=
  sum_nonneg fun b _ => sum_nonneg fun v _ => sum_nonneg fun i _ =>
    mul_nonneg (rowMass_nonneg (hw b v))
      (I_nonneg u k ((bdd_onLabel hW s (b,i)).mul
        ((hY v).sub (bdd_const (targetMean u k W s Y b v i))).sq)
        (fun X n => mul_nonneg (onLabel_nonneg hW₀ s (b,i) X n) (sq_nonneg _)))

private theorem at_label {Y : Obs} (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (hY : Bdd Y) (w a : D → ℝ) :
    I u k (fun X n => W X n * ∑ d, w d * (Y X n - a d)^2) =
        I u k W * (∑ d, w d * (wmean u k W Y - a d)^2) +
        rowMass w * I u k (fun X n => W X n * (Y X n - wmean u k W Y)^2) := by
  let f (d : D) (X n : ℕ) := W X n * (Y X n - a d)^2
  have hf (d : D) : Bdd (f d) := hW.mul (hY.sub (bdd_const _)).sq
  calc
    _ = I u k (fun X n => ∑ d, w d * f d X n) := by
      refine I_congr u k fun X n _ _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun d _ => mul_left_comm _ _ _
    _ = _ := by
      rw [I_sum u k univ (fun d X n => w d * f d X n) (fun d _ => (bdd_const _).mul (hf d)),
        mul_sum, rowMass, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      rw [I_const_mul u k (w d) (hf d)]
      unfold f
      rw [weighted_shift_mean u k hW hW₀ hY]
      ring

theorem risk_eq_rowMse_add (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (s : ℕ → ℕ → B × Ω) (hY : ∀ v, Bdd (Y v))
    (w : B → V → D → ℝ) (a : B → V → D → Ω → ℝ) :
    risk u k W s w Y a =
      rowMse (labelMass u k W s) w (targetMean u k W s Y) a + residualRisk u k W s w Y := by
  let f (j : B × Ω) (v : V) (X n : ℕ) :=
    ∑ d, w j.1 v d * (Y v X n - a j.1 v d j.2)^2
  have hf (j : B × Ω) (v : V) : Bdd (f j v) :=
    bdd_sum univ (fun d X n => w j.1 v d * (Y v X n - a j.1 v d j.2)^2)
      fun d _ => (bdd_const _).mul ((hY v).sub (bdd_const _)).sq
  have hf' (j : B × Ω) : Bdd (fun X n => ∑ v, f j v X n) :=
    bdd_sum univ (f j) fun v _ => hf j v
  unfold risk
  rw [I_lookup u k hW s (fun j X n => ∑ v, f j v X n) hf', Fintype.sum_prod_type]
  unfold rowMse residualRisk
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  simp only [← sum_add_distrib]
  rw [sum_comm (f := fun v i =>
    labelMass u k W s b i * (∑ d, w b v d * (targetMean u k W s Y b v i - a b v d i)^2) +
      rowMass (w b v) * I u k (fun X n =>
        onLabel W s (b,i) X n * (Y v X n - targetMean u k W s Y b v i)^2))]
  refine sum_congr rfl fun i _ => ?_
  have hWi := bdd_onLabel hW s (b,i)
  calc
    _ = I u k (fun X n => ∑ v, onLabel W s (b,i) X n * f (b,i) v X n) :=
      I_congr u k fun _ _ _ _ => mul_sum _ _ _
    _ = _ := by
      rw [I_sum u k univ (fun v X n => onLabel W s (b,i) X n * f (b,i) v X n)
        (fun v _ => hWi.mul (hf (b,i) v))]
      exact sum_congr rfl fun v _ => at_label u k hWi (onLabel_nonneg hW₀ s (b,i))
        (hY v) (w b v) (fun d => a b v d i)

end Labels
end ArrayChowla.Entropy.Ordinary
end
end

-- Chowla.Entropy.Cut
/-! # Row entropy contraction directly on an ordinary cutoff law -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
namespace ArrayChowla.Entropy.Ordinary

variable {B Ω D V : Type*} [Fintype B] [Fintype Ω] [Fintype D] [Fintype V]
  [DecidableEq B] [DecidableEq Ω]
  (u : Cut) (k : ℕ) {W : Obs} {Y : V → Obs} {w : B → V → D → ℝ}

theorem singleRisk_eq_mse_add (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (s : ℕ → ℕ → B × Ω) (hY : ∀ v, Bdd (Y v)) (w : B → V → D → ℝ)
    (z : B → V → Ω → ℝ) :
    singleRisk u k W s w Y z =
      mse (labelMass u k W s) w (targetMean u k W s Y) z + residualRisk u k W s w Y := by
  simpa only [singleRisk, risk, rowMse, mse, rowMass, ← sum_mul, mul_assoc] using
    (risk_eq_rowMse_add u k hW hW₀ s hY w (fun b v _ i => z b v i))

theorem sum_labelMass_mul (hW : Bdd W) (s : ℕ → ℕ → B × Ω) (f : B → ℝ) :
    (∑ b, (∑ i, labelMass u k W s b i) * f b) =
      I u k (fun X n => W X n * f (s X n).1) := by
  rw [I_lookup u k hW s (fun j _ _ => f j.1) (fun _ => bdd_const _),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun i _ => (I_mul_const u k (bdd_onLabel hW s (b,i)) (f b)).symm

theorem totalWeight_eq_I (hW : Bdd W) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) :
    totalWeight (labelMass u k W s) w =
      I u k (fun X n => W X n * ∑ v, rowMass (w (s X n).1 v)) := by
  rw [← sum_labelMass_mul u k hW s (fun b => ∑ v, rowMass (w b v))]
  unfold totalWeight
  exact sum_congr rfl fun b _ => by rw [← sum_mul, mul_comm]

theorem charge_eq_I (hW : Bdd W) (s : ℕ → ℕ → B × Ω) (μ : B → D → ℝ) (c : D → ℝ)
    (θ : ℝ) :
    charge (labelMass u k W s) μ c θ =
      I u k (fun X n => W X n * ∑ d, μ (s X n).1 d * c d) / θ :=
  congrArg (· / θ) (sum_labelMass_mul u k hW s fun b => ∑ d, μ b d * c d)

theorem transfer_risk_bound (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (s : ℕ → ℕ → B × Ω) (hY : ∀ v, Bdd (Y v))
    (hw : ∀ b v d, 0 ≤ w b v d) {a : B → V → D → Ω → ℝ}
    {z : B → V → Ω → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ y, √(mse (labelMass u k W s) w y z) ≤ √(rowMse (labelMass u k W s) w y a) + δ) :
    √(singleRisk u k W s w Y z) ≤ √(risk u k W s w Y a) + δ := by
  rw [singleRisk_eq_mse_add u k hW hW₀ s hY, risk_eq_rowMse_add u k hW hW₀ s hY]
  exact transfer_residual_bound (labelMass_nonneg u k hW hW₀ s) hw
    (residualRisk_nonneg u k hW hW₀ s hw hY) hδ h _

variable [DecidableEq D] {M : B → D → Type*} [∀ b d, Fintype (M b d)]
  [∀ b d, DecidableEq (M b d)]

/-- Weighted Lemma 10 in the ordinary law. The sole sample data passed to
the decoder are the public label and one retained tuple. All dependence on
the cutoff and sample in the dictionary is through those finite data. -/
theorem cut_contraction_with_overlap_bound
    (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) (μ : B → D → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (c : D → ℝ) (θ β : ℝ)
    (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (hw : ∀ b v d, 0 ≤ w b v d)
    (hmass : I u k (fun X n => W X n * ∑ v, rowMass (w (s X n).1 v)) ≤ 1)
    (hb : 0 ≤ β) (hβ : ∀ b v d, post (w b v) d ≤ β)
    (hμ : ∀ b d, 0 ≤ μ b d)
    (hover : ∀ b d e, d ≠ e → (∑ v, w b v d * post (w b v) e) ≤ μ b d)
    (hc : ∀ d, 0 ≤ c d) (hθ : 0 < θ)
    (hcard : ∀ b d, (Fintype.card (M b d) : ℝ) ≤ Real.exp (c d))
    (hf : ∀ b v d x, |f b v d x| ≤ 1) :
    ∃ S : Finset D, (∑ d ∈ S, c d) ≤ θ * ∑ d, c d ∧
      (∀ b r v, |decodeRows (labelMass u k W s) w A f S b r v| ≤ 1) ∧
      ((dictionary (labelMass u k W s) w A f S).card : ℝ) ≤
        Fintype.card B * Real.exp (θ * ∑ d, c d) ∧
      ∀ Y : V → Obs, (∀ v, Bdd (Y v)) →
        √(singleRisk u k W s w Y (decoded (labelMass u k W s) w A f S)) ≤
          √(risk u k W s w Y (readRows A f)) + 2*√β +
            √(√(8 * (I u k (fun X n => W X n * ∑ d, μ (s X n).1 d * c d) / θ))) := by
  have hm : totalWeight (labelMass u k W s) w ≤ 1 :=
    (totalWeight_eq_I u k hW s w).le.trans hmass
  have hc' (b : B) (d : D) : Real.log (Fintype.card (M b d)) ≤ c d := by
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card (M b d))).eq_or_lt with h | h
    · rw [← h, Real.log_zero]
      exact hc d
    · exact (Real.log_le_iff_le_exp h).mpr (hcard b d)
  obtain ⟨S, hs, hbound, hfin⟩ :=
    contraction_with_overlap_bound (labelMass u k W s) w μ A f c θ β
      (labelMass_nonneg u k hW hW₀ s) hw hm hb hβ hμ hover hc hθ hc' hf
  refine ⟨S, hs, hbound, dictionary_card_le hcard hs, ?_⟩
  intro Y hY
  rw [← charge_eq_I u k hW s μ c θ, add_assoc]
  refine transfer_risk_bound u k hW hW₀ s hY hw (by positivity) (fun y => ?_)
  rw [← add_assoc]
  exact hfin y

end ArrayChowla.Entropy.Ordinary
end
end

-- Chowla.Entropy.Stage
/-! # One step of row compression

At fixed bins the public labels determine the incidence weights.
The input readings are arbitrary functions of the row messages.
The retained subset is fixed simultaneously for all samples and targets.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
namespace ArrayChowla.Entropy.Ordinary

section Numerical

variable {D : Type*} [Fintype D]

/-- Control the information charge by the upper bound on the ratio dH/N.
The previous weight cap cancels the normalization of the message cost. -/
theorem charge_bound_of_window (η step : D → ℝ) {N H B₀ R β ρ θ L : ℝ}
    (hη : ∀ d, 0 ≤ η d) (hnorm : ∑ d, η d = 1)
    (hN : 0 < N) (hB : 0 < B₀)
    (hR : 0 ≤ R) (hb : 0 ≤ β) (hρ : 0 ≤ ρ) (hθ : 0 < θ)
    (hwin : ∀ d, step d * H / N ≤ L) :
    (∑ d, η d * step d / N * B₀ * R * β * (H * ρ / B₀)) / θ ≤ L * β * ρ * R / θ := by
  refine div_le_div_of_nonneg_right ?_ hθ.le
  calc
    _ = ∑ d, η d * (step d * H / N * β * ρ * R) := by
      refine sum_congr rfl fun d _ => ?_
      field_simp
    _ ≤ ∑ d, η d * (L * β * ρ * R) :=
      sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hwin d) hb) hρ) hR) (hη d)
    _ = _ := by rw [← sum_mul, hnorm, one_mul]

end Numerical

variable {B Ω D V : Type*} [Fintype B] [Fintype Ω] [Fintype D] [Fintype V]
  [DecidableEq B] [DecidableEq Ω] [DecidableEq D]
  {M : B → D → Type*} [∀ b d, Fintype (M b d)] [∀ b d, DecidableEq (M b d)]
  (u : Cut) (k : ℕ)

/-- One deterministic subset of the messages gives a bounded dictionary
and the stated root mean square error for every bounded target. -/
def StageOutput (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (C θ β J : ℝ) : Prop :=
  ∃ S : Finset D, (S.card : ℝ) * C ≤ θ * (Fintype.card D * C) ∧
    (∀ word ∈ dictionary (labelMass u k W s) w A f S, ∀ v, |word v| ≤ 1) ∧
    ((dictionary (labelMass u k W s) w A f S).card : ℝ) ≤
      Fintype.card B * Real.exp (θ * (Fintype.card D * C)) ∧
    ∀ Y : V → Obs, (∀ v, Bdd (Y v)) →
      √(singleRisk u k W s w Y (decoded (labelMass u k W s) w A f S)) ≤
        √(risk u k W s w Y (readRows A f)) + 2*√β + √(√(8 * J))

/-- Sparse row intersections turn pointwise weight bounds into an
information estimate. The ambient law may be a subprobability. -/
theorem sparse_contraction
    (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) (κ : D → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (C θ β J : ℝ)
    (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n) (hWnorm : I u k W ≤ 1)
    (hw : ∀ b v d, 0 ≤ w b v d)
    (hmass : I u k (fun X n => W X n * ∑ v, rowMass (w (s X n).1 v)) ≤ 1)
    (hb : 0 ≤ β) (hβ : ∀ b v d, post (w b v) d ≤ β)
    (hκ : ∀ d, 0 ≤ κ d) (hcap : ∀ b v d, w b v d ≤ κ d)
    (hs : SingleIntersections w)
    (hC : 0 ≤ C) (hθ : 0 < θ)
    (hcard : ∀ b d, (Fintype.card (M b d) : ℝ) ≤ Real.exp C)
    (hf : ∀ b v d x, |f b v d x| ≤ 1)
    (hJ : (∑ d, κ d * β * C) / θ ≤ J) :
    StageOutput u k W s w A f C θ β J := by
  obtain ⟨S, hcost, _, hd, herr⟩ :=
    cut_contraction_with_overlap_bound u k W s w (fun _ d => κ d * β) A f (fun _ => C)
      θ β hW hW₀ hw hmass hb hβ (fun _ d => mul_nonneg (hκ d) hb)
      (hs.overlap_le hκ hcap hw hb hβ) (fun _ => hC) hθ hcard hf
  simp only [sum_const, card_univ, nsmul_eq_mul] at hcost hd
  refine ⟨S, hcost, (fun _ h => abs_le_one_of_mem_dictionary
    (labelMass_nonneg u k hW hW₀ s) hw hf h), hd, ?_⟩
  intro Y hY
  refine (herr Y hY).trans (add_le_add le_rfl (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))))
  rw [I_mul_const u k hW]
  refine le_trans (div_le_div_of_nonneg_right ?_ hθ.le) hJ
  exact mul_le_of_le_one_left (sum_nonneg fun d _ => mul_nonneg (mul_nonneg (hκ d) hb) hC) hWnorm

end ArrayChowla.Entropy.Ordinary
end
end

-- Chowla.Entropy.Ascend
/-! # Entropy bound for a fixed tuple of bins

The input assumptions are numerical caps, mass and window bounds, and
the finite alphabets of the preceding stage. Both the posterior estimate
and the bound on intersections are proved for the actual incidences.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Law
namespace ArrayChowla.Entropy.Ordinary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → Type*} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
  {B Ω : Type*} [Fintype B] [DecidableEq B] [Fintype Ω] [DecidableEq Ω]
  {M : B → (∀ i, T i) → Type*} [∀ b d, Fintype (M b d)] [∀ b d, DecidableEq (M b d)]
  {N H : ℕ} (u : Cut) (k : ℕ)

/-- One application of the entropy lemma at fixed bins. Here W belongs
to the cutoff law, while a denotes the old residue weight. -/
theorem prime_stage
    (W : Obs) (s : ℕ → ℕ → B × Ω) (r : ∀ i, T i → ℕ) (z : B → ℕ) (a : B → Fin N → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, Fin N → ∀ d, M b d → ℝ)
    (B₀ L ρ θ : ℝ) (R : ι → ℝ)
    (hp : ∀ i t, (r i t).Prime) (hH : ∀ i t, H ≤ r i t)
    (hinj : ∀ i, Function.Injective (r i))
    (hsep : ∀ i j t u, r i t = r j u → i = j)
    (hN : 0 < N) (hsize : ∀ d, N ≤ step r d * H)
    (hwin : ∀ d, (step r d : ℝ) * H / N ≤ L)
    (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n) (hWnorm : I u k W ≤ 1)
    (hB : 0 < B₀) (ha : ∀ b v, 0 ≤ a b v) (hA : ∀ b v, a b v ≤ B₀)
    (hR : ∀ i t y, extra (r i) y t ≤ R i)
    (hmass : I u k (fun X n => W X n * ∑ v : Fin N,
      (a (s X n).1 v * ∏ i, binWeight (r i) (z (s X n).1 + v)) / N) ≤ 1)
    (hρ : 0 ≤ ρ) (hθ : 0 < θ)
    (hcard : ∀ b d, (Fintype.card (M b d) : ℝ) ≤ Real.exp (H * ρ / B₀))
    (hf : ∀ b v d x, |f b v d x| ≤ 1) :
    StageOutput u k W s (incidence r z a) A f (H * ρ / B₀) θ
      ((2 : ℝ)^Fintype.card ι)⁻¹
      (L * ((2 : ℝ)^Fintype.card ι)⁻¹ * ρ * (∏ i, R i) / θ) := by
  let η (_ : ∀ i, T i) := (Fintype.card (∀ i, T i) : ℝ)⁻¹
  have hη (d) : 0 ≤ η d := by unfold η; positivity
  have hnorm : ∑ d, η d = 1 := by
    simp only [η, sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have hr : 0 ≤ ∏ i, R i := by
    refine prod_nonneg fun i _ => ?_
    obtain ⟨t⟩ := ‹∀ i, Nonempty (T i)› i
    exact (extra_nonneg (hp i) 0 t).trans (hR i t 0)
  refine sparse_contraction u k W s (incidence r z a)
    (fun d => η d * step r d / N * B₀ * ∏ i, R i) A f _ _ _ _ hW hW₀ hWnorm
    (incidence_nonneg r z a hp ha) ?_ (by positivity) (incidence_post r z a hp hsep ha)
    (fun d => mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (hη d)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hB.le) hr)
    (incidence_cap r z a hp ha hA hR) (incidence_sparse r z a hp hsep hH hinj hsize)
    (by positivity) hθ hcard hf ?_
  · simpa only [incidence_mass r z a hp hsep] using hmass
  · exact charge_bound_of_window η (fun d => step r d) hη hnorm
      (by exact_mod_cast hN) hB hr (by positivity) hρ hθ hwin

end ArrayChowla.Entropy.Ordinary
end
end

-- Chowla.Erase.Ordinary
/-! # Ordinary means of maximal prime discrepancies

Use exact periodicity of the maximum, even when the chosen dictionary entry
is allowed to change with the starting position. The complete period is held
fixed as the ordinary cutoff goes to infinity.
-/

noncomputable section
noncomputable section
open Finset Filter
open scoped Topology
namespace ArrayChowla.Erase

variable {Q : ℕ} {f : ℕ → ℝ}

/-- One complete period, beginning at zero. -/
def periodMean (Q : ℕ) (f : ℕ → ℝ) : ℝ := (∑ z ∈ range Q, f z) / (Q : ℝ)

lemma period_sum_shift (h : Function.Periodic f Q) :
    ∑ z ∈ range Q, f (z+1) = ∑ z ∈ range Q, f z := by
  have he := sum_range_succ' f Q
  rw [sum_range_succ, show f Q = f 0 by simpa using h 0] at he
  exact (add_right_cancel he).symm

/-- The discrepancy of an initial segment from its expected sum is itself periodic. -/
lemma centered_periodic (hQ : 0 < Q) (h : Function.Periodic f Q) :
    Function.Periodic
      (fun N : ℕ => (∑ z ∈ range N, f (z+1)) - N * periodMean Q f) Q := by
  intro N
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hf : ∀ i, f (Q + i + 1) = f (i + 1) := fun i =>
    (congrArg f (show Q + i + 1 = i + 1 + Q by omega)).trans (h (i+1))
  dsimp only
  rw [Nat.add_comm N Q, sum_range_add, period_sum_shift h, Nat.cast_add, periodMean]
  simp_rw [hf]
  field_simp
  ring

lemma prefix_error (hQ : 0 < Q) (h : Function.Periodic f Q) (hf : ∀ n, 0 ≤ f n)
    {N : ℕ} (hN : 0 < N) :
    |mean N f - periodMean Q f| ≤ (∑ z ∈ range Q, f z) / (N : ℝ) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hq : 0 < (Q : ℝ) := by exact_mod_cast hQ
  let r := N % Q
  have hr : r ≤ Q := (Nat.mod_lt N hQ).le
  have he :
      mean N f - periodMean Q f =
        ((∑ z ∈ range r, f (z+1)) - r * periodMean Q f) / (N : ℝ) := by
    have he' := (centered_periodic hQ h).map_mod_nat N
    unfold mean
    rw [he']
    field_simp
  rw [he, abs_div, abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  have hmean : 0 ≤ periodMean Q f :=
    div_nonneg (sum_nonneg fun _ _ => hf _) hq.le
  have hsum : (∑ z ∈ range r, f (z+1)) ≤ ∑ z ∈ range Q, f z := by
    rw [← period_sum_shift h]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hr) fun _ _ _ => hf _
  have hrm : (r : ℝ) * periodMean Q f ≤ ∑ z ∈ range Q, f z := by
    refine (mul_le_mul_of_nonneg_right (show (r : ℝ) ≤ Q by exact_mod_cast hr) hmean).trans ?_
    rw [periodMean, mul_div_cancel₀ _ hq.ne']
  have h₁ := sum_nonneg (s := range r) (fun i _ => hf (i+1))
  have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hmean
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem tendsto_periodic_mean (hQ : 0 < Q) (h : Function.Periodic f Q) (hf : ∀ n, 0 ≤ f n) :
    Tendsto (fun N => mean N f) atTop (𝓝 (periodMean Q f)) := by
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  have ht := tendsto_const_div_atTop_nhds_zero_nat (∑ z ∈ range Q, f z)
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds he)] with N hN hE
  rw [Real.dist_eq]
  exact (prefix_error hQ h hf hN).trans_lt hE

variable {D : Type*} [Fintype D] [Nonempty D] {P : ℕ} {S : Finset ℕ}

/-- Limiting error over a full period. -/
def cost (P : ℕ) (S : Finset ℕ) (A : D → ℕ → ℕ → ℂ) : ℝ :=
  periodMean (modulus S) (worst P S A)

lemma cost_nonneg (A : D → ℕ → ℕ → ℂ) : 0 ≤ cost P S A :=
  div_nonneg (sum_nonneg fun z _ => worst_nonneg A z) (Nat.cast_nonneg _)

/-- Holding the prime set and dictionary fixed, the maximum averaged over
`n = 1, …, X` converges to its complete-period value. -/
theorem tendsto_worst (hp : ∀ p ∈ S, Nat.Prime p) (A : D → ℕ → ℕ → ℂ) :
    Tendsto (fun X => mean X (worst P S A)) atTop (𝓝 (cost P S A)) :=
  tendsto_periodic_mean (modulus_pos hp) (worst_periodic A) (worst_nonneg A)

/-- A finite cutoff bound for the maximum over all tests. -/
theorem ordinary_bound (hP : 0 < P) (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : S.Nonempty) (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} (hA : Bounded P S A)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) {X : ℕ} (hX : 0 < X) :
    mean X (worst P S A) ≤
      (1 + (modulus S : ℝ) / X) * price S.card (Fintype.card D) t := by
  have hh := (le_abs_self _).trans
    (prefix_error (modulus_pos hp) (worst_periodic (P := P) A) (worst_nonneg A) hX)
  have hq : 0 < (modulus S : ℝ) := by exact_mod_cast modulus_pos hp
  calc
    _ ≤ (1 + (modulus S : ℝ) / X) * periodMean (modulus S) (worst P S A) := by
      rw [add_mul, one_mul, div_mul_eq_mul_div, show (modulus S : ℝ) *
        periodMean (modulus S) (worst P S A) = ∑ z ∈ range (modulus S), worst P S A z by
          rw [periodMean, mul_div_cancel₀ _ hq.ne']]
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (period_bound hP hp hs hb hA ht ht') (by positivity)

/-- A finite cutoff bound for arbitrary, possibly nonperiodic choices. -/
theorem adaptive_ordinary_bound (hP : 0 < P) (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : S.Nonempty) (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} (hA : Bounded P S A) (which : ℕ → D)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) {X : ℕ} (hX : 0 < X) :
    mean X (fun n => ‖discrepancy P S (A (which n)) n‖) ≤
      (1 + (modulus S : ℝ) / X) * price S.card (Fintype.card D) t := by
  apply le_trans _ (ordinary_bound hP hp hs hb hA ht ht' hX)
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => norm_discrepancy_le A (which (i+1)) (i+1)) (Nat.cast_nonneg _)

end ArrayChowla.Erase
end
end
