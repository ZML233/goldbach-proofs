import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A006Entropy
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A009Transport
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A017Entropy
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A024Levels

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Raising.Inputs
/-! # Wave inputs for a single raising step

The wave set can be given on all integer arguments. Restricting to the
naturals supplies the class used by `Levels.Waves`. The two quantitative
inputs are a finite net for individual waves and approximation of averages
of prime progressions by words of the same cost.
-/

noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace ArrayChowla.Raise

open Levels Entropy.Row

/-- An integer-indexed family, allowing interval restrictions and positive
affine reparametrization, including translations of either sign. -/
structure IntegerWaves where
  atoms : Set (ℤ → ℂ)
  zero : (0 : ℤ → ℂ) ∈ atoms
  rotate {a : ℤ → ℂ} (z : ℂ) : ‖z‖ = 1 → a ∈ atoms → z • a ∈ atoms
  neg {a : ℤ → ℂ} : a ∈ atoms → -a ∈ atoms
  restrict {a : ℤ → ℂ} (l u : ℤ) : a ∈ atoms →
    (fun n => if l < n ∧ n ≤ u then a n else 0) ∈ atoms
  affine {a : ℤ → ℂ} (u : ℤ) (p : ℕ) : 0 < p → a ∈ atoms →
    (fun n => a (u + p * n)) ∈ atoms
  bound {a : ℤ → ℂ} : a ∈ atoms → ∀ n, ‖a n‖ ≤ 1

/-- Restrict the integer-indexed family to the coordinate set of the walk. -/
def IntegerWaves.toWaves (W : IntegerWaves) : Waves where
  atoms := {a | ∃ b ∈ W.atoms, a = fun n : ℕ => b n}
  zero := ⟨0, W.zero, rfl⟩
  rotate := by
    rintro a z hz ⟨b,hb,rfl⟩
    exact ⟨z • b, W.rotate z hz hb, rfl⟩
  neg := by
    rintro a ⟨b,hb,rfl⟩
    exact ⟨-b, W.neg hb, rfl⟩
  restrict := by
    rintro a l u ⟨b,hb,rfl⟩
    refine ⟨_, W.restrict l u hb, ?_⟩
    funext n
    simp [cut]
  dilate_mem := by
    rintro a p hp ⟨b,hb,rfl⟩
    refine ⟨_, W.affine 0 p hp hb, ?_⟩
    funext n
    simp [dilate]
  bound := by
    rintro a ⟨b,hb,rfl⟩ n
    exact W.bound hb _

/-- Read a word starting from a specified absolute coordinate. -/
def read (u : ℕ) (a : Word) : Word := fun n => a (u + n)

/-- Place the zero-indexed local word on the aligned interval `(u,u+h]`. -/
def plant (u h : ℕ) (a : Word) : Word :=
  fun n => if u < n ∧ n ≤ u + h then a (n-u-1) else 0

/-- The two coordinate changes used when moving to and from local blocks. -/
structure Relative (W : Waves) : Prop where
  read_mem {a : Word} (u : ℕ) : a ∈ W.atoms → read u a ∈ W.atoms
  plant_mem {a : Word} (u h : ℕ) : a ∈ W.atoms → plant u h a ∈ W.atoms

lemma IntegerWaves.relative (W : IntegerWaves) : Relative W.toWaves where
  read_mem := by
    rintro a u ⟨b,hb,rfl⟩
    refine ⟨_, W.affine u 1 (by decide) hb, ?_⟩
    funext n
    simp [read]
  plant_mem := by
    rintro a u h ⟨b,hb,rfl⟩
    refine ⟨_, W.restrict u (u+h) (W.affine (-(u:ℤ)-1) 1 (by decide) hb), ?_⟩
    funext n
    simp only [plant, Nat.cast_one, one_mul]
    split
    · rename_i hi
      rw [ite_eq_left (by omega : (u:ℤ) < n ∧ (n:ℤ) ≤ (u:ℤ) + h)]
      congr 1
      omega
    · rw [ite_eq_right (by omega : ¬ ((u:ℤ) < n ∧ (n:ℤ) ≤ (u:ℤ) + h))]

/-- A common dictionary for individual waves on a zero-based `h`-block. -/
def AtomNet (W : Waves) (h : ℕ) (η L : ℝ) : Prop :=
  ∃ D : Finset Word, D.Nonempty ∧ Real.log D.card ≤ L ∧
    (∀ d ∈ D, d ∈ W.atoms) ∧
    ∀ a ∈ W.atoms, ∃ d ∈ D, ∀ t < h, ‖d t - a t‖ ≤ η

/-- Common dictionary for the whole hull at a given cost. This will be
deduced from the net of individual waves. -/
def HullNet (W : Waves) (h : ℕ) (K η L : ℝ) : Prop :=
  ∃ D : Finset Word, D.Nonempty ∧ Real.log D.card ≤ L ∧
    (∀ d ∈ D, W.Scaled K d) ∧
    ∀ a : Word, W.Scaled K a → ∃ d ∈ D, ∀ t < h, ‖d t - a t‖ ≤ η

/-- The restriction to each residue progression has cost at most `K`,
independently of all other progressions. -/
def LocalRows (W : Waves) (P : Finset ℕ) (N : ℕ) (K : ℝ)
    (v : ∀ _p : P, Fin N → ℂ) : Prop :=
  ∀ (p : P) (b : Fin p.val), ∃ a : Word, W.Scaled K a ∧
    ∀ n : Fin N, n.val % p.val = b.val → v p n = a (n.val / p.val)

/-- The weighted prime-row approximation input of Part D, with normalized
L² error at most `K * η` after scaling. -/
def Approximation (W : Waves) (P : Finset ℕ) (N : ℕ) (η : ℝ) : Prop :=
  ∀ {K : ℝ}, 0 < K → ∀ (v : ∀ _p : P, Fin N → ℂ), LocalRows W P N K v →
    ∃ c : Word, W.Scaled K c ∧
      energy (fun n : Fin N => c n.val - cav (fun p : P => Band.weight P p.val)
        (fun p => v p n)) ≤ (K * η)^2

end ArrayChowla.Raise
end
end

-- Chowla.Raising.Hull
/-! # Shifting and averaging scaled wave words -/

noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace ArrayChowla.Raise

open Levels Entropy.Row

variable {W : Waves} {K : ℝ} {a : Word}

lemma Relative.read_scaled (h : Relative W) (u : ℕ) (ha : W.Scaled K a) :
    W.Scaled K (read u a) := by
  obtain ⟨x,hx,rfl⟩ := ha
  exact ⟨read u x, Waves.hull_map (read u) (continuous_pi fun n => continuous_apply (u+n))
    (by intros; rfl) (fun _ => h.read_mem u) hx, rfl⟩

lemma Relative.plant_scaled (h : Relative W) (u n : ℕ) (ha : W.Scaled K a) :
    W.Scaled K (plant u n a) := by
  obtain ⟨x,hx,rfl⟩ := ha
  have hc : Continuous (plant u n) := by
    refine continuous_pi fun j => ?_
    by_cases hj : u < j ∧ j ≤ u + n
    · simpa only [plant, ite_eq_left hj] using
        (continuous_apply (j-u-1) : Continuous fun v : Word => v (j-u-1))
    · simp only [plant, ite_eq_right hj]
      exact continuous_const
  have hl : ∀ (s t : ℝ) (a b : Word),
      plant u n (s • a + t • b) = s • plant u n a + t • plant u n b := by
    intro s t a b
    funext j
    by_cases hj : u < j ∧ j ≤ u+n <;> simp [plant, hj]
  refine ⟨plant u n x, Waves.hull_map _ hc hl (fun _ => h.plant_mem u n) hx, ?_⟩
  funext j
  by_cases hj : u < j ∧ j ≤ u+n <;> simp [plant, hj]

lemma scaled_sum {I : Type*} (s : Finset I) {k : I → ℝ} {f : I → Word}
    (hk : ∀ i ∈ s, 0 ≤ k i) (hf : ∀ i ∈ s, W.Scaled (k i) (f i)) :
    W.Scaled (∑ i ∈ s, k i) (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using Waves.Scaled.zero W 0
  | @insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj]
    have hk' : ∀ i ∈ s, 0 ≤ k i := fun i hi => hk i (mem_insert_of_mem hi)
    exact (hf j (mem_insert_self ..)).add
      (ih hk' (fun i hi => hf i (mem_insert_of_mem hi))) (hk j (mem_insert_self ..))
      (sum_nonneg hk')

lemma scaled_average {I : Type*} [Fintype I] {w : I → ℝ} {f : I → Word}
    (hK : 0 ≤ K) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i ≤ 1)
    (hf : ∀ i, W.Scaled K (f i)) :
    W.Scaled K (fun n => cav w (fun i => f i n)) := by
  have hs : W.Scaled (∑ i, w i * K) (∑ i, w i • f i) :=
    scaled_sum univ (fun i _ => mul_nonneg (hw i) hK) (fun i _ => (hf i).scale (w i))
  rw [← sum_mul] at hs
  have he : (fun n => cav w (fun i => f i n)) = ∑ i, w i • f i := by
    funext n
    simp only [cav, Finset.sum_apply, Pi.smul_apply, Complex.real_smul]
  rw [he]
  exact hs.mono (mul_nonneg (sum_nonneg fun i _ => hw i) hK)
    (mul_le_of_le_one_left hK hw1)

/-- Every interval of length `h` beginning at a positive coordinate can be
read from at most two aligned lower blocks. -/
lemma Relative.segment (h : Relative W) {m l : ℕ} (hm : 0 < m) (hl : 0 < l)
    (ha : W.Aligned l K a) :
    ∃ v : Word, W.Scaled (2*K) v ∧ ∀ t < l, v t = -a (m+t) := by
  let j := (m-1) / l
  have h₁ : j*l ≤ m-1 := Nat.div_mul_le_self _ _
  have h₂ : m-1 < j*l+l := Nat.lt_div_mul_add hl
  let b := cut (j*l) ((j+2)*l) a
  have hb : W.Scaled (2*K) b := by simpa only [Nat.cast_ofNat] using ha.cover j 2
  refine ⟨read m (-b), h.read_scaled _ hb.neg, ?_⟩
  intro t ht
  have hij : j*l < m+t ∧ m+t ≤ (j+2)*l := by rw [add_mul]; omega
  simp [read, b, cut, hij]

end ArrayChowla.Raise
end
end

-- Chowla.Raising.Empirical
/-! # Finite approximation of a convex hull by empirical averages

We use a deterministic choice of successive atoms. At each step a weighted
linear functional on the closed hull can be minimized up to the net mesh
by a single member of the net. Summing exponentials of the signed real
and imaginary coordinate discrepancies gives the uniform error bound.
-/

noncomputable section
noncomputable section
open Finset
open Real (exp log)
open scoped Classical

namespace ArrayChowla.Raise.Empirical

open Levels

abbrev Axis (h : ℕ) := Fin h × Bool × Bool

variable {h : ℕ} {W : Waves} {a : Word} {D : Finset Word} {η t : ℝ}

/-- Both signs of both real coordinates at every point of a block. -/
def axis (j : Axis h) : Word →L[ℝ] ℝ :=
  let π : Word →L[ℝ] ℂ := ContinuousLinearMap.proj j.1.val
  let g := if j.2.1 then Complex.reCLM.comp π else Complex.imCLM.comp π
  if j.2.2 then g else -g

lemma axis_bound (j : Axis h) (v : Word) : |axis j v| ≤ ‖v j.1.val‖ := by
  rcases j with ⟨i,b,c⟩
  cases b <;> cases c <;> simp [axis, Complex.abs_re_le_norm, Complex.abs_im_le_norm]

lemma norm_le_of_axes {v : Word} {M : ℝ} (hb : ∀ j : Axis h, axis j v ≤ M) (i : Fin h) :
    ‖v i.val‖ ≤ 2 * M := by
  have hr : |(v i.val).re| ≤ M :=
    abs_le.mpr ⟨neg_le.mp (hb (i,true,false)), hb (i,true,true)⟩
  have hi : |(v i.val).im| ≤ M :=
    abs_le.mpr ⟨neg_le.mp (hb (i,false,false)), hb (i,false,true)⟩
  exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add hr hi).trans_eq (two_mul M).symm)

/-- Approximate minimization of a linear functional over the closed hull. -/
lemma choose_atom (hD : D.Nonempty)
    (hnet : ∀ v ∈ W.atoms, ∃ d ∈ D, ∀ i < h, ‖d i - v i‖ ≤ η)
    (ha : a ∈ W.hull) (w : Axis h → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∃ d ∈ D, (∑ j, w j * axis j (d-a)) ≤ η * ∑ j, w j := by
  let L : Word → ℝ := fun v => ∑ j, w j * axis j v
  obtain ⟨d,hd,hmin⟩ := exists_min_image D L hD
  have hsub : W.atoms ⊆ {v | L d - η * ∑ j, w j ≤ L v} := by
    intro v hv
    obtain ⟨u,hu,hh⟩ := hnet v hv
    have h : L u - L v ≤ η * ∑ j, w j := by
      unfold L
      rw [← sum_sub_distrib, mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← mul_sub, ← map_sub, mul_comm η]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        ((axis_bound j _).trans (hh _ j.1.isLt))) (hw j)
    exact sub_le_iff_le_add.mpr ((hmin u hu).trans (by linarith))
  have hc : Continuous L :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (axis j).continuous
  have hv : Convex ℝ {v | L d - η * ∑ j, w j ≤ L v} := by
    intro x hx y hy b c hb hc hbc
    change L d - _ ≤ L x at hx
    change L d - _ ≤ L y at hy
    change L d - _ ≤ L (b • x + c • y)
    have he : L (b • x + c • y) = b * L x + c * L y := by
      simp only [L, map_add, map_smul, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
      congr 1 <;> exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [he]
    have h₁ := add_le_add (mul_le_mul_of_nonneg_left hx hb) (mul_le_mul_of_nonneg_left hy hc)
    rwa [← add_mul, hbc, one_mul] at h₁
  have hl : L d - η * ∑ j, w j ≤ L a :=
    closedConvexHull_min hsub hv (isClosed_le continuous_const hc) ha
  refine ⟨d, hd, ?_⟩
  simp only [map_sub, mul_sub, sum_sub_distrib]
  exact sub_le_comm.mp hl

/-- Sum of the exponentials of all signed errors. -/
def potential (h : ℕ) (t : ℝ) (v : Word) : ℝ := ∑ j : Axis h, exp (t * axis j v)

lemma step (hD : D.Nonempty) (hmem : ∀ d ∈ D, d ∈ W.atoms)
    (hnet : ∀ v ∈ W.atoms, ∃ d ∈ D, ∀ i < h, ‖d i - v i‖ ≤ η)
    (ha : a ∈ W.hull) (ht : 0 ≤ t) (ht' : t ≤ 1/3) (v : Word) :
    ∃ d ∈ D, potential h t (v + (d-a)) ≤ potential h t v * exp (t*η + 9*t^2) := by
  let w := fun j : Axis h => exp (t * axis j v)
  have hw (j : Axis h) : 0 ≤ w j := (Real.exp_pos _).le
  obtain ⟨d,hd,hlin⟩ := choose_atom hD hnet ha w hw
  have hab (j : Axis h) : |axis j (d-a)| ≤ 3 := by
    refine (axis_bound j _).trans ?_
    rw [Pi.sub_apply]
    refine (norm_sub_le _ _).trans ?_
    linarith [W.bound (hmem d hd) j.1.val, Waves.hull_bound ha j.1.val]
  refine ⟨d, hd, ?_⟩
  calc
    _ ≤ ∑ j, w j * (1 + t * axis j (d-a) + 9*t^2) := by
      refine sum_le_sum fun j _ => ?_
      rw [map_add, mul_add, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Erase.exp_le_quadratic
        (by rwa [abs_of_nonneg ht] : |t| ≤ 1/3) (hab j)) (hw j)
    _ = (∑ j, w j) * (1 + 9*t^2) + t * ∑ j, w j * axis j (d-a) := by
      rw [sum_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    _ ≤ (∑ j, w j) * ((t*η + 9*t^2) + 1) := by
      linarith [mul_le_mul_of_nonneg_left hlin ht]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sum_nonneg fun j _ => hw j)

lemma empirical (hD : D.Nonempty) (hmem : ∀ d ∈ D, d ∈ W.atoms)
    (hnet : ∀ v ∈ W.atoms, ∃ d ∈ D, ∀ i < h, ‖d i - v i‖ ≤ η)
    (ha : a ∈ W.hull) (ht : 0 ≤ t) (ht' : t ≤ 1/3) (n : ℕ) :
    ∃ f : Fin n → D, potential h t (∑ i, ((f i).val - a)) ≤
      (4 * (h : ℝ)) * exp (n * (t*η + 9*t^2)) := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp [potential, Axis]
    linarith
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨d,hd,hstep⟩ := step hD hmem hnet ha ht ht' (∑ i, ((f i).val - a))
    refine ⟨Fin.cons (α := fun _ => D) ⟨d,hd⟩ f, ?_⟩
    rw [Fin.sum_univ_succ, add_comm]
    refine hstep.trans ((mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le).trans_eq ?_)
    rw [mul_assoc, ← Real.exp_add, Nat.cast_succ, add_mul, one_mul]

end ArrayChowla.Raise.Empirical
end
end

-- Chowla.Raising.Net
/-! # Uniform approximation of a block by a finite dictionary of scaled words -/

noncomputable section
noncomputable section
open Finset
open Real (exp log)
open scoped Classical

namespace ArrayChowla.Raise

open Levels Empirical

/-- The mesh obtained by averaging `n` waves approximated with tolerance `η`.
The parameter `t` is the exponential moment parameter. -/
def netError (h n : ℕ) (K η t : ℝ) : ℝ :=
  2 * K * (η + 9 * t + log (4 * h) / (n * t))

variable {h n : ℕ} {W : Waves} {K η t L : ℝ}

namespace Empirical

variable {D : Finset Word} {a : Word}

def sample (K : ℝ) (f : Fin n → D) : Word :=
  (K / n) • ∑ i, (f i).val

lemma sample_scaled (hn : 0 < n) (hmem : ∀ d ∈ D, d ∈ W.atoms) (K : ℝ) (f : Fin n → D) :
    W.Scaled K (sample K f) := by
  have hs := scaled_sum (W := W) (k := fun _ => (1:ℝ)) (f := fun i => (f i).val)
    univ (fun _ _ => zero_le_one) (fun i _ => Waves.Scaled.atom (hmem _ (f i).property))
  have ht := hs.scale (K / n)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    div_mul_cancel₀ _ hn', sample] using ht

lemma sample_sub (hn : 0 < n) (K : ℝ) (f : Fin n → D) (a : Word) :
    sample K f - K • a = (K / n : ℝ) • ∑ i, ((f i).val - a) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_sub, smul_smul, div_mul_cancel₀ _ hn']
  rfl

lemma sample_error (hh : 0 < h) (hn : 0 < n) (hK : 0 ≤ K) (ht : 0 < t)
    (f : Fin n → D) (hf : potential h t (∑ i, ((f i).val - a)) ≤
      (4 * (h : ℝ)) * exp (n * (t*η + 9*t^2))) (i : ℕ) (hi : i < h) :
    ‖sample K f i - (K • a) i‖ ≤ netError h n K η t := by
  let v := ∑ i, ((f i).val - a)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh' : (0 : ℝ) < 4 * h := by positivity
  have hb (j : Axis h) :
      axis j v ≤ n * (η + 9 * t + log (4 * h) / (n * t)) := by
    have hj : exp (t * axis j v) ≤ (4 * (h:ℝ)) * exp (n * (t*η + 9*t^2)) :=
      (single_le_sum (f := fun k : Axis h => exp (t * axis k v))
        (fun _ _ => (Real.exp_pos _).le) (mem_univ j)).trans hf
    have hz := Real.log_le_log (Real.exp_pos _) hj
    rw [Real.log_exp, Real.log_mul hh'.ne' (Real.exp_pos _).ne', Real.log_exp] at hz
    apply le_of_mul_le_mul_left _ ht
    refine hz.trans_eq ?_
    field_simp
    ring
  have hi' := norm_le_of_axes hb (⟨i,hi⟩ : Fin h)
  change ‖(sample K f - K • a) i‖ ≤ _
  rw [sample_sub hn, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hi' (div_nonneg hK hn'.le)).trans_eq ?_
  unfold netError
  calc
    _ = (K / n * n) * (2 * (η + 9 * t + log (4 * h) / (n * t))) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hn'.ne']; ring

end Empirical

/-- The logarithmic dictionary size grows by just the sample count. -/
theorem AtomNet.hull (hnet : AtomNet W h η L) (hh : 0 < h) (hn : 0 < n) (hK : 0 ≤ K)
    (ht : 0 < t) (ht' : t ≤ 1/3) :
    HullNet W h K (netError h n K η t) (n * L) := by
  obtain ⟨D,hD,hcard,hmem,hclose⟩ := hnet
  let : Nonempty D := hD.coe_sort
  let T := (univ : Finset (Fin n → D)).image (sample K)
  have hT : T.Nonempty := univ_nonempty.image _
  refine ⟨T, hT, ?_, ?_, ?_⟩
  · have hc : T.card ≤ D.card ^ n := by
      simpa [Fintype.card_fun] using
        (card_image_le (s := (univ : Finset (Fin n → D))) (f := sample K))
    have ht : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr hT
    have hl : log T.card ≤ log ((D.card : ℝ) ^ n) :=
      Real.log_le_log ht (by exact_mod_cast hc)
    rw [Real.log_pow] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left hcard (by positivity))
  · intro d hd
    obtain ⟨f,_,rfl⟩ := mem_image.mp hd
    exact sample_scaled hn hmem K f
  · rintro _ ⟨a,ha,rfl⟩
    obtain ⟨f,hf⟩ := empirical hD hmem hclose ha ht.le ht' n
    exact ⟨_, mem_image_of_mem (sample K) (mem_univ f), sample_error hh hn hK ht f hf⟩

end ArrayChowla.Raise
end
end

-- Chowla.Minimax.Projection
/-! # Projection onto the hull of the original waves

The words themselves are indexed by the naturals. Compactness in the
product topology gives a closest word on any finite initial interval.
We use the normalized real pairing and squared energy from the row model.
-/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate
namespace ArrayChowla.Minimax
open Levels Entropy Entropy.Row

abbrev Block (N : ℕ) := Fin N → ℂ

def front (N : ℕ) (x : Word) : Block N := fun i => x i.val

variable {N : ℕ}

theorem compact_hull (W : Waves) : IsCompact W.hull := by
  have hc : IsCompact {x : Word | ∀ i, x i ∈ Metric.closedBall (0 : ℂ) 1} :=
    isCompact_pi_infinite (s := fun _ : ℕ => Metric.closedBall (0 : ℂ) 1)
      (fun _ => isCompact_closedBall _ _)
  refine hc.of_isClosed_subset isClosed_closedConvexHull ?_
  exact fun _ hx i => by simpa using Waves.hull_bound hx i

theorem pair_re (x y : Block N) :
    (pair x y).re = avg (uniformLaw _) (fun i => (x i * conj (y i)).re) := by
  simp only [pair, cav, avg, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

theorem energy_nonneg (x : Block N) : 0 ≤ energy x :=
  avg_nonneg uniformLaw_nonneg fun _ => sq_nonneg _

theorem energy_bound (hN : 0 < N) {x : Block N} (hx : ∀ i, ‖x i‖ ≤ 1) : energy x ≤ 1 := by
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  exact avg_le uniformLaw_nonneg (sum_uniformLaw _) fun i =>
    (pow_le_pow_left₀ (norm_nonneg _) (hx i) 2).trans_eq (one_pow _)

theorem energy_comm (x y : Block N) : energy (x-y) = energy (y-x) := by
  unfold energy
  exact avg_congr fun _ => by rw [Pi.sub_apply, Pi.sub_apply, norm_sub_rev]

theorem energy_smul (x : Block N) (a : ℝ) : energy (a • x) = a^2 * energy x := by
  simp only [energy, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_avg]

private theorem complex_step (x y : ℂ) (s : ℝ) :
    ‖x + s • y‖^2 = ‖x‖^2 + (2*s) * (x * conj y).re + s^2 * ‖y‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.real_smul, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem energy_step (x y : Block N) (s : ℝ) :
    energy (x + s • y) = energy x + (2*s) * (pair x y).re + s^2 * energy y := by
  simp only [energy, pair_re, Pi.add_apply, Pi.smul_apply, complex_step, avg_add, mul_avg]

private theorem variation {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ s : ℝ, 0 < s → s ≤ 1 → 0 ≤ 2*s*a + s^2*b) : 0 ≤ a := by
  by_contra! ha
  let s := min 1 (-a / (b+1))
  have hs : 0 < s := lt_min zero_lt_one (div_pos (neg_pos.mpr ha) (by positivity))
  have he := (le_div_iff₀ (by positivity : 0 < b+1)).mp
    (show s ≤ -a / (b+1) from min_le_right _ _)
  have h' : 0 ≤ s * (2*a + s*b) := by linarith only [h s hs (min_le_left _ _)]
  linarith only [nonneg_of_mul_nonneg_right h' hs, he, hs, ha]

/-- Projection does not increase distance to any comparison in the hull. -/
theorem project (W : Waves) (x : Block N) :
    ∃ y ∈ W.hull, ∀ a ∈ W.hull,
      energy (front N y - front N a) ≤ energy (x - front N a) := by
  let f : Word → ℝ := fun y => energy (front N y - x)
  have hcont : Continuous f := by
    unfold f energy avg
    refine continuous_finsetSum _ fun i _ => ?_
    change Continuous (fun y : Word => uniformLaw (Fin N) i * ‖y i.val - x i‖ ^ 2)
    fun_prop
  obtain ⟨y,hy,hmin⟩ := (compact_hull W).exists_isMinOn ⟨_, W.hull_zero⟩ hcont.continuousOn
  refine ⟨y,hy,?_⟩
  intro a ha
  let v := front N y - x
  let d := front N a - front N y
  have hpair : 0 ≤ (pair v d).re := by
    refine variation (energy_nonneg d) fun s hs hs' => ?_
    have hc : (1-s) • y + s • a ∈ W.hull :=
      convex_closedConvexHull hy ha (sub_nonneg.mpr hs') hs.le (by ring)
    have he : f ((1-s) • y + s • a) = energy (v + s • d) := by
      unfold f
      apply congrArg energy
      funext i
      simp only [v, d, front, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    have hh : f y ≤ f ((1-s) • y + s • a) := hmin hc
    rw [he, energy_step] at hh
    change energy v ≤ _ at hh
    linarith only [hh]
  have he : front N a - x = v + (1 : ℝ) • d := by
    rw [one_smul, add_comm]
    exact (sub_add_sub_cancel _ _ _).symm
  rw [energy_comm, energy_comm x, he, energy_step]
  change energy d ≤ _
  linarith only [hpair, energy_nonneg v]

end ArrayChowla.Minimax
end
end

-- Chowla.Minimax.Separation
/-! # Sparse separation by projected updates

Every failed approximation supplies one new witness. After m updates,
comparison with any fixed global word gives a regret bound with initial
cost one. Taking m at least 4/τ² gives a uniform separating margin τ/2.
This produces an actual finite mixture in the original witness class.
-/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate
namespace ArrayChowla.Minimax
open Levels Entropy Entropy.Row

variable {N m : ℕ} {W : Waves} {C : Block N} {T : Set (Block N)} {τ : ℝ}

def blend (f : Fin m → Block N) : Block N :=
  fun n => cav (uniformLaw _) fun i => f i n

theorem blend_bound (hm : 0 < m) {f : Fin m → Block N}
    (hf : ∀ i n, ‖f i n‖ ≤ 1) (n : Fin N) : ‖blend f n‖ ≤ 1 := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  exact norm_cav_le uniformLaw_nonneg (sum_uniformLaw _) fun i => hf i n

theorem blend_pair (f : Fin m → Block N) (x : Block N) :
    (pair x (blend f)).re = (∑ i, (pair x (f i)).re) / m := by
  unfold blend
  rw [pair_cav_right x (uniformLaw _) f]
  simp only [cav, uniformLaw, Fintype.card_fin, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← mul_sum]
  rw [div_eq_inv_mul]

private theorem update (C : Block N) {w : Block N} {c a : Word}
    (hw : energy w ≤ 1) (he : τ ≤ (pair (C-front N c) w).re) {s : ℝ} (hs : 0 < s) :
    energy (front N c + s • w - front N a) +
      2*s*(τ - (pair (C-front N a) w).re) ≤ energy (front N c - front N a) + s^2 := by
  rw [add_sub_right_comm, energy_step]
  have h := mul_le_mul_of_nonneg_left he hs.le
  simp only [pair_sub, Complex.sub_re] at h ⊢
  linarith only [h, mul_le_mul_of_nonneg_left hw (sq_nonneg s)]

private theorem accumulate (hN : 0 < N)
    (hT : ∀ w ∈ T, ∀ n, ‖w n‖ ≤ 1)
    (hsep : ∀ c ∈ W.hull, ∃ w ∈ T, τ ≤ (pair (C-front N c) w).re)
    {s : ℝ} (hs : 0 < s) (m : ℕ) :
    ∃ (f : Fin m → Block N) (c : Word), (∀ i, f i ∈ T) ∧ c ∈ W.hull ∧
      ∀ a ∈ W.hull,
        energy (front N c - front N a) +
          2*s*(m*τ - ∑ i, (pair (C-front N a) (f i)).re) ≤ 1 + m*s^2 := by
  induction m with
  | zero =>
    refine ⟨Fin.elim0, 0, fun i => Fin.elim0 i, W.hull_zero, ?_⟩
    intro a ha
    have h : front N (0 : Word) = 0 := rfl
    rw [energy_comm, h, sub_zero]
    simpa using (energy_bound hN (x := front N a) fun i => Waves.hull_bound ha i.val)
  | succ m ih =>
    obtain ⟨f,c,hf,hc,hreg⟩ := ih
    obtain ⟨w,hw,he⟩ := hsep c hc
    obtain ⟨c',hc',hproj⟩ := project W (front N c + s • w)
    refine ⟨Fin.cons (α := fun _ => Block N) w f, c', ?_, hc', ?_⟩
    · intro i
      exact Fin.cases hw hf i
    intro a ha
    have h := update C (a := a) (energy_bound hN (hT w hw)) he hs
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Nat.cast_succ]
    linarith only [hreg a ha, hproj a ha, h]

/-- A uniform mixture of m original witnesses, repeated witnesses allowed. -/
theorem separate (hN : 0 < N) (hτ : 0 < τ) (hm : 4 ≤ (m:ℝ) * τ^2)
    (hT : ∀ w ∈ T, ∀ n, ‖w n‖ ≤ 1)
    (hsep : ∀ c ∈ W.hull, ∃ w ∈ T, τ ≤ (pair (C-front N c) w).re) :
    ∃ f : Fin m → Block N, (∀ i, f i ∈ T) ∧
      ∀ a ∈ W.hull, τ/2 ≤ (pair (C-front N a) (blend f)).re := by
  have hm' : (0 : ℝ) < m := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hm)
    (sq_nonneg _)
  obtain ⟨f,c,hf,_,hr⟩ := accumulate hN hT hsep (show 0 < τ/2 by positivity) m
  refine ⟨f,hf,?_⟩
  intro a ha
  rw [blend_pair, le_div_iff₀ hm']
  apply le_of_mul_le_mul_left _ hτ
  linarith only [hr a ha, hm, energy_nonneg (front N c - front N a)]

end ArrayChowla.Minimax
end
end

-- Chowla.Minimax.Witness
/-! # A witness for a failed hull approximation

The local rows and the restrictions of any global competitor are in the
same hull. Thus half their difference is again a cost-one mixture. Testing
this mixture against itself uses precisely the threshold η²/4, without
an approximation to the closed hull.
-/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate
namespace ArrayChowla.Minimax
open Levels Entropy Entropy.Row Raise

variable {N : ℕ} {P : Finset ℕ} {W : Waves} {w : P → ℝ}
  {v : ∀ _ : P, Block N} {T : Set (Block N)} {η τ : ℝ}

def mixture (w : P → ℝ) (v : ∀ _ : P, Block N) : Block N :=
  fun n => cav w (fun p => v p n)

/-- The required special case of detection for arbitrary bounded input words. -/
def Witness (W : Waves) (P : Finset ℕ) (N : ℕ) (w : P → ℝ)
    (T : Set (Block N)) (η τ : ℝ) : Prop :=
  ∀ v : ∀ _ : P, Block N, LocalRows W P N 1 v → ∀ B : Block N, (∀ i, ‖B i‖ ≤ 1) →
    η^2 / 4 ≤ ‖pair B (mixture w v)‖ → ∃ f ∈ T, τ ≤ ‖pair B f‖

def rotations (T : Set (Block N)) : Set (Block N) :=
  {g | ∃ f ∈ T, ∃ z : ℂ, ‖z‖ = 1 ∧ g = z • f}

theorem rotations_bound (hT : ∀ f ∈ T, ∀ i, ‖f i‖ ≤ 1) :
    ∀ f ∈ rotations T, ∀ i, ‖f i‖ ≤ 1 := by
  rintro _ ⟨f,hf,z,hz,rfl⟩ i
  rw [Pi.smul_apply, norm_smul, hz, one_mul]
  exact hT f hf i

theorem pair_smul_left (x y : Block N) (r : ℝ) :
    pair (r • x) y = (r : ℂ) * pair x y := by
  simp only [pair, Pi.smul_apply, Complex.real_smul, mul_assoc, mul_cav]

theorem pair_smul_right (x y : Block N) (z : ℂ) :
    pair x (z • y) = pair x y * conj z := by
  unfold pair
  rw [← cav_mul]
  exact cav_congr fun i => by rw [Pi.smul_apply, smul_eq_mul, map_mul]; ring

private theorem rotate {x f : Block N} (hf : f ∈ T) (hτ : 0 < τ)
    (h : τ ≤ ‖pair ((1/2:ℝ) • x) f‖) :
    ∃ g ∈ rotations T, τ ≤ (pair x g).re := by
  rw [pair_smul_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at h
  let z := pair x f
  have hz : 0 < ‖z‖ := by unfold z; linarith
  let c := z / (‖z‖ : ℂ)
  have hc : ‖c‖ = 1 := by
    unfold c
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz, div_self hz.ne']
  refine ⟨c • f, ⟨f,hf,c,hc,rfl⟩, ?_⟩
  rw [pair_smul_right]
  have he : z * conj c = (‖z‖ : ℂ) := by
    unfold c
    rw [map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.mul_conj', sq,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hz.ne')]
  change τ ≤ (z * conj c).re
  rw [he, Complex.ofReal_re]
  change τ ≤ 1/2 * ‖z‖ at h
  linarith

theorem unit_rows (hp : ∀ p ∈ P, 0 < p) (hv : LocalRows W P N 1 v) (p : P) (i : Fin N) :
    ‖v p i‖ ≤ 1 := by
  obtain ⟨a,ha,he⟩ := hv p ⟨i.val % p.val, Nat.mod_lt _ (hp p p.property)⟩
  rw [he i rfl]
  exact ha.bound zero_le_one _

theorem unit_mixture (hp : ∀ p ∈ P, 0 < p) (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1)
    (hv : LocalRows W P N 1 v) (i : Fin N) : ‖mixture w v i‖ ≤ 1 :=
  norm_cav_le hw hw1 fun p => unit_rows hp hv p i

def differences (v : ∀ _ : P, Block N) (a : Word) : ∀ _ : P, Block N :=
  fun p => (1/2:ℝ) • (v p - front N a)

theorem differences_local (hr : Relative W) (hp : ∀ p ∈ P, 0 < p)
    (hv : LocalRows W P N 1 v) {a : Word} (ha : a ∈ W.hull) :
    LocalRows W P N 1 (differences v a) := by
  intro p b
  obtain ⟨c,⟨x,hx,rfl⟩,he⟩ := hv p b
  have hb : read b.val a ∈ W.hull :=
    Waves.hull_map (read b.val) (continuous_pi fun n => continuous_apply (b.val + n))
      (by intros; rfl) (fun _ => hr.read_mem _) ha
  let y := dilate p.val (read b.val a)
  have hy : y ∈ W.hull := Waves.hull_dilate hb (hp p p.property)
  let z := (1/2:ℝ) • x + (1/2:ℝ) • (-y)
  have hz : z ∈ W.hull :=
    convex_closedConvexHull hx (Waves.hull_neg hy) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨z, ⟨z,hz,(one_smul ℝ _).symm⟩, ?_⟩
  intro n hn
  have hny : y (n.val / p.val) = a n.val := by
    unfold y dilate Raise.read
    rw [← hn, Nat.mod_add_div]
  simp only [differences, z, front, Pi.smul_apply, Pi.add_apply, Pi.neg_apply,
    he n hn, one_smul, hny, smul_add, smul_neg, sub_eq_add_neg]

theorem mixture_differences (hw1 : ∑ p, w p = 1) (v : ∀ _ : P, Block N) (a : Word) :
    mixture w (differences v a) = (1/2:ℝ) • (mixture w v - front N a) := by
  funext n
  simp only [mixture, differences, Pi.smul_apply, Pi.sub_apply, Complex.real_smul,
    mul_cav, cav_sub, cav_const hw1]

theorem Witness.residual (h : Witness W P N w T η τ)
    (hr : Relative W) (hp : ∀ p ∈ P, 0 < p) (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1)
    (hτ : 0 < τ) (hv : LocalRows W P N 1 v) {a : Word} (ha : a ∈ W.hull)
    (he : η^2 < energy (front N a - mixture w v)) :
    ∃ g ∈ rotations T, τ ≤ (pair (mixture w v - front N a) g).re := by
  have hu := differences_local hr hp hv ha
  let B := mixture w (differences v a)
  have hB : ∀ i, ‖B i‖ ≤ 1 := unit_mixture hp hw hw1 hu
  have he' : η^2 / 4 ≤ ‖pair B B‖ := by
    rw [pair_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (energy_nonneg _)]
    unfold B
    rw [mixture_differences hw1, energy_smul, energy_comm]
    linarith only [he]
  obtain ⟨f,hf,hf'⟩ := h _ hu B hB he'
  unfold B at hf'
  rw [mixture_differences hw1] at hf'
  exact rotate hf hτ hf'

end ArrayChowla.Minimax
end
end

-- Chowla.Waves.Scheme
/-! # A family of waves on integer arguments -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace ArrayChowla.Wave
open Levels Levels.Harmonic Raise


/-- The uncut orbits are closed under positive integral affine restriction. -/
structure Source where
  tests : Set (ℤ → ℂ)
  zero : (0 : ℤ → ℂ) ∈ tests
  bound {a} : a ∈ tests → ∀ n, ‖a n‖ ≤ 1
  affine {a} (u : ℤ) (p : ℕ) : 0 < p → a ∈ tests →
    (fun n => a (u+p*n)) ∈ tests

namespace Source

variable (A : Source)

/-- Include unit phases and every interval cut. -/
def Piece (a : ℤ → ℂ) : Prop :=
  ∃ w ∈ A.tests, ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ I : Set ℤ, I.OrdConnected ∧
    ∀ n, a n = if n ∈ I then c * w n else 0

theorem mem_piece {A : Source} {a : ℤ → ℂ} (ha : a ∈ A.tests) : A.Piece a :=
  ⟨a, ha, 1, norm_one, Set.univ, Set.ordConnected_univ, fun n => by simp⟩

theorem Piece.phase {A : Source} {a : ℤ → ℂ} (h : A.Piece a)
    {z : ℂ} (hz : ‖z‖ = 1) : A.Piece fun n => z * a n := by
  obtain ⟨w,hw,c,hc,I,hI,h⟩ := h
  refine ⟨w,hw,z*c,by rw [norm_mul,hz,hc,one_mul],I,hI,fun n => ?_⟩
  dsimp only
  rw [h, mul_ite, mul_zero, mul_assoc]

def integer : IntegerWaves where
  atoms := {a | A.Piece a}
  zero := mem_piece A.zero
  rotate := by
    intro a z hz ha
    exact Piece.phase ha hz
  neg := by
    intro a ha
    change A.Piece (fun n => -a n)
    simpa using Piece.phase ha (z := -1) (by simp)
  affine := by
    rintro a u p hp ⟨w,hw,c,hc,I,hI,h⟩
    have hm : Monotone (fun n : ℤ => u + p*n) := by
      intro x y hxy
      exact add_le_add_right (mul_le_mul_of_nonneg_left hxy (Int.natCast_nonneg p)) _
    exact ⟨_, A.affine u p hp hw,c,hc,_,hI.preimage_mono hm,fun n => h _⟩
  restrict := by
    rintro a l u ⟨w,hw,c,hc,I,hI,h⟩
    refine ⟨w,hw,c,hc, Set.Ioc l u ∩ I, Set.ordConnected_Ioc.inter hI,fun n => ?_⟩
    dsimp only
    rw [h, Set.mem_inter_iff, Set.mem_Ioc]
    split_ifs <;> grind
  bound := by
    rintro a ⟨w,hw,c,hc,I,hI,h⟩ n
    rw [h]
    split
    · rw [norm_mul, hc, one_mul]
      exact A.bound hw n
    simp

def system : Waves := A.integer.toWaves

theorem relative : Relative A.system := A.integer.relative

theorem mem_system {a : ℤ → ℂ} (ha : A.Piece a) :
    (fun n : ℕ => a n) ∈ A.system.atoms := ⟨a,ha,rfl⟩

theorem plant {a : ℤ → ℂ} (ha : a ∈ A.tests)
    {c : ℂ} (hc : ‖c‖ = 1) (x H : ℕ) :
    Raise.plant x H (fun i : ℕ => c * a i) ∈ A.system.atoms :=
  A.relative.plant_mem _ _ (A.mem_system ((mem_piece ha).phase hc))

end Source
end ArrayChowla.Wave
end
end

-- Chowla.Minimax.Residues
/-! # Exact disintegration into prime lines

The lengths here are those of the actual lines in the half-open interval.
This avoids an endpoint error when the prime does not divide the length.
-/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate BigOperators
namespace ArrayChowla.Minimax
open Levels Entropy Entropy.Row Raise

variable {N p : ℕ} {P : Finset ℕ}

def pad (x : Block N) : Word := fun n => if hn : n < N then x ⟨n,hn⟩ else 0

@[simp] theorem pad_apply (x : Block N) (i : Fin N) : pad x i.val = x i := by
  simp [pad]

def length (N : ℕ) (b : Fin p) : ℕ := (N + (p-b.val-1)) / p

lemma lt_length {b : Fin p} {i : ℕ} : i < length N b ↔ b.val + p * i < N := by
  have hp : 0 < p := Nat.zero_lt_of_lt b.isLt
  rw [length, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le hp, Nat.succ_mul, mul_comm i]
  omega

lemma length_pos (h : p ≤ N) (b : Fin p) : 0 < length N b := by
  rw [lt_length, mul_zero, add_zero]
  exact b.isLt.trans_le h

def mass (N : ℕ) (b : Fin p) : ℝ := length N b / (N:ℝ)

theorem mass_nonneg (N : ℕ) (b : Fin p) : 0 ≤ mass N b := by
  unfold mass
  positivity

theorem mass_le (hp : p ≤ N) (b : Fin p) : mass N b ≤ 2 / (p:ℝ) := by
  have hp' : 0 < p := Nat.zero_lt_of_lt b.isLt
  have hN : 0 < N := hp'.trans_le hp
  rw [mass, div_le_div_iff₀ (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hp')]
  have h : length N b * p ≤ 2 * N :=
    (Nat.div_mul_le_self _ _).trans (by omega)
  exact_mod_cast h

theorem sum_residues (hp : 0 < p) (N : ℕ) (F : ℕ → ℝ) :
    ∑ n ∈ range N, F n = ∑ b : Fin p, ∑ i ∈ range (length N b), F (b.val+p*i) := by
  let r (u : (_b : Fin p) × ℕ) := u.1.val + p*u.2
  rw [← sum_sigma univ (fun b : Fin p => range (length N b)) (fun u => F (r u))]
  refine sum_nbij' (fun n => ⟨⟨n % p,Nat.mod_lt n hp⟩,n/p⟩) r ?_ ?_ ?_ ?_ ?_
  · intro n hn
    refine mem_sigma.mpr ⟨mem_univ _,mem_range.mpr (lt_length.mpr ?_)⟩
    change n % p + p*(n/p) < N
    rwa [Nat.mod_add_div, ← mem_range]
  · rintro ⟨b,i⟩ h
    exact mem_range.mpr (lt_length.mp (mem_range.mp (mem_sigma.mp h).2))
  · intro n _
    exact Nat.mod_add_div _ _
  · rintro ⟨b,i⟩ _
    have h₁ : (b.val+p*i) % p = b.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
    have h₂ : (b.val+p*i)/p = i := by
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt b.isLt, zero_add]
    exact Sigma.ext (Fin.ext h₁) (heq_of_eq h₂)
  · intro n _
    change F n = F (n % p + p*(n/p))
    rw [Nat.mod_add_div]

theorem sum_mass (hp : 0 < p) (hN : 0 < N) : ∑ b : Fin p, mass N b = 1 := by
  have he := sum_residues hp N (fun _ => (1:ℝ))
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at he
  simp only [mass, ← sum_div, ← he, div_self (show (N : ℝ) ≠ 0 by positivity)]

/-- Real pairing with a global test, in the local probability normalization. -/
def line (b : Fin p) (x : Word) (g : Block N) : ℝ :=
  𝔼 i ∈ range (length N b), (x i * conj (pad g (b.val+p*i))).re

theorem line_le_one (h : p ≤ N) (b : Fin p) {x : Word} {g : Block N}
    (hx : ∀ i, ‖x i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1) : line b x g ≤ 1 := by
  refine expect_le (nonempty_range_iff.mpr (length_pos h b).ne') fun i hi => ?_
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj, pad, dite_eq_left (lt_length.mp (mem_range.mp hi))]
  exact (mul_le_mul (hx i) (hg _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem pair_lines (hp : 0 < p) (v g : Block N) (x : Fin p → Word)
    (hx : ∀ b : Fin p, ∀ i : Fin N, i.val % p = b.val → v i = x b (i.val / p)) :
    (pair v g).re = ∑ b : Fin p, mass N b * line b (x b) g := by
  let F := fun n => (pad v n * conj (pad g n)).re
  have he : (pair v g).re = (∑ n ∈ range N, F n) / N := by
    rw [pair_re, ← Fin.sum_univ_eq_sum_range F N]
    simp only [avg, uniformLaw, Fintype.card_fin, F, pad_apply, inv_mul_eq_div, ← sum_div]
  rw [he, sum_residues hp, sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [mass, line, div_mul_eq_mul_div, ← card_mul_expect, card_range]
  congr 2
  refine expect_congr rfl fun i hi => ?_
  have hi' : b.val + p*i < N := lt_length.mp (mem_range.mp hi)
  have hx' := hx b ⟨_,hi'⟩ (by
    change (b.val+p*i) % p = b.val
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt])
  change v ⟨_,hi'⟩ = x b ((b.val+p*i)/p) at hx'
  rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt b.isLt, zero_add] at hx'
  unfold F
  rw [pad, dite_eq_left hi', hx']

theorem mixture_re (w : P → ℝ) (v : ∀ _ : P, Block N) (g : Block N) :
    (pair (mixture w v) g).re = ∑ p, w p * (pair (v p) g).re := by
  unfold mixture
  rw [pair_cav_left w v g]
  simp only [cav, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

end ArrayChowla.Minimax
end
end

-- Chowla.Waves.Moving
/-! # Averaging over the start of a block -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace ArrayChowla.Wave
open Levels Levels.Harmonic Raise

variable {W : Waves} {H X : ℕ} {a : Word}

private theorem scaled_sum {ι : Type*} (s : Finset ι) (F : ι → Word)
    (h : ∀ i ∈ s, F i ∈ W.atoms) : W.Scaled s.card (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Waves.Scaled.zero W 0)
  | @insert x s hx ih =>
    rw [sum_insert hx, card_insert_of_notMem hx, Nat.cast_succ, add_comm (s.card:ℝ)]
    exact (Waves.Scaled.atom (h x (mem_insert_self ..))).add
      (ih fun i hi => h _ (mem_insert_of_mem hi)) zero_le_one (Nat.cast_nonneg _)

def bunch (S : Finset ℕ) (H : ℕ) (w : ℕ → Word) : Word :=
  ∑ x ∈ S, plant x H (w x)

theorem bunch_apply (S : Finset ℕ) (H : ℕ) (w : ℕ → Word) (n : ℕ) :
    bunch S H w n = ∑ x ∈ S, plant x H (w x) n := by
  simp [bunch, Finset.sum_apply]

/-- At most 2H starts can affect an aligned H-block. -/
theorem aligned_bunch (S : Finset ℕ) (H : ℕ) (w : ℕ → Word)
    (hw : ∀ x ∈ S, plant x H (w x) ∈ W.atoms) :
    W.Aligned H (2 * (H:ℝ)) (bunch S H w) where
  nonneg := by positivity
  at_zero := by simp [bunch_apply,plant]
  read i := by
    let T := S ∩ Ico (i*H-H) ((i+1)*H)
    have hT : T.card ≤ 2*H := by
      apply (card_le_card (inter_subset_right (s₁ := S) (s₂ := Ico (i*H-H) ((i+1)*H)))).trans
      rw [Nat.card_Ico, Nat.add_mul,one_mul]
      omega
    have hsub : T ⊆ S := inter_subset_left
    have he : cut (i*H) ((i+1)*H) (bunch S H w) =
        cut (i*H) ((i+1)*H) (bunch T H w) := by
      funext n
      unfold cut
      split
      · rename_i hn
        rw [bunch_apply, bunch_apply]
        symm
        refine sum_subset hsub fun x hx hx' => ?_
        simp only [T, mem_inter, hx, true_and, mem_Ico] at hx'
        exact ite_eq_right (by omega : ¬ (x < n ∧ n ≤ x+H))
      rfl
    rw [he]
    exact ((scaled_sum T (fun x => plant x H (w x))
      (fun x hx => hw x (hsub hx))).restrict _ _).mono (by positivity) (by exact_mod_cast hT)

/-- The arithmetic weight m is a sum of terminal interval cutoffs. -/
def timesIndex (N : ℕ) (a : Word) : Word := ∑ k ∈ range N, cut k N a

theorem timesIndex_apply {n N : ℕ} (hn : n ≤ N) (a : Word) :
    timesIndex N a n = n * a n := by
  rw [timesIndex, Finset.sum_apply]
  simp only [cut,hn,and_true,← sum_filter]
  have hf : (range N).filter (fun k => k < n) = range n := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  rw [hf, sum_const, card_range, nsmul_eq_mul]

theorem timesIndex_zero {n N : ℕ} (hn : N < n) (a : Word) :
    timesIndex N a n = 0 := by
  simp [timesIndex, Finset.sum_apply, cut, not_le.mpr hn]

theorem aligned_timesIndex (N : ℕ) {K : ℝ} (h : W.Aligned H K a) :
    W.Aligned H (N*K) (timesIndex N a) := by
  simpa only [timesIndex, sum_const, card_range, nsmul_eq_mul] using
    (Waves.Aligned.sum (range N) (w := fun _ => K) (v := fun k => cut k N a)
      (fun k _ => h.cut_mem k _))

theorem ip_timesIndex (N : ℕ) (f a : Word) : ip f (timesIndex N a) =
    ∑ n ∈ Ioc 0 N, f n * conj (a n) := by
  rw [ip, tsum_eq_sum (s := Ioc 0 N)]
  · apply sum_congr rfl
    intro n hn
    obtain ⟨hn, hN⟩ := mem_Ioc.mp hn
    rw [timesIndex_apply hN, map_mul, map_natCast]
    have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  intro n hn
  by_cases h : n = 0
  · simp [h]
  rw [mem_Ioc] at hn
  simp [timesIndex_zero (by omega : N < n)]

theorem ip_bunch {N : ℕ} (S : Finset ℕ) (H : ℕ) (w : ℕ → Word)
    (hs : ∀ x ∈ S, x + H ≤ N) (f : Word) :
    ip f (timesIndex N (bunch S H w)) =
      ∑ x ∈ S, ∑ i : Fin H, f (x+i.val+1) * conj (w x i.val) := by
  simp only [ip_timesIndex, bunch_apply, map_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_subset (show Ioc x (x+H) ⊆ Ioc 0 N from Ioc_subset_Ioc (Nat.zero_le x) (hs x hx))]
  · symm
    refine sum_bij (fun i _ => x+i.val+1) ?_ ?_ ?_ ?_
    · intro i _
      rw [mem_Ioc]
      omega
    · intro i _ j _ hij
      exact Fin.ext (by omega)
    · intro n hn
      rw [mem_Ioc] at hn
      exact ⟨⟨n-x-1, by omega⟩, mem_univ _, by dsimp; omega⟩
    · intro i _
      simp [plant, show x+i.val+1 ≤ x+H by omega, show x+i.val+1-x-1 = i.val by omega]
  · intro n _ hn
    rw [mem_Ioc] at hn
    simp [plant,hn]

theorem moving_to_best (S : Finset ℕ) (hX : H ≤ X) (hH : 0 < H)
    (hs : ∀ x ∈ S, X ≤ x ∧ x < 2*X+1)
    (w : ℕ → Word) (hw : ∀ x ∈ S, plant x H (w x) ∈ W.atoms) (f : Word) :
    (∑ x ∈ S, ∑ i : Fin H, f (x+i.val+1) * conj (w x i.val)).re ≤
      6 * (X:ℝ) * H * best W f (3*X/2) H 1 := by
  let a := timesIndex (3*X) (bunch S H w)
  have ha : W.Aligned H (↑(3*X:ℕ) * (2 * (H:ℝ))) a :=
    aligned_timesIndex _ (aligned_bunch _ _ _ hw)
  have hwin : InWindow (3*(X:ℝ)/2) 1 a := by
    intro n hn
    have hN : n ≤ 3*X := le_of_not_gt fun h => hn (timesIndex_zero h _)
    have hlow : X < n := by
      by_contra! h
      apply hn
      rw [show a = timesIndex (3*X) (bunch S H w) from rfl, timesIndex_apply hN, bunch_apply]
      refine mul_eq_zero_of_right _ ?_
      apply sum_eq_zero
      intro x hx
      have := (hs x hx).1
      exact ite_eq_right (by omega : ¬ (x < n ∧ n ≤ x+H))
    rw [Real.rpow_one]
    have h1 : (X:ℝ) < n := by exact_mod_cast hlow
    have h2 : (n:ℝ) ≤ 3*X := by exact_mod_cast hN
    constructor <;> linarith
  have h := ip_le_cost_mul_best (f := f) hH hwin ha
  dsimp [a] at h
  rw [ip_bunch _ _ _ (fun x hx => by have := hs x hx; omega)] at h
  push_cast at h
  linarith only [h]

end ArrayChowla.Wave
end
end

-- Chowla.Minimax.Support
/-! # Passing a comparison from atoms to closed mixtures -/

noncomputable section
noncomputable section
open Finset
open scoped ComplexConjugate BigOperators

namespace ArrayChowla.Minimax
open Levels Entropy Entropy.Row Raise

variable {N p : ℕ} {W : Waves} {g : Block N} {A : ℝ}

/-- The maximum exists even when the supremum over individual waves is not attained. -/
theorem support (W : Waves) (g : Block N) :
    ∃ a ∈ W.hull, 0 ≤ (pair (front N a) g).re ∧
      ∀ x ∈ W.atoms, (pair (front N x) g).re ≤ (pair (front N a) g).re := by
  let F : Word → ℝ := fun a => (pair (front N a) g).re
  have hc : Continuous F := by
    simp only [F, pair_re, avg, front]
    refine continuous_finsetSum _ fun i _ => ?_
    fun_prop
  obtain ⟨a,ha,hmax⟩ := (compact_hull W).exists_isMaxOn ⟨_,W.hull_zero⟩ hc.continuousOn
  refine ⟨a,ha,?_,fun _ hx => hmax (Waves.mem_hull hx)⟩
  have he : F 0 = 0 := by simp [F, pair, front, cav]
  exact he.symm.trans_le (hmax W.hull_zero)

theorem line_continuous (b : Fin p) (g : Block N) : Continuous fun x => line b x g := by
  simp only [line, expect_eq_sum_div_card]
  refine Continuous.div_const (continuous_finsetSum _ fun i _ => ?_) _
  exact Complex.continuous_re.comp ((continuous_apply i).mul continuous_const)

theorem line_linear (b : Fin p) (g : Block N) (x y : Word) (s t : ℝ) :
    line b (s • x + t • y) g = s * line b x g + t * line b y g := by
  unfold line
  rw [mul_expect, mul_expect, ← expect_add_distrib]
  refine expect_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, add_mul, mul_assoc,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem line_hull {b : Fin p} (h : ∀ x ∈ W.atoms, line b x g ≤ A)
    {x : Word} (hx : x ∈ W.hull) : line b x g ≤ A := by
  let C := {x : Word | line b x g ≤ A}
  have hc : IsClosed C := isClosed_le (line_continuous b g) continuous_const
  have hv : Convex ℝ C := by
    intro x hx y hy s t hs ht hst
    change line b x g ≤ A at hx
    change line b y g ≤ A at hy
    change line b (s • x + t • y) g ≤ A
    rw [line_linear]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)).trans_eq
      (by rw [← add_mul, hst, one_mul])
  exact closedConvexHull_min (show W.atoms ⊆ C from fun _ => h _) hv hc hx

/-- The local comparison with any global upper bound on the atomic pairings. -/
def Compare (W : Waves) (b : Fin p) (g : Block N) (ε : ℝ) : Prop :=
  ∀ A : ℝ, (∀ x ∈ W.atoms, (pair (front N x) g).re ≤ A) →
    ∀ x ∈ W.atoms, line b x g ≤ A + ε

theorem Compare.mono {b : Fin p} {ε ε' : ℝ} (h : Compare W b g ε) (he : ε ≤ ε') :
    Compare W b g ε' :=
  fun A hA x hx => (h A hA x hx).trans (add_le_add_right he _)

/-- Local control for a fixed prime, including every exceptional residue in full. -/
theorem pair_prime (hp : 0 < p) (hpN : p ≤ N) {v : Block N} {ε : ℝ}
    (hv : ∀ b : Fin p, ∃ x : Word, W.Scaled 1 x ∧
      ∀ i : Fin N, i.val % p = b.val → v i = x (i.val / p))
    (hg : ∀ i, ‖g i‖ ≤ 1) (hA : ∀ x ∈ W.atoms, (pair (front N x) g).re ≤ A)
    (hε : 0 ≤ A + ε) (E : Finset (Fin p))
    (he : ∀ b, b ∉ E → Compare W b g ε) :
    (pair v g).re ≤ A + ε + ∑ b ∈ E, mass N b := by
  choose x hx hxr using hv
  have hx' (b : Fin p) : x b ∈ W.hull := by
    obtain ⟨a,ha,he⟩ := hx b
    rwa [he,one_smul]
  rw [pair_lines hp v g x hxr]
  calc
    _ ≤ ∑ b : Fin p, (mass N b * (A + ε) + if b ∈ E then mass N b else 0) := by
      refine sum_le_sum fun b _ => ?_
      have hm := mass_nonneg N b
      by_cases hb : b ∈ E
      · rw [ite_eq_left hb]
        have hh := line_le_one hpN b (Waves.hull_bound (hx' b)) hg
        exact (mul_le_of_le_one_right hm hh).trans (le_add_of_nonneg_left (mul_nonneg hm hε))
      · rw [ite_eq_right hb, add_zero]
        exact mul_le_mul_of_nonneg_left (line_hull (he b hb A hA) (hx' b)) hm
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, sum_mass hp (hp.trans_le hpN), one_mul,
        sum_ite_mem, univ_inter]

end ArrayChowla.Minimax
end
end

-- Chowla.Minimax.Exceptions
/-! # Exception accounting for prime line comparisons

The denominator M counts all available primes, including those with
weight zero. Uniform residue probabilities are converted to actual
line lengths with a factor at most two. Taking a union over finitely
many manifolds costs the sum of the individual exceptional fractions.
-/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators
namespace ArrayChowla.Minimax
open Levels Entropy Entropy.Row Raise

variable {N M : ℕ} {P Q : Finset ℕ} {w : P → ℝ} {D : ℝ}

abbrev Exceptions (P : Finset ℕ) := ∀ p : P, Finset (Fin p.val)

/-- Uniform primes and, conditionally on a prime, uniform residues. -/
def fraction (M : ℕ) (E : Exceptions P) : ℝ :=
  (∑ p : P, (E p).card / (p.val:ℝ)) / M

def trim (h : P ⊆ Q) (E : Exceptions Q) : Exceptions P :=
  fun p => E ⟨p.val,h p.property⟩

theorem fraction_trim (M : ℕ) (h : P ⊆ Q) (E : Exceptions Q) :
    fraction M (trim h E) ≤ fraction M E := by
  let e : P → Q := fun p => ⟨p.val,h p.property⟩
  have hi : Function.Injective e := fun _ _ he => Subtype.ext (congrArg (fun p : Q => p.val) he)
  let F := fun p : Q => ((E p).card:ℝ) / p.val
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  change ∑ p : P, F (e p) ≤ ∑ p : Q, F p
  rw [← sum_image hi.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => by unfold F; positivity

def union {ι : Type*} [Fintype ι] (E : ι → Exceptions P) : Exceptions P :=
  fun p => univ.biUnion fun i => E i p

theorem fraction_union {ι : Type*} [Fintype ι] (M : ℕ) (E : ι → Exceptions P) :
    fraction M (union E) ≤ ∑ i, fraction M (E i) := by
  unfold fraction
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [sum_comm (s := (univ : Finset ι))]
  refine sum_le_sum fun p _ => ?_
  rw [← sum_div, ← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (Nat.cast_nonneg _)

/-- Weighted probability of an exceptional pair under the actual line lengths. -/
def charge (N : ℕ) (w : P → ℝ) (E : Exceptions P) : ℝ :=
  ∑ p : P, w p * ∑ b ∈ E p, mass N b

theorem charge_le (hM : 0 < M) (hpN : ∀ p ∈ P, p ≤ N)
    (hw : ∀ p, 0 ≤ w p) (hcap : ∀ p, (M:ℝ) * w p ≤ D) (E : Exceptions P) :
    charge N w E ≤ 2 * D * fraction M E := by
  have hM' : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  rw [charge, fraction, ← mul_div_assoc, mul_sum, sum_div]
  refine sum_le_sum fun p _ => ?_
  have hmass : ∑ b ∈ E p, mass N b ≤ (E p).card * (2 / (p.val:ℝ)) := by
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum (s := E p) (fun b _ => mass_le (hpN _ p.property) b))
  have hwp : w p ≤ D / M := (le_div_iff₀ hM').mpr ((mul_comm _ _).trans_le (hcap p))
  exact (mul_le_mul hwp hmass (sum_nonneg fun _ _ => mass_nonneg _ _)
    ((hw p).trans hwp)).trans_eq (by ring)

variable {W : Waves} {v : ∀ _ : P, Block N} {g : Block N} {ε : ℝ}

theorem comparison (hp : ∀ p ∈ P, 0 < p) (hpN : ∀ p ∈ P, p ≤ N)
    (hw : ∀ p, 0 ≤ w p) (hw1 : ∑ p, w p = 1)
    (hv : LocalRows W P N 1 v) (hg : ∀ i, ‖g i‖ ≤ 1)
    (hε : 0 ≤ ε) (E : Exceptions P)
    (he : ∀ p : P, ∀ b, b ∉ E p → Compare W b g ε) :
    ∃ a ∈ W.hull, (pair (mixture w v - front N a) g).re ≤ ε + charge N w E := by
  obtain ⟨a,ha,hA,hmax⟩ := support W g
  let A := (pair (front N a) g).re
  refine ⟨a,ha,?_⟩
  have hh : (pair (mixture w v) g).re ≤ A + ε + charge N w E := by
    rw [mixture_re, charge]
    calc
      _ ≤ ∑ p : P, w p * (A + ε + ∑ b ∈ E p, mass N b) := by
        refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hw p)
        exact pair_prime (hp _ p.property) (hpN _ p.property)
          (hv p) hg hmax (add_nonneg hA hε) (E p) (he p)
      _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, hw1, one_mul]
  rw [pair_sub, Complex.sub_re]
  change (pair (mixture w v) g).re - A ≤ _
  linarith only [hh]

end ArrayChowla.Minimax
end
end

-- Chowla.LocalLift.Problem
/-! # The local lift comparison problem

The objects carrying exceptional sets specify global lifts and every
local fiber before the residue or local test is revealed. Restricting
to a particular family of admissible observables is part of the object.
-/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace ArrayChowla.LocalLift
open Minimax (length Exceptions fraction)

universe u

structure Problem where
  X : Type u
  allowed : (ℕ → X → ℂ) → Prop
  globalLifts : Set (ℕ → X)
  localLifts : ∀ p : ℕ, Fin p → Set (ℕ → X)

def overall {X : Type*} (N : ℕ) (F : ℕ → X → ℂ) (g : ℕ → X) : ℝ :=
  𝔼 n ∈ range N, (F n (g n)).re

def along {X : Type*} (N : ℕ) {p : ℕ} (b : Fin p) (F : ℕ → X → ℂ) (h : ℕ → X) : ℝ :=
  𝔼 i ∈ range (length N b), (F (b.val + p*i) (h i)).re

namespace Problem

/-- Comparison with every global upper bound, equivalently the supremum
bound when the global family is nonempty and bounded. -/
def Good (D : Problem) (N : ℕ) {p : ℕ} (b : Fin p) (ε : ℝ) : Prop :=
  ∀ F, D.allowed F → ∀ h ∈ D.localLifts p b, ∀ A : ℝ,
    (∀ g ∈ D.globalLifts, (𝔼 n ∈ range N, (F n (g n)).re) ≤ A) →
      (𝔼 i ∈ range (length N b), (F (b.val+p*i) (h i)).re) ≤ A + ε

/-- One exceptional set of pairs works simultaneously for all test
families and all local lifts. -/
def Holds (D : Problem) (Q : Finset ℕ) (N : ℕ) (ε δ : ℝ) : Prop :=
  ∃ E : Exceptions Q, fraction Q.card E ≤ δ ∧
    ∀ p : Q, ∀ b, b ∉ E p → D.Good N b ε

variable {Q : Finset ℕ} {N p : ℕ} {b : Fin p} {D : Problem} {ε ε' δ δ' : ℝ}

lemma Good.mono (h : D.Good N b ε) (he : ε ≤ ε') : D.Good N b ε' :=
  fun F hF g hg A hA => (h F hF g hg A hA).trans (add_le_add le_rfl he)

lemma Holds.mono (h : D.Holds Q N ε δ) (he : ε ≤ ε') (hd : δ ≤ δ') :
    D.Holds Q N ε' δ' := by
  obtain ⟨E,hE,h⟩ := h
  exact ⟨E,hE.trans hd,fun p b hb => (h p b hb).mono he⟩

end Problem
end ArrayChowla.LocalLift
end
end

-- Chowla.LocalLift.Induction
/-! # Descent in the kernel dimension

At one node there is a single list of children, independent of the prime,
residue, test and local lift. A child may be chosen after seeing all four.
The size of the list is fixed before choosing the next inverse tolerance.
-/

noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.LocalLift
open Minimax (Exceptions fraction)

universe u
namespace Problem
variable {D D' : Problem.{u}} {N p : ℕ} {b : Fin p} {Q : Finset ℕ}
  {F : ℕ → D.X → ℂ} {h : ℕ → D.X} {η ε δ gap loss : ℝ}
  {M : ℕ} {A : Problem.{u} → Prop}

/-- A comparison of one local mean with another. Every global upper
bound for the input is also an upper bound for the child test. -/
def Transfer (D D' : Problem.{u}) (N : ℕ) {p : ℕ} (b : Fin p)
    (F : ℕ → D.X → ℂ) (h : ℕ → D.X) (η : ℝ) : Prop :=
  ∃ F', D'.allowed F' ∧ ∃ h' ∈ D'.localLifts p b,
    along N b F h ≤ along N b F' h' + η ∧
    ∀ a : ℝ, (∀ g ∈ D.globalLifts, overall N F g ≤ a) →
      ∀ g' ∈ D'.globalLifts, overall N F' g' ≤ a

lemma Transfer.le (htr : D.Transfer D' N b F h η) (hc : D'.Good N b ε)
    {a : ℝ} (ha : ∀ g ∈ D.globalLifts, overall N F g ≤ a) :
    along N b F h ≤ a + (ε + η) := by
  obtain ⟨F',hF',h',hh',hl,hg⟩ := htr
  exact hl.trans ((add_le_add (hc F' hF' h' hh' a (hg a ha)) le_rfl).trans_eq (add_assoc ..))

/-- A single descent. The first exceptional set pays for recurrence at
this node. The list is quantified before any local data. -/
def Step (D : Problem.{u}) (Q : Finset ℕ) (N : ℕ) (gap loss : ℝ)
    (M : ℕ) (A : Problem.{u} → Prop) : Prop :=
  ∃ E : Exceptions Q, fraction Q.card E ≤ loss ∧
    ∃ S : Finset Problem.{u}, S.card ≤ M ∧ (∀ D' ∈ S, A D') ∧
      ∀ p : Q, ∀ b, b ∉ E p → ∀ F, D.allowed F → ∀ h ∈ D.localLifts p b,
        ∃ D' ∈ S, D.Transfer D' N b F h gap

lemma fraction_add (E E' : Exceptions Q) :
    fraction Q.card (fun p => E p ∪ E' p) ≤ fraction Q.card E + fraction Q.card E' := by
  unfold fraction
  rw [← add_div, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun p _ => ?_
  rw [← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_union_le ..)) (Nat.cast_nonneg _)

lemma Step.holds (hstep : D.Step Q N gap loss M A)
    (ih : ∀ D', A D' → D'.Holds Q N ε δ) (hδ : 0 ≤ δ) :
    D.Holds Q N (ε + gap) (loss + M * δ) := by
  classical
  obtain ⟨E,hE,S,hS,hA,htr⟩ := hstep
  choose Es hEs hgood using fun i : S => ih i.val (hA i.val i.property)
  refine ⟨fun p => E p ∪ Minimax.union Es p, ?_, ?_⟩
  · refine (fraction_add ..).trans (add_le_add hE ((Minimax.fraction_union _ _).trans ?_))
    calc
      _ ≤ ∑ _ : S, δ := sum_le_sum fun i _ => hEs i
      _ = S.card * δ := by simp [nsmul_eq_mul]
      _ ≤ M * δ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) hδ
  · intro p b hb F hF h hh a ha
    obtain ⟨D',hD',hc⟩ := htr p b (fun he => hb (mem_union_left _ he)) F hF h hh
    refine hc.le (hgood ⟨D',hD'⟩ p b ?_) ha
    exact fun he => hb (mem_union_right _ (mem_biUnion.mpr ⟨⟨D',hD'⟩,mem_univ _,he⟩))

lemma Step.quota {t t' : ℕ} (ht : 0 < t)
    (hstep : D.Step Q N (1 / (2 * (t : ℝ))) (1 / (2 * (t : ℝ))) M A)
    (hnext : 2 * t * (M+1) ≤ t')
    (ih : ∀ D', A D' → D'.Holds Q N (1 / (t':ℝ)) (1 / (t':ℝ))) :
    D.Holds Q N (1 / (t:ℝ)) (1 / (t:ℝ)) := by
  have ht₀ : 0 < (t : ℝ) := by exact_mod_cast ht
  have ht' : 2 * (t:ℝ) * (M+1) ≤ t' := by exact_mod_cast hnext
  have ht'₀ : 0 < (t' : ℝ) := lt_of_lt_of_le (by positivity) ht'
  have haux : 1 / (2 * (t:ℝ)) + 1 / (2 * (t:ℝ)) = 1 / (t:ℝ) := by field_simp; ring
  have ha : ((M:ℝ)+1) * (1 / (t':ℝ)) ≤ 1 / (2 * (t:ℝ)) := by
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ ht'₀ (by positivity), one_mul, mul_comm]
    exact ht'
  refine (hstep.holds ih (by positivity)).mono ?_ ?_
  · rw [← haux]
    refine add_le_add (le_trans ?_ ha) le_rfl
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (Nat.cast_nonneg M) : (1:ℝ) ≤ M + 1)
      (by positivity : 0 ≤ 1 / (t':ℝ))
  · rw [← haux]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity : 0 ≤ 1 / (t':ℝ))).trans ha)

end Problem

/-- The admissible class at remaining dimension `k` and complexity
scale `t` may include all smaller dimensions. `Ready` contains the
analytic and size hypotheses. Their use is confined to the finitely
many scales actually reached by descent. -/
structure Scheme (Q : Finset ℕ) (N : ℕ) where
  cls : ℕ → ℕ → Problem.{u} → Prop
  ready : ℕ → Prop
  count : ℕ → ℕ
  enlarge : ℕ → ℕ
  budget : ∀ t, 0 < t → ready t → 2 * t * (count t + 1) ≤ enlarge t
  terminal : ∀ t, 0 < t → ready t → ∀ D, cls 0 t D →
    D.Holds Q N (1 / (t:ℝ)) (1 / (t:ℝ))
  reduce : ∀ k t, 0 < t → ready t → ∀ D, cls (k+1) t D →
    D.Holds Q N (1 / (t:ℝ)) (1 / (t:ℝ)) ∨
    D.Step Q N (1 / (2 * (t:ℝ))) (1 / (2 * (t:ℝ))) (count t) (cls k (enlarge t))

theorem Scheme.induct {Q : Finset ℕ} {N : ℕ} (s : Scheme Q N) {k t : ℕ}
    (ht : 0 < t) (hr : ∀ j ≤ k, s.ready (s.enlarge^[j] t))
    {D : Problem} (hD : s.cls k t D) :
    D.Holds Q N (1 / (t:ℝ)) (1 / (t:ℝ)) := by
  induction k generalizing t D with
  | zero => exact s.terminal t ht (hr 0 le_rfl) D hD
  | succ k ih =>
    have h : s.ready t := hr 0 (Nat.zero_le _)
    rcases s.reduce k t ht h D hD with done | step
    · exact done
    have he := s.budget t ht h
    refine step.quota ht he (fun D' hD' => ih (lt_of_lt_of_le (by positivity) he) ?_ hD')
    intro j hj
    rw [← Function.iterate_succ_apply]
    exact hr (j+1) (Nat.succ_le_succ hj)

end ArrayChowla.LocalLift
end
end

-- Chowla.Vertical.Mean
/-! # Averaging an admissible family along a central circle -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace ArrayChowla.Vertical

open MeasureTheory

abbrev Angle := CircleFourier.Circle

variable {X : Type*} [PseudoMetricSpace X]
  (A : IsometricCircleAction X) {N Q : ℕ} {F : ℕ → X → ℂ}

def avg (f : X → ℂ) (x : X) := ∫ t : Angle, f (A.act t x) ∂circleHaar

def family (F : ℕ → X → ℂ) (n : ℕ) : X → ℂ := avg A (F n)

theorem avg_invariant (f : X → ℂ) (a : Angle) (x : X) :
    avg A f (A.act a x) = avg A f x := by
  simp only [avg, ← A.add_act]
  exact integral_add_right_eq_self (fun t => f (A.act t x)) a

theorem avg_const (c : ℂ) (x : X) : avg A (fun _ => c) x = c := by
  simp [avg]

theorem avg_norm {f : X → ℂ} {B : ℝ} (hf : ∀ x, ‖f x‖ ≤ B) (x : X) :
    ‖avg A f x‖ ≤ B := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa using integral_mono_of_nonneg
    (ae_of_all circleHaar (fun t : Angle => norm_nonneg (f (A.act t x))))
    (integrable_const B) (ae_of_all circleHaar (fun t => hf (A.act t x)))

theorem along_continuous {f : X → ℂ} (hf : Continuous f) (x : X) :
    Continuous (fun t => f (A.act t x)) :=
  hf.comp (A.continuous_act.comp (continuous_id.prodMk continuous_const))

theorem avg_sub_le {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g)
    {x y : X} {B : ℝ} (h : ∀ t, ‖f (A.act t x) - g (A.act t y)‖ ≤ B) :
    ‖avg A f x - avg A g y‖ ≤ B := by
  rw [avg, avg, ← integral_sub (circle_integrable_of_continuous (along_continuous A hf x))
    (circle_integrable_of_continuous (along_continuous A hg y))]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa using integral_mono_of_nonneg
    (ae_of_all circleHaar (fun t : Angle => norm_nonneg (f (A.act t x) - g (A.act t y))))
    (integrable_const B) (ae_of_all circleHaar h)

theorem allowed_lip (hf : LocalSieve.Allowed N Q dist F) {n : ℕ} (hn : n < N) :
    LipschitzWith (Q : ℝ≥0) (F n) := by
  obtain ⟨_,q,_,_,c,_,h⟩ := hf
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simpa only [dist_eq_norm_sub, sub_self, abs_zero, zero_add, NNReal.coe_natCast] using
    h n hn n hn rfl rfl x y

theorem allowed (hf : LocalSieve.Allowed N Q dist F) :
    LocalSieve.Allowed N Q dist (family A F) := by
  have hlip := fun n hn => (allowed_lip hf (n := n) hn).continuous
  obtain ⟨hb,q,hq,hQ,c,hc,h⟩ := hf
  refine ⟨fun n hn => avg_norm A (hb n hn), q,hq,hQ,c,hc,?_⟩
  intro n hn m hm h₁ h₂ x y
  refine avg_sub_le A (hlip n hn) (hlip m hm) fun t => ?_
  simpa only [(A.isometry_act t).dist_eq] using h n hn m hm h₁ h₂ (A.act t x) (A.act t y)

theorem expect_family {ι : Type*} (s : Finset ι) (f : ι → X → ℂ) (g : ι → X)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    (𝔼 i ∈ s, (avg A (f i) (g i)).re) =
      ∫ t : Angle, (𝔼 i ∈ s, (f i (A.act t (g i))).re) ∂circleHaar := by
  simp only [expect_eq_sum_div_card, div_eq_inv_mul]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    exact sum_congr rfl fun i hi =>
      (integral_re (circle_integrable_of_continuous (along_continuous A (hf i hi) (g i)))).symm
  · intro i hi
    exact circle_integrable_of_continuous (Complex.continuous_re.comp (along_continuous A (hf i hi) (g i)))

theorem avg_re_nonneg {f : X → ℂ} (hf : Continuous f) (hn : ∀ x, 0 ≤ (f x).re) (x : X) :
    0 ≤ (avg A f x).re := by
  refine le_trans ?_ (integral_re
    (circle_integrable_of_continuous (along_continuous A hf x))).le
  exact integral_nonneg (fun _ => hn _)

/-- The same translate works across the entire trajectory. -/
theorem overall_translate (hf : LocalSieve.Allowed N Q dist F) (g : ℕ → X) :
    ∃ t : Angle, LocalLift.overall N (family A F) g ≤
      LocalLift.overall N F (fun n => A.act t (g n)) := by
  let m (t : Angle) := LocalLift.overall N F (fun n => A.act t (g n))
  have hc : Continuous m := by
    simp only [m, LocalLift.overall, expect_eq_sum_div_card, div_eq_inv_mul]
    exact continuous_const.mul (continuous_finsetSum _ (fun n hn =>
      Complex.continuous_re.comp (along_continuous A (allowed_lip hf (mem_range.mp hn)).continuous (g n))))
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  refine ⟨t, ?_⟩
  unfold LocalLift.overall family
  rw [expect_family A _ _ _ (fun n hn => (allowed_lip hf (mem_range.mp hn)).continuous)]
  have hm : ∀ u : Angle, m u ≤ m t := fun u => ht (Set.mem_univ u)
  have h := integral_mono (circle_integrable_of_continuous hc)
    (integrable_const (m t)) hm
  rw [integral_const, probReal_univ, one_smul] at h
  exact h

end ArrayChowla.Vertical
end
end
