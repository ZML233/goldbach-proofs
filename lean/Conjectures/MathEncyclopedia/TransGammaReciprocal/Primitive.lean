import Mathlib
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part086FormalHeight

-- SPDX-License-Identifier: Apache-2.0
/-!
# Two charts for beta integrals

The primitive construction below is adapted from the private lemma
`Curves.Series.primitive` in OpenAI/math, OAI.NumberTheory.Transcendence.Curves.Integrals.WordDeriv
(Apache-2.0, commit 0a7d702ba75db81ba09de7600adeefcd637588c1).
We normalize at zero and use the star-shaped domain Re(xⁿ) < 1.
-/

noncomputable section
namespace GammaReciprocal
open Complex Set Filter Topology
open OAI.NumberTheory.Transcendence Analytic Curves
open scoped ComplexConjugate

variable {n a b : ℕ}

def root (n : ℕ) (z : ℂ) := z ^ (1 / (n : ℂ))

theorem root_pow (hn : 0 < n) (z : ℂ) : root n z ^ n = z := by
  rw [root, ← cpow_mul_nat, one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), cpow_one]

theorem root_ne (hn : 0 < n) {z : ℂ} (hz : z ≠ 0) : root n z ≠ 0 :=
  fun h => hz (by rw [← root_pow hn z, h, zero_pow hn.ne'])

theorem root_zero (hn : 0 < n) : root n 0 = 0 :=
  zero_cpow (div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))

theorem frac_pos (hn : 0 < n) (ha : 0 < a) : 0 < ((a:ℂ) / n).re := by
  rw [← ofReal_natCast, ← ofReal_natCast, ← ofReal_div, ofReal_re]
  positivity

theorem root_cont (hn : 0 < n) {z : ℂ} (hz : 0 ≤ z.re) : ContinuousAt (root n) z :=
  continuousAt_cpow_const_of_re_pos (Or.inl hz) (by simpa using frac_pos hn Nat.one_pos)

theorem root_deriv {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    HasDerivAt (root n) ((1 / (n:ℂ)) * (root n z / z)) z := by
  have hs : z ∈ slitPlane := Or.inl hz
  unfold root
  simpa only [cpow_sub _ _ (slitPlane_ne_zero hs), cpow_one, mul_one] using
    (hasDerivAt_id' z).cpow_const (c := 1 / (n:ℂ)) hs

def region (n : ℕ) := {x : ℂ | (x ^ n).re < 1}

theorem region_open (n : ℕ) : IsOpen (region n) :=
  isOpen_lt (by fun_prop) continuous_const

theorem region_zero (hn : 0 < n) : 0 ∈ region n := by simp [region, zero_pow hn.ne']

theorem region_star (n : ℕ) : StarConvex ℝ 0 (region n) := by
  refine starConvex_zero_iff.mpr ?_
  intro x hx a ha ha'
  change (x ^ n).re < 1 at hx
  change ((a • x) ^ n).re < 1
  rw [real_smul, mul_pow, ← ofReal_pow, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  have h := pow_le_one₀ ha ha' (n := n)
  rcases le_or_gt (x ^ n).re 0 with h'|h'
  · exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ha _) h').trans_lt zero_lt_one
  exact (mul_le_of_le_one_left h'.le h).trans_lt hx

theorem region_pos {x : ℂ} (hx : x ∈ region n) : 0 < (1-x^n).re := by
  rw [sub_re, one_re]
  exact sub_pos.mpr hx

theorem region_nz {x : ℂ} (hx : x ∈ region n) : 1-x^n ≠ 0 :=
  slitPlane_ne_zero (.inl (region_pos hx))

def diff (n a b : ℕ) (x : ℂ) :=
  (n : ℂ) * x ^ (a-1) * root n (1-x^n)^b / (1-x^n)

private theorem primitive {s : Set ℂ} (hs : IsOpen s) [SimplyConnectedSpace s]
    (hx : 0 ∈ s) {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g s) :
    ∃ f : ℂ → ℂ, f 0 = 0 ∧ ∀ z ∈ s, HasDerivAt f (g z) z := by
  have := IsAnalyticCurve.of_isOpen hs
  have h : ∀ z : s, HolAt (fun w : s => g w) z :=
    fun z => (holAt_iff.mpr (hg z z.prop)).comp regAt_subtype_val
  let ω := OneForm.mul _ h (OneForm.d Subtype.val (fun _ => regAt_subtype_val))
  obtain ⟨f, hf, he⟩ := exists_primitive (⟨0, hx⟩ : s) ω (by
    intro γ; rw [Subsingleton.elim γ (.refl _)]; simp)
  classical
  let p (z : ℂ) : s := if h : z ∈ s then ⟨z, h⟩ else ⟨0, hx⟩
  refine ⟨fun z => f (p z) - f (p 0), by simp, fun z hz => ?_⟩
  have pe : Subtype.val ∘ p =ᶠ[𝓝 z] id := (hs.eventually_mem hz).mono (by
    intro t ht; simp [p, ht])
  have hp : HolAt p z := regAt_subtype.mpr (holAt_iff.mpr (analyticAt_id.congr pe.symm))
  have e : deriv (f ∘ p) z = g z := by
    rw [← OneForm.d_eval f hf hp, he]
    unfold ω
    rw [OneForm.mul_eval, OneForm.d_eval _ _ hp, pe.deriv_eq]
    simp [p, hz]
  rw [← e]
  exact (((hf _).comp hp).analyticAt.differentiableAt.hasDerivAt).sub_const _

theorem diff_analytic (n a b : ℕ) : AnalyticOnNhd ℂ (diff n a b) (region n) := by
  apply DifferentiableOn.analyticOnNhd _ (region_open n)
  intro x hx
  have h : DifferentiableAt ℂ (fun x : ℂ => 1-x^n) x := by fun_prop
  have hr := (root_deriv (region_pos hx) n).differentiableAt.comp x h
  exact (((differentiableAt_const _).mul (differentiableAt_id.pow _)).mul
    (hr.pow _ ) |>.div h (region_nz hx)).differentiableWithinAt

theorem prim_exists (hn : 0 < n) (a b : ℕ) :
    ∃ f : ℂ → ℂ, f 0 = 0 ∧ ∀ z ∈ region n, HasDerivAt f (diff n a b z) z := by
  have := (region_star n).contractibleSpace ⟨_, region_zero hn⟩
  exact primitive (region_open n) (region_zero hn) (diff_analytic n a b)

def prim (n a b : ℕ) : ℂ → ℂ :=
  if hn : 0 < n then (prim_exists hn a b).choose else 0

theorem prim_zero (hn : 0 < n) (a b : ℕ) : prim n a b 0 = 0 := by
  rw [prim, dite_eq_left hn]; exact (prim_exists hn a b).choose_spec.1

theorem prim_deriv (hn : 0 < n) (a b : ℕ) {x : ℂ} (hx : x ∈ region n) :
    HasDerivAt (prim n a b) (diff n a b x) x := by
  rw [prim, dite_eq_left hn]; exact (prim_exists hn a b).choose_spec.2 x hx

theorem prim_rotate (hn : 0 < n) (ha : 0 < a) (b : ℕ) {u x : ℂ} (hu : u^n=1)
    (hx : x ∈ region n) : prim n a b (u*x) = u^a * prim n a b x := by
  let F := fun t => prim n a b (u*t) - u^a * prim n a b t
  have hd (t : ℂ) (ht : t ∈ region n) : HasDerivAt F 0 t := by
    have ht' : u*t ∈ region n := by simpa [region, mul_pow, hu] using ht
    have h := ((prim_deriv hn a b ht').comp t ((hasDerivAt_id' t).const_mul u)).sub
      ((prim_deriv hn a b ht).const_mul (u^a))
    convert h using 1
    · rfl
    simp only [diff, mul_pow, hu, one_mul, mul_one]
    rw [show u ^ a = u ^ (a - 1) * u by rw [← pow_succ, Nat.sub_add_cancel ha]]
    ring
  have he := (region_open n).is_const_of_deriv_eq_zero
    ((region_star n).isPathConnected (region_zero hn)).isConnected.isPreconnected
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) hx (region_zero hn)
  apply sub_eq_zero.mp
  simpa only [F, mul_zero, prim_zero hn, sub_zero] using he

end GammaReciprocal
