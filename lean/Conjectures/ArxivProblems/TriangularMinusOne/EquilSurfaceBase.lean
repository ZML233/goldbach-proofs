import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Eisenstein lattice `ℤ[ζ]` arithmetic, discrete developing frames in `ℤ[ζ] × Fin 6`,
combinatorial dart / rotation-system triangulations (`DartTri`), edge flips (Lemma 5.1),
and discrete Green's theorem for developed contours (Lemma 5.4 & `(eq:R)`), supporting
Sections 5–8 of G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### Eisenstein integers `ℤ[ζ]` (`ζ = e^{iπ/3}`, `ζ² = ζ - 1`) -/

/-- Exact Eisenstein lattice point `(a, b)` representing `a + b ζ` with `ζ = exp(iπ/3)`. -/
abbrev Eis := ℤ × ℤ

/-- Addition in `ℤ[ζ]`. -/
def eAdd (u v : Eis) : Eis := (u.1 + v.1, u.2 + v.2)

/-- Subtraction in `ℤ[ζ]`. -/
def eSub (u v : Eis) : Eis := (u.1 - v.1, u.2 - v.2)

/-- Negation in `ℤ[ζ]`. -/
def eNeg (u : Eis) : Eis := (-u.1, -u.2)

/-- Multiplication by `ζ = exp(iπ/3)` (`(a + b ζ) ζ = -b + (a + b) ζ`). -/
def mulZeta (u : Eis) : Eis := (-u.2, u.1 + u.2)

/-- Multiplication by `ζ⁻¹ = 1 - ζ` (`(a + b ζ)(1 - ζ) = (a + b) - a ζ`). -/
def mulZetaInv (u : Eis) : Eis := (u.1 + u.2, -u.1)

/-- Rotation by `ζ^k` (`k : Fin 6`). -/
def rotEis (k : Fin 6) (u : Eis) : Eis :=
  match k.val with
  | 0 => u
  | 1 => (-u.2, u.1 + u.2)
  | 2 => (-u.1 - u.2, u.1)
  | 3 => (-u.1, -u.2)
  | 4 => (u.2, -u.1 - u.2)
  | _ => (u.1 + u.2, -u.1)

/-- The 6 unit lattice directions `ζ^k` (`k : Fin 6`). -/
def unitVec (k : Fin 6) : Eis := rotEis k (1, 0)

/-- Exact squared Euclidean norm `|a + b ζ|² = a² + ab + b² ∈ ℤ`. -/
def eNormSq (u : Eis) : ℤ := u.1 ^ 2 + u.1 * u.2 + u.2 ^ 2

/-- Exact signed cross product `[u, v] / (√3/2) = a₁ b₂ - b₁ a₂ ∈ ℤ`
(equals `1` on the standard CCW equilateral triangle `(0, 1, ζ)`). -/
def eCross (u v : Eis) : ℤ := u.1 * v.2 - u.2 * v.1

/-- Exact doubled dot product `2 ⟨u, v⟩ = 2 a₁ a₂ + a₁ b₂ + b₁ a₂ + 2 b₁ b₂ ∈ ℤ`. -/
def eDot2 (u v : Eis) : ℤ := 2 * u.1 * v.1 + u.1 * v.2 + u.2 * v.1 + 2 * u.2 * v.2

lemma eAdd_assoc (u v w : Eis) : eAdd (eAdd u v) w = eAdd u (eAdd v w) := by
  ext <;> simp [eAdd, add_assoc]

lemma eAdd_comm (u v : Eis) : eAdd u v = eAdd v u := by
  ext <;> simp [eAdd, add_comm]

lemma eAdd_zero (u : Eis) : eAdd u (0, 0) = u := by
  ext <;> simp [eAdd]

lemma eAdd_sub_cancel (u v : Eis) : eAdd (eSub u v) v = u := by
  ext <;> simp [eAdd, eSub]

lemma rotEis_zero (u : Eis) : rotEis 0 u = u := rfl

lemma rotEis_add (k l : Fin 6) (u : Eis) : rotEis k (rotEis l u) = rotEis (k + l) u := by
  fin_cases k <;> fin_cases l <;> ext <;> simp [rotEis] <;> ring

lemma rotEis_eAdd (k : Fin 6) (u v : Eis) : rotEis k (eAdd u v) = eAdd (rotEis k u) (rotEis k v) := by
  fin_cases k <;> ext <;> simp [rotEis, eAdd] <;> ring

lemma rotEis_eSub (k : Fin 6) (u v : Eis) : rotEis k (eSub u v) = eSub (rotEis k u) (rotEis k v) := by
  fin_cases k <;> ext <;> simp [rotEis, eSub] <;> ring

lemma unitVec_add (k l : Fin 6) : rotEis k (unitVec l) = unitVec (k + l) := by
  unfold unitVec; exact rotEis_add k l (1, 0)

lemma unitVec_opp (k : Fin 6) : eAdd (unitVec k) (unitVec (k + 3)) = (0, 0) := by
  fin_cases k <;> decide

lemma unitVec_tri_zero (k : Fin 6) :
    eAdd (eAdd (unitVec k) (unitVec (k + 2))) (unitVec (k + 4)) = (0, 0) := by
  fin_cases k <;> decide

lemma eNormSq_nonneg (u : Eis) : 0 ≤ eNormSq u := by
  unfold eNormSq
  nlinarith [sq_nonneg (2 * u.1 + u.2), sq_nonneg u.2]

lemma eNormSq_eq_zero_iff (u : Eis) : eNormSq u = 0 ↔ u = (0, 0) := by
  constructor
  · intro h; unfold eNormSq at h
    have h1 : (2 * u.1 + u.2) ^ 2 + 3 * u.2 ^ 2 = 0 := by linarith
    have hu2 : u.2 = 0 := by nlinarith [sq_nonneg (2 * u.1 + u.2), sq_nonneg u.2]
    have hu1 : u.1 = 0 := by nlinarith [hu2]
    exact Prod.ext hu1 hu2
  · intro h; rw [h]; rfl

lemma eNormSq_rotEis (k : Fin 6) (u : Eis) : eNormSq (rotEis k u) = eNormSq u := by
  rcases u with ⟨a, b⟩
  fin_cases k <;> simp [eNormSq, rotEis] <;> ring

lemma eNormSq_unitVec (k : Fin 6) : eNormSq (unitVec k) = 1 := by
  fin_cases k <;> decide

lemma eCross_rotEis (k : Fin 6) (u v : Eis) : eCross (rotEis k u) (rotEis k v) = eCross u v := by
  rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩
  fin_cases k <;> simp [eCross, rotEis] <;> ring

lemma eCross_anticomm (u v : Eis) : eCross u v = -eCross v u := by
  unfold eCross; ring

lemma eCross_self (u : Eis) : eCross u u = 0 := by
  unfold eCross; ring

lemma eCross_eAdd_left (u v w : Eis) : eCross (eAdd u v) w = eCross u w + eCross v w := by
  unfold eCross eAdd; dsimp only; ring

lemma eCross_eAdd_right (u v w : Eis) : eCross u (eAdd v w) = eCross u v + eCross u w := by
  unfold eCross eAdd; dsimp only; ring

/-- Exact Heron identity in `ℤ[ζ]`: `3 * [u, v]² + (2 ⟨u, v⟩)² = 4 |u|² |v|²`. -/
lemma eHeron_eq (u v : Eis) :
    3 * (eCross u v) ^ 2 + (eDot2 u v) ^ 2 = 4 * eNormSq u * eNormSq v := by
  unfold eCross eDot2 eNormSq; ring

/-- Exact law of cosines in `ℤ[ζ]`: `|u - v|² = |u|² + |v|² - 2 ⟨u, v⟩`. -/
lemma eNormSq_sub (u v : Eis) :
    eNormSq (eSub u v) = eNormSq u + eNormSq v - eDot2 u v := by
  unfold eNormSq eSub eDot2; dsimp only; ring

/-- Exact Weitzenböck inequality `(eq:A)` in `ℤ[ζ]`:
`3 * |eCross u v| ≤ eNormSq u + eNormSq v + eNormSq (eSub u v)`. -/
lemma eWeitzenbock (u v : Eis) :
    3 * |eCross u v| ≤ eNormSq u + eNormSq v + eNormSq (eSub u v) := by
  set a := eNormSq u
  set b := eNormSq v
  set c := eNormSq (eSub u v)
  set T := eCross u v
  have hdot : eDot2 u v = a + b - c := by linarith [eNormSq_sub u v]
  have hher := eHeron_eq u v
  rw [hdot] at hher
  have hsq : 9 * T ^ 2 ≤ (a + b + c) ^ 2 := by
    have hid : (a + b + c) ^ 2 - 9 * T ^ 2 =
        2 * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by
      have : 3 * T ^ 2 = 4 * a * b - (a + b - c) ^ 2 := by linarith
      nlinarith
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hsum_nn : 0 ≤ a + b + c := by linarith [eNormSq_nonneg u, eNormSq_nonneg v, eNormSq_nonneg (eSub u v)]
  have habs_sq : (3 * |T|) ^ 2 = 9 * T ^ 2 := by rw [mul_pow, sq_abs]; ring
  nlinarith [abs_nonneg T]

/-- Eisenstein norms `m² + mh + h²` cannot be `2` (`mod 3` is `0` or `1`), `5`, or `6` (`mod 9` is `0` if `3 ∣ n`)! -/
lemma eNormSq_ne_two (u : Eis) : eNormSq u ≠ 2 := by
  intro h; unfold eNormSq at h
  have hmod : (u.1 ^ 2 + u.1 * u.2 + u.2 ^ 2) % 3 = 2 := by omega
  have h1 : (u.1 ^ 2 + u.1 * u.2 + u.2 ^ 2) % 3 = ((u.1 - u.2) ^ 2) % 3 := by
    have : u.1 ^ 2 + u.1 * u.2 + u.2 ^ 2 = (u.1 - u.2) ^ 2 + 3 * (u.1 * u.2) := by ring
    rw [this, Int.add_mul_emod_self_left]
  rw [h1] at hmod
  set r := (u.1 - u.2) % 3
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by norm_num)
  have hr3 : r < 3 := Int.emod_lt_of_pos _ (by norm_num)
  have hsq : ((u.1 - u.2) ^ 2) % 3 = (r ^ 2) % 3 := by
    rw [sq, sq, Int.mul_emod]
  rw [hsq] at hmod
  have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases this with hr | hr | hr <;> rw [hr] at hmod <;> norm_num at hmod

lemma eNormSq_ne_five (u : Eis) : eNormSq u ≠ 5 := by
  intro h; unfold eNormSq at h
  have hmod : (u.1 ^ 2 + u.1 * u.2 + u.2 ^ 2) % 3 = 2 := by omega
  have h1 : (u.1 ^ 2 + u.1 * u.2 + u.2 ^ 2) % 3 = ((u.1 - u.2) ^ 2) % 3 := by
    have : u.1 ^ 2 + u.1 * u.2 + u.2 ^ 2 = (u.1 - u.2) ^ 2 + 3 * (u.1 * u.2) := by ring
    rw [this, Int.add_mul_emod_self_left]
  rw [h1] at hmod
  set r := (u.1 - u.2) % 3
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by norm_num)
  have hr3 : r < 3 := Int.emod_lt_of_pos _ (by norm_num)
  have hsq : ((u.1 - u.2) ^ 2) % 3 = (r ^ 2) % 3 := by rw [sq, sq, Int.mul_emod]
  rw [hsq] at hmod
  have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases this with hr | hr | hr <;> rw [hr] at hmod <;> norm_num at hmod

lemma eNormSq_ne_six (u : Eis) : eNormSq u ≠ 6 := by
  intro h; unfold eNormSq at h
  have hdiv3 : 3 ∣ (u.1 - u.2) := by
    have hmod : ((u.1 - u.2) ^ 2) % 3 = 0 := by
      have : u.1 ^ 2 + u.1 * u.2 + u.2 ^ 2 = (u.1 - u.2) ^ 2 + 3 * (u.1 * u.2) := by ring
      omega
    set r := (u.1 - u.2) % 3
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by norm_num)
    have hr3 : r < 3 := Int.emod_lt_of_pos _ (by norm_num)
    have hsq : ((u.1 - u.2) ^ 2) % 3 = (r ^ 2) % 3 := by rw [sq, sq, Int.mul_emod]
    rw [hsq] at hmod
    have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with hr | hr | hr
    · exact Int.dvd_of_emod_eq_zero hr
    · rw [hr] at hmod; norm_num at hmod
    · rw [hr] at hmod; norm_num at hmod
  obtain ⟨j, hj⟩ := hdiv3
  have hu1 : u.1 = u.2 + 3 * j := by linarith
  rw [hu1] at h
  have h1 : (u.2 + 3 * j) ^ 2 + (u.2 + 3 * j) * u.2 + u.2 ^ 2 = 3 * u.2 ^ 2 + 9 * u.2 * j + 9 * j ^ 2 := by ring
  rw [h1] at h
  have hsq_eq : u.2 ^ 2 = 2 - 3 * (u.2 * j + j ^ 2) := by linarith
  have hmod3 : (u.2 ^ 2) % 3 = 2 := by rw [hsq_eq]; omega
  set r := u.2 % 3
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by norm_num)
  have hr3 : r < 3 := Int.emod_lt_of_pos _ (by norm_num)
  have hsq : (u.2 ^ 2) % 3 = (r ^ 2) % 3 := by rw [sq, sq, Int.mul_emod]
  rw [hsq] at hmod3
  have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases this with hr | hr | hr <;> rw [hr] at hmod3 <;> norm_num at hmod3

/-! ### Discrete developing frames in `Eis × Fin 6` -/

/-- A local equilateral frame `(pos, dir) ∈ Eis × Fin 6`: places a dart's tail at `pos` and
its head at `eAdd pos (unitVec dir)`. -/
abbrev DevFrame := Eis × Fin 6

/-- Advance around a CCW equilateral triangle (`d ↦ nextF d`). -/
def stepNextF (fr : DevFrame) : DevFrame :=
  (eAdd fr.1 (unitVec fr.2), fr.2 + 2)

/-- Cross an edge to the opposite dart (`d ↦ twin d`). -/
def stepTwin (fr : DevFrame) : DevFrame :=
  (eAdd fr.1 (unitVec fr.2), fr.2 + 3)

/-- Rotate CCW around the tail vertex (`d ↦ rotV d = twin (nextF (nextF d))`). -/
def stepRotV (fr : DevFrame) : DevFrame :=
  stepTwin (stepNextF (stepNextF fr))

lemma stepNextF_cube (fr : DevFrame) : stepNextF (stepNextF (stepNextF fr)) = fr := by
  rcases fr with ⟨p, k⟩
  unfold stepNextF
  refine Prod.ext ?_ ?_
  · rw [eAdd_assoc, eAdd_assoc]
    have h0 : eAdd (unitVec k) (eAdd (unitVec (k + 2)) (unitVec (k + 2 + 2))) = (0, 0) := by
      have h1 : k + 2 + 2 = k + 4 := by fin_cases k <;> rfl
      rw [h1, ← eAdd_assoc]; exact unitVec_tri_zero k
    rw [h0, eAdd_zero]
  · fin_cases k <;> rfl

lemma stepTwin_invol (fr : DevFrame) : stepTwin (stepTwin fr) = fr := by
  rcases fr with ⟨p, k⟩
  unfold stepTwin
  refine Prod.ext ?_ ?_
  · rw [eAdd_assoc, unitVec_opp, eAdd_zero]
  · fin_cases k <;> rfl

lemma stepRotV_eq (fr : DevFrame) : stepRotV fr = (fr.1, fr.2 + 1) := by
  rcases fr with ⟨p, k⟩
  unfold stepRotV stepTwin stepNextF
  dsimp only
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [eAdd_assoc, eAdd_assoc]
    have h1 : k + 2 + 2 = k + 4 := by fin_cases k <;> rfl
    rw [h1, ← eAdd_assoc (unitVec k), unitVec_tri_zero, eAdd_zero]
  · fin_cases k <;> rfl

lemma stepRotV_iter (n : ℕ) (fr : DevFrame) : stepRotV^[n] fr = (fr.1, fr.2 + Fin.ofNat 6 n) := by
  induction n generalizing fr with
  | zero =>
    rcases fr with ⟨p, k⟩
    simp only [Function.iterate_zero, id_eq]
    refine Prod.ext rfl ?_
    fin_cases k <;> rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, stepRotV_eq, ih]
    refine Prod.ext rfl ?_
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_one, Fin.ofNat]
    omega

/-- Discrete oriented shoelace area contribution of a single developed dart `fr = (p, dir)`:
`eCross p (p + unitVec dir)`. -/
def dartShoelace (fr : DevFrame) : ℤ :=
  eCross fr.1 (eAdd fr.1 (unitVec fr.2))

/-- Opposite darts cancel identically in the discrete shoelace sum! -/
lemma dartShoelace_twin (fr : DevFrame) : dartShoelace (stepTwin fr) = -dartShoelace fr := by
  rcases fr with ⟨p, k⟩
  unfold dartShoelace stepTwin
  dsimp only
  rw [eAdd_assoc, unitVec_opp, eAdd_zero, eCross_anticomm]

/-- The 3 CCW darts of ANY developed equilateral triangle sum to EXACTLY `1`! -/
lemma dartShoelace_face (fr : DevFrame) :
    dartShoelace fr + dartShoelace (stepNextF fr) + dartShoelace (stepNextF (stepNextF fr)) = 1 := by
  rcases fr with ⟨⟨a, b⟩, k⟩
  fin_cases k <;> simp [dartShoelace, stepNextF, eCross, eAdd, unitVec, rotEis] <;> ring

/-- Exact discrete Green's theorem on any finite set `S` of darts closed under `nextF`:
if `frame : D → DevFrame` is a valid flat development on `S` (respecting `nextF` and `twin`
on all interior edges of `S`), then the sum of `dartShoelace (frame d)` over boundary darts
`d ∈ S` with `twin d ∉ S` equals the exact number of equilateral faces `S.card / 3` (times 3:
`3 * ∑_{d ∈ ∂S} dartShoelace (frame d) = S.card`)! -/
theorem discrete_greens_theorem {D : Type*} [DecidableEq D]
    (twin nextF : D → D)
    (htwin_invol : ∀ d, twin (twin d) = d)
    (hnextF_cube : ∀ d, nextF (nextF (nextF d)) = d)
    (_hnextF_ne1 : ∀ d, nextF d ≠ d)
    (_hnextF_ne2 : ∀ d, nextF (nextF d) ≠ d)
    (S : Finset D)
    (hS_closed : ∀ d ∈ S, nextF d ∈ S)
    (frame : D → DevFrame)
    (hfr_next : ∀ d ∈ S, frame (nextF d) = stepNextF (frame d))
    (hfr_twin : ∀ d ∈ S, twin d ∈ S → frame (twin d) = stepTwin (frame d)) :
    3 * (∑ d ∈ S.filter (fun d => twin d ∉ S), dartShoelace (frame d)) = (S.card : ℤ) := by
  -- Step 1: `3 * ∑_{d ∈ S} dartShoelace (frame d) = S.card` by cycling `d ↦ nextF d`!
  have hbij : Function.Bijective (fun d : {x // x ∈ S} => (⟨nextF d.1, hS_closed d.1 d.2⟩ : {x // x ∈ S})) := by
    refine ⟨fun a b h => ?_, fun b => ?_⟩
    · have h1 : nextF a.1 = nextF b.1 := congrArg Subtype.val h
      have h2 := congrArg (fun x => nextF (nextF x)) h1
      rw [hnextF_cube, hnextF_cube] at h2
      exact Subtype.ext h2
    · exact ⟨⟨nextF (nextF b.1), hS_closed _ (hS_closed b.1 b.2)⟩, Subtype.ext (hnextF_cube b.1)⟩
  have hsum1 : ∑ d ∈ S, dartShoelace (frame (nextF d)) = ∑ d ∈ S, dartShoelace (frame d) := by
    refine Finset.sum_nbij nextF (fun d hd => hS_closed d hd) ?_ ?_ (fun _ _ => rfl)
    · intro a _ b _ h
      have h2 := congrArg (fun x => nextF (nextF x)) h
      rwa [hnextF_cube, hnextF_cube] at h2
    · intro b hb
      exact ⟨nextF (nextF b), hS_closed _ (hS_closed b hb), hnextF_cube b⟩
  have hsum2 : ∑ d ∈ S, dartShoelace (frame (nextF (nextF d))) = ∑ d ∈ S, dartShoelace (frame d) := by
    refine Finset.sum_nbij (fun d => nextF (nextF d)) (fun d hd => hS_closed _ (hS_closed d hd)) ?_ ?_ (fun _ _ => rfl)
    · intro a _ b _ h
      have h2 := congrArg nextF h
      rwa [hnextF_cube, hnextF_cube] at h2
    · intro b hb
      exact ⟨nextF b, hS_closed b hb, hnextF_cube b⟩
  have htotal : 3 * ∑ d ∈ S, dartShoelace (frame d) = (S.card : ℤ) := by
    have h3 : 3 * ∑ d ∈ S, dartShoelace (frame d) =
        ∑ d ∈ S, (dartShoelace (frame d) + dartShoelace (frame (nextF d)) +
          dartShoelace (frame (nextF (nextF d)))) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum1, hsum2]; ring
    rw [h3]
    have hconst : ∑ d ∈ S, (dartShoelace (frame d) + dartShoelace (frame (nextF d)) +
        dartShoelace (frame (nextF (nextF d)))) = ∑ _d ∈ S, (1 : ℤ) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [hfr_next d hd, hfr_next (nextF d) (hS_closed d hd), hfr_next d hd]
      exact dartShoelace_face (frame d)
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Step 2: Interior darts (`twin d ∈ S`) sum to `0` by pairing `d` with `twin d`!
  set S_int := S.filter (fun d => twin d ∈ S)
  set S_bdry := S.filter (fun d => twin d ∉ S)
  have hint_zero : ∑ d ∈ S_int, dartShoelace (frame d) = 0 := by
    have hflip : ∑ d ∈ S_int, dartShoelace (frame (twin d)) = ∑ d ∈ S_int, dartShoelace (frame d) := by
      refine Finset.sum_nbij twin ?_ ?_ ?_ (fun _ _ => rfl)
      · intro d hd; simp only [S_int, Finset.mem_filter] at hd ⊢; exact ⟨hd.2, by rw [htwin_invol]; exact hd.1⟩
      · intro a _ b _ h; have := congrArg twin h; rwa [htwin_invol, htwin_invol] at this
      · intro b hb
        have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
        exact ⟨twin b, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hb'.2, by rw [htwin_invol]; exact hb'.1⟩), htwin_invol b⟩
    have hneg : ∑ d ∈ S_int, dartShoelace (frame (twin d)) = -∑ d ∈ S_int, dartShoelace (frame d) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_filter] at hd
      rw [hfr_twin d hd.1 hd.2, dartShoelace_twin]
    linarith
  have hpart : ∑ d ∈ S, dartShoelace (frame d) =
      (∑ d ∈ S_int, dartShoelace (frame d)) + ∑ d ∈ S_bdry, dartShoelace (frame d) := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1; ext d; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  linarith

/-! ### Combinatorial dart triangulations (`DartTri`) and edge flips (Lemma 5.1) -/

/-- A combinatorial oriented triangulation (rotation system) with dart set `D` and vertex set `V`.
Every face is a 3-cycle of `nextF`; every edge is a 2-cycle of `twin`; `vert d` is the tail of `d`,
and `rotV d := twin (nextF (nextF d))` rotates CCW around `vert d`. -/
structure DartTri (D V : Type*) where
  twin : D → D
  nextF : D → D
  vert : D → V
  twin_invol : ∀ d, twin (twin d) = d
  twin_ne : ∀ d, twin d ≠ d
  nextF_cube : ∀ d, nextF (nextF (nextF d)) = d
  nextF_ne : ∀ d, nextF d ≠ d
  vert_nextF : ∀ d, vert (nextF d) = vert (twin d)

namespace DartTri

variable {D V : Type*}

/-- Inverse face rotation `prevF d = nextF (nextF d)`. -/
def prevF (T : DartTri D V) (d : D) : D := T.nextF (T.nextF d)

/-- CCW vertex rotation around `T.vert d`: sends dart `u → v` to dart `u → w` across face `(u, v, w)`. -/
def rotV (T : DartTri D V) (d : D) : D := T.twin (T.prevF d)

/-- CW vertex rotation around `T.vert d`: inverse of `rotV`. -/
def rotVInv (T : DartTri D V) (d : D) : D := T.nextF (T.twin d)

lemma prevF_nextF (T : DartTri D V) (d : D) : T.prevF (T.nextF d) = d := T.nextF_cube d

lemma nextF_prevF (T : DartTri D V) (d : D) : T.nextF (T.prevF d) = d := T.nextF_cube d

lemma vert_rotV (T : DartTri D V) (d : D) : T.vert (T.rotV d) = T.vert d := by
  unfold rotV prevF
  have h1 := T.vert_nextF (T.nextF (T.nextF d))
  rw [T.nextF_cube] at h1
  exact h1.symm

lemma rotV_rotVInv (T : DartTri D V) (d : D) : T.rotV (T.rotVInv d) = d := by
  unfold rotV rotVInv prevF; rw [T.nextF_cube, T.twin_invol]

lemma rotVInv_rotV (T : DartTri D V) (d : D) : T.rotVInv (T.rotV d) = d := by
  unfold rotV rotVInv prevF; rw [T.twin_invol, T.nextF_cube]

/-- Head vertex of dart `d`: `head d = vert (twin d) = vert (nextF d)`. -/
def head (T : DartTri D V) (d : D) : V := T.vert (T.twin d)

/-- Edge flip on dart `d₀` (`X → Y`, with opposite faces `(X, Y, U)` and `(Y, X, V)`):
replaces diagonal `XY` with `UV` on the exact same dart set `D`! -/
def flip [DecidableEq D] (T : DartTri D V) (d₀ : D)
    (hdisj : T.twin d₀ ≠ T.nextF d₀ ∧ T.twin d₀ ≠ T.prevF d₀) : DartTri D V :=
  let e₀ := T.twin d₀
  let d₁ := T.nextF d₀
  let d₂ := T.prevF d₀
  let e₁ := T.nextF e₀
  let e₂ := T.prevF e₀
  -- New face 1: d₀ (V → U) → d₂ (U → X) → e₁ (X → V) → d₀
  -- New face 2: e₀ (U → V) → e₂ (V → Y) → d₁ (Y → U) → e₀
  let nextF' : D → D := fun d =>
    if d = d₀ then d₂
    else if d = d₂ then e₁
    else if d = e₁ then d₀
    else if d = e₀ then e₂
    else if d = e₂ then d₁
    else if d = d₁ then e₀
    else T.nextF d
  let vert' : D → V := fun d =>
    if d = d₀ then T.vert e₂
    else if d = e₀ then T.vert d₂
    else T.vert d
  -- Note: `T.vert e₂ = V` (head of `e₁`), `T.vert d₂ = U` (head of `d₁`)!
  have hd01 : d₀ ≠ d₁ := (T.nextF_ne d₀).symm
  have hd02 : d₀ ≠ d₂ := fun h => T.nextF_ne d₀ (by have := congrArg T.nextF h; rw [T.nextF_prevF] at this; exact this)
  have hd12 : d₁ ≠ d₂ := (T.nextF_ne d₁).symm
  have he01 : e₀ ≠ e₁ := (T.nextF_ne e₀).symm
  have he02 : e₀ ≠ e₂ := fun h => T.nextF_ne e₀ (by have := congrArg T.nextF h; rw [T.nextF_prevF] at this; exact this)
  have he12 : e₁ ≠ e₂ := (T.nextF_ne e₁).symm
  have hde_disj : ∀ x ∈ ({d₀, d₁, d₂} : Finset D), ∀ y ∈ ({e₀, e₁, e₂} : Finset D), x ≠ y := by
    intro x hx y hy heq; subst heq
    have hf : e₀ = d₀ ∨ e₀ = d₁ ∨ e₀ = d₂ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with hy | hy | hy
      · exact Or.inl hy.symm
      · right; right; have := congrArg T.prevF hy; rw [T.prevF_nextF] at this; exact this.symm
      · right; left; have := congrArg T.nextF hy; rw [T.nextF_prevF] at this; exact this.symm
      · exact Or.inr (Or.inl hy.symm)
      · left; have := congrArg T.prevF hy; rw [T.prevF_nextF, T.prevF_nextF] at this; exact this.symm
      · right; right; have := congrArg T.nextF hy; rw [T.nextF_prevF] at this; exact this.symm
      · exact Or.inr (Or.inr hy.symm)
      · right; left; have := congrArg T.prevF hy; rw [T.prevF_nextF] at this
        dsimp only [d₁, d₂, prevF] at this ⊢; rw [T.nextF_cube] at this; exact this.symm
      · left; have := congrArg T.nextF hy; rw [T.nextF_prevF, T.nextF_prevF] at this; exact this.symm
    rcases hf with h | h | h
    · exact T.twin_ne d₀ h
    · exact hdisj.1 h
    · exact hdisj.2 h
  have hd0_e0 : d₀ ≠ e₀ := hde_disj d₀ (by simp) e₀ (by simp)
  have hd0_e1 : d₀ ≠ e₁ := hde_disj d₀ (by simp) e₁ (by simp)
  have hd0_e2 : d₀ ≠ e₂ := hde_disj d₀ (by simp) e₂ (by simp)
  have hd1_e0 : d₁ ≠ e₀ := hde_disj d₁ (by simp) e₀ (by simp)
  have hd1_e1 : d₁ ≠ e₁ := hde_disj d₁ (by simp) e₁ (by simp)
  have hd1_e2 : d₁ ≠ e₂ := hde_disj d₁ (by simp) e₂ (by simp)
  have hd2_e0 : d₂ ≠ e₀ := hde_disj d₂ (by simp) e₀ (by simp)
  have hd2_e1 : d₂ ≠ e₁ := hde_disj d₂ (by simp) e₁ (by simp)
  have hd2_e2 : d₂ ≠ e₂ := hde_disj d₂ (by simp) e₂ (by simp)
  have hnf_d0 : nextF' d₀ = d₂ := by dsimp only [nextF']; simp
  have hnf_d2 : nextF' d₂ = e₁ := by dsimp only [nextF']; simp [hd02.symm]
  have hnf_e1 : nextF' e₁ = d₀ := by dsimp only [nextF']; simp [hd0_e1.symm, hd2_e1.symm]
  have hnf_e0 : nextF' e₀ = e₂ := by dsimp only [nextF']; simp [hd0_e0.symm, hd2_e0.symm, he01]
  have hnf_e2 : nextF' e₂ = d₁ := by dsimp only [nextF']; simp [hd0_e2.symm, hd2_e2.symm, he12.symm, he02.symm]
  have hnf_d1 : nextF' d₁ = e₀ := by dsimp only [nextF']; simp [hd01.symm, hd12, hd1_e1, hd1_e0, hd1_e2]
  have hnot_in6 : ∀ x : D, x ∉ ({d₀, d₁, d₂, e₀, e₁, e₂} : Finset D) →
      T.nextF x ∉ ({d₀, d₁, d₂, e₀, e₁, e₂} : Finset D) := by
    intro x hx hmem; apply hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with h | h | h | h | h | h
    · have := congrArg T.prevF h; rw [T.prevF_nextF] at this; exact Or.inr (Or.inr (Or.inl this))
    · have := congrArg T.prevF h; rw [T.prevF_nextF, T.prevF_nextF] at this; exact Or.inl this
    · have := congrArg T.prevF h; rw [T.prevF_nextF] at this
      exact Or.inr (Or.inl (by dsimp only [d₁, d₂, prevF] at this ⊢; rwa [T.nextF_cube] at this))
    · have := congrArg T.prevF h; rw [T.prevF_nextF] at this; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr this))))
    · have := congrArg T.prevF h; rw [T.prevF_nextF, T.prevF_nextF] at this; exact Or.inr (Or.inr (Or.inr (Or.inl this)))
    · have := congrArg T.prevF h; rw [T.prevF_nextF] at this
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by dsimp only [e₁, e₂, prevF] at this ⊢; rwa [T.nextF_cube] at this)))))
  have heval_nf : ∀ x : D, x ∉ ({d₀, d₁, d₂, e₀, e₁, e₂} : Finset D) → nextF' x = T.nextF x := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    dsimp only [nextF']; simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2]
  have hv_d0 : vert' d₀ = T.vert e₂ := by dsimp only [vert']; simp
  have hv_e0 : vert' e₀ = T.vert d₂ := by dsimp only [vert']; simp [hd0_e0.symm]
  have hv_other : ∀ x : D, x ≠ d₀ → x ≠ e₀ → vert' x = T.vert x := by
    intro x hx1 hx2; dsimp only [vert']; simp [hx1, hx2]
  have htwin_ne_de : ∀ x : D, x ≠ d₀ → x ≠ e₀ → T.twin x ≠ d₀ ∧ T.twin x ≠ e₀ := by
    intro x hx1 hx2
    exact ⟨fun h => hx2 (by have := congrArg T.twin h; rwa [T.twin_invol] at this),
           fun h => hx1 (by have := congrArg T.twin h; rwa [T.twin_invol, T.twin_invol] at this)⟩
  {
    twin := T.twin
    nextF := nextF'
    vert := vert'
    twin_invol := T.twin_invol
    twin_ne := T.twin_ne
    nextF_cube := fun d => by
      by_cases h1 : d = d₀
      · subst h1; rw [hnf_d0, hnf_d2, hnf_e1]
      · by_cases h2 : d = d₂
        · subst h2; rw [hnf_d2, hnf_e1, hnf_d0]
        · by_cases h3 : d = e₁
          · subst h3; rw [hnf_e1, hnf_d0, hnf_d2]
          · by_cases h4 : d = e₀
            · subst h4; rw [hnf_e0, hnf_e2, hnf_d1]
            · by_cases h5 : d = e₂
              · subst h5; rw [hnf_e2, hnf_d1, hnf_e0]
              · by_cases h7 : d = d₁
                · subst h7; rw [hnf_d1, hnf_e0, hnf_e2]
                · have hd_out : d ∉ ({d₀, d₁, d₂, e₀, e₁, e₂} : Finset D) := by simp [h1, h2, h3, h4, h5, h7]
                  have hd1_out := hnot_in6 d hd_out
                  have hd2_out := hnot_in6 (T.nextF d) hd1_out
                  rw [heval_nf d hd_out, heval_nf (T.nextF d) hd1_out, heval_nf (T.nextF (T.nextF d)) hd2_out, T.nextF_cube]
    nextF_ne := fun d => by
      by_cases h1 : d = d₀
      · subst h1; rw [hnf_d0]; exact hd02.symm
      · by_cases h2 : d = d₂
        · subst h2; rw [hnf_d2]; exact hd2_e1.symm
        · by_cases h3 : d = e₁
          · subst h3; rw [hnf_e1]; exact hd0_e1
          · by_cases h4 : d = e₀
            · subst h4; rw [hnf_e0]; exact he02.symm
            · by_cases h5 : d = e₂
              · subst h5; rw [hnf_e2]; exact hd1_e2
              · by_cases h7 : d = d₁
                · subst h7; rw [hnf_d1]; exact hd1_e0.symm
                · have hd_out : d ∉ ({d₀, d₁, d₂, e₀, e₁, e₂} : Finset D) := by simp [h1, h2, h3, h4, h5, h7]
                  rw [heval_nf d hd_out]; exact T.nextF_ne d
    vert_nextF := fun d => by
      by_cases h1 : d = d₀
      · rw [h1, hnf_d0, hv_other d₂ hd02.symm hd2_e0, show T.twin d₀ = e₀ from rfl, hv_e0]
      · by_cases h2 : d = d₂
        · rw [h2]
          have htd := htwin_ne_de d₂ hd02.symm hd2_e0
          rw [hnf_d2, hv_other e₁ hd0_e1.symm he01.symm, hv_other (T.twin d₂) htd.1 htd.2]
          dsimp only [e₁, e₀, d₂]
          rw [T.vert_nextF (T.twin d₀), T.twin_invol, ← T.vert_nextF (T.prevF d₀), T.nextF_prevF]
        · by_cases h3 : d = e₁
          · rw [h3]
            have htd := htwin_ne_de e₁ hd0_e1.symm he01.symm
            rw [hnf_e1, hv_d0, hv_other (T.twin e₁) htd.1 htd.2]
            exact T.vert_nextF e₁
          · by_cases h4 : d = e₀
            · rw [h4, hnf_e0, hv_other e₂ hd0_e2.symm he02.symm, show T.twin e₀ = d₀ from T.twin_invol d₀, hv_d0]
            · by_cases h5 : d = e₂
              · rw [h5]
                have htd := htwin_ne_de e₂ hd0_e2.symm he02.symm
                rw [hnf_e2, hv_other d₁ hd01.symm hd1_e0, hv_other (T.twin e₂) htd.1 htd.2]
                dsimp only [d₁, e₂, e₀]
                rw [T.vert_nextF d₀, ← T.vert_nextF (T.prevF (T.twin d₀)), T.nextF_prevF]
              · by_cases h7 : d = d₁
                · rw [h7]
                  have htd := htwin_ne_de d₁ hd01.symm hd1_e0
                  rw [hnf_d1, hv_e0, hv_other (T.twin d₁) htd.1 htd.2]
                  exact T.vert_nextF d₁
                · have hd_out : d ∉ ({d₀, d₁, d₂, e₀, e₁, e₂} : Finset D) := by simp [h1, h2, h3, h4, h5, h7]
                  have hnd_out := hnot_in6 d hd_out
                  have htd := htwin_ne_de d h1 h4
                  have hnd1 : T.nextF d ≠ d₀ := fun h => hnd_out (by simp [h])
                  have hnd4 : T.nextF d ≠ e₀ := fun h => hnd_out (by simp [h])
                  rw [heval_nf d hd_out, hv_other (T.nextF d) hnd1 hnd4, hv_other (T.twin d) htd.1 htd.2]
                  exact T.vert_nextF d
  }

/-- Degree of vertex `v` in a finite-dart neighborhood `S` (counting darts with `vert d = v`). -/
noncomputable def degIn [DecidableEq V] (T : DartTri D V) (S : Finset D) (v : V) : ℕ :=
  (S.filter (fun d => T.vert d = v)).card

/-- Lemma 5.1 (`flip`): flipping diagonal `d₀` (`X → Y` to `V → U`) leaves every dart's
`vert` unchanged EXCEPT `d₀` (`X ↦ V`) and `twin d₀` (`Y ↦ U`), so for every finite dart set
`S` containing `{d₀, twin d₀}`, `deg'(v) = deg(v) - 1_{v=X} - 1_{v=Y} + 1_{v=U} + 1_{v=V}`! -/
lemma flip_degIn [DecidableEq D] [DecidableEq V] (T : DartTri D V) (d₀ : D)
    (hdisj : T.twin d₀ ≠ T.nextF d₀ ∧ T.twin d₀ ≠ T.prevF d₀)
    (S : Finset D) (hd₀ : d₀ ∈ S) (he₀ : T.twin d₀ ∈ S) (v : V) :
    ((T.flip d₀ hdisj).degIn S v : ℤ) = (T.degIn S v : ℤ) -
      (if v = T.vert d₀ then 1 else 0) - (if v = T.vert (T.twin d₀) then 1 else 0) +
      (if v = T.vert (T.prevF d₀) then 1 else 0) + (if v = T.vert (T.prevF (T.twin d₀)) then 1 else 0) := by
  unfold degIn
  set e₀ := T.twin d₀
  have hde : d₀ ≠ e₀ := (T.twin_ne d₀).symm
  have he_in_er : e₀ ∈ S.erase d₀ := Finset.mem_erase.mpr ⟨hde.symm, he₀⟩
  set S_rem := (S.erase d₀).erase e₀
  have hsplit : ∀ f : D → ℤ, ∑ d ∈ S, f d = f d₀ + f e₀ + ∑ d ∈ S_rem, f d := by
    intro f
    have h1 := Finset.add_sum_erase S f hd₀
    have h2 := Finset.add_sum_erase (S.erase d₀) f he_in_er
    dsimp only [S_rem]; linarith
  have hcard : ∀ (P : D → Prop) [DecidablePred P], ((S.filter P).card : ℤ) = ∑ d ∈ S, (if P d then (1 : ℤ) else 0) := by
    intro P _; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard, hcard, hsplit, hsplit]
  have hrem : ∑ d ∈ S_rem, (if (T.flip d₀ hdisj).vert d = v then (1 : ℤ) else 0) =
      ∑ d ∈ S_rem, (if T.vert d = v then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : d ≠ d₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd)
    have hd2 : d ≠ e₀ := Finset.ne_of_mem_erase hd
    change (if (if d = d₀ then T.vert (T.prevF e₀) else if d = e₀ then T.vert (T.prevF d₀) else T.vert d) = v then _ else _) = _
    simp only [hd1, hd2, ↓reduceIte]
  have hv_d₀ : (T.flip d₀ hdisj).vert d₀ = T.vert (T.prevF e₀) := by
    change (if d₀ = d₀ then T.vert (T.prevF e₀) else _) = _; simp
  have hv_e₀ : (T.flip d₀ hdisj).vert e₀ = T.vert (T.prevF d₀) := by
    change (if e₀ = d₀ then _ else if e₀ = e₀ then T.vert (T.prevF d₀) else _) = _; simp [hde.symm]
  have hsym : ∀ a : V, (if a = v then (1 : ℤ) else 0) = (if v = a then 1 else 0) := by
    intro a; by_cases h : a = v
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hrem, hv_d₀, hv_e₀, hsym (T.vert (T.prevF e₀)), hsym (T.vert (T.prevF d₀)),
      hsym (T.vert d₀), hsym (T.vert e₀)]
  ring

end DartTri

end Conjectures.ArxivProblems.TriangularMinusOneAux
