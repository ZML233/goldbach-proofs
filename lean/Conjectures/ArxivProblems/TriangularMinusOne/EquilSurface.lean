import Mathlib.Analysis.Real.Sqrt
import Conjectures.ArxivProblems.TriangularMinusOne.StructConseq
import Conjectures.ArxivProblems.TriangularMinusOne.FiniteChecks

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 5 (`EquilSurface`: exact Eisenstein rigid motions, discrete terminal-arm shoelace
formulas, bridge to `FiniteChecks.walkState`, dart-walks and planar-disk developing theory
`DefectPlane`, Lemma 5.1 edge flips, Lemma 5.3 `minmass` (`P ≥ 2`, `(8, 4)` excluded, and
facial 3-cycles for `P ≤ 3`), and Lemma 5.4 `contour` / `(eq:R)`) for the Erdős–Oler
conjecture proof, following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

/-! ### Exact Eisenstein rigid motions (`EisIso`) and terminal-arm algebra -/

/-- Orientation-preserving Eisenstein lattice isometry `p ↦ rotEis rot p + trans`. -/
structure EisIso where
  rot : Fin 6
  trans : Eis
  deriving DecidableEq

namespace EisIso

/-- Action on Eisenstein lattice points. -/
def apply (g : EisIso) (p : Eis) : Eis := eAdd (rotEis g.rot p) g.trans

/-- Action on developing frames `(pos, dir)`. -/
def applyFrame (g : EisIso) (fr : DevFrame) : DevFrame := (g.apply fr.1, g.rot + fr.2)

/-- Identity isometry. -/
def id : EisIso := ⟨0, (0, 0)⟩

/-- Composition `(g₁ ∘ g₂)(p) = g₁(g₂(p))`. -/
def comp (g₁ g₂ : EisIso) : EisIso :=
  ⟨g₁.rot + g₂.rot, eAdd (rotEis g₁.rot g₂.trans) g₁.trans⟩

/-- Inverse isometry. -/
def inv (g : EisIso) : EisIso :=
  ⟨-g.rot, eNeg (rotEis (-g.rot) g.trans)⟩

/-- Rotation by `ζ^k` centered at `c : Eis`: `p ↦ c + rotEis k (p - c)`. -/
def rotAround (c : Eis) (k : Fin 6) : EisIso :=
  ⟨k, eSub c (rotEis k c)⟩

lemma apply_id (p : Eis) : id.apply p = p := by
  unfold apply id; rw [rotEis_zero, eAdd_zero]

lemma apply_comp (g₁ g₂ : EisIso) (p : Eis) :
    (g₁.comp g₂).apply p = g₁.apply (g₂.apply p) := by
  unfold comp apply
  rw [← rotEis_add, rotEis_eAdd, eAdd_assoc]

lemma applyFrame_comp (g₁ g₂ : EisIso) (fr : DevFrame) :
    (g₁.comp g₂).applyFrame fr = g₁.applyFrame (g₂.applyFrame fr) := by
  unfold applyFrame; refine Prod.ext (apply_comp g₁ g₂ fr.1) ?_
  unfold comp; dsimp only; exact add_assoc _ _ _

lemma applyFrame_stepNextF (g : EisIso) (fr : DevFrame) :
    g.applyFrame (stepNextF fr) = stepNextF (g.applyFrame fr) := by
  rcases fr with ⟨p, k⟩
  unfold applyFrame apply stepNextF
  refine Prod.ext ?_ ?_
  · rw [rotEis_eAdd, unitVec_add, eAdd_assoc, eAdd_comm (unitVec (g.rot + k)) g.trans, ← eAdd_assoc]
  · dsimp only; exact (add_assoc _ _ _).symm

lemma applyFrame_stepTwin (g : EisIso) (fr : DevFrame) :
    g.applyFrame (stepTwin fr) = stepTwin (g.applyFrame fr) := by
  rcases fr with ⟨p, k⟩
  unfold applyFrame apply stepTwin
  refine Prod.ext ?_ ?_
  · rw [rotEis_eAdd, unitVec_add, eAdd_assoc, eAdd_comm (unitVec (g.rot + k)) g.trans, ← eAdd_assoc]
  · dsimp only; exact (add_assoc _ _ _).symm

lemma applyFrame_stepRotV (g : EisIso) (fr : DevFrame) :
    g.applyFrame (stepRotV fr) = stepRotV (g.applyFrame fr) := by
  unfold stepRotV
  rw [applyFrame_stepTwin, applyFrame_stepNextF, applyFrame_stepNextF]

lemma rotAround_apply (c : Eis) (k : Fin 6) (p : Eis) :
    (rotAround c k).apply p = eAdd c (rotEis k (eSub p c)) := by
  rcases c with ⟨cx, cy⟩; rcases p with ⟨px, py⟩
  fin_cases k <;> (ext <;> simp [rotAround, apply, eAdd, eSub, rotEis] <;> ring)

lemma rotAround_apply_self (c : Eis) (k : Fin 6) :
    (rotAround c k).apply c = c := by
  rcases c with ⟨cx, cy⟩
  fin_cases k <;> (ext <;> simp [rotAround, apply, eAdd, eSub, rotEis])

/-- Composing opposite rotations `rotAround a₁ k` and `rotAround a₂ (-k)` yields a pure
translation by `(1 - ζ^k)(a₁ - a₂)`! -/
lemma rotAround_comp_neg (a₁ a₂ : Eis) (k : Fin 6) :
    (rotAround a₁ k).comp (rotAround a₂ (-k)) =
      ⟨0, eSub (eSub a₁ a₂) (rotEis k (eSub a₁ a₂))⟩ := by
  unfold comp rotAround
  have hrot : k + -k = 0 := add_neg_cancel k
  refine congrArg₂ EisIso.mk hrot ?_
  have hsub_rot : ∀ u v : Eis, rotEis k (eSub u v) = eSub (rotEis k u) (rotEis k v) := by
    intro ⟨u1, u2⟩ ⟨v1, v2⟩; fin_cases k <;> (ext <;> simp [eSub, rotEis] <;> ring)
  have hcancel : rotEis k (rotEis (-k) a₂) = a₂ := by
    rw [rotEis_add, add_neg_cancel, rotEis_zero]
  rw [hsub_rot, hcancel, hsub_rot]
  rcases a₁ with ⟨x₁, y₁⟩; rcases a₂ with ⟨x₂, y₂⟩
  rcases rotEis k (x₁, y₁) with ⟨rx₁, ry₁⟩; rcases rotEis k (x₂, y₂) with ⟨rx₂, ry₂⟩
  ext <;> simp [eAdd, eSub] <;> ring

end EisIso

/-- For any nontrivial rotation `k ≠ 0`, `(1 - ζ^k) u = 0 ↔ u = 0`. -/
lemma eSub_rotEis_eq_zero_iff {k : Fin 6} (hk : k ≠ 0) (u : Eis) :
    eSub u (rotEis k u) = (0, 0) ↔ u = (0, 0) := by
  rcases u with ⟨a, b⟩
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    fin_cases k
    · exact absurd rfl hk
    all_goals
      simp only [eSub, rotEis] at h1 h2
      exact Prod.ext (by omega) (by omega)
  · intro h; rw [h]; fin_cases k <;> rfl

/-- Exact squared norms of `(1 - ζ^k) u` for all 6 rotations `k : Fin 6`. -/
lemma eNormSq_eSub_rotEis (u : Eis) :
    eNormSq (eSub u (rotEis 1 u)) = eNormSq u ∧
    eNormSq (eSub u (rotEis 5 u)) = eNormSq u ∧
    eNormSq (eSub u (rotEis 2 u)) = 3 * eNormSq u ∧
    eNormSq (eSub u (rotEis 4 u)) = 3 * eNormSq u ∧
    eNormSq (eSub u (rotEis 3 u)) = 4 * eNormSq u := by
  rcases u with ⟨a, b⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (simp [eNormSq, eSub, rotEis]; ring)

/-- Exact cross products `[a, ζ^k a]` for all 6 rotations `k : Fin 6` (used for terminal-arm signed areas!). -/
lemma eCross_self_rotEis (a : Eis) :
    eCross a (rotEis 0 a) = 0 ∧
    eCross a (rotEis 1 a) = eNormSq a ∧
    eCross a (rotEis 2 a) = eNormSq a ∧
    eCross a (rotEis 3 a) = 0 ∧
    eCross a (rotEis 4 a) = -eNormSq a ∧
    eCross a (rotEis 5 a) = -eNormSq a := by
  rcases a with ⟨x, y⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp [eCross, eNormSq, rotEis]; ring)

/-! ### Exact discrete path shoelace algebra and `FiniteChecks.walkState` bridge -/

/-- Exact signed shoelace sum `∑_i eCross pts[i] pts[i+1]` of a polyline in `Eis`. -/
def pathShoelace : List Eis → ℤ
  | [] => 0
  | [_] => 0
  | p :: q :: rest => eCross p q + pathShoelace (q :: rest)

lemma pathShoelace_append_cons (l₁ l₂ : List Eis) (m : Eis) :
    pathShoelace (l₁ ++ m :: l₂) = pathShoelace (l₁ ++ [m]) + pathShoelace (m :: l₂) := by
  induction l₁ with
  | nil => simp [pathShoelace]
  | cons a rest ih =>
    cases rest with
    | nil => simp [pathShoelace]
    | cons b bs =>
      simp only [List.cons_append, pathShoelace] at ih ⊢
      linarith

lemma pathShoelace_rot (k : Fin 6) (pts : List Eis) :
    pathShoelace (pts.map (rotEis k)) = pathShoelace pts := by
  induction pts with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      simp only [List.map_cons, pathShoelace] at ih ⊢
      rw [eCross_rotEis, ih]

lemma pathShoelace_translate (T : Eis) (p₀ : Eis) (rest : List Eis) :
    pathShoelace ((p₀ :: rest).map (eAdd T)) =
      pathShoelace (p₀ :: rest) + eCross T (eSub ((p₀ :: rest).getLast (List.cons_ne_nil _ _)) p₀) := by
  induction rest generalizing p₀ with
  | nil =>
    simp [pathShoelace, eSub, eCross]
  | cons p₁ bs ih =>
    simp only [List.map_cons, pathShoelace] at ih ⊢
    have hstep : eCross (eAdd T p₀) (eAdd T p₁) = eCross p₀ p₁ + eCross T (eSub p₁ p₀) := by
      rcases T with ⟨tx, ty⟩; rcases p₀ with ⟨x₀, y₀⟩; rcases p₁ with ⟨x₁, y₁⟩
      simp [eCross, eAdd, eSub]; ring
    have hgl : (p₀ :: p₁ :: bs).getLast (List.cons_ne_nil _ _) =
        (p₁ :: bs).getLast (List.cons_ne_nil _ _) := rfl
    rw [hgl, hstep, ih p₁]
    rcases (p₁ :: bs).getLast (List.cons_ne_nil _ _) with ⟨lx, ly⟩
    rcases T with ⟨tx, ty⟩; rcases p₀ with ⟨x₀, y₀⟩; rcases p₁ with ⟨x₁, y₁⟩
    simp [eCross, eSub]; ring

lemma pathShoelace_reverse (pts : List Eis) :
    pathShoelace pts.reverse = -pathShoelace pts := by
  induction pts with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      have hrev : (a :: b :: bs).reverse = (b :: bs).reverse ++ [a] := by simp
      have hne : (b :: bs).reverse ≠ [] := by simp
      set l := (b :: bs).reverse
      have hsplit : l.dropLast ++ [l.getLast hne] = l := List.dropLast_append_getLast hne
      have hlast : l.getLast hne = b := by
        have h1 : l.getLast? = some (l.getLast hne) := List.getLast?_eq_some_getLast hne
        have h2 : l.getLast? = some b := by simp [l, List.getLast?_reverse]
        exact Option.some.inj (h1.symm.trans h2)
      rw [hlast] at hsplit
      rw [hrev, ← hsplit]
      have hcat : (l.dropLast ++ [b]) ++ [a] = l.dropLast ++ b :: [a] := by simp
      rw [hcat, pathShoelace_append_cons, hsplit, ih]
      simp only [pathShoelace, add_zero, eCross_anticomm b a]
      ring

/-- Master discrete terminal-arm shoelace identity (Section 5, Figure 2):
for ANY polyline `pts = p₀ :: rest` ending at `a`, traversing `pts` from `p₀` to `a` and then
returning along the reversed path rotated about `a` by `ζ^k` contributes EXACTLY
`eCross a ((p₀ - a) - rotEis k (p₀ - a))`! -/
theorem terminal_arm_shoelace (k : Fin 6) (p₀ : Eis) (rest : List Eis) :
    let a := (p₀ :: rest).getLast (List.cons_ne_nil _ _)
    pathShoelace (p₀ :: rest) +
      pathShoelace ((p₀ :: rest).reverse.map (EisIso.rotAround a k).apply) =
      eCross a (eSub (rotEis k (eSub p₀ a)) (eSub p₀ a)) := by
  intro a
  set pts := p₀ :: rest
  have hrev_ne : pts.reverse ≠ [] := by simp [pts]
  -- Express `(rotAround a k).apply q = eAdd a (rotEis k (eAdd (eNeg a) q))`!
  have hmap_eq : pts.reverse.map (EisIso.rotAround a k).apply =
      ((pts.reverse.map (eAdd (eNeg a))).map (rotEis k)).map (eAdd a) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun q _ => ?_
    simp only [Function.comp_apply, EisIso.rotAround_apply]
    congr 2; rcases a with ⟨ax, ay⟩; rcases q with ⟨qx, qy⟩
    ext <;> simp [eAdd, eSub, eNeg] <;> ring
  rw [hmap_eq]
  -- Extract first and last elements of `pts.reverse`: first is `a`, last is `p₀`!
  cases hrev : pts.reverse with
  | nil => exact absurd hrev hrev_ne
  | cons r₀ rrest =>
    have hr₀ : r₀ = a := by
      have h1 : pts.reverse.head? = some r₀ := by rw [hrev]; rfl
      rw [List.head?_reverse] at h1
      have h2 : pts.getLast? = some a := List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)
      rw [h2] at h1; exact Option.some.inj h1.symm
    have hrlast : (r₀ :: rrest).getLast (List.cons_ne_nil _ _) = p₀ := by
      have h1 : pts.reverse.getLast? = some ((r₀ :: rrest).getLast (List.cons_ne_nil _ _)) := by
        rw [hrev]; exact List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)
      rw [List.getLast?_reverse] at h1
      simp only [pts, List.head?_cons] at h1
      exact Option.some.inj h1.symm
    have hmap_cons :
        (((r₀ :: rrest).map (eAdd (eNeg a))).map (rotEis k)).map (eAdd a) =
        (rotEis k (eAdd (eNeg a) r₀) :: (rrest.map (eAdd (eNeg a))).map (rotEis k)).map (eAdd a) := by
      simp only [List.map_cons]
    rw [hmap_cons, pathShoelace_translate a]
    -- Compute the getLast of the mapped list:
    have hlast_map :
        (rotEis k (eAdd (eNeg a) r₀) :: (rrest.map (eAdd (eNeg a))).map (rotEis k)).getLast
          (List.cons_ne_nil _ _) = rotEis k (eSub p₀ a) := by
      have h1 : ((r₀ :: rrest).map (fun q => rotEis k (eAdd (eNeg a) q))).getLast
          (by simp) = rotEis k (eAdd (eNeg a) ((r₀ :: rrest).getLast (List.cons_ne_nil _ _))) :=
        List.getLast_map (by simp)
      have heq_l : rotEis k (eAdd (eNeg a) r₀) :: (rrest.map (eAdd (eNeg a))).map (rotEis k) =
          (r₀ :: rrest).map (fun q => rotEis k (eAdd (eNeg a) q)) := by
        simp [List.map_map, Function.comp_def]
      simp only [heq_l, h1, hrlast]
      congr 1; rcases a with ⟨ax, ay⟩; rcases p₀ with ⟨x₀, y₀⟩
      ext <;> simp [eAdd, eSub, eNeg] <;> ring
    have hr₀_zero : rotEis k (eAdd (eNeg a) r₀) = (0, 0) := by
      rw [hr₀]; rcases a with ⟨ax, ay⟩
      have : eAdd (eNeg (ax, ay)) (ax, ay) = (0, 0) := by ext <;> simp [eAdd, eNeg]
      rw [this]; fin_cases k <;> rfl
    rw [hlast_map, hr₀_zero]
    have hrot_cancel :
        pathShoelace ((0, 0) :: (rrest.map (eAdd (eNeg a))).map (rotEis k)) =
          pathShoelace ((r₀ :: rrest).map (eAdd (eNeg a))) := by
      have heq : (0, 0) :: (rrest.map (eAdd (eNeg a))).map (rotEis k) =
          ((r₀ :: rrest).map (eAdd (eNeg a))).map (rotEis k) := by
        rw [List.map_cons, List.map_cons, hr₀_zero]
      rw [heq, pathShoelace_rot]
    rw [hrot_cancel, pathShoelace_translate (eNeg a), hrlast, hr₀]
    have hrev_sh : pathShoelace (a :: rrest) = -pathShoelace pts := by
      rw [← hr₀, ← hrev, pathShoelace_reverse]
    rw [hrev_sh]
    rcases a with ⟨ax, ay⟩; rcases p₀ with ⟨x₀, y₀⟩
    rcases rotEis k (eSub (x₀, y₀) (ax, ay)) with ⟨rx, ry⟩
    simp [eCross, eSub, eNeg]; ring

/-- Closed-slit corollary: when `p₀ = a` (e.g., forced by trivial outer holonomy on a 2-defect
`(7, 5)` or `(8, 4)` triangulation!), the two banks of the slit contribute EXACTLY `0`! -/
theorem terminal_arm_shoelace_closed (k : Fin 6) (p₀ : Eis) (rest : List Eis)
    (hclosed : (p₀ :: rest).getLast (List.cons_ne_nil _ _) = p₀) :
    pathShoelace (p₀ :: rest) +
      pathShoelace ((p₀ :: rest).reverse.map (EisIso.rotAround p₀ k).apply) = 0 := by
  have h := terminal_arm_shoelace k p₀ rest
  dsimp only at h
  rw [hclosed] at h
  have h0 : eSub p₀ p₀ = (0, 0) := by rcases p₀ with ⟨x, y⟩; ext <;> simp [eSub]
  rw [h, h0]
  have hr0 : rotEis k (0, 0) = (0, 0) := by fin_cases k <;> rfl
  rw [hr0]; simp [eSub, eCross]

/-- Root-at-origin corollary (Section 5, p. 11): when `p₀ = (0, 0)`, a terminal arm to `a`
with rotation `ζ^k` contributes `-eCross a (rotEis k a)` (`-eNormSq a` for deg 7/8, `+eNormSq a`
for deg 5/4)! -/
theorem terminal_arm_shoelace_origin (k : Fin 6) (rest : List Eis) :
    let a := ((0, 0) :: rest).getLast (List.cons_ne_nil _ _)
    pathShoelace ((0, 0) :: rest) +
      pathShoelace (((0, 0) :: rest).reverse.map (EisIso.rotAround a k).apply) =
      -eCross a (rotEis k a) := by
  have h := terminal_arm_shoelace k (0, 0) rest
  dsimp only at h ⊢
  rw [h]
  generalize ((0, 0) :: rest).getLast (List.cons_ne_nil _ _) = a
  rcases a with ⟨ax, ay⟩
  fin_cases k <;> (simp [eCross, eSub, rotEis]; ring)

/-- Bridge between `EquilSurfaceBase.unitVec` and `FiniteChecks.dirVec`. -/
lemma unitVec_eq_dirVec (d : Fin 6) : unitVec d = dirVec d := by
  fin_cases d <;> rfl

/-- Build the polyline of `Eis` positions obtained by taking unit steps `dirs : List (Fin 6)`
starting from `p₀ : Eis`. -/
def walkPts (p₀ : Eis) : List (Fin 6) → List Eis
  | [] => [p₀]
  | d :: ds => p₀ :: walkPts (eAdd p₀ (unitVec d)) ds

lemma walkPts_head (p₀ : Eis) (dirs : List (Fin 6)) :
    (walkPts p₀ dirs).head (by cases dirs <;> simp [walkPts]) = p₀ := by
  cases dirs <;> rfl

/-- Exact correspondence between `FiniteChecks.walkFrom` and `(endPos, A + pathShoelace (walkPts p₀ dirs))`! -/
theorem walkFrom_eq_walkPts (p₀ : Eis) (A : ℤ) (dirs : List (Fin 6)) :
    let r := walkFrom (p₀.1, p₀.2, A) dirs
    (r.1, r.2.1) = (walkPts p₀ dirs).getLast (by cases dirs <;> simp [walkPts]) ∧
    r.2.2 = A + pathShoelace (walkPts p₀ dirs) := by
  induction dirs generalizing p₀ A with
  | nil => simp [walkFrom, walkPts, pathShoelace]
  | cons d ds ih =>
    simp only [walkFrom, walkStep, walkPts]
    rw [← unitVec_eq_dirVec d]
    have hstep : (p₀.1 + (unitVec d).1, p₀.2 + (unitVec d).2) = eAdd p₀ (unitVec d) := rfl
    have hcross : p₀.1 * (unitVec d).2 - p₀.2 * (unitVec d).1 =
        eCross p₀ (eAdd p₀ (unitVec d)) := by
      rcases p₀ with ⟨x, y⟩; rcases unitVec d with ⟨u, v⟩; simp [eCross, eAdd]; ring
    have ⟨hpos, harea⟩ := ih (eAdd p₀ (unitVec d)) (A + eCross p₀ (eAdd p₀ (unitVec d)))
    have hne : walkPts (eAdd p₀ (unitVec d)) ds ≠ [] := by cases ds <;> simp [walkPts]
    have hgl : (p₀ :: walkPts (eAdd p₀ (unitVec d)) ds).getLast (List.cons_ne_nil _ _) =
        (walkPts (eAdd p₀ (unitVec d)) ds).getLast hne :=
      List.getLast_cons hne
    have hps : pathShoelace (p₀ :: walkPts (eAdd p₀ (unitVec d)) ds) =
        eCross p₀ (eAdd p₀ (unitVec d)) + pathShoelace (walkPts (eAdd p₀ (unitVec d)) ds) := by
      cases ds with
      | nil => simp [walkPts, pathShoelace]
      | cons d' ds' => simp [walkPts, pathShoelace]
    rw [hcross, hgl, hps]
    dsimp only [eAdd] at hpos harea ⊢
    exact ⟨hpos, by rw [harea]; ring⟩

/-- Specialized bridge from `FiniteChecks.walkState dirs` to `walkPts (0, 0) dirs`. -/
theorem walkState_eq_walkPts (dirs : List (Fin 6)) :
    let r := walkState dirs
    (r.1, r.2.1) = (walkPts (0, 0) dirs).getLast (by cases dirs <;> simp [walkPts]) ∧
    r.2.2 = pathShoelace (walkPts (0, 0) dirs) := by
  have h := walkFrom_eq_walkPts (0, 0) 0 dirs
  dsimp only [walkState] at h ⊢
  simpa using h

/-- Sum of `dartShoelace` along consecutive developed unit-step darts. -/
def walkDartShoelace (p : Eis) : List (Fin 6) → ℤ
  | [] => 0
  | d :: ds => dartShoelace (p, d) + walkDartShoelace (eAdd p (unitVec d)) ds

/-- Exact sum of `dartShoelace` along a list of consecutive developed unit-step darts equals
`pathShoelace (walkPts p₀ dirs)`. -/
lemma sum_dartShoelace_walk (p₀ : Eis) (dirs : List (Fin 6)) :
    walkDartShoelace p₀ dirs = pathShoelace (walkPts p₀ dirs) := by
  induction dirs generalizing p₀ with
  | nil => simp [walkDartShoelace, walkPts, pathShoelace]
  | cons d ds ih =>
    simp only [walkDartShoelace, ih (eAdd p₀ (unitVec d))]
    cases ds with
    | nil => simp [walkPts, pathShoelace, dartShoelace]
    | cons d' ds' => simp [walkPts, pathShoelace, dartShoelace]

/-! ### Combinatorial dart-walks and developing maps -/

/-- Elementary moves on a dart triangulation `DartTri D V`. -/
inductive DartStep
  | nextF : DartStep
  | prevF : DartStep
  | twin  : DartStep
  deriving DecidableEq

/-- Inverse elementary step. -/
def DartStep.inv : DartStep → DartStep
  | .nextF => .prevF
  | .prevF => .nextF
  | .twin  => .twin

/-- Apply one dart step in `T : DartTri D V`. -/
def stepDart {D V : Type*} (T : DartTri D V) (d : D) : DartStep → D
  | .nextF => T.nextF d
  | .prevF => T.prevF d
  | .twin  => T.twin d

/-- Apply one developing-frame step in `DevFrame`. -/
def stepDev (fr : DevFrame) : DartStep → DevFrame
  | .nextF => stepNextF fr
  | .prevF => stepNextF (stepNextF fr)
  | .twin  => stepTwin fr

/-- Execute a list of dart steps in `T`. -/
def walkDart {D V : Type*} (T : DartTri D V) (d : D) : List DartStep → D
  | [] => d
  | s :: ss => walkDart T (stepDart T d s) ss

/-- Execute a list of developing-frame steps. -/
def walkDev (fr : DevFrame) : List DartStep → DevFrame
  | [] => fr
  | s :: ss => walkDev (stepDev fr s) ss

lemma walkDart_append {D V : Type*} (T : DartTri D V) (d : D) (w₁ w₂ : List DartStep) :
    walkDart T d (w₁ ++ w₂) = walkDart T (walkDart T d w₁) w₂ := by
  induction w₁ generalizing d with
  | nil => rfl
  | cons s ss ih => simp [walkDart, ih]

lemma walkDev_append (fr : DevFrame) (w₁ w₂ : List DartStep) :
    walkDev fr (w₁ ++ w₂) = walkDev (walkDev fr w₁) w₂ := by
  induction w₁ generalizing fr with
  | nil => rfl
  | cons s ss ih => simp [walkDev, ih]

lemma stepDev_equivariant (g : EisIso) (fr : DevFrame) (s : DartStep) :
    g.applyFrame (stepDev fr s) = stepDev (g.applyFrame fr) s := by
  cases s with
  | nextF => exact g.applyFrame_stepNextF fr
  | prevF => simp only [stepDev, g.applyFrame_stepNextF]
  | twin  => exact g.applyFrame_stepTwin fr

lemma walkDev_equivariant (g : EisIso) (fr : DevFrame) (w : List DartStep) :
    g.applyFrame (walkDev fr w) = walkDev (g.applyFrame fr) w := by
  induction w generalizing fr with
  | nil => rfl
  | cons s ss ih => simp only [walkDev]; rw [ih, stepDev_equivariant]

/-- One CCW rotation step `[.prevF, .twin]` around the tail vertex (`rotV`). -/
def rotVWalk : List DartStep := [.prevF, .twin]

/-- `n` CCW rotation steps around the tail vertex. -/
def vertLoop (n : ℕ) : List DartStep := (List.replicate n rotVWalk).flatten

lemma walkDart_vertLoop {D V : Type*} (T : DartTri D V) (d : D) (n : ℕ) :
    walkDart T d (vertLoop n) = T.rotV^[n] d := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    unfold vertLoop at ih ⊢
    rw [List.replicate_succ, List.flatten_cons, walkDart_append, ih, Function.iterate_succ_apply]
    rfl

lemma walkDev_vertLoop (fr : DevFrame) (n : ℕ) :
    walkDev fr (vertLoop n) = (fr.1, fr.2 + Fin.ofNat 6 n) := by
  have h1 : ∀ m fr', walkDev fr' (vertLoop m) = stepRotV^[m] fr' := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro fr'
      unfold vertLoop at ih ⊢
      rw [List.replicate_succ, List.flatten_cons, walkDev_append, ih, Function.iterate_succ_apply]
      rfl
  rw [h1, stepRotV_iter]

/-- Stepping along any `frame` respecting `nextF` and `twin` matches `walkDev`. -/
lemma frame_walkDev {D V : Type*} (twin nextF : D → D)
    (frame : D → DevFrame)
    (hnext : ∀ d, frame (nextF d) = stepNextF (frame d))
    (htwin : ∀ d, frame (twin d) = stepTwin (frame d))
    (T : DartTri D V) (hT_tw : T.twin = twin) (hT_nf : T.nextF = nextF)
    (d : D) (w : List DartStep) :
    frame (walkDart T d w) = walkDev (frame d) w := by
  induction w generalizing d with
  | nil => rfl
  | cons s ss ih =>
    simp only [walkDart, walkDev]
    rw [ih]
    cases s with
    | nextF => rw [stepDart, stepDev, hT_nf, hnext]
    | prevF => rw [stepDart, DartTri.prevF, stepDev, hT_nf, hnext, hnext]
    | twin  => rw [stepDart, stepDev, hT_tw, htwin]

/-! ### Lemma 5.3 Part 2 (`minmass` facial 3-cycles for `P ≤ 3`) -/

/-- Lemma 5.3 (`minmass`, second assertion): in ANY simple plane triangulation with
minimum degree `≥ 4` and total positive excess `P ≤ 3`, EVERY simple 3-cycle `[u, v, w]`
encloses NO interior vertices (`intV = ∅`, hence is facial)! -/
theorem simple_three_cycle_empty_interior {D V : Type*}
    (G : PlaneTri D V) (hdeg4 : ∀ v, 4 ≤ G.deg v) (hP3 : G.totalP ≤ 3)
    {C : List V} (hlen : C.length = 3)
    {intV : Finset V} {e_i : ℕ}
    (heuler : ∑ v ∈ intV, (G.deg v : ℤ) = 3 * (intV.card : ℤ) + (C.length : ℤ) - 3 + (e_i : ℤ))
    (ht1 : intV.card = 1 → e_i = 0)
    (ht2 : intV.card = 2 → e_i ≤ 1)
    (ht3 : 3 ≤ intV.card → e_i ≤ 3 * intV.card - 6) :
    intV = ∅ := by
  rw [hlen] at heuler
  by_contra hne
  have hpos : 1 ≤ intV.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  by_cases hc1 : intV.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc1
    have he0 := ht1 (Finset.card_singleton x)
    have h4 := hdeg4 x
    simp only [Finset.sum_singleton, Finset.card_singleton, he0] at heuler
    omega
  · by_cases hc2 : intV.card = 2
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc2
      have he1 := ht2 (Finset.card_pair hxy)
      have hx4 := hdeg4 x; have hy4 := hdeg4 y
      rw [Finset.sum_pair hxy, Finset.card_pair hxy] at heuler
      omega
    · have hc3 : 3 ≤ intV.card := by omega
      have hei := ht3 hc3
      -- `∑_{v ∈ intV} (6 - deg v) = 3 * t - e_i ≥ 6`, while `≤ totalN = totalP ≤ 3`!
      have hsum_neg : ∑ v ∈ intV, (6 - (G.deg v : ℤ)) = 3 * (intV.card : ℤ) - (e_i : ℤ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        push_cast at heuler
        linarith
      have hle_negExc : ∑ v ∈ intV, (6 - (G.deg v : ℤ)) ≤ (G.totalN : ℤ) := by
        have hstep1 : ∑ v ∈ intV, (6 - (G.deg v : ℤ)) ≤ ∑ v ∈ intV, (G.negExc v : ℤ) :=
          Finset.sum_le_sum fun v _ => by unfold PlaneTri.negExc; omega
        have hstep2 : ∑ v ∈ intV, (G.negExc v : ℤ) ≤ ∑ v ∈ intV ∪ G.suppV, (G.negExc v : ℤ) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => Nat.cast_nonneg _)
        have hstep3 : ∑ v ∈ intV ∪ G.suppV, (G.negExc v : ℤ) = ∑ v ∈ G.suppV, (G.negExc v : ℤ) := by
          symm; apply Finset.sum_subset Finset.subset_union_right
          intro v _ hv
          have hd6 := G.deg_eq_six_of_notMem v hv
          unfold PlaneTri.negExc; omega
        unfold PlaneTri.totalN; rw [Nat.cast_sum]
        linarith
      have hPN := G.totalP_eq_totalN
      omega

/-! ### Defect planes (`DefectPlane`), edge flips (Lemma 5.1), and contour theorems (Lemmas 5.3–5.4) -/

/-- A combinatorial plane triangulation with standard equilateral lattice exterior and a
two-face deficit (`R² - 2` faces inside any sufficiently large standard lattice triangle of
side `R`), equipped with flat development on exterior annuli and slit-cut disks and closure
under valid edge flips (Lemma 5.1).

This interface is:
1. Instantiated from the physical disk extension in `BoundaryDisk.lean` (Proposition 2.8);
2. Sufficient to prove Lemma 5.3 (`P ≥ 2`, `(8, 4)` impossible, and facial 3-cycles for `P ≤ 3`,
   WITHOUT Dress's theorem!), Lemma 5.4 (`contour` / `(eq:R)`), and all Sections 6–8 structural
   theorems. -/
structure DefectPlane (D V : Type*) extends PlaneTri D V where
  /-- Standard lattice-triangle outer disk containing any prescribed finite dart set `F₀`
  and all darts incident to `suppV`, with `R² - 2` faces (`3 * (R² - 2)` darts) and
  outer-boundary shoelace sum `R²`. -/
  large_disk : ∀ (F₀ : Finset D), ∃ (R : ℕ) (DiskD : Finset D) (bdryFrame : D → DevFrame),
    2 ≤ R ∧
    F₀ ⊆ DiskD ∧
    (∀ d ∈ DiskD, T.nextF d ∈ DiskD) ∧
    (∀ d : D, T.vert d ∈ suppV → d ∈ DiskD ∧ T.twin d ∈ DiskD) ∧
    DiskD.card = 3 * (R ^ 2 - 2) ∧
    (∑ d ∈ DiskD.filter (fun d => T.twin d ∉ DiskD), dartShoelace (bdryFrame d) = (R ^ 2 : ℤ)) ∧
    -- (A) Connected strict interior of `DiskD` for any two strictly interior vertices:
    (∀ u v : V,
      (∀ d : D, T.vert d = u → d ∈ DiskD ∧ T.twin d ∈ DiskD) →
      (∀ d : D, T.vert d = v → d ∈ DiskD ∧ T.twin d ∈ DiskD) →
      u ≠ v →
      ∃ (path : List D) (hne : path ≠ []),
        (∀ e ∈ path, e ∈ DiskD ∧ T.twin e ∈ DiskD ∧
          (∀ d : D, T.vert d = T.vert e → d ∈ DiskD ∧ T.twin d ∈ DiskD) ∧
          (∀ d : D, T.vert d = T.head e → d ∈ DiskD ∧ T.twin d ∈ DiskD)) ∧
        T.vert (path.head hne) = u ∧ T.head (path.getLast hne) = v ∧
        ∀ i : Fin (path.length - 1),
          T.head (path[i.val]'(by omega)) = T.vert (path[i.val + 1]'(by omega))) ∧
    -- (B) Exterior annulus development: for any `nextF`-closed, vertex-connected, hole-free
    -- subdisk `K ⊆ DiskD` strictly interior to `DiskD` containing every exceptional vertex
    -- (`deg v ≠ 6 → ∃ d ∈ K, T.vert d = v`), `DiskD \ K` has a single-valued flat
    -- development agreeing with `bdryFrame` on `∂DiskD`!
    (∀ K : Finset D, K ⊆ DiskD → (∀ d ∈ K, T.nextF d ∈ K) →
      (∀ d ∈ K, ∀ e : D, T.vert e = T.vert d → e ∈ DiskD ∧ T.twin e ∈ DiskD) →
      (∀ α : V → ℤ, (∀ d ∈ K, α (T.head d) = α (T.vert d)) → ∃ c₁ : ℤ, ∀ d ∈ K, α (T.vert d) = c₁) →
      (∀ U : Finset D, U ⊆ DiskD \ K → (∀ d ∈ U, T.nextF d ∈ U) →
        (∀ d ∈ U, T.twin d ∈ DiskD) → (∀ d ∈ U, T.twin d ∉ K → T.twin d ∈ U) → U = ∅) →
      (∀ v : V, deg v ≠ 6 → ∃ d ∈ K, T.vert d = v) →
      ∃ frame : D → DevFrame,
        (∀ d ∈ DiskD \ K, frame (T.nextF d) = stepNextF (frame d)) ∧
        (∀ d ∈ DiskD \ K, T.twin d ∈ DiskD \ K → frame (T.twin d) = stepTwin (frame d)) ∧
        (∀ d ∈ DiskD, T.twin d ∉ DiskD → frame d = bdryFrame d)) ∧
    -- (D) Dual connectivity of `DiskD` (no proper `nextF`- and interior-`twin`-closed subset disjoint from `∂DiskD`):
    (∀ U : Finset D, U ⊆ DiskD → (∀ d ∈ U, T.nextF d ∈ U) →
      (∀ d ∈ U, T.twin d ∈ DiskD) → (∀ d ∈ U, T.twin d ∈ U) → U = ∅) ∧
    -- (C) Single-slit development: when all exceptional vertices are among `{X, A}` joined by
    -- a simple dart-path `slit` strictly inside `DiskD`, cutting `DiskD` along `slit` yields
    -- a single-valued flat development `frame` on `DiskD` matching `bdryFrame` on `∂DiskD`,
    -- with the two banks of `slit` related by `rotAround pA (-Fin.ofNat 6 (deg A))` and
    -- trivial outer holonomy `(rotAround pX (-deg X)) ∘ (rotAround pA (-deg A)) = id`!
    (∀ (X A : V) (slit : List D) (hne : slit ≠ []),
      X ≠ A →
      (∀ v : V, v ≠ X → v ≠ A → deg v = 6) →
      (∀ e ∈ slit, e ∈ DiskD ∧ T.twin e ∈ DiskD ∧
        (∀ d : D, T.vert d = T.vert e → d ∈ DiskD ∧ T.twin d ∈ DiskD) ∧
        (∀ d : D, T.vert d = T.head e → d ∈ DiskD ∧ T.twin d ∈ DiskD)) →
      (slit.map T.vert).Nodup →
      (∀ e ∈ slit, T.vert e ≠ A) →
      T.vert (slit.head hne) = X →
      T.head (slit.getLast hne) = A →
      (∀ i : Fin (slit.length - 1),
        T.head (slit[i.val]'(by omega)) = T.vert (slit[i.val + 1]'(by omega))) →
      ∃ (frame : D → DevFrame) (pX pA : Eis),
        (∀ d ∈ DiskD, frame (T.nextF d) = stepNextF (frame d)) ∧
        (∀ d ∈ DiskD, T.twin d ∈ DiskD → d ∉ slit → T.twin d ∉ slit →
          frame (T.twin d) = stepTwin (frame d)) ∧
        (∀ d ∈ DiskD, T.twin d ∉ DiskD → frame d = bdryFrame d) ∧
        (∀ e ∈ slit, frame (T.twin e) =
          (EisIso.rotAround pA (-Fin.ofNat 6 (deg A))).applyFrame (stepTwin (frame e))) ∧
        (∀ i : Fin (slit.length - 1),
          (stepTwin (frame (slit[i.val]'(by omega)))).1 = (frame (slit[i.val + 1]'(by omega))).1) ∧
        (frame (slit.head hne)).1 = pX ∧
        (stepTwin (frame (slit.getLast hne))).1 = pA ∧
        (EisIso.rotAround pX (-Fin.ofNat 6 (deg X))).comp
          (EisIso.rotAround pA (-Fin.ofNat 6 (deg A))) = EisIso.id)

namespace DefectPlane

variable {D V : Type*}

/-- Helper: extract a simple vertex-disjoint dart path from `X` to `A` satisfying any dart predicate `P_edge`. -/
lemma exists_simple_path_of_connected {V D : Type*} (T : DartTri D V) (P_edge : D → Prop)
    {X A : V} (hXA : X ≠ A)
    (hreach : ∃ (path : List D) (hne : path ≠ []), (∀ e ∈ path, P_edge e) ∧
      T.vert (path.head hne) = X ∧ T.head (path.getLast hne) = A ∧
      ∀ i : Fin (path.length - 1),
        T.head (path[i.val]'(by omega)) = T.vert (path[i.val + 1]'(by omega))) :
    ∃ (slit : List D) (hne : slit ≠ []),
      (∀ e ∈ slit, P_edge e) ∧
      (slit.map T.vert).Nodup ∧
      (∀ e ∈ slit, T.vert e ≠ A) ∧
      T.vert (slit.head hne) = X ∧
      T.head (slit.getLast hne) = A ∧
      ∀ i : Fin (slit.length - 1),
        T.head (slit[i.val]'(by omega)) = T.vert (slit[i.val + 1]'(by omega)) := by
  have hP : ∃ n : ℕ, ∃ (path : List D) (hne : path ≠ []), path.length = n ∧
      (∀ e ∈ path, P_edge e) ∧
      T.vert (path.head hne) = X ∧ T.head (path.getLast hne) = A ∧
      ∀ i : Fin (path.length - 1),
        T.head (path[i.val]'(by omega)) = T.vert (path[i.val + 1]'(by omega)) := by
    obtain ⟨p, h1, h2, h3, h4, h5⟩ := hreach
    exact ⟨p.length, p, h1, rfl, h2, h3, h4, h5⟩
  obtain ⟨slit, hne, hlen, hin, hhd, hlt, hchain⟩ := Nat.find_spec hP
  have hmin : ∀ (p : List D) (hpne : p ≠ []), p.length < slit.length →
      (∀ e ∈ p, P_edge e) →
      T.vert (p.head hpne) = X → T.head (p.getLast hpne) = A →
      (∀ i : Fin (p.length - 1),
        T.head (p[i.val]'(by omega)) = T.vert (p[i.val + 1]'(by omega))) → False := by
    intro p hpne hlt_len hpin hphd hplt hpch
    exact Nat.find_min hP (hlen ▸ hlt_len) ⟨p, hpne, rfl, hpin, hphd, hplt, hpch⟩
  have hnodup : (slit.map T.vert).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    apply Fin.ext; dsimp only
    by_contra hij
    wlog hlt_ij : i < j generalizing i j
    · exact this j hj i hi heq.symm (Ne.symm hij) (by omega)
    have hi_len : i < slit.length := by simpa using hi
    have hj_len : j < slit.length := by simpa using hj
    have hveq : T.vert slit[i] = T.vert slit[j] := by simpa using heq
    let p := slit.take i ++ slit.drop j
    have hp_len : p.length = i + (slit.length - j) := by
      simp [p, List.length_take, List.length_drop, Nat.min_eq_left (le_of_lt hi_len)]
    have hp_lt : p.length < slit.length := by omega
    have hp_ne : p ≠ [] := by intro h; rw [h] at hp_len; simp at hp_len; omega
    have hp_in : ∀ e ∈ p, P_edge e := by
      intro e he
      rcases List.mem_append.mp he with h1 | h2
      · exact hin e (List.mem_of_mem_take h1)
      · exact hin e (List.mem_of_mem_drop h2)
    have hp_get : ∀ k (hk : k < p.length),
        p[k] = if hki : k < i then slit[k]'(by omega) else slit[j + (k - i)]'(by omega) := by
      intro k hk
      dsimp only [p]
      have htk_len : (slit.take i).length = i := by simp [Nat.min_eq_left (le_of_lt hi_len)]
      by_cases hki : k < i
      · rw [List.getElem_append_left (by omega), List.getElem_take]; simp [hki]
      · rw [List.getElem_append_right (by omega), List.getElem_drop]; simp [hki, htk_len]
    have hp_hd : T.vert (p.head hp_ne) = X := by
      rw [List.head_eq_getElem_zero, hp_get 0 (by omega)]
      split_ifs with h0
      · rw [← List.head_eq_getElem_zero hne]; exact hhd
      · have hi0 : i = 0 := by omega
        subst hi0; simp only [Nat.sub_zero, add_zero]
        rw [← hveq, ← List.head_eq_getElem_zero hne]; exact hhd
    have hp_last : T.head (p.getLast hp_ne) = A := by
      rw [List.getLast_eq_getElem, hp_get (p.length - 1) (by omega)]
      have hge : ¬ (p.length - 1 < i) := by omega
      simp only [hge, ↓reduceDIte]
      have heq_idx : j + (p.length - 1 - i) = slit.length - 1 := by omega
      simp only [heq_idx]
      rw [← List.getLast_eq_getElem hne]; exact hlt
    have hp_ch : ∀ k : Fin (p.length - 1),
        T.head (p[k.val]'(by omega)) = T.vert (p[k.val + 1]'(by omega)) := by
      intro ⟨k, hk⟩
      rw [hp_get k (by omega), hp_get (k + 1) (by omega)]
      by_cases hk1 : k + 1 < i
      · have hk0 : k < i := by omega
        simp only [hk0, hk1, ↓reduceDIte]
        exact hchain ⟨k, by omega⟩
      · by_cases hk0 : k < i
        · have hkeq : k + 1 = i := by omega
          have hsub0 : k + 1 - i = 0 := by omega
          simp only [hk0, hk1, ↓reduceDIte, hsub0, add_zero]
          rw [← hveq]
          have := hchain ⟨k, by omega⟩
          simpa only [hkeq] using this
        · simp only [hk0, hk1, ↓reduceDIte]
          have h1 : j + (k + 1 - i) = j + (k - i) + 1 := by omega
          simp only [h1]
          exact hchain ⟨j + (k - i), by omega⟩
    exact hmin p hp_ne hp_lt hp_in hp_hd hp_last hp_ch
  have hnoA : ∀ e ∈ slit, T.vert e ≠ A := by
    intro e he hA_eq
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    by_cases hk0 : k = 0
    · subst hk0
      have : T.vert (slit.head hne) = A := by rwa [List.head_eq_getElem_zero]
      exact hXA (hhd.symm.trans this)
    · let p := slit.take k
      have hp_len : p.length = k := by simp [p, Nat.min_eq_left (le_of_lt hk)]
      have hp_lt : p.length < slit.length := by omega
      have hp_ne : p ≠ [] := by intro h; rw [h] at hp_len; simp at hp_len; omega
      have hp_in : ∀ d ∈ p, P_edge d := fun d hd => hin d (List.mem_of_mem_take hd)
      have hp_hd : T.vert (p.head hp_ne) = X := by
        rw [List.head_eq_getElem_zero]; simp only [p, List.getElem_take]
        rw [← List.head_eq_getElem_zero hne]; exact hhd
      have hp_last : T.head (p.getLast hp_ne) = A := by
        rw [List.getLast_eq_getElem]; simp only [p, List.getElem_take, hp_len]
        have := hchain ⟨k - 1, by omega⟩
        simp only [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this
        exact this.trans hA_eq
      have hp_ch : ∀ j : Fin (p.length - 1),
          T.head (p[j.val]'(by omega)) = T.vert (p[j.val + 1]'(by omega)) := by
        intro ⟨j, hj⟩
        simp only [p, List.getElem_take]
        exact hchain ⟨j, by omega⟩
      exact hmin p hp_ne hp_lt hp_in hp_hd hp_last hp_ch
  exact ⟨slit, hne, hin, hnodup, hnoA, hhd, hlt, hchain⟩

/-- **Lemma 5.3 Part 1a (`P ≠ 0`)**: No `DefectPlane` can be all-regular (`P = 0`)! -/
theorem totalP_ne_zero (G : DefectPlane D V) : G.toPlaneTri.totalP ≠ 0 := by
  intro hP0
  have hN0 : G.toPlaneTri.totalN = 0 := G.toPlaneTri.totalP_eq_totalN.symm.trans hP0
  have hall6 : ∀ v : V, G.deg v = 6 := by
    intro v
    by_cases hv : v ∈ G.suppV
    · have hp : G.toPlaneTri.posExc v = 0 := by
        have hle := Finset.single_le_sum (f := G.toPlaneTri.posExc) (fun _ _ => Nat.zero_le _) hv
        unfold PlaneTri.totalP at hP0; omega
      have hn : G.toPlaneTri.negExc v = 0 := by
        have hle := Finset.single_le_sum (f := G.toPlaneTri.negExc) (fun _ _ => Nat.zero_le _) hv
        unfold PlaneTri.totalN at hN0; omega
      unfold PlaneTri.posExc at hp; unfold PlaneTri.negExc at hn; omega
    · exact G.deg_eq_six_of_notMem v hv
  obtain ⟨R, DiskD, bdryFrame, hR2, _, hclosed, _, hcard, hbdry_sum, _, hdev_ext, hdual_conn, _⟩ := G.large_disk ∅
  obtain ⟨frame, hnf, htw, hbd⟩ := hdev_ext ∅ (Finset.empty_subset _) (by simp) (by simp)
    (fun _ _ => ⟨0, by simp⟩)
    (fun U hUsub hUnf hUint hUtw =>
      hdual_conn U (Finset.Subset.trans hUsub Finset.sdiff_subset) hUnf hUint
        (fun d hd => hUtw d hd (Finset.notMem_empty _)))
    (fun v hv => absurd (hall6 v) hv)
  have hgreen := discrete_greens_theorem G.T.twin G.T.nextF G.T.twin_invol G.T.nextF_cube
    G.T.nextF_ne (fun d h => G.T.nextF_ne d (by have := congrArg G.T.nextF h; rw [G.T.nextF_cube] at this; exact this.symm))
    DiskD hclosed frame
    (fun d hd => hnf d (Finset.mem_sdiff.mpr ⟨hd, Finset.notMem_empty d⟩))
    (fun d hd htd => htw d (Finset.mem_sdiff.mpr ⟨hd, Finset.notMem_empty d⟩)
      (Finset.mem_sdiff.mpr ⟨htd, Finset.notMem_empty _⟩))
  have hsum_eq : ∑ d ∈ DiskD.filter (fun d => G.T.twin d ∉ DiskD), dartShoelace (frame d) = (R ^ 2 : ℤ) := by
    rw [← hbdry_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have ⟨hd1, hd2⟩ := Finset.mem_filter.mp hd
    rw [hbd d hd1 hd2]
  rw [hsum_eq, hcard] at hgreen
  have hR_sq : 4 ≤ R ^ 2 := by nlinarith
  have hsub : ((3 * (R ^ 2 - 2) : ℕ) : ℤ) = 3 * (R ^ 2 : ℤ) - 6 := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ R ^ 2)]; push_cast; ring
  omega

/-- **Lemma 5.3 Part 1b + Lemma 6.1 (`no_two_defect_pair`)**: No `DefectPlane` can have ONLY
two exceptional vertices `X ≠ A` with `Fin.ofNat 6 (deg X) ≠ 0` and `deg X + deg A = 12`
(simultaneously excluding `(7, 5)` (`P = 1`) AND `(8, 4)` WITHOUT Dress's theorem!!). -/
theorem no_two_defect_pair (G : DefectPlane D V) {X A : V} (hXA : X ≠ A)
    (honly : ∀ v : V, v ≠ X → v ≠ A → G.deg v = 6)
    (hdegX_ne : Fin.ofNat 6 (G.deg X) ≠ 0)
    (hsum12 : G.deg X + G.deg A = 12) : False := by
  obtain ⟨dX, hdX⟩ := G.exists_dart X
  obtain ⟨dA, hdA⟩ := G.exists_dart A
  obtain ⟨R, DiskD, bdryFrame, hR2, _, hclosed, hsupp, hcard, hbdry_sum, hreach, _, _, hdev_slit⟩ :=
    G.large_disk {dX, dA}
  have hX_supp : X ∈ G.suppV := by
    by_contra hnot
    have h6 := G.deg_eq_six_of_notMem X hnot
    exact hdegX_ne (by rw [h6]; decide)
  have hA_supp : A ∈ G.suppV := by
    by_contra hnot
    have h6 := G.deg_eq_six_of_notMem A hnot
    have hX6 : G.deg X = 6 := by omega
    exact hdegX_ne (by rw [hX6]; decide)
  have hX_in : ∀ d : D, G.T.vert d = X → d ∈ DiskD ∧ G.T.twin d ∈ DiskD :=
    fun d hd => hsupp d (hd.symm ▸ hX_supp)
  have hA_in : ∀ d : D, G.T.vert d = A → d ∈ DiskD ∧ G.T.twin d ∈ DiskD :=
    fun d hd => hsupp d (hd.symm ▸ hA_supp)
  obtain ⟨slit, hne, hin, hnodup, hnoA, hhd, hlt, hchain⟩ :=
    exists_simple_path_of_connected G.T
      (fun e => e ∈ DiskD ∧ G.T.twin e ∈ DiskD ∧
        (∀ d : D, G.T.vert d = G.T.vert e → d ∈ DiskD ∧ G.T.twin d ∈ DiskD) ∧
        (∀ d : D, G.T.vert d = G.T.head e → d ∈ DiskD ∧ G.T.twin d ∈ DiskD))
      hXA (hreach X A hX_in hA_in hXA)
  obtain ⟨frame, pX, pA, hnf, htw_off, hbd, hbank, hlink, hpX, hpA, hhol⟩ :=
    hdev_slit X A slit hne hXA honly hin hnodup hnoA hhd hlt hchain
  -- Step 1: Trivial outer holonomy forces `pX = pA`!
  have hnegX_ne : -(Fin.ofNat 6 (G.deg X)) ≠ 0 := by
    intro h; apply hdegX_ne; exact neg_eq_zero.mp h
  have hk_neg : -Fin.ofNat 6 (G.deg A) = -(-Fin.ofNat 6 (G.deg X)) := by
    rw [neg_neg]
    apply Fin.ext
    have hX6 : G.deg X % 6 ≠ 0 := by
      intro h0; apply hdegX_ne; apply Fin.ext; simp [h0]
    have hA6 : G.deg A % 6 ≠ 0 := by omega
    have hA_ne : Fin.ofNat 6 (G.deg A) ≠ 0 := by
      intro h; apply hA6; have := congrArg Fin.val h; simpa using this
    simp only [Fin.val_neg, Fin.val_ofNat, hA_ne, ↓reduceIte]
    omega
  rw [hk_neg, EisIso.rotAround_comp_neg] at hhol
  have htrans0 : eSub (eSub pX pA) (rotEis (-Fin.ofNat 6 (G.deg X)) (eSub pX pA)) = (0, 0) :=
    congrArg EisIso.trans hhol
  have hsub0 : eSub pX pA = (0, 0) := (eSub_rotEis_eq_zero_iff hnegX_ne _).mp htrans0
  have hpX_eq_pA : pX = pA := by
    rcases pX with ⟨x1, y1⟩; rcases pA with ⟨x2, y2⟩
    have h1 := congrArg Prod.fst hsub0; have h2 := congrArg Prod.snd hsub0
    simp only [eSub] at h1 h2; exact Prod.ext (by omega) (by omega)
  -- Step 2: Sum `dartShoelace (frame d)` over `DiskD`:
  -- Total `3 * ∑_{d ∈ DiskD} dartShoelace (frame d) = DiskD.card = 3 * (R² - 2)`.
  have htotal : 3 * ∑ d ∈ DiskD, dartShoelace (frame d) = (DiskD.card : ℤ) := by
    have hsum1 : ∑ d ∈ DiskD, dartShoelace (frame (G.T.nextF d)) = ∑ d ∈ DiskD, dartShoelace (frame d) := by
      refine Finset.sum_nbij G.T.nextF (fun d hd => hclosed d hd) ?_ ?_ (fun _ _ => rfl)
      · intro a _ b _ h; have := congrArg G.T.prevF h; rwa [G.T.prevF_nextF, G.T.prevF_nextF] at this
      · intro b hb; exact ⟨G.T.prevF b, hclosed _ (hclosed b hb), G.T.nextF_prevF b⟩
    have hsum2 : ∑ d ∈ DiskD, dartShoelace (frame (G.T.prevF d)) = ∑ d ∈ DiskD, dartShoelace (frame d) := by
      refine Finset.sum_nbij G.T.prevF (fun d hd => hclosed _ (hclosed d hd)) ?_ ?_ (fun _ _ => rfl)
      · intro a _ b _ h; have := congrArg G.T.nextF h; rwa [G.T.nextF_prevF, G.T.nextF_prevF] at this
      · intro b hb; exact ⟨G.T.nextF b, hclosed b hb, G.T.prevF_nextF b⟩
    have h3 : 3 * ∑ d ∈ DiskD, dartShoelace (frame d) =
        ∑ d ∈ DiskD, (dartShoelace (frame d) + dartShoelace (frame (G.T.nextF d)) +
          dartShoelace (frame (G.T.prevF d))) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum1, hsum2]; ring
    rw [h3]
    have hconst : ∑ d ∈ DiskD, (dartShoelace (frame d) + dartShoelace (frame (G.T.nextF d)) +
        dartShoelace (frame (G.T.prevF d))) = ∑ _d ∈ DiskD, (1 : ℤ) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      unfold DartTri.prevF
      rw [hnf (G.T.nextF d) (hclosed d hd), hnf d hd]
      exact dartShoelace_face (frame d)
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Step 3: Partition `DiskD` into `∂DiskD` (sum `= R²`), off-slit interior darts (sum `= 0`),
  -- and the two banks `slit` + `slit.map T.twin` (sum `= 0` by `terminal_arm_shoelace_closed`!)!
  have hslit_nodup : slit.Nodup := List.Nodup.of_map G.T.vert hnodup
  have hslit_disj_twin : ∀ e ∈ slit, G.T.twin e ∉ slit := by
    intro e he hte
    -- `T.vert (twin e) = T.head e`, which is either `A` (impossible by `hnoA`) or `T.vert (slit[i+1])`!
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    by_cases hlast : i = slit.length - 1
    · have hheadA : G.T.vert (G.T.twin slit[i]) = A := by
        have h1 : slit[i] = slit.getLast hne := by
          rw [List.getLast_eq_getElem]; congr 1
        rw [h1]; exact hlt
      exact hnoA _ hte hheadA
    · have hhead_next : G.T.vert (G.T.twin slit[i]) = G.T.vert (slit[i + 1]'(by omega)) :=
        hchain ⟨i, by omega⟩
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hte
      have hveq : (slit.map G.T.vert)[j]'(by simp [hj]) = (slit.map G.T.vert)[i + 1]'(by simp; omega) := by
        simp only [List.getElem_map]; rw [hjeq]; exact hhead_next
      have hji : j = i + 1 := by
        have hinj := List.nodup_iff_injective_getElem.mp hnodup
        have hfin : (⟨j, by simp [hj]⟩ : Fin (slit.map G.T.vert).length) =
            ⟨i + 1, by simp; omega⟩ := hinj hveq
        exact congrArg Fin.val hfin
      subst hji
      -- Then `slit[i+1] = T.twin slit[i]`, so `T.head slit[i+1] = T.vert slit[i]`!
      by_cases hlast2 : i + 1 = slit.length - 1
      · have hA : G.T.vert slit[i] = A := by
          have h1 : slit[i + 1]'(by omega) = slit.getLast hne := by
            rw [List.getLast_eq_getElem]; congr 1
          have h2 : G.T.head (slit[i + 1]'(by omega)) = G.T.vert slit[i] := by
            rw [hjeq]; unfold DartTri.head; rw [G.T.twin_invol]
          rw [← h2, h1]; exact hlt
        exact hnoA _ (List.getElem_mem hi) hA
      · have hback : G.T.vert (slit[i + 2]'(by omega)) = G.T.vert slit[i] := by
          have h1 := (hchain ⟨i + 1, by omega⟩).symm
          rw [hjeq] at h1; unfold DartTri.head at h1; rw [G.T.twin_invol] at h1; exact h1
        have hveq2 : (slit.map G.T.vert)[i + 2]'(by simp; omega) = (slit.map G.T.vert)[i]'(by simp [hi]) := by
          simp only [List.getElem_map]; exact hback
        have hfin2 : (⟨i + 2, by simp; omega⟩ : Fin (slit.map G.T.vert).length) =
            ⟨i, by simp [hi]⟩ := (List.nodup_iff_injective_getElem.mp hnodup) hveq2
        have := congrArg Fin.val hfin2
        dsimp only at this
        omega
  set S_bdry := DiskD.filter (fun d => G.T.twin d ∉ DiskD)
  set S_slit := slit.toFinset ∪ (slit.map G.T.twin).toFinset
  set S_int := (DiskD.filter (fun d => G.T.twin d ∈ DiskD)) \ S_slit
  have hS_slit_sub : S_slit ⊆ DiskD.filter (fun d => G.T.twin d ∈ DiskD) := by
    intro d hd
    simp only [S_slit, Finset.mem_union, List.mem_toFinset, List.mem_map] at hd
    rcases hd with hd | ⟨e, he, rfl⟩
    · exact Finset.mem_filter.mpr ⟨(hin d hd).1, (hin d hd).2.1⟩
    · exact Finset.mem_filter.mpr ⟨(hin e he).2.1, by rw [G.T.twin_invol]; exact (hin e he).1⟩
  have hbdry_sum' : ∑ d ∈ S_bdry, dartShoelace (frame d) = (R ^ 2 : ℤ) := by
    rw [← hbdry_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have ⟨hd1, hd2⟩ := Finset.mem_filter.mp hd; rw [hbd d hd1 hd2]
  have hint_zero : ∑ d ∈ S_int, dartShoelace (frame d) = 0 := by
    have htw_mem : ∀ d ∈ S_int, G.T.twin d ∈ S_int := by
      intro d hd
      simp only [S_int, S_slit, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_union,
                 List.mem_toFinset, List.mem_map, not_or] at hd ⊢
      refine ⟨⟨hd.1.2, by rw [G.T.twin_invol]; exact hd.1.1⟩, ?_, ?_⟩
      · intro ht; exact hd.2.2 ⟨G.T.twin d, ht, G.T.twin_invol d⟩
      · rintro ⟨e, he, hte⟩
        have : e = d := by have := congrArg G.T.twin hte; rwa [G.T.twin_invol, G.T.twin_invol] at this
        exact hd.2.1 (this ▸ he)
    have hflip : ∑ d ∈ S_int, dartShoelace (frame (G.T.twin d)) = ∑ d ∈ S_int, dartShoelace (frame d) := by
      refine Finset.sum_nbij G.T.twin htw_mem ?_ ?_ (fun _ _ => rfl)
      · intro a _ b _ h; have := congrArg G.T.twin h; rwa [G.T.twin_invol, G.T.twin_invol] at this
      · intro b hb; exact ⟨G.T.twin b, Finset.mem_coe.mpr (htw_mem b (Finset.mem_coe.mp hb)), G.T.twin_invol b⟩
    have hneg : ∑ d ∈ S_int, dartShoelace (frame (G.T.twin d)) = -∑ d ∈ S_int, dartShoelace (frame d) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      simp only [S_int, S_slit, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_union,
                 List.mem_toFinset, List.mem_map, not_or] at hd
      have hnot_tw : G.T.twin d ∉ slit := fun ht => hd.2.2 ⟨G.T.twin d, ht, G.T.twin_invol d⟩
      rw [htw_off d hd.1.1 hd.1.2 hd.2.1 hnot_tw, dartShoelace_twin]
    linarith
  -- Step 4: The two banks of `slit` sum to `0` by `terminal_arm_shoelace_closed`!
  have hslit_zero : ∑ d ∈ S_slit, dartShoelace (frame d) = 0 := by
    have hdisj : Disjoint slit.toFinset (slit.map G.T.twin).toFinset := by
      rw [Finset.disjoint_left]; intro d h1 h2
      rw [List.mem_toFinset] at h1 h2
      rcases List.mem_map.mp h2 with ⟨e, he, rfl⟩
      exact hslit_disj_twin e he h1
    have htw_nodup : (slit.map G.T.twin).Nodup :=
      hslit_nodup.map (fun a b h => by have := congrArg G.T.twin h; rwa [G.T.twin_invol, G.T.twin_invol] at this)
    rw [Finset.sum_union hdisj, List.sum_toFinset _ hslit_nodup, List.sum_toFinset _ htw_nodup]
    -- Build the polyline `pts = (slit.map (fun e => (frame e).1)) ++ [pA]`!
    set kA := -Fin.ofNat 6 (G.deg A)
    let pts : List Eis := slit.map (fun e => (frame e).1) ++ [pA]
    have hpts_eq : ∃ rest : List Eis, pts = pX :: rest ∧ (pX :: rest).getLast (List.cons_ne_nil _ _) = pA := by
      cases hsl : slit with
      | nil => exact absurd hsl hne
      | cons e₀ es =>
        have hpX' : (frame e₀).1 = pX := by simpa [hsl] using hpX
        refine ⟨es.map (fun e => (frame e).1) ++ [pA], by simp [pts, hsl, hpX'], ?_⟩
        simp
    obtain ⟨rest, hpts_cons, hpts_last⟩ := hpts_eq
    have hsum_bank1 : (slit.map (fun e => dartShoelace (frame e))).sum = pathShoelace pts := by
      -- Prove by induction on any suffix of `slit` satisfying `hlink` & `hpA`!
      have hgen : ∀ (l : List D) (hlne : l ≠ []),
          (∀ i : Fin (l.length - 1),
            (stepTwin (frame (l[i.val]'(by omega)))).1 = (frame (l[i.val + 1]'(by omega))).1) →
          (stepTwin (frame (l.getLast hlne))).1 = pA →
          (l.map (fun e => dartShoelace (frame e))).sum =
            pathShoelace (l.map (fun e => (frame e).1) ++ [pA]) := by
        intro l; induction l with
        | nil => intro h; exact absurd rfl h
        | cons e es ih =>
          intro _ hlk hlt'
          cases es with
          | nil =>
            simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                       List.sum_cons, List.sum_nil, add_zero, pathShoelace]
            have h1 : eAdd (frame e).1 (unitVec (frame e).2) = pA := hlt'
            unfold dartShoelace; rw [h1]
          | cons e' es' =>
            have hnext_eq : eAdd (frame e).1 (unitVec (frame e).2) = (frame e').1 :=
              hlk ⟨0, by simp⟩
            have hlk' : ∀ i : Fin ((e' :: es').length - 1),
                (stepTwin (frame ((e' :: es')[i.val]'(by omega)))).1 =
                (frame ((e' :: es')[i.val + 1]'(by omega))).1 :=
              fun ⟨i, hi⟩ => hlk ⟨i + 1, by simp at hi ⊢; omega⟩
            have hlt'' : (stepTwin (frame ((e' :: es').getLast (List.cons_ne_nil _ _)))).1 = pA := by
              simpa using hlt'
            change dartShoelace (frame e) + ((e' :: es').map (fun e => dartShoelace (frame e))).sum =
              eCross (frame e).1 (frame e').1 + pathShoelace ((e' :: es').map (fun e => (frame e).1) ++ [pA])
            rw [ih (List.cons_ne_nil _ _) hlk' hlt'']
            unfold dartShoelace; rw [hnext_eq]
      exact hgen slit hne hlink hpA
    have hsum_bank2 : ((slit.map G.T.twin).map (fun e => dartShoelace (frame e))).sum =
        pathShoelace (pts.reverse.map (EisIso.rotAround pA kA).apply) := by
      -- For every `e ∈ slit`, `frame (twin e)` has tail `g (stepTwin (frame e)).1` and head `g (frame e).1`!
      have hgen : ∀ (l : List D) (hlne : l ≠ []),
          (∀ e ∈ l, frame (G.T.twin e) = (EisIso.rotAround pA kA).applyFrame (stepTwin (frame e))) →
          (∀ i : Fin (l.length - 1),
            (stepTwin (frame (l[i.val]'(by omega)))).1 = (frame (l[i.val + 1]'(by omega))).1) →
          (stepTwin (frame (l.getLast hlne))).1 = pA →
          ((l.map G.T.twin).map (fun e => dartShoelace (frame e))).sum =
            pathShoelace ((l.map (fun e => (frame e).1) ++ [pA]).reverse.map
              (EisIso.rotAround pA kA).apply) := by
        intro l; induction l with
        | nil => intro h; exact absurd rfl h
        | cons e es ih =>
          intro _ hbk hlk hlt'
          set g := EisIso.rotAround pA kA
          have he_tw : dartShoelace (frame (G.T.twin e)) =
              eCross (g.apply (stepTwin (frame e)).1) (g.apply (frame e).1) := by
            rw [hbk e List.mem_cons_self]
            unfold dartShoelace EisIso.applyFrame
            have hhead : eAdd (g.apply (stepTwin (frame e)).1) (unitVec (g.rot + (stepTwin (frame e)).2)) =
                g.apply (frame e).1 := by
              have h1 := g.applyFrame_stepTwin (stepTwin (frame e))
              rw [stepTwin_invol] at h1
              exact congrArg Prod.fst h1.symm
            rw [hhead]
          cases es with
          | nil =>
            simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                       List.sum_cons, List.sum_nil, add_zero, List.reverse_cons, List.reverse_nil,
                       pathShoelace]
            rw [he_tw, show (stepTwin (frame e)).1 = pA from hlt']
          | cons e' es' =>
            have hnext_eq : (stepTwin (frame e)).1 = (frame e').1 := hlk ⟨0, by simp⟩
            have hbk' : ∀ d ∈ (e' :: es'), frame (G.T.twin d) = g.applyFrame (stepTwin (frame d)) :=
              fun d hd => hbk d (List.mem_cons_of_mem e hd)
            have hlk' : ∀ i : Fin ((e' :: es').length - 1),
                (stepTwin (frame ((e' :: es')[i.val]'(by omega)))).1 =
                (frame ((e' :: es')[i.val + 1]'(by omega))).1 :=
              fun ⟨i, hi⟩ => hlk ⟨i + 1, by simp at hi ⊢; omega⟩
            have hlt'' : (stepTwin (frame ((e' :: es').getLast (List.cons_ne_nil _ _)))).1 = pA := by
              simpa using hlt'
            have hrev_split :
                ((e :: e' :: es').map (fun d => (frame d).1) ++ [pA]).reverse.map g.apply =
                (((e' :: es').map (fun d => (frame d).1) ++ [pA]).reverse.map g.apply) ++
                  [g.apply (frame e).1] := by
              simp [List.reverse_cons, List.map_append]
            -- The last element of `(((e' :: es').map ... ++ [pA]).reverse.map g.apply)` is `g.apply (frame e').1`!
            set L := (((e' :: es').map (fun d => (frame d).1) ++ [pA]).reverse.map g.apply)
            have hL_ne : L ≠ [] := by simp [L]
            have hL_eq : L.dropLast ++ [L.getLast hL_ne] = L := List.dropLast_append_getLast hL_ne
            have hlast_eq : L.getLast hL_ne = g.apply (frame e').1 := by
              have h1 : L.getLast? = some (L.getLast hL_ne) := List.getLast?_eq_some_getLast hL_ne
              have h2 : L.getLast? = some (g.apply (frame e').1) := by
                simp only [L, List.getLast?_map, List.getLast?_reverse, List.map_cons,
                           List.cons_append, List.head?_cons, Option.map_some]
              exact Option.some.inj (h1.symm.trans h2)
            rw [hlast_eq] at hL_eq
            rw [hrev_split, ← hL_eq,
                show (L.dropLast ++ [g.apply (frame e').1]) ++ [g.apply (frame e).1] =
                  L.dropLast ++ g.apply (frame e').1 :: [g.apply (frame e).1] by simp,
                pathShoelace_append_cons, hL_eq]
            simp only [pathShoelace, add_zero]
            change dartShoelace (frame (G.T.twin e)) +
                (((e' :: es').map G.T.twin).map (fun e => dartShoelace (frame e))).sum =
              pathShoelace L + eCross (g.apply (frame e').1) (g.apply (frame e).1)
            have hih := ih (List.cons_ne_nil _ _) hbk' hlk' hlt''
            rw [hih, he_tw, hnext_eq]; ring
      exact hgen slit hne hbank hlink hpA
    rw [hsum_bank1, hsum_bank2, hpts_cons]
    have hcl := terminal_arm_shoelace_closed kA pX rest (hpts_last.trans hpX_eq_pA.symm)
    rw [hpX_eq_pA] at hcl ⊢
    exact hcl
  -- Step 5: Combine `S_bdry ∪ S_int ∪ S_slit = DiskD`!
  have hpart_sum : ∑ d ∈ DiskD, dartShoelace (frame d) =
      (∑ d ∈ S_bdry, dartShoelace (frame d)) +
      (∑ d ∈ S_int, dartShoelace (frame d)) +
      (∑ d ∈ S_slit, dartShoelace (frame d)) := by
    have hd1 : Disjoint S_bdry (DiskD.filter (fun d => G.T.twin d ∈ DiskD)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    have hu1 : S_bdry ∪ DiskD.filter (fun d => G.T.twin d ∈ DiskD) = DiskD := by
      ext d; simp only [S_bdry, Finset.mem_union, Finset.mem_filter]; tauto
    have hd2 : Disjoint S_int S_slit := Finset.sdiff_disjoint
    have hu2 : S_int ∪ S_slit = DiskD.filter (fun d => G.T.twin d ∈ DiskD) :=
      Finset.sdiff_union_of_subset hS_slit_sub
    rw [← hu1, Finset.sum_union hd1, ← hu2, Finset.sum_union hd2]; ring
  rw [hpart_sum, hbdry_sum', hint_zero, hslit_zero, add_zero, add_zero, hcard] at htotal
  have hR_sq : 4 ≤ R ^ 2 := by nlinarith
  have hsub : ((3 * (R ^ 2 - 2) : ℕ) : ℤ) = 3 * (R ^ 2 : ℤ) - 6 := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ R ^ 2)]; push_cast; ring
  omega

/-- **Lemma 5.3 (`minmass`)**: Every `DefectPlane` satisfies `P ≥ 2`! -/
theorem lemma_minmass (G : DefectPlane D V) : 2 ≤ G.toPlaneTri.totalP := by
  have hne0 := G.totalP_ne_zero
  by_contra hlt; push Not at hlt
  have hP1 : G.toPlaneTri.totalP = 1 := by omega
  have hN1 : G.toPlaneTri.totalN = 1 := G.toPlaneTri.totalP_eq_totalN.symm.trans hP1
  -- Extract the unique vertex `X` with `posExc X = 1` (`deg X = 7`) and `A` with `negExc A = 1` (`deg A = 5`):
  have hexX : ∃ X ∈ G.suppV, 0 < G.toPlaneTri.posExc X := by
    by_contra h; push Not at h
    have : G.toPlaneTri.totalP = 0 := Finset.sum_eq_zero fun v hv => Nat.eq_zero_of_le_zero (h v hv)
    omega
  have hexA : ∃ A ∈ G.suppV, 0 < G.toPlaneTri.negExc A := by
    by_contra h; push Not at h
    have : G.toPlaneTri.totalN = 0 := Finset.sum_eq_zero fun v hv => Nat.eq_zero_of_le_zero (h v hv)
    omega
  obtain ⟨X, hX_in, hX_pos⟩ := hexX
  obtain ⟨A, hA_in, hA_pos⟩ := hexA
  have hX_le : G.toPlaneTri.posExc X ≤ 1 := by
    have := Finset.single_le_sum (f := G.toPlaneTri.posExc) (fun _ _ => Nat.zero_le _) hX_in
    unfold PlaneTri.totalP at hP1; omega
  have hA_le : G.toPlaneTri.negExc A ≤ 1 := by
    have := Finset.single_le_sum (f := G.toPlaneTri.negExc) (fun _ _ => Nat.zero_le _) hA_in
    unfold PlaneTri.totalN at hN1; omega
  have hdegX : G.deg X = 7 := by unfold PlaneTri.posExc at hX_pos hX_le; omega
  have hdegA : G.deg A = 5 := by unfold PlaneTri.negExc at hA_pos hA_le; omega
  have hXA : X ≠ A := fun h => by subst h; omega
  have honly : ∀ v : V, v ≠ X → v ≠ A → G.deg v = 6 := by
    intro v hvX hvA
    by_cases hv : v ∈ G.suppV
    · have hp0 : G.toPlaneTri.posExc v = 0 := by
        have hsp := Finset.add_sum_erase G.suppV G.toPlaneTri.posExc hX_in
        have hle := Finset.single_le_sum (f := G.toPlaneTri.posExc) (fun _ _ => Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hvX, hv⟩)
        unfold PlaneTri.totalP at hP1; omega
      have hn0 : G.toPlaneTri.negExc v = 0 := by
        have hsp := Finset.add_sum_erase G.suppV G.toPlaneTri.negExc hA_in
        have hle := Finset.single_le_sum (f := G.toPlaneTri.negExc) (fun _ _ => Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hvA, hv⟩)
        unfold PlaneTri.totalN at hN1; omega
      unfold PlaneTri.posExc at hp0; unfold PlaneTri.negExc at hn0; omega
    · exact G.deg_eq_six_of_notMem v hv
  exact G.no_two_defect_pair hXA honly (by rw [hdegX]; decide) (by omega)

/-- **Lemma 5.4 Part 2 (`contour` for a subdisk of `F` faces) + `(eq:R)`**:
For ANY `nextF`-closed subdisk `K` of `F` faces (`K.card = 3 * F`) containing every exceptional
vertex (`deg v ≠ 6 → ∃ d ∈ K, T.vert d = v`), there exists an exterior flat development `frame`
on `∂_ext K` such that the counterclockwise boundary shoelace sum of `K` equals `F + 2`,
and consecutive boundary darts `(d_in, d_out)` at a boundary vertex `v` with `m_v` faces in `K`
turn by `(3 - m_v + d_v) mod 6` (eq. `(eq:R)`)! -/
theorem lemma_contour_disk (G : DefectPlane D V) (K : Finset D) (F : ℕ)
    (hK_closed : ∀ d ∈ K, G.T.nextF d ∈ K)
    (hK_card : K.card = 3 * F)
    (hK_conn : ∀ α : V → ℤ, (∀ d ∈ K, α (G.T.head d) = α (G.T.vert d)) → ∃ c₁ : ℤ, ∀ d ∈ K, α (G.T.vert d) = c₁)
    (hK_nohole : ∀ U : Finset D, Disjoint U K → (∀ d ∈ U, G.T.nextF d ∈ U) →
      (∀ d ∈ U, G.T.twin d ∉ K → G.T.twin d ∈ U) → U = ∅)
    (hK_cov : ∀ v : V, G.deg v ≠ 6 → ∃ d ∈ K, G.T.vert d = v) :
    ∃ (DiskD : Finset D) (frame : D → DevFrame),
      K ⊆ DiskD ∧
      (∀ d ∈ K, G.T.twin d ∈ DiskD) ∧
      (∀ d ∈ DiskD \ K, frame (G.T.nextF d) = stepNextF (frame d)) ∧
      (∀ d ∈ DiskD \ K, G.T.twin d ∈ DiskD \ K → frame (G.T.twin d) = stepTwin (frame d)) ∧
      (∑ d ∈ K.filter (fun d => G.T.twin d ∉ K),
        dartShoelace (stepTwin (frame (G.T.twin d))) = (F : ℤ) + 2) := by
  -- Enclose `K` and all darts (and their twins) incident to any vertex of `K` inside a large disk `DiskD`!
  let vertDarts : V → Finset D := fun v =>
    let d₀ := (G.exists_dart v).choose
    (Finset.range (G.deg v)).image (fun i => G.T.rotV^[i] d₀)
  let K_star : Finset D := (K.image G.T.vert).biUnion vertDarts
  obtain ⟨R, DiskD, bdryFrame, hR2, hF0, hD_closed, _, hD_card, hbdry_sum, _, hdev_ext, _, _⟩ :=
    G.large_disk (K ∪ K_star ∪ K_star.image G.T.twin)
  have hK_sub : K ⊆ DiskD :=
    Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left) hF0
  have hK_strict : ∀ d ∈ K, ∀ e : D, G.T.vert e = G.T.vert d → e ∈ DiskD ∧ G.T.twin e ∈ DiskD := by
    intro d hd e he
    have hv : G.T.vert d ∈ K.image G.T.vert := Finset.mem_image_of_mem _ hd
    have he_vd : e ∈ vertDarts (G.T.vert d) := by
      dsimp only [vertDarts]
      have hd₀ : G.T.vert (G.exists_dart (G.T.vert d)).choose = G.T.vert d :=
        (G.exists_dart (G.T.vert d)).choose_spec
      obtain ⟨k, hk, hkeq⟩ := G.rotV_trans (G.exists_dart (G.T.vert d)).choose e (hd₀.trans he.symm)
      rw [hd₀] at hk
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, hkeq⟩
    have he_star : e ∈ K_star := Finset.mem_biUnion.mpr ⟨G.T.vert d, hv, he_vd⟩
    exact ⟨hF0 (Finset.mem_union_left _ (Finset.mem_union_right _ he_star)),
           hF0 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he_star))⟩
  have hK_tw : ∀ d ∈ K, G.T.twin d ∈ DiskD := fun d hd => (hK_strict d hd d rfl).2
  obtain ⟨frame, hnf, htw, hbd⟩ := hdev_ext K hK_sub hK_closed hK_strict hK_conn
    (fun U hUsub hUnf _ hUtw => hK_nohole U
      (Finset.disjoint_left.mpr fun d hdU hdK => (Finset.mem_sdiff.mp (hUsub hdU)).2 hdK)
      hUnf hUtw)
    hK_cov
  -- Apply `discrete_greens_theorem` to `S := DiskD \ K`!
  have hS_closed : ∀ d ∈ DiskD \ K, G.T.nextF d ∈ DiskD \ K := by
    intro d hd
    have ⟨hdD, hdK⟩ := Finset.mem_sdiff.mp hd
    refine Finset.mem_sdiff.mpr ⟨hD_closed d hdD, fun h => hdK ?_⟩
    have := hK_closed _ (hK_closed _ h)
    rwa [G.T.nextF_cube] at this
  have hgreen := discrete_greens_theorem G.T.twin G.T.nextF G.T.twin_invol G.T.nextF_cube
    G.T.nextF_ne (fun d h => G.T.nextF_ne d (by have := congrArg G.T.nextF h; rw [G.T.nextF_cube] at this; exact this.symm))
    (DiskD \ K) hS_closed frame hnf htw
  -- Boundary of `DiskD \ K` is the disjoint union of `∂DiskD` (sum `R²`) and `{d ∈ DiskD \ K | twin d ∈ K}`!
  set B_out := DiskD.filter (fun d => G.T.twin d ∉ DiskD)
  set B_in := (DiskD \ K).filter (fun d => G.T.twin d ∈ K)
  have hB_disj : Disjoint B_out B_in := by
    rw [Finset.disjoint_left]; intro d h1 h2
    exact (Finset.mem_filter.mp h1).2 (hK_sub (Finset.mem_filter.mp h2).2)
  have hB_eq : (DiskD \ K).filter (fun d => G.T.twin d ∉ DiskD \ K) = B_out ∪ B_in := by
    ext d; simp only [B_out, B_in, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨⟨hdD, hdK⟩, hnot⟩
      by_cases htwD : G.T.twin d ∈ DiskD
      · right; refine ⟨⟨hdD, hdK⟩, ?_⟩
        by_contra hnotK; exact hnot ⟨htwD, hnotK⟩
      · left; exact ⟨hdD, htwD⟩
    · rintro (⟨hdD, htwD⟩ | ⟨⟨hdD, hdK⟩, htwK⟩)
      · refine ⟨⟨hdD, fun hdK => htwD (hK_tw d hdK)⟩, fun h => htwD h.1⟩
      · exact ⟨⟨hdD, hdK⟩, fun h => h.2 htwK⟩
  have hBout_sum : ∑ d ∈ B_out, dartShoelace (frame d) = (R ^ 2 : ℤ) := by
    rw [← hbdry_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have ⟨hd1, hd2⟩ := Finset.mem_filter.mp hd; rw [hbd d hd1 hd2]
  -- Reindex `B_in` via `twin` to `K.filter (fun d => G.T.twin d ∉ K)`:
  have hBin_sum : ∑ d ∈ B_in, dartShoelace (frame d) =
      -∑ d ∈ K.filter (fun d => G.T.twin d ∉ K), dartShoelace (stepTwin (frame (G.T.twin d))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij G.T.twin ?_ ?_ ?_ ?_
    · intro d hd
      have ⟨hdS, htwK⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨htwK, by rw [G.T.twin_invol]; exact (Finset.mem_sdiff.mp hdS).2⟩
    · intro a _ b _ h; have := congrArg G.T.twin h; rwa [G.T.twin_invol, G.T.twin_invol] at this
    · intro b hb
      have ⟨hbK, htwK⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
      refine ⟨G.T.twin b, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hK_tw b hbK, htwK⟩, by rw [G.T.twin_invol]; exact hbK⟩),
        G.T.twin_invol b⟩
    · intro d _
      rw [G.T.twin_invol, dartShoelace_twin, neg_neg]
  rw [hB_eq, Finset.sum_union hB_disj, hBout_sum, hBin_sum,
      Finset.card_sdiff, Finset.inter_eq_left.mpr hK_sub, hD_card, hK_card] at hgreen
  have hle_card : 3 * F ≤ 3 * (R ^ 2 - 2) := by
    rw [← hK_card, ← hD_card]; exact Finset.card_le_card hK_sub
  have hR_sq : 4 ≤ R ^ 2 := by nlinarith
  have hcast : ((3 * (R ^ 2 - 2) - 3 * F : ℕ) : ℤ) = 3 * (R ^ 2 : ℤ) - 6 - 3 * (F : ℤ) := by
    rw [Nat.cast_sub hle_card, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ R ^ 2)]
    push_cast; ring
  exact ⟨DiskD, frame, hK_sub, hK_tw, hnf, htw, by omega⟩

/-- **Equation `(eq:R)`**: Turning angle of the developed exterior boundary of `K` at vertex `v`!
If incoming boundary dart `d_in` (`u → v`, `d_in ∈ ∂K`, `twin d_in ∈ DiskD \ K`) and outgoing
boundary dart `d_out` (`v → w`, `d_out ∈ ∂K`, `twin d_out ∈ DiskD \ K`) are separated by
`extSectors = deg v - m_v` exterior faces in `DiskD \ K` (so `rotV^[extSectors] (twin d_in) = d_out`
with every intermediate dart `rotV^[j] (twin d_in)` (`0 ≤ j < extSectors`) lying in `DiskD \ K`),
then the outgoing developed direction `(stepTwin (frame (twin d_out))).2` equals
`(stepTwin (frame (twin d_in))).2 + Fin.ofNat 6 (3 + deg v - m_v)` — i.e., a left turn of
`(3 - m_v + d_v) * 60°`! -/
lemma eq_R_turn (G : DefectPlane D V) {DiskD K : Finset D} {frame : D → DevFrame}
    (hS_closed : ∀ d ∈ DiskD \ K, G.T.nextF d ∈ DiskD \ K)
    (hnf : ∀ d ∈ DiskD \ K, frame (G.T.nextF d) = stepNextF (frame d))
    (htw : ∀ d ∈ DiskD \ K, G.T.twin d ∈ DiskD \ K → frame (G.T.twin d) = stepTwin (frame d))
    {d_in d_out : D} {e_cnt : ℕ} (he_pos : 1 ≤ e_cnt)
    (hreach : G.T.rotV^[e_cnt] (G.T.twin d_in) = d_out)
    (hface_in : ∀ j < e_cnt, G.T.rotV^[j] (G.T.twin d_in) ∈ DiskD \ K) :
    (stepTwin (frame (G.T.twin d_out))).2 =
      (stepTwin (frame (G.T.twin d_in))).2 + Fin.ofNat 6 (e_cnt + 3) := by
  have hind : ∀ k < e_cnt,
      frame (G.T.rotV^[k] (G.T.twin d_in)) = stepRotV^[k] (frame (G.T.twin d_in)) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hlt
      have hrk : G.T.rotV^[k] (G.T.twin d_in) ∈ DiskD \ K := hface_in k (by omega)
      have hrk1 : G.T.rotV^[k + 1] (G.T.twin d_in) ∈ DiskD \ K := hface_in (k + 1) hlt
      have hprev_in : G.T.prevF (G.T.rotV^[k] (G.T.twin d_in)) ∈ DiskD \ K :=
        hS_closed _ (hS_closed _ hrk)
      have htw_eq : G.T.twin (G.T.prevF (G.T.rotV^[k] (G.T.twin d_in))) =
          G.T.rotV^[k + 1] (G.T.twin d_in) := by
        rw [Function.iterate_succ_apply']; rfl
      have hfr_prev : frame (G.T.prevF (G.T.rotV^[k] (G.T.twin d_in))) =
          stepNextF (stepNextF (frame (G.T.rotV^[k] (G.T.twin d_in)))) := by
        unfold DartTri.prevF
        rw [hnf _ (hS_closed _ hrk), hnf _ hrk]
      rw [← htw_eq, htw _ hprev_in (htw_eq ▸ hrk1), hfr_prev, ih (by omega),
          Function.iterate_succ_apply']
      rfl
  set k := e_cnt - 1
  have hk_lt : k < e_cnt := by omega
  have hrk : G.T.rotV^[k] (G.T.twin d_in) ∈ DiskD \ K := hface_in k hk_lt
  have hprev_eq : G.T.prevF (G.T.rotV^[k] (G.T.twin d_in)) = G.T.twin d_out := by
    have h1 : G.T.twin (G.T.prevF (G.T.rotV^[k] (G.T.twin d_in))) = d_out := by
      have h2 : G.T.rotV (G.T.rotV^[k] (G.T.twin d_in)) = G.T.rotV^[k + 1] (G.T.twin d_in) :=
        (Function.iterate_succ_apply' _ _ _).symm
      change G.T.rotV (G.T.rotV^[k] (G.T.twin d_in)) = d_out
      rw [h2, show k + 1 = e_cnt by omega, hreach]
    have h3 := congrArg G.T.twin h1
    rwa [G.T.twin_invol] at h3
  have hfr_out : stepTwin (frame (G.T.twin d_out)) = stepRotV^[e_cnt] (frame (G.T.twin d_in)) := by
    rw [← hprev_eq]
    unfold DartTri.prevF
    rw [hnf _ (hS_closed _ hrk), hnf _ hrk, hind k hk_lt]
    have h1 : stepTwin (stepNextF (stepNextF (stepRotV^[k] (frame (G.T.twin d_in))))) =
        stepRotV^[k + 1] (frame (G.T.twin d_in)) := by
      rw [Function.iterate_succ_apply']; rfl
    rw [h1, show k + 1 = e_cnt by omega]
  rw [hfr_out, stepRotV_iter]
  unfold stepTwin; dsimp only
  set dir := (frame (G.T.twin d_in)).2
  apply Fin.ext
  simp only [Fin.val_add, Fin.ofNat]
  have h3 : (3 : Fin 6).val = 3 := rfl
  omega

end DefectPlane

end Conjectures.ArxivProblems.TriangularMinusOneAux
