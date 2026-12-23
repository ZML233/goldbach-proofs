import Conjectures.ArxivProblems.TriangularMinusOne.EquilSurfaceTree

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Combinatorial planar-disk homotopy and discrete abelian cohomology engine for Sections 5–8 of
G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1):
- Primal `H¹ = 0` (`PrimalH1Zero`) on a finite `nextF`-closed disk `DiskD`, and its 15-line
  invariance under valid edge flips (`primal_H1_flip_preserved`, Lemma 5.1).
- Dual-walk integration (`dual_potential_of_cycles_zero`, `dualWalkSum_eq_edge_sum`,
  `edge_sum_coboundary`) with ZERO factor-of-2 loss, working over every `AddCommGroup A`
  (in particular `ZMod 6`, `Eis = ℤ × ℤ`, and `ℤ`).
- Forest-cut dual connectivity (`dual_connected_of_forest_cut`): cutting a dual-connected
  disk along any acyclic dart set (1 slit, 2 disjoint slits, or a rooted tree) leaves the
  dual graph connected.
- `HomotopyDiskPlane`: minimal flip-invariant planar-disk interface, its flip closure
  (`HomotopyDiskPlane.flip`, Lemma 5.1), derivation of `DefectPlane` (`(A)`, `(B)`, `(C)`),
  and the 2-slit translational holonomy & global height function (Proposition 6.4 / Lemma 8.2).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section DualCohomology

variable {D V : Type*}

/-! ### Dual walks, signed dual cycles, and factor-2-free edge pairing -/

/-- A dart-step walk staying inside `nextF`-closed `S` and only crossing `twin` on `C ⊆ S`. -/
def DualWalkValid (T : DartTri D V) (S C : Finset D) : D → List DartStep → Prop
  | d, [] => d ∈ S
  | d, .nextF :: ss => d ∈ S ∧ DualWalkValid T S C (T.nextF d) ss
  | d, .prevF :: ss => d ∈ S ∧ DualWalkValid T S C (T.prevF d) ss
  | d, .twin :: ss => d ∈ C ∧ DualWalkValid T S C (T.twin d) ss

/-- Dual reachability from `d₀` to `d` inside `(S, C)`. -/
def DualReach (T : DartTri D V) (S C : Finset D) (d₀ d : D) : Prop :=
  ∃ w : List DartStep, DualWalkValid T S C d₀ w ∧ walkDart T d₀ w = d

lemma dualWalkValid_append {T : DartTri D V} {S C : Finset D} {d : D} {w₁ w₂ : List DartStep}
    (h₁ : DualWalkValid T S C d w₁) (h₂ : DualWalkValid T S C (walkDart T d w₁) w₂) :
    DualWalkValid T S C d (w₁ ++ w₂) := by
  induction w₁ generalizing d with
  | nil => exact h₂
  | cons s ss ih =>
    cases s with
    | nextF => exact ⟨h₁.1, ih h₁.2 h₂⟩
    | prevF => exact ⟨h₁.1, ih h₁.2 h₂⟩
    | twin  => exact ⟨h₁.1, ih h₁.2 h₂⟩

lemma walkDart_step_inv (T : DartTri D V) (d : D) (s : DartStep) :
    stepDart T (stepDart T d s) s.inv = d := by
  cases s with
  | nextF => exact T.prevF_nextF d
  | prevF => exact T.nextF_prevF d
  | twin  => exact T.twin_invol d

/-- Reverse of a dart walk (`w.reverse.map DartStep.inv`). -/
def revWalk (w : List DartStep) : List DartStep :=
  w.reverse.map DartStep.inv

lemma walkDart_rev (T : DartTri D V) (d : D) (w : List DartStep) :
    walkDart T (walkDart T d w) (revWalk w) = d := by
  induction w generalizing d with
  | nil => rfl
  | cons s ss ih =>
    unfold revWalk at ih ⊢
    rw [List.reverse_cons, List.map_append, List.map_singleton, walkDart_append]
    simp only [walkDart]
    rw [ih (stepDart T d s), walkDart_step_inv]

lemma dualWalkValid_rev {T : DartTri D V} {S C : Finset D}
    (hS_nf : ∀ d ∈ S, T.nextF d ∈ S)
    (hC_sub : C ⊆ S) (hC_tw : ∀ d ∈ C, T.twin d ∈ C)
    {d : D} {w : List DartStep} (hv : DualWalkValid T S C d w) :
    DualWalkValid T S C (walkDart T d w) (revWalk w) := by
  induction w generalizing d with
  | nil => exact hv
  | cons s ss ih =>
    unfold revWalk at ih ⊢
    rw [List.reverse_cons, List.map_append, List.map_singleton]
    have hstep : DualWalkValid T S C (stepDart T d s) ss := by
      cases s <;> exact hv.2
    have hih := ih hstep
    refine dualWalkValid_append hih ?_
    dsimp only [walkDart]
    have hrev : List.map DartStep.inv ss.reverse = revWalk ss := rfl
    rw [hrev, walkDart_rev]
    cases s with
    | nextF => exact ⟨hS_nf d hv.1, by simp [stepDart, T.prevF_nextF]; exact hv.1⟩
    | prevF => exact ⟨hS_nf _ (hS_nf d hv.1), by simp [stepDart, T.nextF_prevF]; exact hv.1⟩
    | twin  => exact ⟨hC_tw d hv.1, by simp [stepDart, T.twin_invol]; exact hC_sub hv.1⟩

/-- Sum of an `AddCommGroup`-valued dual 1-cochain `ψ` along the `.twin` steps of walk `w`. -/
def dualWalkSum {A : Type*} [AddCommGroup A] (T : DartTri D V) (ψ : D → A) :
    D → List DartStep → A
  | _, [] => 0
  | d, .nextF :: ss => dualWalkSum T ψ (T.nextF d) ss
  | d, .prevF :: ss => dualWalkSum T ψ (T.prevF d) ss
  | d, .twin :: ss => ψ d + dualWalkSum T ψ (T.twin d) ss

lemma dualWalkSum_append {A : Type*} [AddCommGroup A] (T : DartTri D V) (ψ : D → A)
    (d : D) (w₁ w₂ : List DartStep) :
    dualWalkSum T ψ d (w₁ ++ w₂) =
      dualWalkSum T ψ d w₁ + dualWalkSum T ψ (walkDart T d w₁) w₂ := by
  induction w₁ generalizing d with
  | nil => simp [dualWalkSum, walkDart]
  | cons s ss ih =>
    cases s with
    | nextF => exact ih (T.nextF d)
    | prevF => exact ih (T.prevF d)
    | twin  =>
      simp only [List.cons_append, dualWalkSum, walkDart, stepDart]
      rw [ih (T.twin d), add_assoc]

lemma dualWalkSum_rev {A : Type*} [AddCommGroup A] {T : DartTri D V} {S C : Finset D}
    {ψ : D → A} (hψ_anti : ∀ d ∈ C, ψ (T.twin d) = -ψ d)
    {d : D} {w : List DartStep} (hv : DualWalkValid T S C d w) :
    dualWalkSum T ψ (walkDart T d w) (revWalk w) = -dualWalkSum T ψ d w := by
  induction w generalizing d with
  | nil => simp [revWalk, dualWalkSum]
  | cons s ss ih =>
    unfold revWalk at ih ⊢
    rw [List.reverse_cons, List.map_append, List.map_singleton, dualWalkSum_append]
    dsimp only [walkDart]
    have hrev : List.map DartStep.inv ss.reverse = revWalk ss := rfl
    rw [hrev, walkDart_rev]
    cases s with
    | nextF =>
      simp only [dualWalkSum, stepDart, DartStep.inv, add_zero]
      rw [← hrev]; exact ih hv.2
    | prevF =>
      simp only [dualWalkSum, stepDart, DartStep.inv, add_zero]
      rw [← hrev]; exact ih hv.2
    | twin =>
      simp only [dualWalkSum, stepDart, DartStep.inv, add_zero]
      rw [← hrev, ih hv.2, hψ_anti d hv.1, neg_add, add_comm]

/-- Any antisymmetric dual 1-cochain `ψ` whose sum vanishes on all closed dual walks in `(S, C)`
integrates to a face-constant potential `φ : D → A` on the dual component of `d₀`. -/
theorem dual_potential_of_cycles_zero {A : Type*} [AddCommGroup A]
    (T : DartTri D V) (S C : Finset D)
    (hS_nf : ∀ d ∈ S, T.nextF d ∈ S)
    (hC_sub : C ⊆ S) (hC_tw : ∀ d ∈ C, T.twin d ∈ C)
    (ψ : D → A) (hψ_anti : ∀ d ∈ C, ψ (T.twin d) = -ψ d)
    (hcyc : ∀ d ∈ S, ∀ w : List DartStep, DualWalkValid T S C d w → walkDart T d w = d →
      dualWalkSum T ψ d w = 0)
    (d₀ : D) (hd₀ : d₀ ∈ S) (val₀ : A) :
    ∃ φ : D → A,
      φ d₀ = val₀ ∧
      (∀ d, DualReach T S C d₀ d → d ∈ S → φ (T.nextF d) = φ d) ∧
      (∀ d, DualReach T S C d₀ d → d ∈ C → φ (T.twin d) = φ d + ψ d) := by
  let φ : D → A := fun d =>
    if h : DualReach T S C d₀ d then val₀ + dualWalkSum T ψ d₀ h.choose else val₀
  have hwalk_eq : ∀ {d : D} {w₁ w₂ : List DartStep},
      DualWalkValid T S C d₀ w₁ → walkDart T d₀ w₁ = d →
      DualWalkValid T S C d₀ w₂ → walkDart T d₀ w₂ = d →
      dualWalkSum T ψ d₀ w₁ = dualWalkSum T ψ d₀ w₂ := by
    intro d w₁ w₂ hv₁ he₁ hv₂ he₂
    have hv_rev : DualWalkValid T S C d (revWalk w₂) := he₂ ▸ dualWalkValid_rev hS_nf hC_sub hC_tw hv₂
    have hv_cl : DualWalkValid T S C d₀ (w₁ ++ revWalk w₂) :=
      dualWalkValid_append hv₁ (he₁ ▸ hv_rev)
    have hcl : walkDart T d₀ (w₁ ++ revWalk w₂) = d₀ := by
      rw [walkDart_append, he₁, ← he₂, walkDart_rev]
    have h0 := hcyc d₀ hd₀ (w₁ ++ revWalk w₂) hv_cl hcl
    rw [dualWalkSum_append, he₁, ← he₂, dualWalkSum_rev hψ_anti hv₂] at h0
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
  refine ⟨φ, ?_, ?_, ?_⟩
  · have hr0 : DualReach T S C d₀ d₀ := ⟨[], hd₀, rfl⟩
    dsimp only [φ]; rw [dite_eq_left_of_eq_true (eq_true hr0)]
    have h0 := hwalk_eq (w₂ := []) hr0.choose_spec.1 hr0.choose_spec.2 hd₀ rfl
    simp [h0, dualWalkSum]
  · intro d hr hdS
    have hr' : DualReach T S C d₀ (T.nextF d) := by
      have hr_copy := hr; obtain ⟨w, hw, he⟩ := hr_copy
      refine ⟨w ++ [.nextF], dualWalkValid_append hw ?_, ?_⟩
      · rw [he]; exact ⟨hdS, hS_nf d hdS⟩
      · rw [walkDart_append, he]; rfl
    dsimp only [φ]; rw [dite_eq_left_of_eq_true (eq_true hr'), dite_eq_left_of_eq_true (eq_true hr)]
    have hr_copy := hr; obtain ⟨w, hw, he⟩ := hr_copy
    have hv_app : DualWalkValid T S C d₀ (w ++ [.nextF]) :=
      dualWalkValid_append hw (by rw [he]; exact ⟨hdS, hS_nf d hdS⟩)
    have h1 := hwalk_eq hr'.choose_spec.1 hr'.choose_spec.2 hv_app
      (by rw [walkDart_append, he]; rfl)
    have h2 := hwalk_eq hr.choose_spec.1 hr.choose_spec.2 hw he
    rw [h1, h2, dualWalkSum_append, he]
    simp [dualWalkSum]
  · intro d hr hdC
    have hr' : DualReach T S C d₀ (T.twin d) := by
      have hr_copy := hr; obtain ⟨w, hw, he⟩ := hr_copy
      refine ⟨w ++ [.twin], dualWalkValid_append hw ?_, ?_⟩
      · rw [he]; exact ⟨hdC, hC_sub (hC_tw d hdC)⟩
      · rw [walkDart_append, he]; rfl
    dsimp only [φ]; rw [dite_eq_left_of_eq_true (eq_true hr'), dite_eq_left_of_eq_true (eq_true hr)]
    have hr_copy := hr; obtain ⟨w, hw, he⟩ := hr_copy
    have hv_app : DualWalkValid T S C d₀ (w ++ [.twin]) :=
      dualWalkValid_append hw (by rw [he]; exact ⟨hdC, hC_sub (hC_tw d hdC)⟩)
    have h1 := hwalk_eq hr'.choose_spec.1 hr'.choose_spec.2 hv_app
      (by rw [walkDart_append, he]; rfl)
    have h2 := hwalk_eq hr.choose_spec.1 hr.choose_spec.2 hw he
    rw [h1, h2, dualWalkSum_append, he]
    simp [dualWalkSum, add_assoc]

/-- Signed traversal count of dart `e` across `.twin` steps of walk `w` starting at `d`. -/
noncomputable def dualWalkCycle (T : DartTri D V) : D → List DartStep → D → ℤ
  | _, [], _ => 0
  | d, .nextF :: ss, e => dualWalkCycle T (T.nextF d) ss e
  | d, .prevF :: ss, e => dualWalkCycle T (T.prevF d) ss e
  | d, .twin :: ss, e =>
      (if e = d then 1 else 0) - (if e = T.twin d then 1 else 0) +
        dualWalkCycle T (T.twin d) ss e

lemma dualWalkCycle_twin (T : DartTri D V) (d : D) (w : List DartStep) (e : D) :
    dualWalkCycle T d w (T.twin e) = -dualWalkCycle T d w e := by
  induction w generalizing d with
  | nil => simp [dualWalkCycle]
  | cons s ss ih =>
    cases s with
    | nextF => exact ih (T.nextF d)
    | prevF => exact ih (T.prevF d)
    | twin =>
      simp only [dualWalkCycle, ih (T.twin d)]
      have h1 : (T.twin e = d) ↔ (e = T.twin d) :=
        ⟨fun h => by rw [← h, T.twin_invol], fun h => by rw [h, T.twin_invol]⟩
      have h2 : (T.twin e = T.twin d) ↔ (e = d) :=
        ⟨fun h => by have := congrArg T.twin h; rwa [T.twin_invol, T.twin_invol] at this,
         fun h => congrArg T.twin h⟩
      simp only [h1, h2]; ring

lemma dualWalkCycle_support {T : DartTri D V} {S C : Finset D}
    (hC_tw : ∀ d ∈ C, T.twin d ∈ C) {d : D} {w : List DartStep}
    (hv : DualWalkValid T S C d w) {e : D} (he : e ∉ C) :
    dualWalkCycle T d w e = 0 := by
  induction w generalizing d with
  | nil => rfl
  | cons s ss ih =>
    cases s with
    | nextF => exact ih hv.2
    | prevF => exact ih hv.2
    | twin =>
      simp only [dualWalkCycle]
      have h1 : e ≠ d := fun h => he (h ▸ hv.1)
      have h2 : e ≠ T.twin d := fun h => he (h ▸ hC_tw d hv.1)
      simp only [h1, h2, ↓reduceIte, sub_self, zero_add]
      exact ih hv.2

/-- Face membership indicator (`1` if `e` lies in the face of `a`, else `0`). -/
noncomputable def faceInd (T : DartTri D V) (a e : D) : ℤ :=
  if e = a ∨ e = T.nextF a ∨ e = T.prevF a then 1 else 0

lemma faceInd_nextF_left (T : DartTri D V) (a e : D) :
    faceInd T (T.nextF a) e = faceInd T a e := by
  unfold faceInd
  have hiff : (e = T.nextF a ∨ e = T.nextF (T.nextF a) ∨ e = T.prevF (T.nextF a)) ↔
      (e = a ∨ e = T.nextF a ∨ e = T.prevF a) := by
    rw [T.prevF_nextF]; unfold DartTri.prevF; tauto
  simp only [hiff]

lemma faceInd_prevF_left (T : DartTri D V) (a e : D) :
    faceInd T (T.prevF a) e = faceInd T a e := by
  have h := faceInd_nextF_left T (T.prevF a) e
  rw [T.nextF_prevF] at h; exact h.symm

lemma faceInd_eq_sum_three (T : DartTri D V) (a e : D) :
    (if e = a then (1 : ℤ) else 0) + (if T.nextF e = a then 1 else 0) +
      (if T.prevF e = a then 1 else 0) = faceInd T a e := by
  unfold faceInd
  have hne1 : T.nextF a ≠ a := T.nextF_ne a
  have hne2 : T.prevF a ≠ a := fun h =>
    T.nextF_ne a (by have := congrArg T.nextF h; rw [T.nextF_prevF] at this; exact this.symm)
  have hne12 : T.nextF a ≠ T.prevF a := fun h =>
    T.nextF_ne (T.nextF a) (by unfold DartTri.prevF at h; exact h.symm)
  have h1 : (T.nextF e = a) ↔ (e = T.prevF a) :=
    ⟨fun h => by rw [← h, T.prevF_nextF], fun h => by rw [h, T.nextF_prevF]⟩
  have h2 : (T.prevF e = a) ↔ (e = T.nextF a) :=
    ⟨fun h => by rw [← h, T.nextF_prevF], fun h => by rw [h, T.prevF_nextF]⟩
  simp only [h1, h2]
  by_cases ha : e = a
  · subst ha; simp [hne1.symm, hne2.symm]
  · by_cases hb : e = T.nextF a
    · subst hb; simp [hne1, hne12]
    · by_cases hc : e = T.prevF a
      · subst hc; simp [hne2, hne12.symm]
      · simp [ha, hb, hc]

/-- Divergence of `dualWalkCycle` at any face equals `faceInd d e - faceInd (walkDart d w) e`;
in particular it is `0` on every closed dual walk! -/
lemma dualWalkCycle_face_sum (T : DartTri D V) (d : D) (w : List DartStep) (e : D) :
    dualWalkCycle T d w e + dualWalkCycle T d w (T.nextF e) + dualWalkCycle T d w (T.prevF e) =
      faceInd T d e - faceInd T (walkDart T d w) e := by
  induction w generalizing d with
  | nil => simp [dualWalkCycle, walkDart]
  | cons s ss ih =>
    cases s with
    | nextF =>
      simpa [dualWalkCycle, walkDart, stepDart, faceInd_nextF_left] using ih (T.nextF d)
    | prevF =>
      simpa [dualWalkCycle, walkDart, stepDart, faceInd_prevF_left] using ih (T.prevF d)
    | twin =>
      simp only [dualWalkCycle, walkDart, stepDart]
      have hih := ih (T.twin d)
      have hpos := faceInd_eq_sum_three T d e
      have hneg := faceInd_eq_sum_three T (T.twin d) e
      linarith

/-- Total, factor-2-free edge pairing on `Sym2 D`: equals `c d • ψ d` whenever
`c (twin d) = -c d` and `ψ (twin d) = -ψ d`. -/
noncomputable def edgePair {A : Type*} [AddCommGroup A] (c : D → ℤ) (ψ : D → A) (E : Sym2 D) : A :=
  E.lift ⟨fun d₁ d₂ => if c d₁ • ψ d₁ = c d₂ • ψ d₂ then c d₁ • ψ d₁ else 0, by
    intro d₁ d₂; dsimp only
    by_cases h : c d₁ • ψ d₁ = c d₂ • ψ d₂
    · simp only [h, ↓reduceIte]
    · have h' : c d₂ • ψ d₂ ≠ c d₁ • ψ d₁ := Ne.symm h
      simp only [h, h', ↓reduceIte]⟩

lemma edgePair_mk {A : Type*} [AddCommGroup A] {T : DartTri D V} {c : D → ℤ} {ψ : D → A}
    {d : D} (hc : c (T.twin d) = -c d) (hψ : ψ (T.twin d) = -ψ d) :
    edgePair c ψ s(d, T.twin d) = c d • ψ d := by
  change (if c d • ψ d = c (T.twin d) • ψ (T.twin d) then c d • ψ d else 0) = c d • ψ d
  have heq : c (T.twin d) • ψ (T.twin d) = c d • ψ d := by rw [hc, hψ, neg_smul, smul_neg, neg_neg]
  simp [heq]

/-- Exact equality `dualWalkSum = ∑_{E ∈ C_edges} edgePair (dualWalkCycle) ψ E` (no factor of 2!). -/
theorem dualWalkSum_eq_edge_sum {A : Type*} [AddCommGroup A]
    (T : DartTri D V) (S C : Finset D) (hC_tw : ∀ d ∈ C, T.twin d ∈ C)
    (ψ : D → A) (hψ_anti : ∀ d ∈ C, ψ (T.twin d) = -ψ d)
    (d : D) (w : List DartStep) (hv : DualWalkValid T S C d w) :
    dualWalkSum T ψ d w =
      ∑ E ∈ C.image (fun x => s(x, T.twin x)), edgePair (dualWalkCycle T d w) ψ E := by
  induction w generalizing d with
  | nil =>
    simp only [dualWalkSum]
    symm; apply Finset.sum_eq_zero
    intro E hE
    rcases Finset.mem_image.mp hE with ⟨x, hx, rfl⟩
    rw [edgePair_mk (dualWalkCycle_twin T d [] x) (hψ_anti x hx)]
    simp [dualWalkCycle]
  | cons s ss ih =>
    cases s with
    | nextF => exact ih (T.nextF d) hv.2
    | prevF => exact ih (T.prevF d) hv.2
    | twin =>
      simp only [dualWalkSum]
      rw [ih (T.twin d) hv.2]
      have hterm : ∀ E ∈ C.image (fun x => s(x, T.twin x)),
          edgePair (dualWalkCycle T d (.twin :: ss)) ψ E =
            (if E = s(d, T.twin d) then ψ d else 0) +
              edgePair (dualWalkCycle T (T.twin d) ss) ψ E := by
        intro E hE
        rcases Finset.mem_image.mp hE with ⟨x, hx, rfl⟩
        rw [edgePair_mk (dualWalkCycle_twin T d (.twin :: ss) x) (hψ_anti x hx),
            edgePair_mk (dualWalkCycle_twin T (T.twin d) ss x) (hψ_anti x hx)]
        simp only [dualWalkCycle, add_smul]
        congr 1
        by_cases hxd : x = d
        · subst hxd
          have hne : x ≠ T.twin x := (T.twin_ne x).symm
          simp [hne]
        · by_cases hxtw : x = T.twin d
          · subst hxtw
            have hne : T.twin d ≠ d := T.twin_ne d
            have hsym : s(T.twin d, T.twin (T.twin d)) = s(d, T.twin d) := by
              rw [T.twin_invol, Sym2.eq_swap]
            simp [hne, hsym, hψ_anti d hv.1]
          · have hneq : s(x, T.twin x) ≠ s(d, T.twin d) := by
              intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hxd h1
              · exact hxtw h1
            simp [hxd, hxtw, hneq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
      have hd_mem : s(d, T.twin d) ∈ C.image (fun x => s(x, T.twin x)) :=
        Finset.mem_image_of_mem _ hv.1
      simp [hd_mem]

/-- Exact factor-2-free summation by parts over `C_edges`:
`∑_{E ∈ C_edges} edgePair (dα) ψ E = ∑_{d ∈ C} α(head d) • ψ d`! -/
theorem edge_sum_coboundary {A : Type*} [AddCommGroup A]
    (T : DartTri D V) (C : Finset D) (hC_tw : ∀ d ∈ C, T.twin d ∈ C)
    (α : V → ℤ) (ψ : D → A) (hψ_anti : ∀ d ∈ C, ψ (T.twin d) = -ψ d) :
    ∑ E ∈ C.image (fun x => s(x, T.twin x)),
        edgePair (fun d => α (T.head d) - α (T.vert d)) ψ E =
      ∑ d ∈ C, α (T.head d) • ψ d := by
  let pairs := C.image (fun x => s(x, T.twin x))
  have hbi : C = pairs.biUnion (fun E => C.filter (fun d => s(d, T.twin d) = E)) := by
    ext d; simp only [Finset.mem_biUnion, Finset.mem_filter, pairs, Finset.mem_image]
    constructor
    · intro hd; exact ⟨s(d, T.twin d), ⟨d, hd, rfl⟩, hd, rfl⟩
    · rintro ⟨_, _, hd, _⟩; exact hd
  have hdisj : (pairs : Set (Sym2 D)).PairwiseDisjoint
      (fun E => C.filter (fun d => s(d, T.twin d) = E)) := by
    intro E₁ _ E₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro d h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  conv_rhs => rw [hbi]
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun E hE => ?_
  rcases Finset.mem_image.mp hE with ⟨d, hd, rfl⟩
  have hfib : C.filter (fun x => s(x, T.twin x) = s(d, T.twin d)) = {d, T.twin d} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    constructor
    · rintro ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩; exact Or.inl rfl; exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨hd, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hC_tw d hd, Or.inr ⟨rfl, T.twin_invol d⟩⟩
  rw [hfib, Finset.sum_pair (T.twin_ne d).symm]
  have hc_tw : α (T.head (T.twin d)) - α (T.vert (T.twin d)) = -(α (T.head d) - α (T.vert d)) := by
    unfold DartTri.head; rw [T.twin_invol]; ring
  rw [edgePair_mk hc_tw (hψ_anti d hd), hψ_anti d hd]
  have hhd_tw : T.head (T.twin d) = T.vert d := by unfold DartTri.head; rw [T.twin_invol]
  rw [hhd_tw, sub_smul, smul_neg, sub_eq_add_neg]

/-! ### Primal `H¹ = 0` on a finite disk and its flip invariance (Lemma 5.1) -/

/-- Combinatorial simply-connectedness (`H¹(DiskD; ℤ) = 0`): every `ℤ`-valued primal 1-cocycle
on `DiskD` is a coboundary `α(head d) - α(vert d)`. -/
def PrimalH1Zero (T : DartTri D V) (DiskD : Finset D) : Prop :=
  ∀ c : D → ℤ,
    (∀ d ∈ DiskD, T.twin d ∈ DiskD → c (T.twin d) = -c d) →
    (∀ d ∈ DiskD, c d + c (T.nextF d) + c (T.prevF d) = 0) →
    ∃ α : V → ℤ, ∀ d ∈ DiskD, c d = α (T.head d) - α (T.vert d)

/-- **Lemma 5.1 core**: `PrimalH1Zero` is preserved by EVERY interior edge flip `T.flip d₀`! -/
theorem primal_H1_flip_preserved (T : DartTri D V) (DiskD : Finset D)
    (hD_nf : ∀ d ∈ DiskD, T.nextF d ∈ DiskD)
    (d₀ : D) (hdisj : T.twin d₀ ≠ T.nextF d₀ ∧ T.twin d₀ ≠ T.prevF d₀)
    (hd₀ : d₀ ∈ DiskD) (he₀ : T.twin d₀ ∈ DiskD)
    (hH1 : PrimalH1Zero T DiskD) :
    PrimalH1Zero (T.flip d₀ hdisj) DiskD := by
  intro c' hc'_tw hc'_face
  set e₀ := T.twin d₀
  set d₁ := T.nextF d₀
  set d₂ := T.prevF d₀
  set e₁ := T.nextF e₀
  set e₂ := T.prevF e₀
  have hd₁ : d₁ ∈ DiskD := hD_nf d₀ hd₀
  have hd₂ : d₂ ∈ DiskD := hD_nf d₁ hd₁
  have he₁ : e₁ ∈ DiskD := hD_nf e₀ he₀
  have he₂ : e₂ ∈ DiskD := hD_nf e₁ he₁
  have hd01 : d₀ ≠ d₁ := (T.nextF_ne d₀).symm
  have hd02 : d₀ ≠ d₂ := fun h => T.nextF_ne d₀ (by have := congrArg T.nextF h; rwa [T.nextF_prevF] at this)
  have hd12 : d₁ ≠ d₂ := (T.nextF_ne d₁).symm
  have he01 : e₀ ≠ e₁ := (T.nextF_ne e₀).symm
  have he02 : e₀ ≠ e₂ := fun h => T.nextF_ne e₀ (by have := congrArg T.nextF h; rwa [T.nextF_prevF] at this)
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
        dsimp only [d₁, d₂, DartTri.prevF] at this ⊢; rw [T.nextF_cube] at this; exact this.symm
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
  -- Explicit `nextF` values in `T' := T.flip d₀ hdisj`:
  set T' := T.flip d₀ hdisj
  have hnf'_d0 : T'.nextF d₀ = d₂ := by change (if d₀ = d₀ then d₂ else _) = d₂; simp
  have hnf'_d2 : T'.nextF d₂ = e₁ := by change (if d₂ = d₀ then _ else if d₂ = d₂ then e₁ else _) = e₁; simp [hd02.symm]
  have hnf'_e1 : T'.nextF e₁ = d₀ := by
    change (if e₁ = d₀ then _ else if e₁ = d₂ then _ else if e₁ = e₁ then d₀ else _) = d₀
    simp [hd0_e1.symm, hd2_e1.symm]
  have hnf'_e0 : T'.nextF e₀ = e₂ := by
    change (if e₀ = d₀ then _ else if e₀ = d₂ then _ else if e₀ = e₁ then _ else if e₀ = e₀ then e₂ else _) = e₂
    simp [hd0_e0.symm, hd2_e0.symm, he01]
  have hnf'_e2 : T'.nextF e₂ = d₁ := by
    change (if e₂ = d₀ then _ else if e₂ = d₂ then _ else if e₂ = e₁ then _ else if e₂ = e₀ then _ else if e₂ = e₂ then d₁ else _) = d₁
    simp [hd0_e2.symm, hd2_e2.symm, he12.symm, he02.symm]
  have hnf'_d1 : T'.nextF d₁ = e₀ := by
    change (if d₁ = d₀ then _ else if d₁ = d₂ then _ else if d₁ = e₁ then _ else if d₁ = e₀ then _ else if d₁ = e₂ then _ else if d₁ = d₁ then e₀ else _) = e₀
    simp [hd01.symm, hd12, hd1_e1, hd1_e0, hd1_e2]
  have hnf'_out : ∀ x, x ∉ ({d₀, d₁, d₂, e₀, e₁, e₂} : Finset D) → T'.nextF x = T.nextF x := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    change (if x = d₀ then _ else if x = d₂ then _ else if x = e₁ then _ else if x = e₀ then _ else if x = e₂ then _ else if x = d₁ then _ else T.nextF x) = T.nextF x
    simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2]
  have hface1' : c' d₀ + c' d₂ + c' e₁ = 0 := by
    have h := hc'_face d₀ hd₀
    unfold DartTri.prevF at h; rwa [hnf'_d0, hnf'_d2] at h
  have hface2' : c' e₀ + c' e₂ + c' d₁ = 0 := by
    have h := hc'_face e₀ he₀
    unfold DartTri.prevF at h; rwa [hnf'_e0, hnf'_e2] at h
  have htw_d0 : c' e₀ = -c' d₀ := hc'_tw d₀ hd₀ he₀
  -- Define `c` on `T` coinciding with `c'` off `{d₀, e₀}` and summing to `0` on the two old faces:
  let c : D → ℤ := fun x =>
    if x = d₀ then -(c' d₁ + c' d₂)
    else if x = e₀ then -(c' e₁ + c' e₂)
    else c' x
  have hc_d0 : c d₀ = -(c' d₁ + c' d₂) := by simp [c]
  have hc_e0 : c e₀ = -(c' e₁ + c' e₂) := by simp [c, hd0_e0.symm]
  have hc_out : ∀ x, x ≠ d₀ → x ≠ e₀ → c x = c' x := fun x h1 h2 => by simp [c, h1, h2]
  have hc_tw : ∀ x ∈ DiskD, T.twin x ∈ DiskD → c (T.twin x) = -c x := by
    intro x hx htx
    by_cases h1 : x = d₀
    · rw [h1]; change c e₀ = -c d₀; rw [hc_e0, hc_d0]; linarith
    · by_cases h2 : x = e₀
      · rw [h2, show T.twin e₀ = d₀ from T.twin_invol d₀, hc_d0, hc_e0]; linarith
      · have htx1 : T.twin x ≠ d₀ := fun h => h2 (by have := congrArg T.twin h; rwa [T.twin_invol] at this)
        have htx2 : T.twin x ≠ e₀ := fun h => h1 (by have := congrArg T.twin h; rwa [T.twin_invol, T.twin_invol] at this)
        rw [hc_out (T.twin x) htx1 htx2, hc_out x h1 h2]
        exact hc'_tw x hx htx
  have hc_face : ∀ x ∈ DiskD, c x + c (T.nextF x) + c (T.prevF x) = 0 := by
    intro x hx
    by_cases h1 : x = d₀
    · subst h1; rw [hc_d0, hc_out d₁ hd01.symm hd1_e0, hc_out d₂ hd02.symm hd2_e0]; ring
    · by_cases h2 : x = d₁
      · subst h2
        have hn : T.nextF d₁ = d₂ := rfl
        have hp : T.prevF d₁ = d₀ := T.prevF_nextF d₀
        rw [hn, hp, hc_d0, hc_out d₁ hd01.symm hd1_e0, hc_out d₂ hd02.symm hd2_e0]; ring
      · by_cases h3 : x = d₂
        · subst h3
          have hn : T.nextF d₂ = d₀ := T.nextF_prevF d₀
          have hp : T.prevF d₂ = d₁ := by unfold DartTri.prevF; rw [T.nextF_prevF]
          rw [hn, hp, hc_d0, hc_out d₁ hd01.symm hd1_e0, hc_out d₂ hd02.symm hd2_e0]; ring
        · by_cases h4 : x = e₀
          · subst h4; rw [hc_e0, hc_out e₁ hd0_e1.symm he01.symm, hc_out e₂ hd0_e2.symm he02.symm]; ring
          · by_cases h5 : x = e₁
            · subst h5
              have hn : T.nextF e₁ = e₂ := rfl
              have hp : T.prevF e₁ = e₀ := T.prevF_nextF e₀
              rw [hn, hp, hc_e0, hc_out e₁ hd0_e1.symm he01.symm, hc_out e₂ hd0_e2.symm he02.symm]; ring
            · by_cases h6 : x = e₂
              · subst h6
                have hn : T.nextF e₂ = e₀ := T.nextF_prevF e₀
                have hp : T.prevF e₂ = e₁ := by unfold DartTri.prevF; rw [T.nextF_prevF]
                rw [hn, hp, hc_e0, hc_out e₁ hd0_e1.symm he01.symm, hc_out e₂ hd0_e2.symm he02.symm]; ring
              · have hx_out : x ∉ ({d₀, d₁, d₂, e₀, e₁, e₂} : Finset D) := by simp [h1, h2, h3, h4, h5, h6]
                have hnot6 : ∀ y, y ∉ ({d₀, d₁, d₂, e₀, e₁, e₂} : Finset D) →
                    T.nextF y ∉ ({d₀, d₁, d₂, e₀, e₁, e₂} : Finset D) := by
                  intro y hy hmem; apply hy
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
                  rcases hmem with h | h | h | h | h | h
                  · have := congrArg T.prevF h; rw [T.prevF_nextF] at this; exact Or.inr (Or.inr (Or.inl this))
                  · have := congrArg T.prevF h; rw [T.prevF_nextF, T.prevF_nextF] at this; exact Or.inl this
                  · have := congrArg T.prevF h; rw [T.prevF_nextF] at this
                    exact Or.inr (Or.inl (by dsimp only [d₁, d₂, DartTri.prevF] at this ⊢; rwa [T.nextF_cube] at this))
                  · have := congrArg T.prevF h; rw [T.prevF_nextF] at this; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr this))))
                  · have := congrArg T.prevF h; rw [T.prevF_nextF, T.prevF_nextF] at this; exact Or.inr (Or.inr (Or.inr (Or.inl this)))
                  · have := congrArg T.prevF h; rw [T.prevF_nextF] at this
                    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by dsimp only [e₁, e₂, DartTri.prevF] at this ⊢; rwa [T.nextF_cube] at this)))))
                have hnx_out := hnot6 x hx_out
                have hpx_out := hnot6 (T.nextF x) hnx_out
                have hnx_eq : T'.nextF x = T.nextF x := hnf'_out x hx_out
                have hpx_eq : T'.prevF x = T.prevF x := by
                  unfold DartTri.prevF; rw [hnx_eq, hnf'_out (T.nextF x) hnx_out]
                rw [hc_out x h1 h4,
                    hc_out (T.nextF x) (fun h => hnx_out (by simp [h])) (fun h => hnx_out (by simp [h])),
                    hc_out (T.prevF x) (fun h => hpx_out (by unfold DartTri.prevF at h; simp [h]))
                      (fun h => hpx_out (by unfold DartTri.prevF at h; simp [h])),
                    ← hnx_eq, ← hpx_eq]
                exact hc'_face x hx
  obtain ⟨α, hα⟩ := hH1 c hc_tw hc_face
  refine ⟨α, fun x hx => ?_⟩
  have hv'_d0 : T'.vert d₀ = T.vert e₂ := by change (if d₀ = d₀ then T.vert e₂ else _) = _; simp
  have hv'_e0 : T'.vert e₀ = T.vert d₂ := by change (if e₀ = d₀ then _ else if e₀ = e₀ then T.vert d₂ else _) = _; simp [hd0_e0.symm]
  have hv'_out : ∀ y, y ≠ d₀ → y ≠ e₀ → T'.vert y = T.vert y := fun y h1 h2 => by
    change (if y = d₀ then _ else if y = e₀ then _ else T.vert y) = _; simp [h1, h2]
  by_cases h1 : x = d₀
  · rw [h1]
    have hhd' : T'.head d₀ = T.vert d₂ := hv'_e0
    have hd2_eq := hα d₂ hd₂
    have he1_eq := hα e₁ he₁
    rw [hc_out d₂ hd02.symm hd2_e0] at hd2_eq
    rw [hc_out e₁ hd0_e1.symm he01.symm] at he1_eq
    have hhd_d2 : T.head d₂ = T.vert d₀ := by
      unfold DartTri.head; rw [← T.vert_nextF, T.nextF_prevF]
    have hv_e1 : T.vert e₁ = T.vert d₀ := by
      dsimp only [e₁, e₀]; rw [T.vert_nextF, T.twin_invol]
    have hhd_e1 : T.head e₁ = T.vert e₂ := by
      unfold DartTri.head; rw [← T.vert_nextF]; rfl
    rw [hhd_d2] at hd2_eq
    rw [hv_e1, hhd_e1] at he1_eq
    rw [hhd', hv'_d0]; linarith
  · by_cases h2 : x = e₀
    · rw [h2]
      have hhd' : T'.head e₀ = T.vert e₂ := by
        unfold DartTri.head; change T'.vert (T.twin e₀) = _; rw [T.twin_invol]; exact hv'_d0
      have hd1_eq := hα d₁ hd₁
      have he2_eq := hα e₂ he₂
      rw [hc_out d₁ hd01.symm hd1_e0] at hd1_eq
      rw [hc_out e₂ hd0_e2.symm he02.symm] at he2_eq
      have hhd_e2 : T.head e₂ = T.vert e₀ := by
        unfold DartTri.head; rw [← T.vert_nextF, T.nextF_prevF]
      have hv_d1 : T.vert d₁ = T.vert e₀ := T.vert_nextF d₀
      have hhd_d1 : T.head d₁ = T.vert d₂ := by
        unfold DartTri.head; rw [← T.vert_nextF]; rfl
      rw [hhd_d1, hv_d1] at hd1_eq
      rw [hhd_e2] at he2_eq
      rw [hhd', hv'_e0]; linarith
    · have htx1 : T.twin x ≠ d₀ := fun h => h2 (by have := congrArg T.twin h; rwa [T.twin_invol] at this)
      have htx2 : T.twin x ≠ e₀ := fun h => h1 (by have := congrArg T.twin h; rwa [T.twin_invol, T.twin_invol] at this)
      have hhd' : T'.head x = T.head x := hv'_out (T.twin x) htx1 htx2
      rw [hhd', hv'_out x h1 h2, ← hc_out x h1 h2]
      exact hα x hx

/-! ### Forest-cut dual connectivity (`dual_connected_of_forest_cut`) -/

/-- A `twin`-closed dart set `Cut` is a *forest* (acyclic) if it contains no nonempty
non-backtracking closed directed cycle. -/
def IsForestDarts (T : DartTri D V) (Cut : Finset D) : Prop :=
  ∀ (L : List D) (hne : L ≠ []),
    (∀ d ∈ L, d ∈ Cut) →
    (∀ i : Fin L.length,
      T.head L[i] = T.vert (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)))) →
    (∀ i : Fin L.length,
      L[(i.val + 1) % L.length]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)) ≠ T.twin L[i]) →
    False

/-- Cutting a dual-connected `nextF`-closed disk `DiskD` along any acyclic `twin`-closed interior
edge set `Cut` (disjoint from the boundary collar) leaves `DiskD` dual-connected! -/
theorem dual_connected_of_forest_cut (G : PlaneTri D V) (DiskD Cut : Finset D)
    (hD_nf : ∀ d ∈ DiskD, G.T.nextF d ∈ DiskD)
    (hCut_tw : ∀ d ∈ Cut, G.T.twin d ∈ Cut)
    (hD_conn : ∀ d₁ ∈ DiskD, ∀ d₂ ∈ DiskD,
      DualReach G.T DiskD (DiskD.filter (fun d => G.T.twin d ∈ DiskD)) d₁ d₂)
    (hforest : IsForestDarts G.T Cut)
    (d₀ : D) (hd₀ : d₀ ∈ DiskD)
    (hbdry_reach : ∀ d ∈ DiskD, G.T.twin d ∉ DiskD →
      DualReach G.T DiskD ((DiskD.filter (fun x => G.T.twin x ∈ DiskD)) \ Cut) d₀ d) :
    ∀ d ∈ DiskD, DualReach G.T DiskD ((DiskD.filter (fun x => G.T.twin x ∈ DiskD)) \ Cut) d₀ d := by
  set T := G.T
  set C_all := DiskD.filter (fun x => T.twin x ∈ DiskD)
  set C := C_all \ Cut
  set Comp := DiskD.filter (fun d => DualReach T DiskD C d₀ d)
  set S₂ := DiskD \ Comp
  have hComp_nf : ∀ d ∈ Comp, T.nextF d ∈ Comp := by
    intro d hd
    have ⟨hdD, ⟨w, hv, he⟩⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨hD_nf d hdD, w ++ [.nextF], ?_, by rw [walkDart_append, he]; rfl⟩
    exact dualWalkValid_append hv (by rw [he]; exact ⟨hdD, hD_nf d hdD⟩)
  have hS₂_nf : ∀ d ∈ S₂, T.nextF d ∈ S₂ := by
    intro d hd
    have ⟨hdD, hdC⟩ := Finset.mem_sdiff.mp hd
    refine Finset.mem_sdiff.mpr ⟨hD_nf d hdD, fun h => hdC ?_⟩
    have := hComp_nf _ (hComp_nf _ h)
    rwa [T.nextF_cube] at this
  have hS₂_int : ∀ d ∈ S₂, T.twin d ∈ DiskD := by
    intro d hd
    have ⟨hdD, hdC⟩ := Finset.mem_sdiff.mp hd
    by_contra hnot
    exact hdC (Finset.mem_filter.mpr ⟨hdD, hbdry_reach d hdD hnot⟩)
  have hS₂_empty : S₂ = ∅ := by
    by_contra hne
    obtain ⟨d_bad, hd_bad⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hd_badD : d_bad ∈ DiskD := (Finset.mem_sdiff.mp hd_bad).1
    set B := S₂.filter (fun d => T.twin d ∈ Comp)
    have hB_sub_Cut : ∀ d ∈ B, d ∈ Cut := by
      intro d hd
      have ⟨hdS₂, htwComp⟩ := Finset.mem_filter.mp hd
      by_contra hnotCut
      have hdD : d ∈ DiskD := (Finset.mem_sdiff.mp hdS₂).1
      have htwD : T.twin d ∈ DiskD := (Finset.mem_filter.mp htwComp).1
      have htwC : T.twin d ∈ C := Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨htwD, by rw [T.twin_invol]; exact hdD⟩,
         fun h => hnotCut (by have := hCut_tw _ h; rwa [T.twin_invol] at this)⟩
      obtain ⟨w, hv, he⟩ := (Finset.mem_filter.mp htwComp).2
      have hreach : DualReach T DiskD C d₀ d :=
        ⟨w ++ [.twin], dualWalkValid_append hv (by rw [he]; exact ⟨htwC, by rw [T.twin_invol]; exact hdD⟩),
         by rw [walkDart_append, he]; exact T.twin_invol d⟩
      exact (Finset.mem_sdiff.mp hdS₂).2 (Finset.mem_filter.mpr ⟨hdD, hreach⟩)
    have hB_nonempty : B.Nonempty := by
      obtain ⟨w, hv, he⟩ := hD_conn d₀ hd₀ d_bad hd_badD
      have hd₀_Comp : d₀ ∈ Comp := Finset.mem_filter.mpr ⟨hd₀, [], hd₀, rfl⟩
      have hstep_ex : ∀ (x : D) (l : List DartStep),
          x ∈ Comp → DualWalkValid T DiskD C_all x l → walkDart T x l ∈ S₂ →
          ∃ d ∈ B, True := by
        intro x l; induction l generalizing x with
        | nil => intro hx _ hxs; exact absurd hx (Finset.mem_sdiff.mp hxs).2
        | cons s ss ih =>
          intro hx hvl hlast
          cases s with
          | nextF => exact ih (T.nextF x) (hComp_nf x hx) hvl.2 hlast
          | prevF => exact ih (T.prevF x) (hComp_nf _ (hComp_nf x hx)) hvl.2 hlast
          | twin =>
            by_cases htw : T.twin x ∈ Comp
            · exact ih (T.twin x) htw hvl.2 hlast
            · have htwD : T.twin x ∈ DiskD := (Finset.mem_filter.mp hvl.1).2
              refine ⟨T.twin x, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨htwD, htw⟩, ?_⟩, trivial⟩
              rwa [T.twin_invol]
      obtain ⟨d, hd, _⟩ := hstep_ex d₀ w hd₀_Comp hv (he ▸ hd_bad)
      exact ⟨d, hd⟩
    -- At every `d ∈ B`, stepping `rotVInv` from `e₀ = nextF d ∈ S₂` hits a first exit `d' ∈ B`!
    have hvert_rotVInv : ∀ x : D, T.vert (T.rotVInv x) = T.vert x := by
      intro x
      have h := T.vert_rotV (T.rotVInv x)
      rw [T.rotV_rotVInv] at h; exact h.symm
    have hvert_rotVInv_iter : ∀ n x, T.vert (T.rotVInv^[n] x) = T.vert x := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ih => intro x; rw [Function.iterate_succ_apply', hvert_rotVInv, ih]
    have hnext_B : ∀ d ∈ B, ∃ d' ∈ B, T.vert d' = T.head d ∧ d' ≠ T.twin d := by
      intro d hd
      have ⟨hdS₂, htwComp⟩ := Finset.mem_filter.mp hd
      set e₀ := T.nextF d
      have he₀_S₂ : e₀ ∈ S₂ := hS₂_nf d hdS₂
      have he₀_vert : T.vert e₀ = T.head d := T.vert_nextF d
      have hrot_e₀ : T.rotV e₀ = T.twin d := by
        change T.twin (T.prevF (T.nextF d)) = T.twin d; rw [T.prevF_nextF]
      have hrotVInv_deg : T.rotVInv^[G.deg (T.head d)] e₀ = e₀ := by
        have h1 := G.rotV_pow_deg e₀
        rw [he₀_vert] at h1
        have hcomm : ∀ n x, T.rotVInv^[n] (T.rotV^[n] x) = x := by
          intro n; induction n with
          | zero => intro _; rfl
          | succ n ih =>
            intro x
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply', T.rotVInv_rotV, ih]
        have h2 := hcomm (G.deg (T.head d)) e₀
        rwa [h1] at h2
      have hdeg_pos : 1 ≤ G.deg (T.head d) := G.deg_pos (T.head d)
      have hlast_not : T.rotVInv^[G.deg (T.head d) - 1] e₀ ∉ S₂ := by
        have hstep : T.rotVInv^[G.deg (T.head d) - 1] e₀ = T.rotV e₀ := by
          have h1 : T.rotVInv (T.rotVInv^[G.deg (T.head d) - 1] e₀) = e₀ := by
            rw [← Function.iterate_succ_apply' T.rotVInv _ e₀,
                show (G.deg (T.head d) - 1).succ = G.deg (T.head d) by omega]
            exact hrotVInv_deg
          have h2 := congrArg T.rotV h1
          rwa [T.rotV_rotVInv] at h2
        rw [hstep, hrot_e₀]
        exact (Finset.mem_sdiff.mp · |>.2 htwComp)
      have hex_exit : ∃ k : ℕ, T.rotVInv^[k] e₀ ∉ S₂ := ⟨G.deg (T.head d) - 1, hlast_not⟩
      set k := Nat.find hex_exit
      have hk_not : T.rotVInv^[k] e₀ ∉ S₂ := Nat.find_spec hex_exit
      have hk_pos : 1 ≤ k := by
        by_contra h0; have hk0 : k = 0 := by omega
        rw [hk0] at hk_not; exact hk_not he₀_S₂
      set x := T.rotVInv^[k - 1] e₀
      have hx_S₂ : x ∈ S₂ := by
        by_contra hnot
        exact Nat.find_min hex_exit (by omega : k - 1 < k) hnot
      have hnxt_not : T.rotVInv x ∉ S₂ := by
        have : T.rotVInv x = T.rotVInv^[k] e₀ := by
          dsimp only [x]; rw [← Function.iterate_succ_apply' T.rotVInv _ e₀, show (k - 1).succ = k by omega]
        rwa [this]
      have htwx_not : T.twin x ∉ S₂ := fun h => hnxt_not (hS₂_nf (T.twin x) h)
      have htwx_D : T.twin x ∈ DiskD := hS₂_int x hx_S₂
      have htwx_Comp : T.twin x ∈ Comp := by
        by_contra hnot
        exact htwx_not (Finset.mem_sdiff.mpr ⟨htwx_D, hnot⟩)
      refine ⟨x, Finset.mem_filter.mpr ⟨hx_S₂, htwx_Comp⟩, ?_, ?_⟩
      · rw [hvert_rotVInv_iter, he₀_vert]
      · intro heq; rw [heq] at hx_S₂; exact (Finset.mem_sdiff.mp hx_S₂).2 htwComp
    -- Pigeonhole on the finite set `B` yields a nonempty non-backtracking cycle in `B ⊆ Cut`!
    obtain ⟨b₀, hb₀⟩ := hB_nonempty
    let nxt : D → D := fun d => if h : d ∈ B then (hnext_B d h).choose else d
    have hnxt_mem : ∀ n, nxt^[n] b₀ ∈ B := by
      intro n; induction n with
      | zero => exact hb₀
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        dsimp only [nxt]; rw [dif_pos ih]; exact (hnext_B _ ih).choose_spec.1
    have hnxt_spec : ∀ n, T.vert (nxt^[n + 1] b₀) = T.head (nxt^[n] b₀) ∧
        nxt^[n + 1] b₀ ≠ T.twin (nxt^[n] b₀) := by
      intro n
      have ih := hnxt_mem n
      rw [Function.iterate_succ_apply']
      dsimp only [nxt]; rw [dif_pos ih]
      exact (hnext_B _ ih).choose_spec.2
    have hnot_inj : ¬ Set.InjOn (fun k : ℕ => nxt^[k] b₀) (Finset.range (B.card + 1) : Set ℕ) := by
      intro hinj
      have hsub : (Finset.range (B.card + 1)).image (fun k => nxt^[k] b₀) ⊆ B := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        exact hnxt_mem k
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hle
      omega
    unfold Set.InjOn at hnot_inj; push Not at hnot_inj
    obtain ⟨i, hi, j, hj, heq_ij, hne_ij⟩ := hnot_inj
    obtain ⟨a, b, hab_lt, heq_ab⟩ : ∃ a b : ℕ, a < b ∧ nxt^[a] b₀ = nxt^[b] b₀ := by
      rcases lt_or_gt_of_ne hne_ij with h | h
      · exact ⟨i, j, h, heq_ij⟩
      · exact ⟨j, i, h, heq_ij.symm⟩
    set m := b - a
    have hm_pos : 0 < m := by omega
    let L : List D := (List.range m).map (fun t => nxt^[a + t] b₀)
    have hL_len : L.length = m := by simp [L]
    have hL_ne : L ≠ [] := by intro h; rw [h] at hL_len; simp at hL_len; omega
    have hL_get : ∀ (t : ℕ) (ht : t < L.length), L[t] = nxt^[a + t] b₀ := by
      intro t ht; simp [L]
    have hL_mem : ∀ d ∈ L, d ∈ Cut := by
      intro d hd; simp only [L, List.mem_map] at hd
      rcases hd with ⟨t, _, rfl⟩; exact hB_sub_Cut _ (hnxt_mem (a + t))
    have hL_cyc : ∀ idx : Fin L.length,
        T.head L[idx] = T.vert (L[(idx.val + 1) % L.length]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) idx.isLt))) ∧
        L[(idx.val + 1) % L.length]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) idx.isLt)) ≠ T.twin L[idx] := by
      intro idx
      simp only [Fin.getElem_fin]
      rw [hL_get idx.val idx.isLt, hL_get ((idx.val + 1) % L.length) _]
      by_cases hlast : idx.val + 1 < L.length
      · rw [Nat.mod_eq_of_lt hlast, show a + (idx.val + 1) = (a + idx.val) + 1 by omega]
        exact ⟨(hnxt_spec (a + idx.val)).1.symm, (hnxt_spec (a + idx.val)).2⟩
      · have heq_l : idx.val + 1 = L.length := by omega
        rw [heq_l, Nat.mod_self, add_zero]
        have heq_b : a + idx.val + 1 = b := by omega
        have hstep := hnxt_spec (a + idx.val)
        rw [heq_b, ← heq_ab] at hstep
        exact ⟨hstep.1.symm, hstep.2⟩
    exact hforest L hL_ne hL_mem (fun idx => (hL_cyc idx).1) (fun idx => (hL_cyc idx).2)
  intro d hd
  have hmem : d ∈ Comp := by
    by_contra hnot
    have : d ∈ S₂ := Finset.mem_sdiff.mpr ⟨hd, hnot⟩
    rw [hS₂_empty] at this; exact Finset.notMem_empty d this
  exact (Finset.mem_filter.mp hmem).2

/-! ### Canonical per-face trial frames (`faceRep`, `trialDir`, `trialPos`) -/

/-- The 3-element dart set of the face containing `d`. -/
noncomputable def faceSet (T : DartTri D V) (d : D) : Finset D :=
  {d, T.nextF d, T.prevF d}

lemma faceSet_nextF (T : DartTri D V) (d : D) : faceSet T (T.nextF d) = faceSet T d := by
  ext x; simp only [faceSet, Finset.mem_insert, Finset.mem_singleton]
  rw [T.prevF_nextF]; unfold DartTri.prevF; tauto

lemma mem_faceSet_self (T : DartTri D V) (d : D) : d ∈ faceSet T d := by
  simp [faceSet]

/-- Canonical representative dart of the face of `d`, invariant under `nextF`. -/
noncomputable def faceRep (T : DartTri D V) (d : D) : D :=
  (⟨d, mem_faceSet_self T d⟩ : (faceSet T d).Nonempty).choose

lemma faceRep_mem (T : DartTri D V) (d : D) : faceRep T d ∈ faceSet T d :=
  (⟨d, mem_faceSet_self T d⟩ : (faceSet T d).Nonempty).choose_spec

private lemma nonempty_choose_eq {α : Type*} {s t : Finset α}
    (h : s = t) (hs : s.Nonempty) (ht : t.Nonempty) : hs.choose = ht.choose := by
  subst h; rfl

lemma faceRep_nextF (T : DartTri D V) (d : D) : faceRep T (T.nextF d) = faceRep T d := by
  unfold faceRep
  exact nonempty_choose_eq (faceSet_nextF T d) _ _

lemma dart_eq_faceRep_cases (T : DartTri D V) (d : D) :
    d = faceRep T d ∨ d = T.nextF (faceRep T d) ∨ d = T.prevF (faceRep T d) := by
  have hm := faceRep_mem T d
  simp only [faceSet, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h
  · left; exact h.symm
  · right; right; rw [h]; exact (T.prevF_nextF d).symm
  · right; left; rw [h]; exact (T.nextF_prevF d).symm

/-- Conversion between `ZMod 6` and `Fin 6`. -/
def zmod6ToFin6 (x : ZMod 6) : Fin 6 := ⟨x.val, x.isLt⟩
def fin6ToZMod6 (x : Fin 6) : ZMod 6 := (x.val : ZMod 6)

lemma fin6ToZMod6_zmod6ToFin6 (x : ZMod 6) : fin6ToZMod6 (zmod6ToFin6 x) = x := by
  fin_cases x <;> rfl

lemma zmod6ToFin6_fin6ToZMod6 (x : Fin 6) : zmod6ToFin6 (fin6ToZMod6 x) = x := by
  fin_cases x <;> rfl

lemma zmod6ToFin6_add (x y : ZMod 6) : zmod6ToFin6 (x + y) = zmod6ToFin6 x + zmod6ToFin6 y := by
  fin_cases x <;> fin_cases y <;> rfl

/-- Per-face trial direction `δ₀ : D → ZMod 6` advancing by `+2` along `nextF`. -/
noncomputable def trialDir (T : DartTri D V) (d : D) : ZMod 6 :=
  let r := faceRep T d
  if d = r then 0 else if d = T.nextF r then 2 else 4

lemma trialDir_nextF (T : DartTri D V) (d : D) : trialDir T (T.nextF d) = trialDir T d + 2 := by
  unfold trialDir
  rw [faceRep_nextF]
  set r := faceRep T d
  have hne1 : T.nextF r ≠ r := T.nextF_ne r
  have hne2 : T.prevF r ≠ r := fun h =>
    T.nextF_ne r (by have := congrArg T.nextF h; rw [T.nextF_prevF] at this; exact this.symm)
  have hne12 : T.nextF r ≠ T.prevF r := fun h =>
    T.nextF_ne (T.nextF r) (by unfold DartTri.prevF at h; exact h.symm)
  have hcases : d = r ∨ d = T.nextF r ∨ d = T.prevF r := dart_eq_faceRep_cases T d
  rcases hcases with h | h | h
  · rw [h]; simp only [hne1, ↓reduceIte]; decide
  · rw [h]; change (if T.prevF r = r then (0 : ZMod 6) else if T.prevF r = T.nextF r then 2 else 4) =
      (if T.nextF r = r then 0 else if T.nextF r = T.nextF r then 2 else 4) + 2
    simp only [hne1, hne2, hne12.symm, ↓reduceIte]; decide
  · rw [h, T.nextF_prevF]
    simp only [hne2, hne12.symm, ↓reduceIte]; decide

lemma trialDir_prevF (T : DartTri D V) (d : D) : trialDir T (T.prevF d) = trialDir T d - 2 := by
  have h1 := trialDir_nextF T (T.prevF d)
  rw [T.nextF_prevF] at h1
  exact eq_sub_of_add_eq h1.symm

/-- Per-face trial position `p₀ : D → Eis` respecting `unitVec (dir d)` along `nextF`. -/
noncomputable def trialPos (T : DartTri D V) (dir : D → Fin 6) (d : D) : Eis :=
  let r := faceRep T d
  if d = r then (0, 0)
  else if d = T.nextF r then unitVec (dir r)
  else eNeg (unitVec (dir (T.prevF r)))

lemma trialPos_nextF (T : DartTri D V) (dir : D → Fin 6) (d : D)
    (hdir : dir (T.nextF (faceRep T d)) = dir (faceRep T d) + 2 ∧
            dir (T.prevF (faceRep T d)) = dir (faceRep T d) + 4) :
    trialPos T dir (T.nextF d) = eAdd (trialPos T dir d) (unitVec (dir d)) := by
  unfold trialPos
  rw [faceRep_nextF]
  set r := faceRep T d
  have hne1 : T.nextF r ≠ r := T.nextF_ne r
  have hne2 : T.prevF r ≠ r := fun h =>
    T.nextF_ne r (by have := congrArg T.nextF h; rw [T.nextF_prevF] at this; exact this.symm)
  have hne12 : T.nextF r ≠ T.prevF r := fun h =>
    T.nextF_ne (T.nextF r) (by unfold DartTri.prevF at h; exact h.symm)
  have hcases : d = r ∨ d = T.nextF r ∨ d = T.prevF r := dart_eq_faceRep_cases T d
  rcases hcases with h | h | h
  · rw [h]; simp only [hne1, ↓reduceIte, eAdd, zero_add]
  · rw [h]
    change (if T.prevF r = r then (0, 0) else if T.prevF r = T.nextF r then unitVec (dir r) else eNeg (unitVec (dir (T.prevF r)))) =
      eAdd (if T.nextF r = r then (0, 0) else if T.nextF r = T.nextF r then unitVec (dir r) else eNeg (unitVec (dir (T.prevF r)))) (unitVec (dir (T.nextF r)))
    simp only [hne1, hne2, hne12.symm, ↓reduceIte, hdir.1, hdir.2]
    have h0 := unitVec_tri_zero (dir r)
    have hx := congrArg Prod.fst h0; have hy := congrArg Prod.snd h0
    simp only [eAdd] at hx hy
    ext <;> (simp only [eAdd, eNeg]; omega)
  · rw [h, T.nextF_prevF]
    simp only [hne2, hne12.symm, ↓reduceIte]
    ext <;> (simp only [eAdd, eNeg]; omega)

/-! ### Step 1: Abelian `ZMod 6` direction builder from `PrimalH1Zero` -/

/-- Exact incoming-dart mismatch sum around an interior vertex `v`:
`∑_{head d = v} (δ₀(twin d) - δ₀(d) - 3) = -(G.defc v : ZMod 6)`. -/
lemma sum_dir_mismatch_vertex (G : PlaneTri D V) (S : Finset D) (v : V)
    (hS_all : ∀ d : D, G.T.head d = v → d ∈ S) :
    ∑ d ∈ S.filter (fun d => G.T.head d = v),
        (trialDir G.T (G.T.twin d) - trialDir G.T d - 3) =
      -((G.defc v : ℤ) : ZMod 6) := by
  set T := G.T
  set Fin_in := S.filter (fun d => T.head d = v)
  set Fin_out := Fin_in.image T.nextF
  have hinj_nf : Set.InjOn T.nextF (Fin_in : Set D) := fun a _ b _ h => by
    have := congrArg T.prevF h; rwa [T.prevF_nextF, T.prevF_nextF] at this
  -- `Fin_out` is closed under `rotV` and equals the full `rotV`-orbit of `v` (card = `G.deg v`)!
  have hFin_out_mem : ∀ e : D, e ∈ Fin_out ↔ T.vert e = v := by
    intro e; constructor
    · intro he
      rcases Finset.mem_image.mp he with ⟨d, hd, rfl⟩
      rw [T.vert_nextF]; exact (Finset.mem_filter.mp hd).2
    · intro hv
      refine Finset.mem_image.mpr ⟨T.prevF e, Finset.mem_filter.mpr ⟨?_, ?_⟩, T.nextF_prevF e⟩
      · apply hS_all; unfold DartTri.head; rw [← T.vert_nextF, T.nextF_prevF]; exact hv
      · unfold DartTri.head; rw [← T.vert_nextF, T.nextF_prevF]; exact hv
  -- Reindex sum over `Fin_in` via `d ↦ nextF d` to `Fin_out`:
  have hsum1 : ∑ d ∈ Fin_in, (trialDir T (T.twin d) - trialDir T d - 3) =
      ∑ e ∈ Fin_out, (trialDir T (T.rotV e) - trialDir T e - 1) := by
    rw [Finset.sum_image (fun a ha b hb h => hinj_nf ha hb h)]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hrot : T.rotV (T.nextF d) = T.twin d := by
      unfold DartTri.rotV; rw [T.prevF_nextF]
    have htd : trialDir T d = trialDir T (T.nextF d) - 2 := by
      have h := trialDir_prevF T (T.nextF d); rwa [T.prevF_nextF] at h
    rw [hrot, htd]; ring
  rw [hsum1, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  -- `rotV` permutes `Fin_out`, so `∑ trialDir (rotV e) = ∑ trialDir e`!
  have hrot_sum : ∑ e ∈ Fin_out, trialDir T (T.rotV e) = ∑ e ∈ Fin_out, trialDir T e := by
    refine Finset.sum_nbij T.rotV ?_ ?_ ?_ (fun _ _ => rfl)
    · intro e he; rw [hFin_out_mem, T.vert_rotV]; exact (hFin_out_mem e).mp he
    · intro a _ b _ h; have := congrArg T.rotVInv h; rwa [T.rotVInv_rotV, T.rotVInv_rotV] at this
    · intro b hb
      refine ⟨T.rotVInv b, Finset.mem_coe.mpr ((hFin_out_mem _).mpr ?_), T.rotV_rotVInv b⟩
      have h1 := T.vert_rotV (T.rotVInv b); rw [T.rotV_rotVInv] at h1
      exact h1.symm.trans ((hFin_out_mem b).mp (Finset.mem_coe.mp hb))
  rw [hrot_sum, sub_self, zero_sub, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- `Fin_out.card = G.deg v`:
  have hcard : Fin_out.card = G.deg v := by
    obtain ⟨d₀, hd₀⟩ := G.exists_dart v
    have hbij : Fin_out = (Finset.range (G.deg v)).image (fun k => T.rotV^[k] d₀) := by
      ext e; rw [hFin_out_mem, Finset.mem_image]
      constructor
      · intro hv
        obtain ⟨k, hk, heq⟩ := G.rotV_trans d₀ e (hd₀.trans hv.symm)
        rw [hd₀] at hk
        exact ⟨k, Finset.mem_range.mpr hk, heq⟩
      · rintro ⟨k, _, rfl⟩
        have hiter : ∀ n x, T.vert (T.rotV^[n] x) = T.vert x := by
          intro n; induction n with
          | zero => intro _; rfl
          | succ n ih => intro x; rw [Function.iterate_succ_apply', T.vert_rotV, ih]
        rw [hiter, hd₀]
    have hinj_rot : Set.InjOn (fun k => T.rotV^[k] d₀) (Finset.range (G.deg v) : Set ℕ) := by
      have haux : ∀ a b, a < G.deg v → b < G.deg v → a < b → T.rotV^[a] d₀ = T.rotV^[b] d₀ → False := by
        intro a b ha hb hlt heq
        have hpow : T.rotV^[b - a] d₀ = d₀ := by
          have h1 : T.rotV^[a] (T.rotV^[b - a] d₀) = T.rotV^[a] d₀ := by
            rw [← Function.iterate_add_apply T.rotV a (b - a) d₀, show a + (b - a) = b by omega, heq]
          have hcancel : ∀ n x y, T.rotV^[n] x = T.rotV^[n] y → x = y := by
            intro n; induction n with
            | zero => intro _ _ h; exact h
            | succ n ih =>
              intro x y h
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
              apply ih; have := congrArg T.rotVInv h; rwa [T.rotVInv_rotV, T.rotVInv_rotV] at this
          exact hcancel a _ _ h1
        exact G.rotV_inj_lt d₀ (b - a) (by omega) (by rw [hd₀]; omega) hpow
      intro i hi j hj heq
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact haux i j hi hj h heq
      · exact haux j i hj hi h heq.symm
    rw [hbij, Finset.card_image_of_injOn hinj_rot, Finset.card_range]
  rw [hcard]
  unfold PlaneTri.defc
  push_cast
  have h6 : (6 : ZMod 6) = 0 := by decide
  rw [h6, sub_zero]

/-- **Step 1 Master Theorem (`build_dir_of_primal_H1`)**:
Given `DiskD` with `PrimalH1Zero`, `S ⊆ DiskD` (`nextF`-closed), `C ⊆ int(S)` (`twin`-closed),
and a root dart `d₀ ∈ S` with initial direction `k₀ : Fin 6`:
if every `α : V → ℤ` vanishing on `V_bdry := (∂DiskD).image vert` and constant along `DiskD \ C`
satisfies `∑ v ∈ V_int, α v • (G.defc v : ZMod 6) = 0`, then there exists `dir : D → Fin 6`
with `dir d₀ = k₀`, `dir (nextF d) = dir d + 2` on `Comp(d₀)`, and `dir (twin d) = dir d + 3` on `Comp(d₀) ∩ C`! -/
theorem build_dir_of_primal_H1 (G : PlaneTri D V) (DiskD S C : Finset D)
    (hD_nf : ∀ d ∈ DiskD, G.T.nextF d ∈ DiskD)
    (hS_sub : S ⊆ DiskD) (hS_nf : ∀ d ∈ S, G.T.nextF d ∈ S)
    (hC_sub : C ⊆ S) (hC_tw : ∀ d ∈ C, G.T.twin d ∈ C)
    (hC_int : ∀ d ∈ C, G.T.twin d ∈ DiskD)
    (hH1 : PrimalH1Zero G.T DiskD)
    (hbdry_conn : ∀ α : V → ℤ,
      (∀ d ∈ DiskD, G.T.twin d ∉ DiskD → α (G.T.head d) = α (G.T.vert d)) →
      ∃ c₀ : ℤ, ∀ d ∈ DiskD, G.T.twin d ∉ DiskD → α (G.T.vert d) = c₀ ∧ α (G.T.head d) = c₀)
    (hbdry_deg6 : ∀ d ∈ DiskD, G.T.twin d ∉ DiskD → G.deg (G.T.vert d) = 6 ∧ G.deg (G.T.head d) = 6)
    (hint_full : ∀ v : V, v ∈ (DiskD.filter (fun d => G.T.twin d ∈ DiskD)).image G.T.head →
      (∀ d ∈ DiskD, G.T.twin d ∉ DiskD → G.T.vert d ≠ v ∧ G.T.head d ≠ v) →
      ∀ d : D, G.T.head d = v → d ∈ DiskD ∧ G.T.twin d ∈ DiskD)
    (hbal : ∀ α : V → ℤ,
      (∀ d ∈ DiskD, G.T.twin d ∉ DiskD → α (G.T.vert d) = 0 ∧ α (G.T.head d) = 0) →
      (∀ d ∈ DiskD, d ∉ C → α (G.T.head d) = α (G.T.vert d)) →
      ∑ v ∈ (DiskD.filter (fun d => G.T.twin d ∈ DiskD)).image G.T.head,
        α v • ((G.defc v : ℤ) : ZMod 6) = 0)
    (d₀ : D) (hd₀ : d₀ ∈ S) (k₀ : Fin 6) :
    ∃ dir : D → Fin 6,
      dir d₀ = k₀ ∧
      (∀ d, DualReach G.T S C d₀ d → d ∈ S → dir (G.T.nextF d) = dir d + 2) ∧
      (∀ d, DualReach G.T S C d₀ d → d ∈ C → dir (G.T.twin d) = dir d + 3) := by
  set T := G.T
  set C_all := DiskD.filter (fun d => T.twin d ∈ DiskD)
  let m : D → ZMod 6 := fun d => trialDir T (T.twin d) - trialDir T d - 3
  have hm_anti : ∀ d : D, m (T.twin d) = -m d := by
    intro d; dsimp only [m]; rw [T.twin_invol]
    have h3 : -(3 : ZMod 6) = 3 := by decide
    calc trialDir T d - trialDir T (T.twin d) - 3
        = -(trialDir T (T.twin d) - trialDir T d) + (-3) := by ring
      _ = -(trialDir T (T.twin d) - trialDir T d) + 3 := by rw [h3]
      _ = -(trialDir T (T.twin d) - trialDir T d - 3) := by ring
  let ψ : D → ZMod 6 := fun d => -m d
  have hψ_anti : ∀ d ∈ C, ψ (T.twin d) = -ψ d := fun d _ => by dsimp only [ψ]; rw [hm_anti]
  have hcyc : ∀ d ∈ S, ∀ w : List DartStep, DualWalkValid T S C d w → walkDart T d w = d →
      dualWalkSum T ψ d w = 0 := by
    intro d hdS w hv hcl
    rw [dualWalkSum_eq_edge_sum T S C hC_tw ψ hψ_anti d w hv]
    set c := dualWalkCycle T d w
    have hc_tw : ∀ x ∈ DiskD, T.twin x ∈ DiskD → c (T.twin x) = -c x :=
      fun x _ _ => dualWalkCycle_twin T d w x
    have hc_face : ∀ x ∈ DiskD, c x + c (T.nextF x) + c (T.prevF x) = 0 := by
      intro x _; have h := dualWalkCycle_face_sum T d w x; rw [hcl, sub_self] at h; exact h
    obtain ⟨α₀, hα₀⟩ := hH1 c hc_tw hc_face
    have hconst_out : ∀ x ∈ DiskD, x ∉ C → α₀ (T.head x) = α₀ (T.vert x) := by
      intro x hx hxC
      have h0 : c x = 0 := dualWalkCycle_support hC_tw hv hxC
      have h1 := hα₀ x hx
      omega
    have hbd_const : ∀ x ∈ DiskD, T.twin x ∉ DiskD → α₀ (T.head x) = α₀ (T.vert x) :=
      fun x hx htw => hconst_out x hx (fun hxC => htw (hC_int x hxC))
    obtain ⟨c₀, hc₀⟩ := hbdry_conn α₀ hbd_const
    let α : V → ℤ := fun v => α₀ v - c₀
    have hα_bdry : ∀ x ∈ DiskD, T.twin x ∉ DiskD → α (T.vert x) = 0 ∧ α (T.head x) = 0 := by
      intro x hx htw; have ⟨h1, h2⟩ := hc₀ x hx htw; dsimp only [α]; omega
    have hα_out : ∀ x ∈ DiskD, x ∉ C → α (T.head x) = α (T.vert x) := by
      intro x hx hxC; have h1 := hconst_out x hx hxC; dsimp only [α]; omega
    have hc_eq_α : ∀ x ∈ DiskD, c x = α (T.head x) - α (T.vert x) := by
      intro x hx; rw [hα₀ x hx]; dsimp only [α]; ring
    have hC_sub_all : C ⊆ C_all := fun x hx => Finset.mem_filter.mpr ⟨hS_sub (hC_sub hx), hC_int x hx⟩
    have hC_all_tw : ∀ x ∈ C_all, T.twin x ∈ C_all := fun x hx => by
      have ⟨h1, h2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨h2, by rw [T.twin_invol]; exact h1⟩
    have hsum_ext : ∑ E ∈ C.image (fun x => s(x, T.twin x)), edgePair c ψ E =
        ∑ E ∈ C_all.image (fun x => s(x, T.twin x)),
          edgePair (fun x => α (T.head x) - α (T.vert x)) ψ E := by
      have hcongr1 : ∑ E ∈ C.image (fun x => s(x, T.twin x)), edgePair c ψ E =
          ∑ E ∈ C.image (fun x => s(x, T.twin x)),
            edgePair (fun x => α (T.head x) - α (T.vert x)) ψ E := by
        refine Finset.sum_congr rfl fun E hE => ?_
        rcases Finset.mem_image.mp hE with ⟨x, hx, rfl⟩
        have h1 : α (T.head (T.twin x)) - α (T.vert (T.twin x)) = -(α (T.head x) - α (T.vert x)) := by
          unfold DartTri.head; rw [T.twin_invol]; ring
        rw [edgePair_mk (hc_tw x (hS_sub (hC_sub hx)) (hC_int x hx)) (hψ_anti x hx),
            edgePair_mk h1 (hψ_anti x hx), hc_eq_α x (hS_sub (hC_sub hx))]
      rw [hcongr1]
      refine Finset.sum_subset (Finset.image_subset_image hC_sub_all) fun E hE hnot => ?_
      rcases Finset.mem_image.mp hE with ⟨x, hx, rfl⟩
      have hx_notC : x ∉ C := fun h => hnot (Finset.mem_image_of_mem _ h)
      have h1 : α (T.head (T.twin x)) - α (T.vert (T.twin x)) = -(α (T.head x) - α (T.vert x)) := by
        unfold DartTri.head; rw [T.twin_invol]; ring
      have h2 : ψ (T.twin x) = -ψ x := by dsimp only [ψ]; rw [hm_anti]
      rw [edgePair_mk h1 h2, hα_out x (Finset.mem_filter.mp hx).1 hx_notC, sub_self, zero_zsmul]
    rw [hsum_ext, edge_sum_coboundary T C_all hC_all_tw α ψ (fun x _ => by dsimp only [ψ]; rw [hm_anti])]
    have hgroup : ∑ x ∈ C_all, α (T.head x) • ψ x =
        ∑ v ∈ C_all.image T.head, α v • (∑ x ∈ C_all.filter (fun x => T.head x = v), ψ x) := by
      have hbi : C_all = (C_all.image T.head).biUnion (fun v => C_all.filter (fun x => T.head x = v)) := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
        exact ⟨fun hx => ⟨T.head x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
      have hdisj : ((C_all.image T.head : Finset V) : Set V).PairwiseDisjoint
          (fun v => C_all.filter (fun x => T.head x = v)) := by
        intro v₁ _ v₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      conv_lhs => rw [hbi]
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    rw [hgroup]
    have hvert_eval : ∑ v ∈ C_all.image T.head, α v • (∑ x ∈ C_all.filter (fun x => T.head x = v), ψ x) =
        ∑ v ∈ C_all.image T.head, α v • ((G.defc v : ℤ) : ZMod 6) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      by_cases hbd : ∃ x ∈ DiskD, T.twin x ∉ DiskD ∧ (T.vert x = v ∨ T.head x = v)
      · obtain ⟨x, hxD, htwx, hxv | hxv⟩ := hbd
        · have hα0 := (hα_bdry x hxD htwx).1; rw [hxv] at hα0; rw [hα0, zero_zsmul, zero_zsmul]
        · have hα0 := (hα_bdry x hxD htwx).2; rw [hxv] at hα0; rw [hα0, zero_zsmul, zero_zsmul]
      · push Not at hbd
        have hall : ∀ x : D, T.head x = v → x ∈ C_all := fun x hx =>
          Finset.mem_filter.mpr (hint_full v hv (fun y hyD htwy => hbd y hyD htwy) x hx)
        have hsum_v := sum_dir_mismatch_vertex G C_all v hall
        have hneg : ∑ x ∈ C_all.filter (fun x => T.head x = v), ψ x =
            -(∑ x ∈ C_all.filter (fun x => T.head x = v), m x) := by
          dsimp only [ψ]; rw [Finset.sum_neg_distrib]
        rw [hneg, hsum_v, neg_neg]
    rw [hvert_eval]
    exact hbal α hα_bdry hα_out
  obtain ⟨φ, hφ0, hφ_nf, hφ_tw⟩ :=
    dual_potential_of_cycles_zero T S C hS_nf hC_sub hC_tw ψ hψ_anti hcyc d₀ hd₀
      (fin6ToZMod6 k₀ - trialDir T d₀)
  refine ⟨fun d => zmod6ToFin6 (trialDir T d + φ d), ?_, ?_, ?_⟩
  · dsimp only; rw [hφ0, add_sub_cancel, zmod6ToFin6_fin6ToZMod6]
  · intro d hr hdS
    dsimp only; rw [trialDir_nextF, hφ_nf d hr hdS, add_right_comm, zmod6ToFin6_add]; rfl
  · intro d hr hdC
    dsimp only; rw [hφ_tw d hr hdC]
    have hcalc : trialDir T (T.twin d) + (φ d + ψ d) = (trialDir T d + φ d) + 3 := by
      dsimp only [ψ, m]; ring
    rw [hcalc, zmod6ToFin6_add]; rfl

/-! ### Step 2: Abelian `Eis` position builder & 2-slit height function from `PrimalH1Zero` -/

/-- Exact incoming-dart position mismatch sum around any uncut interior vertex `v`:
`∑_{head d = v} (p₀(d) + unitVec(dir d) - p₀(twin d)) = (0, 0)`. -/
lemma sum_pos_mismatch_uncut_vertex (G : PlaneTri D V) (S : Finset D) (dir : D → Fin 6) (v : V)
    (hS_all : ∀ d : D, G.T.head d = v → d ∈ S)
    (hdir_nf : ∀ d : D, G.T.head d = v →
      dir (G.T.nextF (faceRep G.T d)) = dir (faceRep G.T d) + 2 ∧
      dir (G.T.prevF (faceRep G.T d)) = dir (faceRep G.T d) + 4) :
    ∑ d ∈ S.filter (fun d => G.T.head d = v),
        (trialPos G.T dir d + unitVec (dir d) - trialPos G.T dir (G.T.twin d)) = (0, 0) := by
  set T := G.T
  set Fin_in := S.filter (fun d => T.head d = v)
  set Fin_out := Fin_in.image T.nextF
  have hinj_nf : Set.InjOn T.nextF (Fin_in : Set D) := fun a _ b _ h => by
    have := congrArg T.prevF h; rwa [T.prevF_nextF, T.prevF_nextF] at this
  have hFin_out_mem : ∀ e : D, e ∈ Fin_out ↔ T.vert e = v := by
    intro e; constructor
    · intro he
      rcases Finset.mem_image.mp he with ⟨d, hd, rfl⟩
      rw [T.vert_nextF]; exact (Finset.mem_filter.mp hd).2
    · intro hv
      refine Finset.mem_image.mpr ⟨T.prevF e, Finset.mem_filter.mpr ⟨?_, ?_⟩, T.nextF_prevF e⟩
      · apply hS_all; unfold DartTri.head; rw [← T.vert_nextF, T.nextF_prevF]; exact hv
      · unfold DartTri.head; rw [← T.vert_nextF, T.nextF_prevF]; exact hv
  have hsum1 : ∑ d ∈ Fin_in, (trialPos T dir d + unitVec (dir d) - trialPos T dir (T.twin d)) =
      ∑ e ∈ Fin_out, (trialPos T dir e - trialPos T dir (T.rotV e)) := by
    rw [Finset.sum_image (fun a ha b hb h => hinj_nf ha hb h)]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hv_d : T.head d = v := (Finset.mem_filter.mp hd).2
    have hrot : T.rotV (T.nextF d) = T.twin d := by unfold DartTri.rotV; rw [T.prevF_nextF]
    have htp : trialPos T dir d + unitVec (dir d) = trialPos T dir (T.nextF d) :=
      (trialPos_nextF T dir d (hdir_nf d hv_d)).symm
    rw [hrot, htp]
  rw [hsum1, Finset.sum_sub_distrib]
  have hrot_sum : ∑ e ∈ Fin_out, trialPos T dir (T.rotV e) = ∑ e ∈ Fin_out, trialPos T dir e := by
    refine Finset.sum_nbij T.rotV ?_ ?_ ?_ (fun _ _ => rfl)
    · intro e he; rw [hFin_out_mem, T.vert_rotV]; exact (hFin_out_mem e).mp he
    · intro a _ b _ h; have := congrArg T.rotVInv h; rwa [T.rotVInv_rotV, T.rotVInv_rotV] at this
    · intro b hb
      refine ⟨T.rotVInv b, Finset.mem_coe.mpr ((hFin_out_mem _).mpr ?_), T.rotV_rotVInv b⟩
      have h1 := T.vert_rotV (T.rotVInv b); rw [T.rotV_rotVInv] at h1
      exact h1.symm.trans ((hFin_out_mem b).mp (Finset.mem_coe.mp hb))
  rw [hrot_sum, sub_self]; rfl

/-- Exact 10-line boundary-sum identity for `τ_ext`:
if `τ_ext d = trialPos d + unitVec (dir d) - trialPos (twin d)` on `C` and `(0, 0)` on `C_all \ C`,
and every dart of `C_all` whose head lies on `V_bdry` is in `C`, then the total translational
holonomy over ALL non-boundary vertices equals `∑_{d ∈ ∂DiskD} unitVec (dir d)`! -/
lemma sum_pos_mismatch_int_eq_bdry (T : DartTri D V) (DiskD C : Finset D) (dir : D → Fin 6)
    (hD_nf : ∀ d ∈ DiskD, T.nextF d ∈ DiskD)
    (hC_tw : ∀ d ∈ C, T.twin d ∈ C)
    (hdir_nf_bd : ∀ d ∈ DiskD,
      (T.head d ∈ (DiskD.filter (fun x => T.twin x ∉ DiskD)).image T.vert) →
      dir (T.nextF (faceRep T d)) = dir (faceRep T d) + 2 ∧
      dir (T.prevF (faceRep T d)) = dir (faceRep T d) + 4)
    (hdir_tw : ∀ d ∈ C, dir (T.twin d) = dir d + 3)
    (hbdry_cyc : ∀ d ∈ DiskD, T.twin d ∉ DiskD →
      T.head d ∈ (DiskD.filter (fun x => T.twin x ∉ DiskD)).image T.vert)
    (hbdry_in_C : ∀ d ∈ DiskD, T.twin d ∈ DiskD →
      T.head d ∈ (DiskD.filter (fun x => T.twin x ∉ DiskD)).image T.vert → d ∈ C) :
    let B := DiskD.filter (fun x => T.twin x ∉ DiskD)
    let C_all := DiskD.filter (fun x => T.twin x ∈ DiskD)
    let V_bd := B.image T.vert
    let τ_ext : D → Eis := fun d =>
      if d ∈ C then trialPos T dir d + unitVec (dir d) - trialPos T dir (T.twin d) else (0, 0)
    ∑ d ∈ C_all.filter (fun d => T.head d ∉ V_bd), τ_ext d = ∑ d ∈ B, unitVec (dir d) := by
  dsimp only
  set B := DiskD.filter (fun x => T.twin x ∉ DiskD)
  set C_all := DiskD.filter (fun x => T.twin x ∈ DiskD)
  set V_bd := B.image T.vert
  set τ_ext : D → Eis := fun d =>
    if d ∈ C then trialPos T dir d + unitVec (dir d) - trialPos T dir (T.twin d) else (0, 0)
  have hτ_anti : ∀ d ∈ C_all, τ_ext (T.twin d) = -τ_ext d := by
    intro d _
    dsimp only [τ_ext]
    by_cases hdC : d ∈ C
    · have htwC : T.twin d ∈ C := hC_tw d hdC
      simp only [hdC, htwC, ↓reduceIte, T.twin_invol, hdir_tw d hdC]
      have hopp := unitVec_opp (dir d)
      have hx := congrArg Prod.fst hopp; have hy := congrArg Prod.snd hopp
      simp only [eAdd] at hx hy
      ext <;> (simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; omega)
    · have htwC : T.twin d ∉ C := fun h => hdC (by have := hC_tw _ h; rwa [T.twin_invol] at this)
      simp only [hdC, htwC, ↓reduceIte]; rfl
  have hsum_all_zero : ∑ d ∈ C_all, τ_ext d = (0, 0) := by
    have hflip : ∑ d ∈ C_all, τ_ext (T.twin d) = ∑ d ∈ C_all, τ_ext d := by
      refine Finset.sum_nbij T.twin ?_ ?_ ?_ (fun _ _ => rfl)
      · intro d hd; have ⟨h1, h2⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_filter.mpr ⟨h2, by rw [T.twin_invol]; exact h1⟩
      · intro a _ b _ h; have := congrArg T.twin h; rwa [T.twin_invol, T.twin_invol] at this
      · intro b hb
        have ⟨h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
        exact ⟨T.twin b, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨h2, by rw [T.twin_invol]; exact h1⟩), T.twin_invol b⟩
    have hneg : ∑ d ∈ C_all, τ_ext (T.twin d) = -∑ d ∈ C_all, τ_ext d := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun d hd => hτ_anti d hd
    have h2 : ∑ d ∈ C_all, τ_ext d + ∑ d ∈ C_all, τ_ext d = (0, 0) := by
      have h1 : ∑ d ∈ C_all, τ_ext d = -∑ d ∈ C_all, τ_ext d := hflip.symm.trans hneg
      calc ∑ d ∈ C_all, τ_ext d + ∑ d ∈ C_all, τ_ext d
          = ∑ d ∈ C_all, τ_ext d + -∑ d ∈ C_all, τ_ext d := by conv_lhs => arg 2; rw [h1]
        _ = (0, 0) := add_neg_cancel _
    rcases hsum : (∑ d ∈ C_all, τ_ext d) with ⟨sx, sy⟩
    rw [hsum] at h2
    have hx := congrArg Prod.fst h2; have hy := congrArg Prod.snd h2
    simp at hx hy; exact Prod.ext (by omega) (by omega)
  have hpart : ∑ d ∈ C_all, τ_ext d =
      (∑ d ∈ C_all.filter (fun d => T.head d ∉ V_bd), τ_ext d) +
      (∑ d ∈ C_all.filter (fun d => T.head d ∈ V_bd), τ_ext d) := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
    congr 1; ext d; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hbd_sum : ∑ d ∈ C_all.filter (fun d => T.head d ∈ V_bd), τ_ext d = -∑ d ∈ B, unitVec (dir d) := by
    have hcongr : ∑ d ∈ C_all.filter (fun d => T.head d ∈ V_bd), τ_ext d =
        ∑ d ∈ C_all.filter (fun d => T.head d ∈ V_bd),
          (trialPos T dir (T.nextF d) - trialPos T dir (T.twin d)) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have ⟨hdC_all, hhdV⟩ := Finset.mem_filter.mp hd
      have ⟨hdD, htwD⟩ := Finset.mem_filter.mp hdC_all
      have hdC : d ∈ C := hbdry_in_C d hdD htwD hhdV
      dsimp only [τ_ext]; rw [if_pos hdC]
      have heq : trialPos T dir d + unitVec (dir d) = eAdd (trialPos T dir d) (unitVec (dir d)) := rfl
      rw [heq, ← trialPos_nextF T dir d (hdir_nf_bd d hdD hhdV)]
    rw [hcongr, Finset.sum_sub_distrib]
    -- Bijection 1 (`d ↦ nextF d`): `{d ∈ DiskD | head d ∈ V_bd} ↔ {e ∈ DiskD | vert e ∈ V_bd}`!
    have hbij1 : ∑ d ∈ DiskD.filter (fun d => T.head d ∈ V_bd), trialPos T dir (T.nextF d) =
        ∑ e ∈ DiskD.filter (fun e => T.vert e ∈ V_bd), trialPos T dir e := by
      refine Finset.sum_nbij T.nextF ?_ ?_ ?_ (fun _ _ => rfl)
      · intro d hd
        have ⟨hdD, hhdV⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_filter.mpr ⟨hD_nf d hdD, by rw [T.vert_nextF]; exact hhdV⟩
      · intro a _ b _ h; have := congrArg T.prevF h; rwa [T.prevF_nextF, T.prevF_nextF] at this
      · intro e he
        have ⟨heD, heV⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he)
        refine ⟨T.prevF e, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨hD_nf _ (hD_nf e heD), by unfold DartTri.head; rw [← T.vert_nextF, T.nextF_prevF]; exact heV⟩),
          T.nextF_prevF e⟩
    -- Bijection 2 (`d ↦ twin d`): `{d ∈ C_all | head d ∈ V_bd} ↔ {e ∈ C_all | vert e ∈ V_bd}`!
    have hbij2 : ∑ d ∈ C_all.filter (fun d => T.head d ∈ V_bd), trialPos T dir (T.twin d) =
        ∑ e ∈ C_all.filter (fun e => T.vert e ∈ V_bd), trialPos T dir e := by
      refine Finset.sum_nbij T.twin ?_ ?_ ?_ (fun _ _ => rfl)
      · intro d hd
        have ⟨hdC, hhdV⟩ := Finset.mem_filter.mp hd
        have ⟨h1, h2⟩ := Finset.mem_filter.mp hdC
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h2, by rw [T.twin_invol]; exact h1⟩, hhdV⟩
      · intro a _ b _ h; have := congrArg T.twin h; rwa [T.twin_invol, T.twin_invol] at this
      · intro e he
        have ⟨heC, heV⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he)
        have ⟨h1, h2⟩ := Finset.mem_filter.mp heC
        refine ⟨T.twin e, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨h2, by rw [T.twin_invol]; exact h1⟩,
           by unfold DartTri.head; rw [T.twin_invol]; exact heV⟩), T.twin_invol e⟩
    have hsplit_hd : DiskD.filter (fun d => T.head d ∈ V_bd) =
        C_all.filter (fun d => T.head d ∈ V_bd) ∪ B := by
      ext d; simp only [C_all, B, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hdD, hhd⟩
        by_cases htw : T.twin d ∈ DiskD
        · exact Or.inl ⟨⟨hdD, htw⟩, hhd⟩
        · exact Or.inr ⟨hdD, htw⟩
      · rintro (⟨⟨hdD, _⟩, hhd⟩ | ⟨hdD, htw⟩)
        · exact ⟨hdD, hhd⟩
        · exact ⟨hdD, hbdry_cyc d hdD htw⟩
    have hdisj_hd : Disjoint (C_all.filter (fun d => T.head d ∈ V_bd)) B :=
      Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
    have hsplit_vt : DiskD.filter (fun e => T.vert e ∈ V_bd) =
        C_all.filter (fun e => T.vert e ∈ V_bd) ∪ B := by
      ext e; simp only [C_all, B, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨heD, hvt⟩
        by_cases htw : T.twin e ∈ DiskD
        · exact Or.inl ⟨⟨heD, htw⟩, hvt⟩
        · exact Or.inr ⟨heD, htw⟩
      · rintro (⟨⟨heD, _⟩, hvt⟩ | ⟨heD, htw⟩)
        · exact ⟨heD, hvt⟩
        · exact ⟨heD, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨heD, htw⟩)⟩
    have hdisj_vt : Disjoint (C_all.filter (fun e => T.vert e ∈ V_bd)) B :=
      Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
    rw [hsplit_hd, Finset.sum_union hdisj_hd, hsplit_vt, Finset.sum_union hdisj_vt] at hbij1
    rw [hbij2]
    have hdiff : ∑ d ∈ C_all.filter (fun d => T.head d ∈ V_bd), trialPos T dir (T.nextF d) -
        ∑ e ∈ C_all.filter (fun e => T.vert e ∈ V_bd), trialPos T dir e =
        ∑ d ∈ B, trialPos T dir d - ∑ d ∈ B, trialPos T dir (T.nextF d) := by
      rcases h1 : (∑ d ∈ C_all.filter (fun d => T.head d ∈ V_bd), trialPos T dir (T.nextF d)) with ⟨a1, a2⟩
      rcases h2 : (∑ d ∈ B, trialPos T dir (T.nextF d)) with ⟨b1, b2⟩
      rcases h3 : (∑ e ∈ C_all.filter (fun e => T.vert e ∈ V_bd), trialPos T dir e) with ⟨c1, c2⟩
      rcases h4 : (∑ d ∈ B, trialPos T dir d) with ⟨d1, d2⟩
      rw [h1, h2, h3, h4] at hbij1
      have hx := congrArg Prod.fst hbij1; have hy := congrArg Prod.snd hbij1
      simp at hx hy; ext <;> simp <;> omega
    rw [hdiff, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have ⟨hdD, htw⟩ := Finset.mem_filter.mp hd
    have htp := trialPos_nextF T dir d (hdir_nf_bd d hdD (hbdry_cyc d hdD htw))
    rw [htp]; ext <;> (simp only [eAdd, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; omega)
  rw [hbd_sum] at hpart
  rcases h1 : (∑ d ∈ C_all.filter (fun d => T.head d ∉ V_bd), τ_ext d) with ⟨x1, x2⟩
  rcases h2 : (∑ d ∈ B, unitVec (dir d)) with ⟨y1, y2⟩
  rw [hsum_all_zero, h1, h2] at hpart
  have hx := congrArg Prod.fst hpart; have hy := congrArg Prod.snd hpart
  simp at hx hy; ext <;> simp <;> omega

/-- **Step 2 Master Theorem (`build_pos_of_primal_H1`)**:
Given `dir : D → Fin 6` on `(S, C)` (dual-reachable from `d₀ ∈ S`, agreeing with a zero-sum
boundary `∑_{d ∈ ∂DiskD} unitVec (dir d) = (0, 0)`), if every `α : V → ℤ` vanishing on
`V_bd` and constant along `DiskD \ C` is constant across ALL cut-incident interior vertices
(which holds automatically for any single connected cut: exterior annulus `DiskD \ K`,
single slit `slit`, or rooted tree `Tree`!), then there exists `pos : D → Eis` with
`pos d₀ = p₀`, `pos (nextF d) = eAdd (pos d) (unitVec (dir d))` on `Comp(d₀)`, and
`pos (twin d) = eAdd (pos d) (unitVec (dir d))` on `Comp(d₀) ∩ C`! -/
theorem build_pos_of_primal_H1 (G : PlaneTri D V) (DiskD S C : Finset D) (dir : D → Fin 6)
    (hD_nf : ∀ d ∈ DiskD, G.T.nextF d ∈ DiskD)
    (hS_sub : S ⊆ DiskD) (hS_nf : ∀ d ∈ S, G.T.nextF d ∈ S)
    (hC_sub : C ⊆ S) (hC_tw : ∀ d ∈ C, G.T.twin d ∈ C)
    (hC_int : ∀ d ∈ C, G.T.twin d ∈ DiskD)
    (hH1 : PrimalH1Zero G.T DiskD)
    (hbdry_conn : ∀ α : V → ℤ,
      (∀ d ∈ DiskD, G.T.twin d ∉ DiskD → α (G.T.head d) = α (G.T.vert d)) →
      ∃ c₀ : ℤ, ∀ d ∈ DiskD, G.T.twin d ∉ DiskD → α (G.T.vert d) = c₀ ∧ α (G.T.head d) = c₀)
    (hbdry_cyc : ∀ d ∈ DiskD, G.T.twin d ∉ DiskD →
      G.T.head d ∈ (DiskD.filter (fun x => G.T.twin x ∉ DiskD)).image G.T.vert)
    (hbdry_in_C : ∀ d ∈ DiskD, G.T.twin d ∈ DiskD →
      G.T.head d ∈ (DiskD.filter (fun x => G.T.twin x ∉ DiskD)).image G.T.vert → d ∈ C)
    (hdir_nf_all : ∀ d ∈ S, dir (G.T.nextF d) = dir d + 2)
    (hdir_nf_bd : ∀ d ∈ DiskD,
      G.T.head d ∈ (DiskD.filter (fun x => G.T.twin x ∉ DiskD)).image G.T.vert → d ∈ S)
    (hdir_tw : ∀ d ∈ C, dir (G.T.twin d) = dir d + 3)
    (hbdry_vec0 : ∑ d ∈ DiskD.filter (fun x => G.T.twin x ∉ DiskD), unitVec (dir d) = (0, 0))
    (hint_full : ∀ v : V, v ∈ (DiskD.filter (fun d => G.T.twin d ∈ DiskD)).image G.T.head →
      v ∉ (DiskD.filter (fun x => G.T.twin x ∉ DiskD)).image G.T.vert →
      ∀ d : D, G.T.head d = v → d ∈ DiskD ∧ G.T.twin d ∈ DiskD)
    -- Every `α` constant along `DiskD \ C` and `0` on `V_bd` is constant on all cut-incident vertices!
    (hcut_single : ∀ α : V → ℤ,
      (∀ d ∈ DiskD, G.T.twin d ∉ DiskD → α (G.T.vert d) = 0 ∧ α (G.T.head d) = 0) →
      (∀ d ∈ DiskD, d ∉ C → α (G.T.head d) = α (G.T.vert d)) →
      ∃ c₁ : ℤ, ∀ v ∈ (DiskD.filter (fun d => G.T.twin d ∈ DiskD)).image G.T.head,
        v ∉ (DiskD.filter (fun x => G.T.twin x ∉ DiskD)).image G.T.vert →
        (∃ d ∈ DiskD, G.T.twin d ∈ DiskD ∧ G.T.head d = v ∧ d ∉ C) →
        α v = c₁)
    (d₀ : D) (hd₀ : d₀ ∈ S) (p₀ : Eis) :
    ∃ pos : D → Eis,
      pos d₀ = p₀ ∧
      (∀ d, DualReach G.T S C d₀ d → d ∈ S → pos (G.T.nextF d) = eAdd (pos d) (unitVec (dir d))) ∧
      (∀ d, DualReach G.T S C d₀ d → d ∈ C → pos (G.T.twin d) = eAdd (pos d) (unitVec (dir d))) := by
  set T := G.T
  set B := DiskD.filter (fun x => T.twin x ∉ DiskD)
  set C_all := DiskD.filter (fun x => T.twin x ∈ DiskD)
  set V_bd := B.image T.vert
  have hdir_rep : ∀ d ∈ S,
      dir (T.nextF (faceRep T d)) = dir (faceRep T d) + 2 ∧
      dir (T.prevF (faceRep T d)) = dir (faceRep T d) + 4 := by
    intro d hdS
    have hrS : faceRep T d ∈ S := by
      have hm := faceRep_mem T d
      simp only [faceSet, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · rw [h]; exact hdS
      · rw [h]; exact hS_nf d hdS
      · rw [h]; exact hS_nf _ (hS_nf d hdS)
    refine ⟨hdir_nf_all _ hrS, ?_⟩
    unfold DartTri.prevF
    rw [hdir_nf_all _ (hS_nf _ hrS), hdir_nf_all _ hrS]
    generalize dir (faceRep T d) = k
    fin_cases k <;> rfl
  let τ : D → Eis := fun d =>
    if d ∈ C then trialPos T dir d + unitVec (dir d) - trialPos T dir (T.twin d) else (0, 0)
  have hτ_anti : ∀ d ∈ C_all, τ (T.twin d) = -τ d := by
    intro d _; dsimp only [τ]
    by_cases hdC : d ∈ C
    · have htwC : T.twin d ∈ C := hC_tw d hdC
      simp only [hdC, htwC, ↓reduceIte, T.twin_invol, hdir_tw d hdC]
      have hopp := unitVec_opp (dir d)
      have hx := congrArg Prod.fst hopp; have hy := congrArg Prod.snd hopp
      simp only [eAdd] at hx hy
      ext <;> (simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; omega)
    · have htwC : T.twin d ∉ C := fun h => hdC (by have := hC_tw _ h; rwa [T.twin_invol] at this)
      simp only [hdC, htwC, ↓reduceIte]; rfl
  have hC_sub_all : C ⊆ C_all := fun x hx => Finset.mem_filter.mpr ⟨hS_sub (hC_sub hx), hC_int x hx⟩
  have hC_all_tw : ∀ x ∈ C_all, T.twin x ∈ C_all := fun x hx => by
    have ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨h2, by rw [T.twin_invol]; exact h1⟩
  have hsum_int_zero : ∑ d ∈ C_all.filter (fun d => T.head d ∉ V_bd), τ d = (0, 0) := by
    have h := sum_pos_mismatch_int_eq_bdry T DiskD C dir hD_nf hC_tw
      (fun d hdD hhd => hdir_rep d (hdir_nf_bd d hdD hhd)) hdir_tw hbdry_cyc hbdry_in_C
    dsimp only at h
    rw [h, hbdry_vec0]
  have hcyc : ∀ d ∈ S, ∀ w : List DartStep, DualWalkValid T S C d w → walkDart T d w = d →
      dualWalkSum T τ d w = 0 := by
    intro d hdS w hv hcl
    rw [dualWalkSum_eq_edge_sum T S C hC_tw τ (fun x hx => hτ_anti x (hC_sub_all hx)) d w hv]
    set c := dualWalkCycle T d w
    have hc_tw : ∀ x ∈ DiskD, T.twin x ∈ DiskD → c (T.twin x) = -c x :=
      fun x _ _ => dualWalkCycle_twin T d w x
    have hc_face : ∀ x ∈ DiskD, c x + c (T.nextF x) + c (T.prevF x) = 0 := by
      intro x _; have h := dualWalkCycle_face_sum T d w x; rw [hcl, sub_self] at h; exact h
    obtain ⟨α₀, hα₀⟩ := hH1 c hc_tw hc_face
    have hconst_out : ∀ x ∈ DiskD, x ∉ C → α₀ (T.head x) = α₀ (T.vert x) := by
      intro x hx hxC; have h0 : c x = 0 := dualWalkCycle_support hC_tw hv hxC; have h1 := hα₀ x hx; omega
    have hbd_const : ∀ x ∈ DiskD, T.twin x ∉ DiskD → α₀ (T.head x) = α₀ (T.vert x) :=
      fun x hx htw => hconst_out x hx (fun hxC => htw (hC_int x hxC))
    obtain ⟨c₀, hc₀⟩ := hbdry_conn α₀ hbd_const
    let α : V → ℤ := fun v => α₀ v - c₀
    have hα_bdry : ∀ x ∈ DiskD, T.twin x ∉ DiskD → α (T.vert x) = 0 ∧ α (T.head x) = 0 := by
      intro x hx htw; have ⟨h1, h2⟩ := hc₀ x hx htw; dsimp only [α]; omega
    have hα_out : ∀ x ∈ DiskD, x ∉ C → α (T.head x) = α (T.vert x) := by
      intro x hx hxC; have h1 := hconst_out x hx hxC; dsimp only [α]; omega
    have hc_eq_α : ∀ x ∈ DiskD, c x = α (T.head x) - α (T.vert x) := by
      intro x hx; rw [hα₀ x hx]; dsimp only [α]; ring
    have hsum_ext : ∑ E ∈ C.image (fun x => s(x, T.twin x)), edgePair c τ E =
        ∑ E ∈ C_all.image (fun x => s(x, T.twin x)),
          edgePair (fun x => α (T.head x) - α (T.vert x)) τ E := by
      have hcongr1 : ∑ E ∈ C.image (fun x => s(x, T.twin x)), edgePair c τ E =
          ∑ E ∈ C.image (fun x => s(x, T.twin x)),
            edgePair (fun x => α (T.head x) - α (T.vert x)) τ E := by
        refine Finset.sum_congr rfl fun E hE => ?_
        rcases Finset.mem_image.mp hE with ⟨x, hx, rfl⟩
        have h1 : α (T.head (T.twin x)) - α (T.vert (T.twin x)) = -(α (T.head x) - α (T.vert x)) := by
          unfold DartTri.head; rw [T.twin_invol]; ring
        rw [edgePair_mk (hc_tw x (hS_sub (hC_sub hx)) (hC_int x hx)) (hτ_anti x (hC_sub_all hx)),
            edgePair_mk h1 (hτ_anti x (hC_sub_all hx)), hc_eq_α x (hS_sub (hC_sub hx))]
      rw [hcongr1]
      refine Finset.sum_subset (Finset.image_subset_image hC_sub_all) fun E hE hnot => ?_
      rcases Finset.mem_image.mp hE with ⟨x, hx, rfl⟩
      have hx_notC : x ∉ C := fun h => hnot (Finset.mem_image_of_mem _ h)
      have h1 : α (T.head (T.twin x)) - α (T.vert (T.twin x)) = -(α (T.head x) - α (T.vert x)) := by
        unfold DartTri.head; rw [T.twin_invol]; ring
      rw [edgePair_mk h1 (hτ_anti x hx), hα_out x (Finset.mem_filter.mp hx).1 hx_notC, sub_self, zero_zsmul]
    rw [hsum_ext, edge_sum_coboundary T C_all hC_all_tw α τ hτ_anti]
    -- Group `∑ x ∈ C_all, α (T.head x) • τ x` by `v = T.head x`:
    have hgroup : ∀ f : V → ℤ, ∑ x ∈ C_all, f (T.head x) • τ x =
        ∑ v ∈ C_all.image T.head, f v • (∑ x ∈ C_all.filter (fun x => T.head x = v), τ x) := by
      intro f
      have hbi : C_all = (C_all.image T.head).biUnion (fun v => C_all.filter (fun x => T.head x = v)) := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
        exact ⟨fun hx => ⟨T.head x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
      have hdisj : ((C_all.image T.head : Finset V) : Set V).PairwiseDisjoint
          (fun v => C_all.filter (fun x => T.head x = v)) := by
        intro v₁ _ v₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      conv_lhs => rw [hbi]
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    obtain ⟨c₁, hc₁⟩ := hcut_single α hα_bdry hα_out
    rw [hgroup α]
    have hconst_c1 : ∑ v ∈ C_all.image T.head, α v • (∑ x ∈ C_all.filter (fun x => T.head x = v), τ x) =
        ∑ v ∈ (C_all.image T.head).filter (fun v => v ∉ V_bd),
          c₁ • (∑ x ∈ C_all.filter (fun x => T.head x = v), τ x) := by
      rw [← Finset.sum_filter_add_sum_filter_not (C_all.image T.head) (fun v => v ∉ V_bd)]
      have hbd_zero : ∑ v ∈ (C_all.image T.head).filter (fun v => ¬ v ∉ V_bd),
          α v • (∑ x ∈ C_all.filter (fun x => T.head x = v), τ x) = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        have hv_bd : v ∈ V_bd := by have := (Finset.mem_filter.mp hv).2; push Not at this; exact this
        rcases Finset.mem_image.mp hv_bd with ⟨x, hxB, rfl⟩
        have ⟨hxD, htwx⟩ := Finset.mem_filter.mp hxB
        rw [(hα_bdry x hxD htwx).1, zero_zsmul]
      rw [hbd_zero, add_zero]
      refine Finset.sum_congr rfl fun v hv => ?_
      have ⟨hv_im, hv_not_bd⟩ := Finset.mem_filter.mp hv
      by_cases hcut : ∃ x ∈ DiskD, T.twin x ∈ DiskD ∧ T.head x = v ∧ x ∉ C
      · rw [hc₁ v hv_im hv_not_bd hcut]
      · push Not at hcut
        have hall : ∀ x : D, T.head x = v → x ∈ C_all := fun x hx =>
          Finset.mem_filter.mpr (hint_full v hv_im hv_not_bd x hx)
        have hallC : ∀ x : D, T.head x = v → x ∈ C := fun x hx => by
          have ⟨h1, h2⟩ := hint_full v hv_im hv_not_bd x hx
          exact hcut x h1 h2 hx
        have hcongr_v : ∑ x ∈ C_all.filter (fun x => T.head x = v), τ x =
            ∑ x ∈ C_all.filter (fun x => T.head x = v),
              (trialPos T dir x + unitVec (dir x) - trialPos T dir (T.twin x)) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          dsimp only [τ]; rw [if_pos (hallC x (Finset.mem_filter.mp hx).2)]
        rw [hcongr_v, sum_pos_mismatch_uncut_vertex G C_all dir v hall
          (fun x hx => hdir_rep x (hC_sub (hallC x hx))),
          show ((0, 0) : Eis) = 0 from rfl, smul_zero, smul_zero]
    rw [hconst_c1, ← Finset.smul_sum]
    -- Recombine `∑ v ∉ V_bd, ∑_{head x = v} τ x = ∑_{head x ∉ V_bd} τ x = (0, 0)`!
    have hrecomb : ∑ v ∈ (C_all.image T.head).filter (fun v => v ∉ V_bd),
        (∑ x ∈ C_all.filter (fun x => T.head x = v), τ x) =
        ∑ x ∈ C_all.filter (fun x => T.head x ∉ V_bd), τ x := by
      have hbi : C_all.filter (fun x => T.head x ∉ V_bd) =
          ((C_all.image T.head).filter (fun v => v ∉ V_bd)).biUnion
            (fun v => C_all.filter (fun x => T.head x = v)) := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨hx, hnot⟩; exact ⟨T.head x, ⟨⟨x, hx, rfl⟩, hnot⟩, hx, rfl⟩
        · rintro ⟨v, ⟨_, hnot⟩, hx, rfl⟩; exact ⟨hx, hnot⟩
      have hdisj : (((C_all.image T.head).filter (fun v => v ∉ V_bd) : Finset V) : Set V).PairwiseDisjoint
          (fun v => C_all.filter (fun x => T.head x = v)) := by
        intro v₁ _ v₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      conv_rhs => rw [hbi]
      exact (Finset.sum_biUnion hdisj).symm
    rw [hrecomb, hsum_int_zero, show ((0, 0) : Eis) = 0 from rfl, smul_zero]
  obtain ⟨φ, hφ0, hφ_nf, hφ_tw⟩ :=
    dual_potential_of_cycles_zero T S C hS_nf hC_sub hC_tw τ
      (fun x hx => hτ_anti x (hC_sub_all hx)) hcyc d₀ hd₀ (p₀ - trialPos T dir d₀)
  refine ⟨fun d => trialPos T dir d + φ d, ?_, ?_, ?_⟩
  · dsimp only; rw [hφ0, add_sub_cancel]
  · intro d hr hdS
    dsimp only; rw [trialPos_nextF T dir d (hdir_rep d hdS), hφ_nf d hr hdS]
    rcases trialPos T dir d with ⟨a1, a2⟩
    rcases unitVec (dir d) with ⟨b1, b2⟩
    rcases φ d with ⟨c1, c2⟩
    ext <;> simp [eAdd] <;> ring
  · intro d hr hdC
    dsimp only; rw [hφ_tw d hr hdC]
    dsimp only [τ]; rw [if_pos hdC]
    rcases trialPos T dir d with ⟨a1, a2⟩
    rcases trialPos T dir (T.twin d) with ⟨q1, q2⟩
    rcases unitVec (dir d) with ⟨b1, b2⟩
    rcases φ d with ⟨c1, c2⟩
    ext <;> simp [eAdd] <;> ring

/-- **Step 2b Master Theorem (`build_height_of_two_slits`)** (Proposition 6.4 `strip` & Lemma 8.2):
Given TWO disjoint balanced cuts (`V₁, V₂` disjoint from `V_bd` and each other, covering every
cut-incident interior vertex), their translational holonomies `b₁, b₂ : Eis` satisfy `b₁ + b₂ = (0, 0)`
AND `eCross b₁` kills every closed dual walk's holonomy, yielding a SINGLE-VALUED integer height
function `h : D → ℤ` on `(S, C)` advancing by `eCross b₁ (unitVec (dir d))` across every
`nextF` and every uncut `twin`! -/
theorem build_height_of_two_slits (G : PlaneTri D V) (DiskD S C : Finset D) (dir : D → Fin 6)
    (hD_nf : ∀ d ∈ DiskD, G.T.nextF d ∈ DiskD)
    (hS_sub : S ⊆ DiskD) (hS_nf : ∀ d ∈ S, G.T.nextF d ∈ S)
    (hC_sub : C ⊆ S) (hC_tw : ∀ d ∈ C, G.T.twin d ∈ C)
    (hC_int : ∀ d ∈ C, G.T.twin d ∈ DiskD)
    (hH1 : PrimalH1Zero G.T DiskD)
    (hbdry_conn : ∀ α : V → ℤ,
      (∀ d ∈ DiskD, G.T.twin d ∉ DiskD → α (G.T.head d) = α (G.T.vert d)) →
      ∃ c₀ : ℤ, ∀ d ∈ DiskD, G.T.twin d ∉ DiskD → α (G.T.vert d) = c₀ ∧ α (G.T.head d) = c₀)
    (hbdry_cyc : ∀ d ∈ DiskD, G.T.twin d ∉ DiskD →
      G.T.head d ∈ (DiskD.filter (fun x => G.T.twin x ∉ DiskD)).image G.T.vert)
    (hbdry_in_C : ∀ d ∈ DiskD, G.T.twin d ∈ DiskD →
      G.T.head d ∈ (DiskD.filter (fun x => G.T.twin x ∉ DiskD)).image G.T.vert → d ∈ C)
    (hdir_nf_all : ∀ d ∈ S, dir (G.T.nextF d) = dir d + 2)
    (hdir_nf_bd : ∀ d ∈ DiskD,
      G.T.head d ∈ (DiskD.filter (fun x => G.T.twin x ∉ DiskD)).image G.T.vert → d ∈ S)
    (hdir_tw : ∀ d ∈ C, dir (G.T.twin d) = dir d + 3)
    (hbdry_vec0 : ∑ d ∈ DiskD.filter (fun x => G.T.twin x ∉ DiskD), unitVec (dir d) = (0, 0))
    (hint_full : ∀ v : V, v ∈ (DiskD.filter (fun d => G.T.twin d ∈ DiskD)).image G.T.head →
      v ∉ (DiskD.filter (fun x => G.T.twin x ∉ DiskD)).image G.T.vert →
      ∀ d : D, G.T.head d = v → d ∈ DiskD ∧ G.T.twin d ∈ DiskD)
    (V₁ V₂ : Finset V) (hV12_disj : Disjoint V₁ V₂)
    (hV1_int : Disjoint V₁ ((DiskD.filter (fun x => G.T.twin x ∉ DiskD)).image G.T.vert))
    (hV2_int : Disjoint V₂ ((DiskD.filter (fun x => G.T.twin x ∉ DiskD)).image G.T.vert))
    (hV_cover : ∀ v ∈ (DiskD.filter (fun d => G.T.twin d ∈ DiskD)).image G.T.head,
      v ∉ (DiskD.filter (fun x => G.T.twin x ∉ DiskD)).image G.T.vert →
      (∃ d ∈ DiskD, G.T.twin d ∈ DiskD ∧ G.T.head d = v ∧ d ∉ C) →
      v ∈ V₁ ∨ v ∈ V₂)
    (hcut_const : ∀ α : V → ℤ,
      (∀ d ∈ DiskD, d ∉ C → α (G.T.head d) = α (G.T.vert d)) →
      (∃ c₁ : ℤ, ∀ v ∈ V₁, α v = c₁) ∧ (∃ c₂ : ℤ, ∀ v ∈ V₂, α v = c₂))
    (d₀ : D) (hd₀ : d₀ ∈ S) :
    let C_all := DiskD.filter (fun x => G.T.twin x ∈ DiskD)
    let τ : D → Eis := fun d =>
      if d ∈ C then trialPos G.T dir d + unitVec (dir d) - trialPos G.T dir (G.T.twin d) else (0, 0)
    let b₁ : Eis := ∑ d ∈ C_all.filter (fun d => G.T.head d ∈ V₁), τ d
    let b₂ : Eis := ∑ d ∈ C_all.filter (fun d => G.T.head d ∈ V₂), τ d
    eAdd b₁ b₂ = (0, 0) ∧
    ∃ h : D → ℤ,
      h d₀ = 0 ∧
      (∀ d, DualReach G.T S C d₀ d → d ∈ S → h (G.T.nextF d) = h d + eCross b₁ (unitVec (dir d))) ∧
      (∀ d, DualReach G.T S C d₀ d → d ∈ C → h (G.T.twin d) = h d + eCross b₁ (unitVec (dir d))) := by
  dsimp only
  set T := G.T
  set B := DiskD.filter (fun x => T.twin x ∉ DiskD)
  set C_all := DiskD.filter (fun x => T.twin x ∈ DiskD)
  set V_bd := B.image T.vert
  have hdir_rep : ∀ d ∈ S,
      dir (T.nextF (faceRep T d)) = dir (faceRep T d) + 2 ∧
      dir (T.prevF (faceRep T d)) = dir (faceRep T d) + 4 := by
    intro d hdS
    have hrS : faceRep T d ∈ S := by
      have hm := faceRep_mem T d
      simp only [faceSet, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · rw [h]; exact hdS
      · rw [h]; exact hS_nf d hdS
      · rw [h]; exact hS_nf _ (hS_nf d hdS)
    refine ⟨hdir_nf_all _ hrS, ?_⟩
    unfold DartTri.prevF
    rw [hdir_nf_all _ (hS_nf _ hrS), hdir_nf_all _ hrS]
    generalize dir (faceRep T d) = k
    fin_cases k <;> rfl
  set τ : D → Eis := fun d =>
    if d ∈ C then trialPos T dir d + unitVec (dir d) - trialPos T dir (T.twin d) else (0, 0)
  set b₁ : Eis := ∑ d ∈ C_all.filter (fun d => T.head d ∈ V₁), τ d
  set b₂ : Eis := ∑ d ∈ C_all.filter (fun d => T.head d ∈ V₂), τ d
  have hτ_anti : ∀ d ∈ C_all, τ (T.twin d) = -τ d := by
    intro d _; dsimp only [τ]
    by_cases hdC : d ∈ C
    · have htwC : T.twin d ∈ C := hC_tw d hdC
      simp only [hdC, htwC, ↓reduceIte, T.twin_invol, hdir_tw d hdC]
      have hopp := unitVec_opp (dir d)
      have hx := congrArg Prod.fst hopp; have hy := congrArg Prod.snd hopp
      simp only [eAdd] at hx hy
      ext <;> (simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; omega)
    · have htwC : T.twin d ∉ C := fun h => hdC (by have := hC_tw _ h; rwa [T.twin_invol] at this)
      simp only [hdC, htwC, ↓reduceIte]; rfl
  have hC_sub_all : C ⊆ C_all := fun x hx => Finset.mem_filter.mpr ⟨hS_sub (hC_sub hx), hC_int x hx⟩
  have hC_all_tw : ∀ x ∈ C_all, T.twin x ∈ C_all := fun x hx => by
    have ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨h2, by rw [T.twin_invol]; exact h1⟩
  have hsum_int_zero : ∑ d ∈ C_all.filter (fun d => T.head d ∉ V_bd), τ d = (0, 0) := by
    have h := sum_pos_mismatch_int_eq_bdry T DiskD C dir hD_nf hC_tw
      (fun d hdD hhd => hdir_rep d (hdir_nf_bd d hdD hhd)) hdir_tw hbdry_cyc hbdry_in_C
    dsimp only at h; rw [h, hbdry_vec0]
  -- For any uncut interior vertex `v ∉ V_bd ∪ V₁ ∪ V₂`, `∑_{head x = v} τ x = (0, 0)`!
  have huncut_zero : ∀ v ∈ C_all.image T.head, v ∉ V_bd → v ∉ V₁ → v ∉ V₂ →
      ∑ x ∈ C_all.filter (fun x => T.head x = v), τ x = (0, 0) := by
    intro v hv hv_bd hv1 hv2
    have hall : ∀ x : D, T.head x = v → x ∈ C_all := fun x hx =>
      Finset.mem_filter.mpr (hint_full v hv hv_bd x hx)
    have hallC : ∀ x : D, T.head x = v → x ∈ C := fun x hx => by
      by_contra hnot
      have ⟨h1, h2⟩ := hint_full v hv hv_bd x hx
      rcases hV_cover v hv hv_bd ⟨x, h1, h2, hx, hnot⟩ with h | h <;> [exact hv1 h; exact hv2 h]
    have hcongr_v : ∑ x ∈ C_all.filter (fun x => T.head x = v), τ x =
        ∑ x ∈ C_all.filter (fun x => T.head x = v),
          (trialPos T dir x + unitVec (dir x) - trialPos T dir (T.twin x)) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      dsimp only [τ]; rw [if_pos (hallC x (Finset.mem_filter.mp hx).2)]
    rw [hcongr_v]
    exact sum_pos_mismatch_uncut_vertex G C_all dir v hall (fun x hx => hdir_rep x (hC_sub (hallC x hx)))
  -- Grouping helper for any `f : V → ℤ`:
  have hgroup_sum : ∀ f : V → ℤ,
      (∀ v ∈ V_bd, f v = 0) →
      (∃ c₁, ∀ v ∈ V₁, f v = c₁) → (∃ c₂, ∀ v ∈ V₂, f v = c₂) →
      ∃ c₁ c₂ : ℤ, ∑ x ∈ C_all, f (T.head x) • τ x = c₁ • b₁ + c₂ • b₂ := by
    intro f hf_bd ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    refine ⟨c₁, c₂, ?_⟩
    have hbi : C_all = (C_all.image T.head).biUnion (fun v => C_all.filter (fun x => T.head x = v)) := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
      exact ⟨fun hx => ⟨T.head x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
    have hdisj : ((C_all.image T.head : Finset V) : Set V).PairwiseDisjoint
        (fun v => C_all.filter (fun x => T.head x = v)) := by
      intro v₁ _ v₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hgr : ∑ x ∈ C_all, f (T.head x) • τ x =
        ∑ v ∈ C_all.image T.head, f v • (∑ x ∈ C_all.filter (fun x => T.head x = v), τ x) := by
      conv_lhs => rw [hbi]
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    rw [hgr]
    have hsplit : ∑ v ∈ C_all.image T.head, f v • (∑ x ∈ C_all.filter (fun x => T.head x = v), τ x) =
        ∑ v ∈ (C_all.image T.head).filter (fun v => v ∈ V₁), c₁ • (∑ x ∈ C_all.filter (fun x => T.head x = v), τ x) +
        ∑ v ∈ (C_all.image T.head).filter (fun v => v ∈ V₂), c₂ • (∑ x ∈ C_all.filter (fun x => T.head x = v), τ x) := by
      set S1 := (C_all.image T.head).filter (fun v => v ∈ V₁)
      set S2 := (C_all.image T.head).filter (fun v => v ∈ V₂)
      have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun v h1 h2 =>
        Finset.disjoint_left.mp hV12_disj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hsub12 : S1 ∪ S2 ⊆ C_all.image T.head :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [← Finset.sum_subset hsub12]
      · rw [Finset.sum_union hd12]
        congr 1
        · exact Finset.sum_congr rfl fun v hv => by rw [hc₁ v (Finset.mem_filter.mp hv).2]
        · exact Finset.sum_congr rfl fun v hv => by rw [hc₂ v (Finset.mem_filter.mp hv).2]
      · intro v hv hnot
        simp only [S1, S2, Finset.mem_union, Finset.mem_filter, not_or] at hnot
        have hv1 : v ∉ V₁ := fun h => hnot.1 ⟨hv, h⟩
        have hv2 : v ∉ V₂ := fun h => hnot.2 ⟨hv, h⟩
        by_cases hbd : v ∈ V_bd
        · rw [hf_bd v hbd, zero_zsmul]
        · rw [huncut_zero v hv hbd hv1 hv2, show ((0, 0) : Eis) = 0 from rfl, smul_zero]
    rw [hsplit, ← Finset.smul_sum, ← Finset.smul_sum]
    have hrecomb : ∀ U : Finset V,
        ∑ v ∈ (C_all.image T.head).filter (fun v => v ∈ U),
          (∑ x ∈ C_all.filter (fun x => T.head x = v), τ x) =
        ∑ x ∈ C_all.filter (fun x => T.head x ∈ U), τ x := by
      intro U
      have hbiU : C_all.filter (fun x => T.head x ∈ U) =
          ((C_all.image T.head).filter (fun v => v ∈ U)).biUnion
            (fun v => C_all.filter (fun x => T.head x = v)) := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨hx, hxU⟩; exact ⟨T.head x, ⟨⟨x, hx, rfl⟩, hxU⟩, hx, rfl⟩
        · rintro ⟨v, ⟨_, hvU⟩, hx, rfl⟩; exact ⟨hx, hvU⟩
      have hdisjU : (((C_all.image T.head).filter (fun v => v ∈ U) : Finset V) : Set V).PairwiseDisjoint
          (fun v => C_all.filter (fun x => T.head x = v)) := by
        intro v₁ _ v₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      conv_rhs => rw [hbiU]
      exact (Finset.sum_biUnion hdisjU).symm
    rw [hrecomb V₁, hrecomb V₂]
  -- Apply `hgroup_sum` to `f(v) = if v ∈ V_bd then 0 else 1` to get `b₁ + b₂ = (0, 0)`!
  have hb_sum : eAdd b₁ b₂ = (0, 0) := by
    let f1 : V → ℤ := fun v => if v ∈ V_bd then 0 else 1
    have hf1_bd : ∀ v ∈ V_bd, f1 v = 0 := fun v hv => by simp [f1, hv]
    have hf1_V1 : ∀ v ∈ V₁, f1 v = 1 := fun v hv => by
      simp [f1, Finset.disjoint_left.mp hV1_int hv]
    have hf1_V2 : ∀ v ∈ V₂, f1 v = 1 := fun v hv => by
      simp [f1, Finset.disjoint_left.mp hV2_int hv]
    obtain ⟨c₁, c₂, hlin⟩ := hgroup_sum f1 hf1_bd ⟨1, hf1_V1⟩ ⟨1, hf1_V2⟩
    --Wait: `c₁, c₂` in `hgroup_sum` are the exact `1, 1` — check directly:
    have hbi1 : ∑ x ∈ C_all, f1 (T.head x) • τ x = (0, 0) := by
      have hfilt : ∑ x ∈ C_all, f1 (T.head x) • τ x =
          ∑ x ∈ C_all.filter (fun x => T.head x ∉ V_bd), τ x := by
        rw [← Finset.sum_filter_add_sum_filter_not C_all (fun x => T.head x ∉ V_bd)]
        have h0 : ∑ x ∈ C_all.filter (fun x => ¬ T.head x ∉ V_bd), f1 (T.head x) • τ x = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hmem : T.head x ∈ V_bd := by have := (Finset.mem_filter.mp hx).2; push Not at this; exact this
          simp [f1, hmem]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun x hx => by simp [f1, (Finset.mem_filter.mp hx).2]
      rw [hfilt, hsum_int_zero]
    -- Re-run the exact `c₁ = 1, c₂ = 1` sum:
    have h12 : b₁ + b₂ = ∑ x ∈ C_all.filter (fun x => T.head x ∉ V_bd), τ x := by
      have hdisj_d : Disjoint (C_all.filter (fun d => T.head d ∈ V₁)) (C_all.filter (fun d => T.head d ∈ V₂)) :=
        Finset.disjoint_left.mpr fun d h1 h2 =>
          Finset.disjoint_left.mp hV12_disj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [← Finset.sum_union hdisj_d]
      have hsub : C_all.filter (fun d => T.head d ∈ V₁) ∪ C_all.filter (fun d => T.head d ∈ V₂) ⊆
          C_all.filter (fun d => T.head d ∉ V_bd) := by
        intro d hd; simp only [Finset.mem_union, Finset.mem_filter] at hd ⊢
        rcases hd with ⟨hdC, hd1⟩ | ⟨hdC, hd2⟩
        · exact ⟨hdC, Finset.disjoint_left.mp hV1_int hd1⟩
        · exact ⟨hdC, Finset.disjoint_left.mp hV2_int hd2⟩
      -- Group both sides by `v = T.head d`:
      have hre : ∀ (P : V → Prop) [DecidablePred P],
          ∑ d ∈ C_all.filter (fun d => P (T.head d)), τ d =
          ∑ v ∈ (C_all.image T.head).filter P, ∑ x ∈ C_all.filter (fun x => T.head x = v), τ x := by
        intro P _
        have hbiP : C_all.filter (fun d => P (T.head d)) =
            ((C_all.image T.head).filter P).biUnion (fun v => C_all.filter (fun x => T.head x = v)) := by
          ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨hx, hp⟩; exact ⟨T.head x, ⟨⟨x, hx, rfl⟩, hp⟩, hx, rfl⟩
          · rintro ⟨v, ⟨_, hp⟩, hx, rfl⟩; exact ⟨hx, hp⟩
        have hdisjP : (((C_all.image T.head).filter P : Finset V) : Set V).PairwiseDisjoint
            (fun v => C_all.filter (fun x => T.head x = v)) := by
          intro v₁ _ v₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        conv_lhs => rw [hbiP]
        exact Finset.sum_biUnion hdisjP
      rw [Finset.sum_union hdisj_d, hre (· ∈ V₁), hre (· ∈ V₂), hre (· ∉ V_bd)]
      set S1 := (C_all.image T.head).filter (fun v => v ∈ V₁)
      set S2 := (C_all.image T.head).filter (fun v => v ∈ V₂)
      have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun v h1 h2 =>
        Finset.disjoint_left.mp hV12_disj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [← Finset.sum_union hd12]
      refine Finset.sum_subset ?_ fun v hv hnot => ?_
      · intro v hv; simp only [S1, S2, Finset.mem_union, Finset.mem_filter] at hv ⊢
        rcases hv with ⟨h, h1⟩ | ⟨h, h2⟩
        · exact ⟨h, Finset.disjoint_left.mp hV1_int h1⟩
        · exact ⟨h, Finset.disjoint_left.mp hV2_int h2⟩
      · have ⟨hv_im, hv_nbd⟩ := Finset.mem_filter.mp hv
        simp only [S1, S2, Finset.mem_union, Finset.mem_filter, not_or] at hnot
        exact huncut_zero v hv_im hv_nbd (fun h => hnot.1 ⟨hv_im, h⟩) (fun h => hnot.2 ⟨hv_im, h⟩)
    rw [hsum_int_zero] at h12
    exact h12
  refine ⟨hb_sum, ?_⟩
  -- Now integrate `ψ_h d := eCross b₁ (τ d) : ℤ` via `dual_potential_of_cycles_zero`!
  let ψ_h : D → ℤ := fun d => eCross b₁ (τ d)
  have hψh_anti : ∀ d ∈ C, ψ_h (T.twin d) = -ψ_h d := by
    intro d hd; dsimp only [ψ_h]; rw [hτ_anti d (hC_sub_all hd)]
    rcases b₁ with ⟨bx, by_⟩; rcases τ d with ⟨tx, ty⟩; simp [eCross]; ring
  have hcyc_h : ∀ d ∈ S, ∀ w : List DartStep, DualWalkValid T S C d w → walkDart T d w = d →
      dualWalkSum T ψ_h d w = 0 := by
    intro d hdS w hv hcl
    have hlin_w : dualWalkSum T ψ_h d w = eCross b₁ (dualWalkSum T τ d w) := by
      clear hcl
      induction w generalizing d with
      | nil => simp [dualWalkSum, eCross]
      | cons s ss ih =>
        cases s with
        | nextF => exact ih (T.nextF d) (hS_nf d hdS) hv.2
        | prevF => exact ih (T.prevF d) (hS_nf _ (hS_nf d hdS)) hv.2
        | twin =>
          simp only [dualWalkSum, ψ_h]
          rw [ih (T.twin d) (hC_sub (hC_tw d hv.1)) hv.2]
          rcases b₁ with ⟨bx, by_⟩; rcases τ d with ⟨tx, ty⟩
          rcases dualWalkSum T τ (T.twin d) ss with ⟨sx, sy⟩
          simp [eCross]; ring
    rw [hlin_w, dualWalkSum_eq_edge_sum T S C hC_tw τ (fun x hx => hτ_anti x (hC_sub_all hx)) d w hv]
    set c := dualWalkCycle T d w
    have hc_tw : ∀ x ∈ DiskD, T.twin x ∈ DiskD → c (T.twin x) = -c x :=
      fun x _ _ => dualWalkCycle_twin T d w x
    have hc_face : ∀ x ∈ DiskD, c x + c (T.nextF x) + c (T.prevF x) = 0 := by
      intro x _; have h := dualWalkCycle_face_sum T d w x; rw [hcl, sub_self] at h; exact h
    obtain ⟨α₀, hα₀⟩ := hH1 c hc_tw hc_face
    have hconst_out : ∀ x ∈ DiskD, x ∉ C → α₀ (T.head x) = α₀ (T.vert x) := by
      intro x hx hxC; have h0 : c x = 0 := dualWalkCycle_support hC_tw hv hxC; have h1 := hα₀ x hx; omega
    have hbd_const : ∀ x ∈ DiskD, T.twin x ∉ DiskD → α₀ (T.head x) = α₀ (T.vert x) :=
      fun x hx htw => hconst_out x hx (fun hxC => htw (hC_int x hxC))
    obtain ⟨c₀, hc₀⟩ := hbdry_conn α₀ hbd_const
    let α : V → ℤ := fun v => α₀ v - c₀
    have hα_bdry : ∀ v ∈ V_bd, α v = 0 := by
      intro v hv; rcases Finset.mem_image.mp hv with ⟨x, hxB, rfl⟩
      have ⟨hxD, htwx⟩ := Finset.mem_filter.mp hxB
      have ⟨h1, _⟩ := hc₀ x hxD htwx; dsimp only [α]; omega
    have hα_out : ∀ x ∈ DiskD, x ∉ C → α (T.head x) = α (T.vert x) := by
      intro x hx hxC; have h1 := hconst_out x hx hxC; dsimp only [α]; omega
    have hc_eq_α : ∀ x ∈ DiskD, c x = α (T.head x) - α (T.vert x) := by
      intro x hx; rw [hα₀ x hx]; dsimp only [α]; ring
    have hsum_ext : ∑ E ∈ C.image (fun x => s(x, T.twin x)), edgePair c τ E =
        ∑ E ∈ C_all.image (fun x => s(x, T.twin x)),
          edgePair (fun x => α (T.head x) - α (T.vert x)) τ E := by
      have hcongr1 : ∑ E ∈ C.image (fun x => s(x, T.twin x)), edgePair c τ E =
          ∑ E ∈ C.image (fun x => s(x, T.twin x)),
            edgePair (fun x => α (T.head x) - α (T.vert x)) τ E := by
        refine Finset.sum_congr rfl fun E hE => ?_
        rcases Finset.mem_image.mp hE with ⟨x, hx, rfl⟩
        have h1 : α (T.head (T.twin x)) - α (T.vert (T.twin x)) = -(α (T.head x) - α (T.vert x)) := by
          unfold DartTri.head; rw [T.twin_invol]; ring
        rw [edgePair_mk (hc_tw x (hS_sub (hC_sub hx)) (hC_int x hx)) (hτ_anti x (hC_sub_all hx)),
            edgePair_mk h1 (hτ_anti x (hC_sub_all hx)), hc_eq_α x (hS_sub (hC_sub hx))]
      rw [hcongr1]
      refine Finset.sum_subset (Finset.image_subset_image hC_sub_all) fun E hE hnot => ?_
      rcases Finset.mem_image.mp hE with ⟨x, hx, rfl⟩
      have hx_notC : x ∉ C := fun h => hnot (Finset.mem_image_of_mem _ h)
      have h1 : α (T.head (T.twin x)) - α (T.vert (T.twin x)) = -(α (T.head x) - α (T.vert x)) := by
        unfold DartTri.head; rw [T.twin_invol]; ring
      rw [edgePair_mk h1 (hτ_anti x hx), hα_out x (Finset.mem_filter.mp hx).1 hx_notC, sub_self, zero_zsmul]
    rw [hsum_ext, edge_sum_coboundary T C_all hC_all_tw α τ hτ_anti]
    have ⟨hc1_ex, hc2_ex⟩ := hcut_const α hα_out
    obtain ⟨c₁, c₂, hval⟩ := hgroup_sum α hα_bdry hc1_ex hc2_ex
    rw [hval]
    rcases b₁ with ⟨b1x, b1y⟩; rcases b₂ with ⟨b2x, b2y⟩
    have hx := congrArg Prod.fst hb_sum; have hy := congrArg Prod.snd hb_sum
    simp only [eAdd] at hx hy
    simp only [eCross, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    have hb2x : b2x = -b1x := by omega
    have hb2y : b2y = -b1y := by omega
    rw [hb2x, hb2y]; ring
  obtain ⟨φ, hφ0, hφ_nf, hφ_tw⟩ :=
    dual_potential_of_cycles_zero T S C hS_nf hC_sub hC_tw ψ_h hψh_anti hcyc_h d₀ hd₀
      (-eCross b₁ (trialPos T dir d₀))
  refine ⟨fun d => eCross b₁ (trialPos T dir d) + φ d, ?_, ?_, ?_⟩
  · dsimp only; rw [hφ0, add_neg_cancel]
  · intro d hr hdS
    dsimp only; rw [trialPos_nextF T dir d (hdir_rep d hdS), hφ_nf d hr hdS, eCross_eAdd_right]; ring
  · intro d hr hdC
    dsimp only; rw [hφ_tw d hr hdC]; dsimp only [ψ_h, τ]; rw [if_pos hdC]
    rcases b₁ with ⟨bx, by_⟩; rcases trialPos T dir d with ⟨p1, p2⟩
    rcases trialPos T dir (T.twin d) with ⟨q1, q2⟩; rcases unitVec (dir d) with ⟨u1, u2⟩
    simp only [eCross, Prod.mk_add_mk, Prod.mk_sub_mk]; ring

end DualCohomology

end Conjectures.ArxivProblems.TriangularMinusOneAux
