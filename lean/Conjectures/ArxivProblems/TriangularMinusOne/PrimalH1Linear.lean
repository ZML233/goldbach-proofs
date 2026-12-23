import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Data.Rat.Defs
import Conjectures.ArxivProblems.TriangularMinusOne.EquilSurfaceHomotopy

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Combinatorial primal `H¹(DiskD; ℤ) = 0` from vertex connectivity, dual connectivity,
nonempty boundary, and Euler characteristic `|V| - |E| + |F| = 1`, proved via `ℚ`-rank
orthogonality (`ker d¹ ⊓ range ∂₂ = ⊥`) followed by path-integrality over `ℤ`.
Used in `GluedPlane.lean` to instantiate `HomotopyDiskPlane`.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section PrimalH1

variable {D V : Type*}

/-- Vertex reachability inside `DiskD` along undirected dart steps. -/
inductive VertReach (T : DartTri D V) (DiskD : Finset D) : V → V → Prop
  | refl (u : V) : VertReach T DiskD u u
  | step_fwd {u v w : V} {d : D} (hd : d ∈ DiskD) (h1 : T.vert d = u) (h2 : T.head d = v)
      (hr : VertReach T DiskD v w) : VertReach T DiskD u w
  | step_bwd {u v w : V} {d : D} (hd : d ∈ DiskD) (h1 : T.head d = u) (h2 : T.vert d = v)
      (hr : VertReach T DiskD v w) : VertReach T DiskD u w

private lemma vertReach_const {T : DartTri D V} {DiskD : Finset D} {α : V → ℚ}
    (hconst : ∀ d ∈ DiskD, α (T.head d) = α (T.vert d))
    {u v : V} (hr : VertReach T DiskD u v) : α u = α v := by
  induction hr with
  | refl _ => rfl
  | step_fwd hd h1 h2 _ ih =>
    rw [← h1, ← hconst _ hd, h2]; exact ih
  | step_bwd hd h1 h2 _ ih =>
    rw [← h1, hconst _ hd, h2]; exact ih

private lemma vertReach_int_diff {T : DartTri D V} {DiskD : Finset D} {c : D → ℤ} {α : V → ℚ}
    (hc : ∀ d ∈ DiskD, (c d : ℚ) = α (T.head d) - α (T.vert d))
    {u v : V} (hr : VertReach T DiskD u v) :
    ∃ z : ℤ, α v - α u = (z : ℚ) := by
  induction hr with
  | refl u => exact ⟨0, by simp⟩
  | @step_fwd u v w d hd h1 h2 _ ih =>
    rcases ih with ⟨z, hz⟩
    refine ⟨z + c d, ?_⟩
    push_cast
    have hcd := hc d hd
    rw [h1, h2] at hcd
    linarith
  | @step_bwd u v w d hd h1 h2 _ ih =>
    rcases ih with ⟨z, hz⟩
    refine ⟨z - c d, ?_⟩
    push_cast
    have hcd := hc d hd
    rw [h1, h2] at hcd
    linarith

private lemma faceSet_eq_nextF (T : DartTri D V) (d : D) :
    ({T.nextF d, T.nextF (T.nextF d), T.prevF (T.nextF d)} : Finset D) =
      {d, T.nextF d, T.prevF d} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [T.prevF_nextF]; unfold DartTri.prevF; tauto

private lemma faceSet_eq_prevF (T : DartTri D V) (d : D) :
    ({T.prevF d, T.nextF (T.prevF d), T.prevF (T.prevF d)} : Finset D) =
      {d, T.nextF d, T.prevF d} := by
  have h := faceSet_eq_nextF T (T.prevF d)
  rw [T.nextF_prevF] at h ⊢; exact h.symm

private lemma dualWalk_face_const {T : DartTri D V} {DiskD : Finset D} {g : Finset D → ℚ}
    (hstep : ∀ d ∈ DiskD, T.twin d ∈ DiskD →
      g ({T.twin d, T.nextF (T.twin d), T.prevF (T.twin d)} : Finset D) =
      g ({d, T.nextF d, T.prevF d} : Finset D))
    {d : D} {w : List DartStep}
    (hv : DualWalkValid T DiskD (DiskD.filter (fun x => T.twin x ∈ DiskD)) d w) :
    g ({walkDart T d w, T.nextF (walkDart T d w), T.prevF (walkDart T d w)} : Finset D) =
      g ({d, T.nextF d, T.prevF d} : Finset D) := by
  induction w generalizing d with
  | nil => rfl
  | cons s ss ih =>
    cases s with
    | nextF =>
      simp only [walkDart, stepDart]
      rw [ih hv.2, faceSet_eq_nextF]
    | prevF =>
      simp only [walkDart, stepDart]
      rw [ih hv.2, faceSet_eq_prevF]
    | twin =>
      simp only [walkDart, stepDart]
      have hmem := Finset.mem_filter.mp hv.1
      rw [ih hv.2, hstep d hmem.1 hmem.2]

/-- **Master Primal `H¹ = 0` Theorem**: any finite `nextF`-closed dart complex `DiskD` with
nonempty boundary, dual connectivity, vertex connectivity, and Euler characteristic
`|V_D| - |E_D| + |F_D| = 1` satisfies `PrimalH1Zero T DiskD` over `ℤ`. -/
theorem primalH1Zero_of_euler_and_connected (T : DartTri D V) (DiskD : Finset D)
    (hD_nf : ∀ d ∈ DiskD, T.nextF d ∈ DiskD)
    (hD_bdy : ∃ d ∈ DiskD, T.twin d ∉ DiskD)
    (hDual : ∀ d₁ ∈ DiskD, ∀ d₂ ∈ DiskD,
      DualReach T DiskD (DiskD.filter (fun x => T.twin x ∈ DiskD)) d₁ d₂)
    (hVertConn : ∀ u ∈ DiskD.image T.vert, ∀ v ∈ DiskD.image T.vert, VertReach T DiskD u v)
    (hEuler :
      ((DiskD.image T.vert).card : ℤ) -
      ((DiskD.image (fun d => s(d, T.twin d))).card : ℤ) +
      ((DiskD.image (fun d => ({d, T.nextF d, T.prevF d} : Finset D))).card : ℤ) = 1) :
    PrimalH1Zero T DiskD := by
  set VD : Finset V := DiskD.image T.vert
  set ED : Finset (Sym2 D) := DiskD.image (fun d => s(d, T.twin d))
  set FD : Finset (Finset D) := DiskD.image (fun d => ({d, T.nextF d, T.prevF d} : Finset D))
  have hD_pf : ∀ d ∈ DiskD, T.prevF d ∈ DiskD := fun d hd => by
    unfold DartTri.prevF; exact hD_nf _ (hD_nf d hd)
  have hhead_mem : ∀ d ∈ DiskD, T.head d ∈ VD := fun d hd => by
    have hnf : T.nextF d ∈ DiskD := hD_nf d hd
    have heq : T.head d = T.vert (T.nextF d) := (T.vert_nextF d).symm
    rw [heq]; exact Finset.mem_image_of_mem _ hnf
  have hvert_mem : ∀ d ∈ DiskD, T.vert d ∈ VD := fun d hd => Finset.mem_image_of_mem _ hd
  have hedge_mem : ∀ d ∈ DiskD, s(d, T.twin d) ∈ ED := fun d hd => Finset.mem_image_of_mem _ hd
  have hface_mem : ∀ d ∈ DiskD, ({d, T.nextF d, T.prevF d} : Finset D) ∈ FD := fun d hd =>
    Finset.mem_image_of_mem _ hd
  -- Choose canonical dart `rep e ∈ DiskD` for each undirected edge `e ∈ ED`:
  have hrep_ex : ∀ e : ED, ∃ d ∈ DiskD, s(d, T.twin d) = e.val := fun e => by
    rcases Finset.mem_image.mp e.property with ⟨d, hd, he⟩; exact ⟨d, hd, he⟩
  let rep : ED → D := fun e => (hrep_ex e).choose
  have hrep_mem : ∀ e : ED, rep e ∈ DiskD := fun e => (hrep_ex e).choose_spec.1
  have hrep_eq : ∀ e : ED, s(rep e, T.twin (rep e)) = e.val := fun e => (hrep_ex e).choose_spec.2
  -- Orientation sign `sgn d ∈ {1, -1}` on `DiskD`:
  let sgn : D → ℚ := fun d =>
    if h : d ∈ DiskD then
      if d = rep ⟨s(d, T.twin d), hedge_mem d h⟩ then 1 else -1
    else 0
  have hsgn_bdry : ∀ d ∈ DiskD, T.twin d ∉ DiskD → sgn d = 1 := by
    intro d hd htw
    have heq : rep ⟨s(d, T.twin d), hedge_mem d hd⟩ = d := by
      have h1 := hrep_eq ⟨s(d, T.twin d), hedge_mem d hd⟩
      have h2 := hrep_mem ⟨s(d, T.twin d), hedge_mem d hd⟩
      rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨h3, _⟩ | ⟨h3, _⟩
      · exact h3
      · exfalso; exact htw (h3 ▸ h2)
    simp only [sgn, dif_pos hd, heq, ↓reduceIte]
  have hsgn_twin : ∀ d ∈ DiskD, T.twin d ∈ DiskD → sgn (T.twin d) = -sgn d := by
    intro d hd htw
    have he_eq : (⟨s(T.twin d, T.twin (T.twin d)), hedge_mem _ htw⟩ : ED) =
        ⟨s(d, T.twin d), hedge_mem d hd⟩ := by
      apply Subtype.ext; dsimp only; rw [T.twin_invol, Sym2.eq_swap]
    have hrep_cases : rep ⟨s(d, T.twin d), hedge_mem d hd⟩ = d ∨
        rep ⟨s(d, T.twin d), hedge_mem d hd⟩ = T.twin d := by
      have h1 := hrep_eq ⟨s(d, T.twin d), hedge_mem d hd⟩
      rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨h2, _⟩ | ⟨h2, _⟩; exact Or.inl h2; exact Or.inr h2
    simp only [sgn, dif_pos hd, dif_pos htw, he_eq]
    rcases hrep_cases with h | h
    · rw [h, if_pos rfl, if_neg (T.twin_ne d)]
    · rw [h, if_pos rfl, if_neg (T.twin_ne d).symm]; ring
  have hsgn_sq : ∀ d ∈ DiskD, sgn d * sgn d = 1 := by
    intro d hd; simp only [sgn, dif_pos hd]; split_ifs <;> ring
  -- Coboundary `d0 : (VD → ℚ) →ₗ[ℚ] (ED → ℚ)`:
  let d0 : (VD → ℚ) →ₗ[ℚ] (ED → ℚ) :=
    { toFun := fun α e =>
        α ⟨T.head (rep e), hhead_mem _ (hrep_mem e)⟩ - α ⟨T.vert (rep e), hvert_mem _ (hrep_mem e)⟩
      map_add' := fun α β => by ext e; simp only [Pi.add_apply]; ring
      map_smul' := fun r α => by ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  -- Helper: evaluate a 1-cochain `ω : ED → ℚ` on any dart `d ∈ DiskD`:
  let evalD : (ED → ℚ) → D → ℚ := fun ω d =>
    if h : d ∈ DiskD then sgn d * ω ⟨s(d, T.twin d), hedge_mem d h⟩ else 0
  have hevalD_d0 : ∀ (α : VD → ℚ) (d : D) (hd : d ∈ DiskD),
      evalD (d0 α) d = α ⟨T.head d, hhead_mem d hd⟩ - α ⟨T.vert d, hvert_mem d hd⟩ := by
    intro α d hd
    set e : ED := ⟨s(d, T.twin d), hedge_mem d hd⟩
    have hrep_cases : rep e = d ∨ rep e = T.twin d := by
      have h1 := hrep_eq e; rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨h2, _⟩ | ⟨h2, _⟩; exact Or.inl h2; exact Or.inr h2
    simp only [evalD, dif_pos hd, sgn, d0, LinearMap.coe_mk, AddHom.coe_mk]
    rcases hrep_cases with h | h
    · rw [if_pos h.symm, one_mul]
      have hre : rep ⟨s(d, T.twin d), hedge_mem d hd⟩ = d := h
      congr 1 <;> (congr 1; apply Subtype.ext; dsimp only; rw [hre])
    · have hne : d ≠ rep e := by rw [h]; exact (T.twin_ne d).symm
      rw [if_neg hne]
      have h1 : T.head (rep e) = T.vert d := by rw [h]; unfold DartTri.head; rw [T.twin_invol]
      have h2 : T.vert (rep e) = T.head d := by rw [h]; rfl
      have hs1 : (⟨T.head (rep e), hhead_mem _ (hrep_mem e)⟩ : VD) = ⟨T.vert d, hvert_mem d hd⟩ := Subtype.ext h1
      have hs2 : (⟨T.vert (rep e), hvert_mem _ (hrep_mem e)⟩ : VD) = ⟨T.head d, hhead_mem d hd⟩ := Subtype.ext h2
      rw [hs1, hs2]; ring
  -- Coboundary `d1 : (ED → ℚ) →ₗ[ℚ] (FD → ℚ)`:
  let d1 : (ED → ℚ) →ₗ[ℚ] (FD → ℚ) :=
    { toFun := fun ω f => ∑ d ∈ f.val, evalD ω d
      map_add' := fun ω₁ ω₂ => by
        ext f; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        dsimp only [evalD]
        split_ifs
        · simp only [Pi.add_apply]; ring
        · ring
      map_smul' := fun r ω => by
        ext f; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        dsimp only [evalD]
        split_ifs
        · simp only [Pi.smul_apply, smul_eq_mul]; ring
        · ring }
  -- Every face `f ∈ FD` is a subset of `DiskD` and equals `{d₀, nextF d₀, prevF d₀}`:
  have hface_sub : ∀ f : FD, f.val ⊆ DiskD := fun f => by
    rcases Finset.mem_image.mp f.property with ⟨d, hd, hfeq⟩
    rw [← hfeq]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl; exact hd; exact hD_nf d hd; exact hD_pf d hd
  have hface_disj : ∀ f₁ f₂ : FD, f₁ ≠ f₂ → Disjoint f₁.val f₂.val := by
    intro f₁ f₂ hne
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp f₁.property with ⟨d₁, hd₁, hf1⟩
    rcases Finset.mem_image.mp f₂.property with ⟨d₂, hd₂, hf2⟩
    have hx_face : ∀ {d : D}, x ∈ ({d, T.nextF d, T.prevF d} : Finset D) →
        ({x, T.nextF x, T.prevF x} : Finset D) = {d, T.nextF d, T.prevF d} := by
      intro d hxd; simp only [Finset.mem_insert, Finset.mem_singleton] at hxd
      rcases hxd with rfl | rfl | rfl
      · rfl
      · exact faceSet_eq_nextF T d
      · exact faceSet_eq_prevF T d
    apply hne; apply Subtype.ext
    rw [← hf1] at hx1 ⊢; rw [← hf2] at hx2 ⊢
    rw [← hx_face hx1, ← hx_face hx2]
  have hface_cover : FD.biUnion id = DiskD := by
    ext d; simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨f, hf, hdf⟩; exact hface_sub ⟨f, hf⟩ hdf
    · intro hd; exact ⟨{d, T.nextF d, T.prevF d}, hface_mem d hd, by simp⟩
  have hface_of_mem : ∀ (f : FD) (d : D) (hdf : d ∈ f.val),
      f = ⟨{d, T.nextF d, T.prevF d}, hface_mem d (hface_sub f hdf)⟩ := by
    intro f d hdf
    rcases Finset.mem_image.mp f.property with ⟨d₀, hd₀, hf0⟩
    have hmem : d ∈ ({d₀, T.nextF d₀, T.prevF d₀} : Finset D) := hf0 ▸ hdf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    apply Subtype.ext; rw [← hf0]
    rcases hmem with rfl | rfl | rfl
    · rfl
    · exact (faceSet_eq_nextF T d₀).symm
    · exact (faceSet_eq_prevF T d₀).symm
  -- Step 1: `range d0 ≤ ker d1`:
  have hrange_le_ker : LinearMap.range d0 ≤ LinearMap.ker d1 := by
    rintro _ ⟨α, rfl⟩
    rw [LinearMap.mem_ker]; ext f
    rcases Finset.mem_image.mp f.property with ⟨d, hd, hfeq⟩
    have hne1 : d ≠ T.nextF d := (T.nextF_ne d).symm
    have hne2 : d ≠ T.prevF d := fun h =>
      T.nextF_ne d (by have := congrArg T.nextF h; rw [T.nextF_prevF] at this; exact this)
    have hne3 : T.nextF d ≠ T.prevF d := fun h =>
      T.nextF_ne (T.nextF d) (by unfold DartTri.prevF at h; exact h.symm)
    simp only [d1, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, ← hfeq]
    rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]), Finset.sum_singleton]
    rw [hevalD_d0 α d hd, hevalD_d0 α (T.nextF d) (hD_nf d hd), hevalD_d0 α (T.prevF d) (hD_pf d hd)]
    have h1 : (⟨T.head d, hhead_mem d hd⟩ : VD) = ⟨T.vert (T.nextF d), hvert_mem _ (hD_nf d hd)⟩ :=
      Subtype.ext (T.vert_nextF d).symm
    have h2 : (⟨T.head (T.nextF d), hhead_mem _ (hD_nf d hd)⟩ : VD) =
        ⟨T.vert (T.prevF d), hvert_mem _ (hD_pf d hd)⟩ :=
      Subtype.ext (by unfold DartTri.prevF; exact (T.vert_nextF (T.nextF d)).symm)
    have h3 : (⟨T.head (T.prevF d), hhead_mem _ (hD_pf d hd)⟩ : VD) =
        ⟨T.vert d, hvert_mem d hd⟩ :=
      Subtype.ext (by dsimp only; unfold DartTri.head; rw [← T.vert_nextF, T.nextF_prevF])
    rw [h1, h2, h3]; ring
  -- Step 2: `finrank (ker d0) ≤ 1`:
  have hker_d0_le : Module.finrank ℚ (LinearMap.ker d0) ≤ 1 := by
    have hle : LinearMap.ker d0 ≤ Submodule.span ℚ ({fun _ : VD => (1 : ℚ)} : Set (VD → ℚ)) := by
      intro α hα
      rw [LinearMap.mem_ker] at hα
      have hstep : ∀ (d : D) (hd : d ∈ DiskD), α ⟨T.head d, hhead_mem d hd⟩ = α ⟨T.vert d, hvert_mem d hd⟩ := by
        intro d hd
        have h0 := congrFun hα ⟨s(d, T.twin d), hedge_mem d hd⟩
        have hev := hevalD_d0 α d hd
        simp only [evalD, dif_pos hd, h0, Pi.zero_apply, mul_zero] at hev
        linarith
      rcases hD_bdy with ⟨d₀, hd₀, _⟩
      let v₀ : VD := ⟨T.vert d₀, hvert_mem d₀ hd₀⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨α v₀, ?_⟩
      ext v
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      let αext : V → ℚ := fun x => if h : x ∈ VD then α ⟨x, h⟩ else 0
      have hcext : ∀ d ∈ DiskD, αext (T.head d) = αext (T.vert d) := fun d hd => by
        simp only [αext, dif_pos (hhead_mem d hd), dif_pos (hvert_mem d hd)]
        exact hstep d hd
      have hreach := hVertConn v₀.val v₀.property v.val v.property
      have heq := vertReach_const hcext hreach
      simp only [αext, dif_pos v₀.property, dif_pos v.property] at heq
      exact heq
    have h1 := Submodule.finrank_mono hle
    have hne1 : (fun _ : VD => (1 : ℚ)) ≠ 0 := by
      rcases hD_bdy with ⟨d₀, hd₀, _⟩
      intro h0
      have := congrFun h0 ⟨T.vert d₀, hvert_mem d₀ hd₀⟩
      norm_num at this
    rw [finrank_span_singleton hne1] at h1
    exact h1
  -- Step 3: Transpose boundary map `bd2 : (FD → ℚ) →ₗ[ℚ] (ED → ℚ)` is injective and orthogonal to `ker d1`:
  let bd2 : (FD → ℚ) →ₗ[ℚ] (ED → ℚ) :=
    { toFun := fun g e =>
        ∑ d ∈ DiskD.filter (fun d => s(d, T.twin d) = e.val),
          if hd : d ∈ DiskD then sgn d * g ⟨{d, T.nextF d, T.prevF d}, hface_mem d hd⟩ else 0
      map_add' := fun g₁ g₂ => by
        ext e; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_; split_ifs <;> ring
      map_smul' := fun r g => by
        ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_; split_ifs <;> ring }
  -- Transpose dot-product identity `∑ f, g f * d1 ω f = ∑ e, ω e * bd2 g e`:
  have htranspose : ∀ (g : FD → ℚ) (ω : ED → ℚ),
      (∑ f : FD, g f * (d1 ω) f) = ∑ e : ED, ω e * (bd2 g) e := by
    intro g ω
    -- LHS = ∑ d ∈ DiskD, g (faceOf d) * evalD ω d:
    have hLHS : (∑ f : FD, g f * (d1 ω) f) =
        ∑ d ∈ DiskD, if hd : d ∈ DiskD then g ⟨{d, T.nextF d, T.prevF d}, hface_mem d hd⟩ * evalD ω d else 0 := by
      have h1 : (∑ f : FD, g f * (d1 ω) f) =
          ∑ f ∈ (Finset.univ : Finset FD), ∑ d ∈ f.val,
            if hd : d ∈ DiskD then g ⟨{d, T.nextF d, T.prevF d}, hface_mem d hd⟩ * evalD ω d else 0 := by
        refine Finset.sum_congr rfl fun f _ => ?_
        simp only [d1, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdD : d ∈ DiskD := hface_sub f hd
        rw [dif_pos hdD, ← hface_of_mem f d hd]
      rw [h1, ← Finset.sum_biUnion]
      · congr 1
        ext d; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Subtype.exists]
        constructor
        · rintro ⟨f, hf, hdf⟩; exact hface_sub ⟨f, hf⟩ hdf
        · intro hd; exact ⟨{d, T.nextF d, T.prevF d}, hface_mem d hd, by simp⟩
      · intro f₁ _ f₂ _ hne; exact hface_disj f₁ f₂ hne
    -- RHS = ∑ d ∈ DiskD, same summand (partition `DiskD` by `s(d, T.twin d) ∈ ED`):
    have hRHS : (∑ e : ED, ω e * (bd2 g) e) =
        ∑ d ∈ DiskD, if hd : d ∈ DiskD then g ⟨{d, T.nextF d, T.prevF d}, hface_mem d hd⟩ * evalD ω d else 0 := by
      have h1 : (∑ e : ED, ω e * (bd2 g) e) =
          ∑ e ∈ (Finset.univ : Finset ED), ∑ d ∈ DiskD.filter (fun d => s(d, T.twin d) = e.val),
            if hd : d ∈ DiskD then g ⟨{d, T.nextF d, T.prevF d}, hface_mem d hd⟩ * evalD ω d else 0 := by
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [bd2, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_f := Finset.mem_filter.mp hd
        rw [dif_pos hd_f.1]
        have heq : (⟨s(d, T.twin d), hedge_mem d hd_f.1⟩ : ED) = e := Subtype.ext hd_f.2
        simp only [evalD, dif_pos hd_f.1, heq]; ring
      rw [h1, ← Finset.sum_biUnion]
      · congr 1
        ext d; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Subtype.exists]
        constructor
        · rintro ⟨_, _, hd, _⟩; exact hd
        · intro hd; exact ⟨s(d, T.twin d), hedge_mem d hd, hd, rfl⟩
      · intro e₁ _ e₂ _ hne; dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro d h1 h2
        exact hne (Subtype.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    rw [hLHS, hRHS]
  -- `bd2` is injective:
  have hbd2_inj : Function.Injective bd2 := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro g hg
    rw [LinearMap.mem_ker] at hg
    let gext : Finset D → ℚ := fun f => if h : f ∈ FD then g ⟨f, h⟩ else 0
    have hstep_tw : ∀ d ∈ DiskD, T.twin d ∈ DiskD →
        gext ({T.twin d, T.nextF (T.twin d), T.prevF (T.twin d)} : Finset D) =
        gext ({d, T.nextF d, T.prevF d} : Finset D) := by
      intro d hd htw
      have hfilt : DiskD.filter (fun x => s(x, T.twin x) = s(d, T.twin d)) = {d, T.twin d} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
        constructor
        · rintro ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩; exact Or.inl rfl; exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨hd, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨htw, Or.inr ⟨rfl, T.twin_invol d⟩⟩
      have h0 := congrFun hg ⟨s(d, T.twin d), hedge_mem d hd⟩
      simp only [bd2, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, hfilt] at h0
      rw [Finset.sum_pair (T.twin_ne d).symm, dif_pos hd, dif_pos htw, hsgn_twin d hd htw] at h0
      have hsgn_ne : sgn d ≠ 0 := fun hz => by have := hsgn_sq d hd; rw [hz] at this; norm_num at this
      have hdiff : sgn d * (g ⟨{d, T.nextF d, T.prevF d}, hface_mem d hd⟩ -
          g ⟨{T.twin d, T.nextF (T.twin d), T.prevF (T.twin d)}, hface_mem _ htw⟩) = 0 := by linarith
      have heq : g ⟨{d, T.nextF d, T.prevF d}, hface_mem d hd⟩ =
          g ⟨{T.twin d, T.nextF (T.twin d), T.prevF (T.twin d)}, hface_mem _ htw⟩ :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hsgn_ne)
      simp only [gext, dif_pos (hface_mem d hd), dif_pos (hface_mem _ htw), heq]
    rcases hD_bdy with ⟨db, hdb, hdb_tw⟩
    have hdb_zero : gext ({db, T.nextF db, T.prevF db} : Finset D) = 0 := by
      have hfilt : DiskD.filter (fun x => s(x, T.twin x) = s(db, T.twin db)) = {db} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Sym2.eq_iff]
        constructor
        · rintro ⟨hx, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
          · rfl
          · exact absurd hx hdb_tw
        · rintro rfl; exact ⟨hdb, Or.inl ⟨rfl, rfl⟩⟩
      have h0 := congrFun hg ⟨s(db, T.twin db), hedge_mem db hdb⟩
      simp only [bd2, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, hfilt, Finset.sum_singleton,
        dif_pos hdb, hsgn_bdry db hdb hdb_tw, one_mul] at h0
      simp only [gext, dif_pos (hface_mem db hdb), h0]
    ext f
    rcases Finset.mem_image.mp f.property with ⟨d, hd, hfeq⟩
    obtain ⟨w, hw, hwd⟩ := hDual db hdb d hd
    have hconst := dualWalk_face_const hstep_tw hw
    rw [hwd, hdb_zero] at hconst
    simp only [gext, dif_pos (hface_mem d hd)] at hconst
    have hsub_eq : (⟨{d, T.nextF d, T.prevF d}, hface_mem d hd⟩ : FD) = f := Subtype.ext hfeq
    rw [← hsub_eq, hconst]; rfl
  -- Step 4: `Disjoint (ker d1) (range bd2)` via `∑ (ω e)^2 = 0 ⇒ ω = 0`:
  have hdisj : Disjoint (LinearMap.ker d1) (LinearMap.range bd2) := by
    rw [Submodule.disjoint_def]
    rintro ω hω1 ⟨g, rfl⟩
    rw [LinearMap.mem_ker] at hω1
    have hsum0 : ∑ e : ED, (bd2 g e) ^ 2 = 0 := by
      have htr := htranspose g (bd2 g)
      rw [hω1] at htr
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at htr
      have hsq : ∀ e : ED, (bd2 g e) ^ 2 = bd2 g e * bd2 g e := fun e => sq _
      simp_rw [hsq]; exact htr.symm
    ext e
    have hle : (bd2 g e) ^ 2 ≤ ∑ e' : ED, (bd2 g e') ^ 2 :=
      Finset.single_le_sum (fun e' _ => sq_nonneg (bd2 g e')) (Finset.mem_univ e)
    have h0 : (bd2 g e) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sq_eq_zero_iff.mp h0
  -- Step 5: Finrank counting gives `range d0 = ker d1`:
  have hrank_d0 : VD.card - 1 ≤ Module.finrank ℚ (LinearMap.range d0) := by
    have h := LinearMap.finrank_range_add_finrank_ker d0
    have hdim : Module.finrank ℚ (VD → ℚ) = VD.card := by
      rw [Module.finrank_pi, Fintype.card_coe]
    omega
  have hrank_bd2 : Module.finrank ℚ (LinearMap.range bd2) = FD.card := by
    rw [LinearMap.finrank_range_of_inj hbd2_inj, Module.finrank_pi, Fintype.card_coe]
  have hker_d1_le : Module.finrank ℚ (LinearMap.ker d1) ≤ ED.card - FD.card := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker d1) (LinearMap.range bd2)
    have hinf : LinearMap.ker d1 ⊓ LinearMap.range bd2 = ⊥ := disjoint_iff.mp hdisj
    rw [hinf, finrank_bot, add_zero, hrank_bd2] at hsup
    have hle : Module.finrank ℚ ↑(LinearMap.ker d1 ⊔ LinearMap.range bd2) ≤ ED.card := by
      calc Module.finrank ℚ ↑(LinearMap.ker d1 ⊔ LinearMap.range bd2)
          ≤ Module.finrank ℚ (ED → ℚ) := Submodule.finrank_le _
        _ = ED.card := by rw [Module.finrank_pi, Fintype.card_coe]
    omega
  have hrange_eq_ker : LinearMap.range d0 = LinearMap.ker d1 := by
    refine Submodule.eq_of_le_of_finrank_le hrange_le_ker ?_
    have hVD_pos : 1 ≤ VD.card := by
      rcases hD_bdy with ⟨db, hdb, _⟩
      exact Finset.card_pos.mpr ⟨T.vert db, hvert_mem db hdb⟩
    omega
  -- Step 6: Given any `ℤ`-cocycle `c`, lift to `ℚ`, integrate via `range d0 = ker d1`, recover `ℤ` potential!
  intro c hc_tw hc_face
  let ω : ED → ℚ := fun e => (c (rep e) : ℚ)
  have heval_c : ∀ d ∈ DiskD, evalD ω d = (c d : ℚ) := by
    intro d hd
    set e : ED := ⟨s(d, T.twin d), hedge_mem d hd⟩
    have hrep_cases : rep e = d ∨ rep e = T.twin d := by
      have h1 := hrep_eq e; rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨h2, _⟩ | ⟨h2, _⟩; exact Or.inl h2; exact Or.inr h2
    simp only [evalD, dif_pos hd, sgn, ω]
    rcases hrep_cases with h | h
    · rw [if_pos h.symm, h, one_mul]
    · have htw : T.twin d ∈ DiskD := h ▸ hrep_mem e
      have hne : d ≠ rep e := by rw [h]; exact (T.twin_ne d).symm
      rw [if_neg hne, h, hc_tw d hd htw]
      push_cast; ring
  have hω_ker : ω ∈ LinearMap.ker d1 := by
    rw [LinearMap.mem_ker]; ext f
    rcases Finset.mem_image.mp f.property with ⟨d, hd, hfeq⟩
    have hne1 : d ≠ T.nextF d := (T.nextF_ne d).symm
    have hne2 : d ≠ T.prevF d := fun h =>
      T.nextF_ne d (by have := congrArg T.nextF h; rw [T.nextF_prevF] at this; exact this)
    have hne3 : T.nextF d ≠ T.prevF d := fun h =>
      T.nextF_ne (T.nextF d) (by unfold DartTri.prevF at h; exact h.symm)
    simp only [d1, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, ← hfeq]
    rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]), Finset.sum_singleton]
    rw [heval_c d hd, heval_c (T.nextF d) (hD_nf d hd), heval_c (T.prevF d) (hD_pf d hd)]
    have h0 : (c d : ℚ) + (c (T.nextF d) : ℚ) + (c (T.prevF d) : ℚ) = 0 := by
      exact_mod_cast hc_face d hd
    linarith
  rw [← hrange_eq_ker] at hω_ker
  rcases hω_ker with ⟨αQ, hαQ⟩
  let αext : V → ℚ := fun x => if h : x ∈ VD then αQ ⟨x, h⟩ else 0
  have hc_Q : ∀ d ∈ DiskD, (c d : ℚ) = αext (T.head d) - αext (T.vert d) := fun d hd => by
    have h1 := hevalD_d0 αQ d hd
    rw [hαQ, heval_c d hd] at h1
    simp only [αext, dif_pos (hhead_mem d hd), dif_pos (hvert_mem d hd)]
    exact h1
  rcases hD_bdy with ⟨db, hdb, _⟩
  let v₀ : V := T.vert db
  have hv₀ : v₀ ∈ VD := hvert_mem db hdb
  have hint : ∀ v ∈ VD, ∃ z : ℤ, αext v - αext v₀ = (z : ℚ) := fun v hv =>
    vertReach_int_diff hc_Q (hVertConn v₀ hv₀ v hv)
  let αZ : V → ℤ := fun v => if h : v ∈ VD then (hint v h).choose else 0
  refine ⟨αZ, fun d hd => ?_⟩
  have h1 : αext (T.head d) - αext v₀ = (αZ (T.head d) : ℚ) := by
    simp only [αZ, dif_pos (hhead_mem d hd)]; exact (hint _ (hhead_mem d hd)).choose_spec
  have h2 : αext (T.vert d) - αext v₀ = (αZ (T.vert d) : ℚ) := by
    simp only [αZ, dif_pos (hvert_mem d hd)]; exact (hint _ (hvert_mem d hd)).choose_spec
  have hQ : (c d : ℚ) = ((αZ (T.head d) - αZ (T.vert d) : ℤ) : ℚ) := by
    push_cast; linarith [hc_Q d hd]
  exact Int.cast_injective hQ

end PrimalH1

end Conjectures.ArxivProblems.TriangularMinusOneAux
