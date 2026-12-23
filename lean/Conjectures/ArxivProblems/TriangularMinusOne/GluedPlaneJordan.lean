import Conjectures.ArxivProblems.TriangularMinusOne.GluedPlaneHomotopy

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 2.3 (Part 4: Combinatorial Jordan separation from `PrimalH1Zero`, subdisk Euler
characteristic `χ = 1`, `e_i ≤ 3t - 6`, `three_cycle_facial`, `cycle_enclosure`,
`common_nbr_enclosure`, `SimplePlaneTri`, `PhysPlane`, and master theorem
`glued_plane_of_counterexample`) of the Erdős–Oler conjecture proof
(G. Wang, J. Yue, and X. Zeng, arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

/-! ### Part 1: Converse Euler formula (`PrimalH1Zero` + connected + boundary ⇒ `χ = 1`) -/

section SubdiskEuler

variable {D V : Type*}

lemma faceSet_eq_nf (T : DartTri D V) (d : D) :
    ({T.nextF d, T.nextF (T.nextF d), T.prevF (T.nextF d)} : Finset D) =
      {d, T.nextF d, T.prevF d} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [T.prevF_nextF]; unfold DartTri.prevF; tauto

lemma faceSet_eq_pf (T : DartTri D V) (d : D) :
    ({T.prevF d, T.nextF (T.prevF d), T.prevF (T.prevF d)} : Finset D) =
      {d, T.nextF d, T.prevF d} := by
  have h := faceSet_eq_nf T (T.prevF d)
  rw [T.nextF_prevF] at h ⊢; exact h.symm

/-- Converse of `primalH1Zero_of_euler_and_connected`: any finite `nextF`-closed dart complex `S`
with nonempty boundary, dual connectivity, vertex connectivity, and `PrimalH1Zero T S` satisfies
`|V_S| - |E_S| + |F_S| = 1`. -/
theorem euler_eq_one_of_primalH1Zero (T : DartTri D V) (S : Finset D)
    (hS_nf : ∀ d ∈ S, T.nextF d ∈ S)
    (hS_bdy : ∃ d ∈ S, T.twin d ∉ S)
    (hDual : ∀ d₁ ∈ S, ∀ d₂ ∈ S, DualReach T S (S.filter (fun x => T.twin x ∈ S)) d₁ d₂)
    (hVertConn : ∀ u ∈ S.image T.vert, ∀ v ∈ S.image T.vert, VertReach T S u v)
    (hH1 : PrimalH1Zero T S) :
    ((S.image T.vert).card : ℤ) -
    ((S.image (fun d => s(d, T.twin d))).card : ℤ) +
    ((S.image (fun d => ({d, T.nextF d, T.prevF d} : Finset D))).card : ℤ) = 1 := by
  set VS : Finset V := S.image T.vert
  set ES : Finset (Sym2 D) := S.image (fun d => s(d, T.twin d))
  set faceClasses : Finset (Finset D) := S.image (fun d => ({d, T.nextF d, T.prevF d} : Finset D))
  have hS_pf : ∀ d ∈ S, T.prevF d ∈ S := fun d hd => by unfold DartTri.prevF; exact hS_nf _ (hS_nf d hd)
  have hhead_mem : ∀ d ∈ S, T.head d ∈ VS := fun d hd => by
    unfold DartTri.head; rw [← T.vert_nextF]; exact Finset.mem_image_of_mem T.vert (hS_nf d hd)
  have horient_ex : ∀ e ∈ ES, ∃ d ∈ S, s(d, T.twin d) = e := fun e he => Finset.mem_image.mp he
  let rep : ES → D := fun e => (horient_ex e.1 e.2).choose
  have hrep_mem : ∀ e : ES, rep e ∈ S := fun e => (horient_ex e.1 e.2).choose_spec.1
  have hrep_eq : ∀ e : ES, s(rep e, T.twin (rep e)) = e.1 := fun e => (horient_ex e.1 e.2).choose_spec.2
  have hface_ex : ∀ f ∈ faceClasses, ∃ d ∈ S, ({d, T.nextF d, T.prevF d} : Finset D) = f := fun f hf => Finset.mem_image.mp hf
  let frep : faceClasses → D := fun f => (hface_ex f.1 f.2).choose
  have hfrep_mem : ∀ f : faceClasses, frep f ∈ S := fun f => (hface_ex f.1 f.2).choose_spec.1
  have hfrep_eq : ∀ f : faceClasses, ({frep f, T.nextF (frep f), T.prevF (frep f)} : Finset D) = f.1 :=
    fun f => (hface_ex f.1 f.2).choose_spec.2
  -- Orient each dart `d ∈ S` as `+1` or `-1` relative to its edge representative `rep`:
  let dartSign (d : D) (hd : d ∈ S) : ℚ :=
    let e : ES := ⟨s(d, T.twin d), Finset.mem_image_of_mem _ hd⟩
    if d = rep e then 1 else -1
  let dartVal (c : ES → ℚ) (d : D) : ℚ :=
    if hd : d ∈ S then
      let e : ES := ⟨s(d, T.twin d), Finset.mem_image_of_mem _ hd⟩
      dartSign d hd * c e
    else 0
  have hdart_or : ∀ (d : D) (hd : d ∈ S),
      let e : ES := ⟨s(d, T.twin d), Finset.mem_image_of_mem _ hd⟩
      d = rep e ∨ d = T.twin (rep e) := fun d hd => by
    dsimp only; have h := hrep_eq ⟨s(d, T.twin d), Finset.mem_image_of_mem _ hd⟩
    rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr h2.symm
  have hdartVal_tw : ∀ (c : ES → ℚ) (d : D) (hd : d ∈ S) (htw : T.twin d ∈ S),
      dartVal c (T.twin d) = -dartVal c d := by
    intro c d hd htw
    set e : ES := ⟨s(d, T.twin d), Finset.mem_image_of_mem _ hd⟩
    have he_tw : (⟨s(T.twin d, T.twin (T.twin d)), Finset.mem_image_of_mem _ htw⟩ : ES) = e :=
      Subtype.ext (show s(T.twin d, T.twin (T.twin d)) = s(d, T.twin d) by rw [T.twin_invol, Sym2.eq_swap])
    unfold dartVal
    rw [dite_eq_left_of_eq_true (eq_true htw), dite_eq_left_of_eq_true (eq_true hd)]
    dsimp only [dartSign]; simp only [he_tw]
    change (if T.twin d = rep e then (1 : ℚ) else -1) * c e = -((if d = rep e then (1 : ℚ) else -1) * c e)
    rcases hdart_or d hd with h1 | h2
    · have hne : T.twin d ≠ rep e := by rw [h1]; exact T.twin_ne _
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne), ite_eq_left_iff.mpr (fun h => absurd h1 h)]; ring
    · have hne : d ≠ rep e := by rw [h2]; exact T.twin_ne _
      have htw_eq : T.twin d = rep e := by rw [h2, T.twin_invol]
      rw [ite_eq_left_iff.mpr (fun h => absurd htw_eq h), ite_eq_right_iff.mpr (fun h => absurd h hne)]; ring
  -- Define `d⁰ : (VS → ℚ) →ₗ[ℚ] (ES → ℚ)` and `d¹ : (ES → ℚ) →ₗ[ℚ] (faceClasses → ℚ)`:
  let d0 : (VS → ℚ) →ₗ[ℚ] (ES → ℚ) :=
    { toFun := fun α e =>
        α ⟨T.head (rep e), hhead_mem (rep e) (hrep_mem e)⟩ -
        α ⟨T.vert (rep e), Finset.mem_image_of_mem T.vert (hrep_mem e)⟩
      map_add' := fun α β => by ext e; simp; ring
      map_smul' := fun r α => by ext e; simp; ring }
  let d1 : (ES → ℚ) →ₗ[ℚ] (faceClasses → ℚ) :=
    { toFun := fun c f =>
        dartVal c (frep f) + dartVal c (T.nextF (frep f)) + dartVal c (T.prevF (frep f))
      map_add' := fun c₁ c₂ => by
        ext f; dsimp only [Pi.add_apply, dartVal]
        simp only [hfrep_mem f, hS_nf _ (hfrep_mem f), hS_pf _ (hfrep_mem f), ↓reduceDIte]; ring
      map_smul' := fun r c => by
        ext f; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dartVal]
        simp only [hfrep_mem f, hS_nf _ (hfrep_mem f), hS_pf _ (hfrep_mem f), ↓reduceDIte]; ring }
  -- Step 1: `finrank (ker d0) = 1` (vertex connectivity + nonempty `VS`):
  obtain ⟨d_b, hd_b, htw_b⟩ := hS_bdy
  have hv0 : T.vert d_b ∈ VS := Finset.mem_image_of_mem T.vert hd_b
  have hker_d0 : LinearMap.ker d0 = Submodule.span ℚ {(fun _ : VS => (1 : ℚ))} := by
    apply le_antisymm
    · intro α hα
      rw [LinearMap.mem_ker] at hα
      have hconst_d : ∀ (d : D) (hd : d ∈ S), α ⟨T.head d, hhead_mem d hd⟩ = α ⟨T.vert d, Finset.mem_image_of_mem T.vert hd⟩ := by
        intro d hd
        set e : ES := ⟨s(d, T.twin d), Finset.mem_image_of_mem _ hd⟩
        have h0 : α ⟨T.head (rep e), hhead_mem (rep e) (hrep_mem e)⟩ -
            α ⟨T.vert (rep e), Finset.mem_image_of_mem T.vert (hrep_mem e)⟩ = 0 := congrFun hα e
        rcases hdart_or d hd with h1 | h2
        · have hv_eq : (⟨T.vert d, Finset.mem_image_of_mem T.vert hd⟩ : VS) =
              ⟨T.vert (rep e), Finset.mem_image_of_mem T.vert (hrep_mem e)⟩ := Subtype.ext (congrArg T.vert h1)
          have hh_eq : (⟨T.head d, hhead_mem d hd⟩ : VS) =
              ⟨T.head (rep e), hhead_mem (rep e) (hrep_mem e)⟩ := Subtype.ext (congrArg T.head h1)
          rw [hv_eq, hh_eq]; linarith
        · have hv_eq : T.vert d = T.head (rep e) := by rw [h2]; rfl
          have hh_eq : T.head d = T.vert (rep e) := by unfold DartTri.head; rw [h2, T.twin_invol]
          have h1' : (⟨T.vert d, Finset.mem_image_of_mem T.vert hd⟩ : VS) = ⟨T.head (rep e), hhead_mem (rep e) (hrep_mem e)⟩ := Subtype.ext hv_eq
          have h2' : (⟨T.head d, hhead_mem d hd⟩ : VS) = ⟨T.vert (rep e), Finset.mem_image_of_mem T.vert (hrep_mem e)⟩ := Subtype.ext hh_eq
          rw [h1', h2']; linarith
      let α' : V → ℚ := fun v => if h : v ∈ VS then α ⟨v, h⟩ else 0
      have hα'_eq : ∀ d ∈ S, α' (T.head d) = α' (T.vert d) := fun d hd => by
        dsimp only [α']
        rw [dite_eq_left_of_eq_true (eq_true (hhead_mem d hd)),
            dite_eq_left_of_eq_true (eq_true (Finset.mem_image_of_mem T.vert hd))]
        exact hconst_d d hd
      have hvr_eq : ∀ {u v : V}, VertReach T S u v → α' u = α' v := by
        intro u v hr; induction hr with
        | refl _ => rfl
        | step_fwd hd h1 h2 _ ih => rw [← h1, ← hα'_eq _ hd, h2]; exact ih
        | step_bwd hd h1 h2 _ ih => rw [← h1, hα'_eq _ hd, h2]; exact ih
      rw [Submodule.mem_span_singleton]
      refine ⟨α ⟨T.vert d_b, hv0⟩, ?_⟩
      ext ⟨v, hv⟩
      have h := hvr_eq (hVertConn _ hv0 v hv)
      dsimp only [α'] at h
      rw [dite_eq_left_of_eq_true (eq_true hv0), dite_eq_left_of_eq_true (eq_true hv)] at h
      simp [h]
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      ext e; simp [d0]
  have hrank_d0 : Module.finrank ℚ (LinearMap.range d0) = VS.card - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker d0
    have hdom : Module.finrank ℚ (VS → ℚ) = VS.card := by simp
    have hker1 : Module.finrank ℚ (LinearMap.ker d0) = 1 := by
      rw [hker_d0, finrank_span_singleton]
      intro h; have := congrFun h ⟨T.vert d_b, hv0⟩; simp at this
    omega
  -- Step 2: `LinearMap.range d0 = LinearMap.ker d1` (using `PrimalH1Zero T S` after clearing denominators!):
  have hrange_eq_ker : LinearMap.range d0 = LinearMap.ker d1 := by
    apply le_antisymm
    · rintro _ ⟨α, rfl⟩
      rw [LinearMap.mem_ker]; ext f; dsimp only [d1, Pi.zero_apply]
      have hval_eq : ∀ d (hd : d ∈ S),
          dartVal (d0 α) d = α ⟨T.head d, hhead_mem d hd⟩ - α ⟨T.vert d, Finset.mem_image_of_mem T.vert hd⟩ := by
        intro d hd; unfold dartVal; rw [dite_eq_left_of_eq_true (eq_true hd)]
        set e : ES := ⟨s(d, T.twin d), Finset.mem_image_of_mem _ hd⟩
        change (if d = rep e then (1 : ℚ) else -1) *
            (α ⟨T.head (rep e), hhead_mem (rep e) (hrep_mem e)⟩ -
             α ⟨T.vert (rep e), Finset.mem_image_of_mem T.vert (hrep_mem e)⟩) =
            α ⟨T.head d, hhead_mem d hd⟩ - α ⟨T.vert d, Finset.mem_image_of_mem T.vert hd⟩
        rcases hdart_or d hd with h1 | h2
        · have hv_eq : (⟨T.vert d, Finset.mem_image_of_mem T.vert hd⟩ : VS) =
              ⟨T.vert (rep e), Finset.mem_image_of_mem T.vert (hrep_mem e)⟩ := Subtype.ext (congrArg T.vert h1)
          have hh_eq : (⟨T.head d, hhead_mem d hd⟩ : VS) =
              ⟨T.head (rep e), hhead_mem (rep e) (hrep_mem e)⟩ := Subtype.ext (congrArg T.head h1)
          rw [hv_eq, hh_eq]; split_ifs with hA; ring; exact absurd h1 hA
        · have hne : d ≠ rep e := by rw [h2]; exact T.twin_ne _
          have hv_eq : (⟨T.vert d, Finset.mem_image_of_mem T.vert hd⟩ : VS) = ⟨T.head (rep e), hhead_mem (rep e) (hrep_mem e)⟩ :=
            Subtype.ext (show T.vert d = T.head (rep e) by rw [h2]; rfl)
          have hh_eq : (⟨T.head d, hhead_mem d hd⟩ : VS) = ⟨T.vert (rep e), Finset.mem_image_of_mem T.vert (hrep_mem e)⟩ :=
            Subtype.ext (show T.head d = T.vert (rep e) by unfold DartTri.head; rw [h2, T.twin_invol])
          rw [hv_eq, hh_eq]; split_ifs with hA; exact absurd hA hne; ring
      change dartVal (d0 α) (frep f) + dartVal (d0 α) (T.nextF (frep f)) + dartVal (d0 α) (T.prevF (frep f)) = 0
      rw [hval_eq _ (hfrep_mem f), hval_eq _ (hS_nf _ (hfrep_mem f)), hval_eq _ (hS_pf _ (hfrep_mem f))]
      have h1 : (⟨T.vert (T.nextF (frep f)), Finset.mem_image_of_mem T.vert (hS_nf _ (hfrep_mem f))⟩ : VS) =
          ⟨T.head (frep f), hhead_mem _ (hfrep_mem f)⟩ := Subtype.ext (T.vert_nextF _)
      have h2 : (⟨T.vert (T.prevF (frep f)), Finset.mem_image_of_mem T.vert (hS_pf _ (hfrep_mem f))⟩ : VS) =
          ⟨T.head (T.nextF (frep f)), hhead_mem _ (hS_nf _ (hfrep_mem f))⟩ := Subtype.ext (T.vert_nextF _)
      have h3 : (⟨T.head (T.prevF (frep f)), hhead_mem _ (hS_pf _ (hfrep_mem f))⟩ : VS) =
          ⟨T.vert (frep f), Finset.mem_image_of_mem T.vert (hfrep_mem f)⟩ :=
        Subtype.ext (show T.head (T.prevF (frep f)) = T.vert (frep f) by unfold DartTri.head; rw [← T.vert_nextF, T.nextF_prevF])
      rw [h1, h2, h3]; ring
    · intro c hc
      rw [LinearMap.mem_ker] at hc
      -- Clear denominators by multiplying `c` by `N = ∏ e : ES, (c e).den > 0`!
      set N : ℕ := ∏ e : ES, (c e).den
      have hN_pos : 0 < N := Finset.prod_pos fun e _ => (c e).pos
      have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN_pos)
      have hint_e : ∀ e : ES, ∃ z : ℤ, (N : ℚ) * c e = (z : ℚ) := fun e => by
        have hdvd : (c e).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ e)
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨(q : ℤ) * (c e).num, ?_⟩
        rw [hq, Nat.cast_mul, mul_comm ((c e).den : ℚ) (q : ℚ), mul_assoc,
            mul_comm ((c e).den : ℚ) (c e), Rat.mul_den_eq_num (c e)]; push_cast; ring
      let cZ : D → ℤ := fun d =>
        if hd : d ∈ S then
          let e : ES := ⟨s(d, T.twin d), Finset.mem_image_of_mem _ hd⟩
          if d = rep e then (hint_e e).choose else -(hint_e e).choose
        else 0
      have hcZ_eq : ∀ d ∈ S, (cZ d : ℚ) = (N : ℚ) * dartVal c d := fun d hd => by
        dsimp only [cZ, dartVal]
        rw [dite_eq_left_of_eq_true (eq_true hd), dite_eq_left_of_eq_true (eq_true hd)]
        set e : ES := ⟨s(d, T.twin d), Finset.mem_image_of_mem _ hd⟩
        change ((if d = rep e then (hint_e e).choose else -(hint_e e).choose : ℤ) : ℚ) =
            (N : ℚ) * ((if d = rep e then (1 : ℚ) else -1) * c e)
        by_cases h1 : d = rep e
        · simp only [h1, ↓reduceIte, one_mul]; exact (hint_e e).choose_spec.symm
        · simp only [h1, ↓reduceIte, Int.cast_neg]; rw [(hint_e e).choose_spec.symm]; ring
      have hcZ_tw : ∀ d ∈ S, T.twin d ∈ S → cZ (T.twin d) = -cZ d := fun d hd htw => by
        suffices h : (cZ (T.twin d) : ℚ) = (-cZ d : ℚ) by exact_mod_cast h
        rw [hcZ_eq _ htw, hcZ_eq _ hd, hdartVal_tw c d hd htw]; ring
      have hcZ_face : ∀ d ∈ S, cZ d + cZ (T.nextF d) + cZ (T.prevF d) = 0 := fun d hd => by
        suffices h : ((cZ d + cZ (T.nextF d) + cZ (T.prevF d) : ℤ) : ℚ) = 0 by exact_mod_cast h
        push_cast
        rw [hcZ_eq d hd, hcZ_eq _ (hS_nf d hd), hcZ_eq _ (hS_pf d hd)]
        set f : faceClasses := ⟨{d, T.nextF d, T.prevF d}, Finset.mem_image_of_mem _ hd⟩
        have hf0 : dartVal c (frep f) + dartVal c (T.nextF (frep f)) + dartVal c (T.prevF (frep f)) = 0 := congrFun hc f
        have hmem : frep f ∈ ({d, T.nextF d, T.prevF d} : Finset D) := by
          have hfeq : ({frep f, T.nextF (frep f), T.prevF (frep f)} : Finset D) = {d, T.nextF d, T.prevF d} := hfrep_eq f
          rw [← hfeq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h2 | h3
        · rw [h1] at hf0; linear_combination (N : ℚ) * hf0
        · rw [h2, T.prevF_nextF] at hf0
          have hnn : T.nextF (T.nextF d) = T.prevF d := rfl
          rw [hnn] at hf0; linear_combination (N : ℚ) * hf0
        · rw [h3, T.nextF_prevF] at hf0
          have hpp : T.prevF (T.prevF d) = T.nextF d := by unfold DartTri.prevF; rw [T.nextF_cube]
          rw [hpp] at hf0; linear_combination (N : ℚ) * hf0
      obtain ⟨αZ, hαZ⟩ := hH1 cZ hcZ_tw hcZ_face
      refine ⟨fun v => (αZ v.1 : ℚ) / (N : ℚ), ?_⟩
      ext e
      have h1 := hαZ (rep e) (hrep_mem e)
      have h2 := hcZ_eq (rep e) (hrep_mem e)
      have hval : dartVal c (rep e) = c e := by
        unfold dartVal; rw [dite_eq_left_of_eq_true (eq_true (hrep_mem e))]
        have he_eq : (⟨s(rep e, T.twin (rep e)), Finset.mem_image_of_mem _ (hrep_mem e)⟩ : ES) = e :=
          Subtype.ext (hrep_eq e)
        dsimp only [dartSign]; simp only [he_eq, ↓reduceIte, one_mul]
      rw [h1, hval] at h2
      change (αZ (T.head (rep e)) : ℚ) / (N : ℚ) - (αZ (T.vert (rep e)) : ℚ) / (N : ℚ) = c e
      push_cast at h2
      field_simp [hN_ne]; linarith
  -- Step 3: `d1` is surjective (i.e. `finrank (range d1) = faceClasses.card`), because its dual `∂₂ : (faceClasses → ℚ) →ₗ (ES → ℚ)` is injective!
  let bd2 : (faceClasses → ℚ) →ₗ[ℚ] (ES → ℚ) :=
    { toFun := fun g e =>
        let d := rep e
        let f1 : faceClasses := ⟨{d, T.nextF d, T.prevF d}, Finset.mem_image_of_mem _ (hrep_mem e)⟩
        if htw : T.twin d ∈ S then
          let f2 : faceClasses := ⟨{T.twin d, T.nextF (T.twin d), T.prevF (T.twin d)}, Finset.mem_image_of_mem _ htw⟩
          g f1 - g f2
        else g f1
      map_add' := fun g1 g2 => by ext e; dsimp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun r g => by ext e; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  -- Exact inner-product adjunction `∑ f, d1 c f * g f = ∑ e, c e * bd2 g e`:
  have hadj : ∀ (c : ES → ℚ) (g : faceClasses → ℚ), ∑ f : faceClasses, d1 c f * g f = ∑ e : ES, c e * bd2 g e := by
    intro c g
    let gD : D → ℚ := fun d => if hd : d ∈ S then g ⟨{d, T.nextF d, T.prevF d}, Finset.mem_image_of_mem _ hd⟩ else 0
    have hLHS : ∑ f : faceClasses, d1 c f * g f = ∑ d ∈ S, dartVal c d * gD d := by
      have hbi : S = faceClasses.biUnion id := by
        ext d; simp only [Finset.mem_biUnion, id_eq, faceClasses, Finset.mem_image]
        constructor
        · intro hd; exact ⟨{d, T.nextF d, T.prevF d}, ⟨d, hd, rfl⟩, by simp⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, hm⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl; exact hx; exact hS_nf x hx; exact hS_pf x hx
      have hdisj : (faceClasses : Set (Finset D)).PairwiseDisjoint id := by
        intro f1 hf1 f2 hf2 hne; change Disjoint f1 f2; rw [Finset.disjoint_left]; intro d h1 h2
        rcases Finset.mem_image.mp hf1 with ⟨x, _, rfl⟩
        rcases Finset.mem_image.mp hf2 with ⟨y, _, rfl⟩
        have hx : ({d, T.nextF d, T.prevF d} : Finset D) = {x, T.nextF x, T.prevF x} := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl | rfl; rfl; exact faceSet_eq_nf T x; exact faceSet_eq_pf T x
        have hy : ({d, T.nextF d, T.prevF d} : Finset D) = {y, T.nextF y, T.prevF y} := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with rfl | rfl | rfl; rfl; exact faceSet_eq_nf T y; exact faceSet_eq_pf T y
        exact hne (hx.symm.trans hy)
      conv_rhs => rw [hbi, Finset.sum_biUnion hdisj]
      rw [← Finset.sum_attach faceClasses]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← hfrep_eq f]
      set x := frep f
      have hx : x ∈ S := hfrep_mem f
      have h12 : x ≠ T.nextF x := (T.nextF_ne x).symm
      have h13 : x ≠ T.prevF x := fun h => T.nextF_ne x (by have := congrArg T.nextF h; rwa [T.nextF_prevF] at this)
      have h23 : T.nextF x ≠ T.prevF x := (T.nextF_ne (T.nextF x)).symm
      dsimp only [id_eq]
      rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
      have hg1 : gD x = g f := by dsimp only [gD]; rw [dite_eq_left_of_eq_true (eq_true hx)]; congr 1; exact Subtype.ext (hfrep_eq f)
      have hg2 : gD (T.nextF x) = g f := by
        dsimp only [gD]; rw [dite_eq_left_of_eq_true (eq_true (hS_nf x hx))]; congr 1
        exact Subtype.ext ((faceSet_eq_nf T x).trans (hfrep_eq f))
      have hg3 : gD (T.prevF x) = g f := by
        dsimp only [gD]; rw [dite_eq_left_of_eq_true (eq_true (hS_pf x hx))]; congr 1
        exact Subtype.ext ((faceSet_eq_pf T x).trans (hfrep_eq f))
      rw [hg1, hg2, hg3]
      change (dartVal c x + dartVal c (T.nextF x) + dartVal c (T.prevF x)) * g f =
          dartVal c x * g f + (dartVal c (T.nextF x) * g f + dartVal c (T.prevF x) * g f)
      ring
    have hRHS : ∑ e : ES, c e * bd2 g e = ∑ d ∈ S, dartVal c d * gD d := by
      have hbi : S = ES.biUnion (fun e => S.filter (fun d => s(d, T.twin d) = e)) := by
        ext d; simp only [Finset.mem_biUnion, Finset.mem_filter, ES, Finset.mem_image]
        exact ⟨fun hd => ⟨s(d, T.twin d), ⟨d, hd, rfl⟩, hd, rfl⟩, fun ⟨_, _, hd, _⟩ => hd⟩
      have hdisj : (ES : Set (Sym2 D)).PairwiseDisjoint (fun e => S.filter (fun d => s(d, T.twin d) = e)) := by
        intro e1 _ e2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro d h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      conv_rhs => rw [hbi, Finset.sum_biUnion hdisj]
      rw [← Finset.sum_attach ES]
      refine Finset.sum_congr rfl fun e _ => ?_
      set d := rep e
      have hd : d ∈ S := hrep_mem e
      have hval_d : dartVal c d = c e := by
        unfold dartVal; rw [dite_eq_left_of_eq_true (eq_true hd)]
        have he_eq : (⟨s(d, T.twin d), Finset.mem_image_of_mem _ hd⟩ : ES) = e := Subtype.ext (hrep_eq e)
        dsimp only [dartSign]; rw [he_eq]; change (if rep e = rep e then (1 : ℚ) else -1) * c e = c e; simp
      by_cases htw : T.twin d ∈ S
      · have hfib : S.filter (fun x => s(x, T.twin x) = e.1) = {d, T.twin d} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, ← hrep_eq e, Sym2.eq_iff]
          constructor
          · rintro ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩; left; rfl; right; rfl
          · rintro (rfl | rfl)
            · exact ⟨hd, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨htw, Or.inr ⟨rfl, T.twin_invol d⟩⟩
        rw [hfib, Finset.sum_pair (T.twin_ne d).symm, hdartVal_tw c d hd htw, hval_d]
        change c e * (if htw' : T.twin d ∈ S then
            g ⟨{d, T.nextF d, T.prevF d}, Finset.mem_image_of_mem _ hd⟩ -
            g ⟨{T.twin d, T.nextF (T.twin d), T.prevF (T.twin d)}, Finset.mem_image_of_mem _ htw'⟩
          else g ⟨{d, T.nextF d, T.prevF d}, Finset.mem_image_of_mem _ hd⟩) =
          c e * gD d + -c e * gD (T.twin d)
        dsimp only [gD]; rw [dite_eq_left_of_eq_true (eq_true htw), dite_eq_left_of_eq_true (eq_true hd),
          dite_eq_left_of_eq_true (eq_true htw)]; ring
      · have hfib : S.filter (fun x => s(x, T.twin x) = e.1) = {d} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_singleton, ← hrep_eq e, Sym2.eq_iff]
          constructor
          · rintro ⟨hx, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩; rfl; exact absurd hx htw
          · rintro rfl; exact ⟨hd, Or.inl ⟨rfl, rfl⟩⟩
        rw [hfib, Finset.sum_singleton, hval_d]
        change c e * (if htw' : T.twin d ∈ S then
            g ⟨{d, T.nextF d, T.prevF d}, Finset.mem_image_of_mem _ hd⟩ -
            g ⟨{T.twin d, T.nextF (T.twin d), T.prevF (T.twin d)}, Finset.mem_image_of_mem _ htw'⟩
          else g ⟨{d, T.nextF d, T.prevF d}, Finset.mem_image_of_mem _ hd⟩) = c e * gD d
        dsimp only [gD]; rw [dite_eq_right_of_eq_false (eq_false htw), dite_eq_left_of_eq_true (eq_true hd)]
    exact hLHS.trans hRHS.symm
  -- `bd2` is injective (same 10-line dual-walk argument as `PrimalH1Linear`!):
  have hbd2_inj : Function.Injective bd2 := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro g hg; rw [LinearMap.mem_ker] at hg
    have hstep : ∀ (d : D) (hd : d ∈ S) (htw : T.twin d ∈ S),
        g ⟨{T.twin d, T.nextF (T.twin d), T.prevF (T.twin d)}, Finset.mem_image_of_mem _ htw⟩ =
        g ⟨{d, T.nextF d, T.prevF d}, Finset.mem_image_of_mem _ hd⟩ := by
      intro d hd htw
      set e : ES := ⟨s(d, T.twin d), Finset.mem_image_of_mem _ hd⟩
      have h0 : (if htw' : T.twin (rep e) ∈ S then
          g ⟨{rep e, T.nextF (rep e), T.prevF (rep e)}, Finset.mem_image_of_mem _ (hrep_mem e)⟩ -
          g ⟨{T.twin (rep e), T.nextF (T.twin (rep e)), T.prevF (T.twin (rep e))}, Finset.mem_image_of_mem _ htw'⟩
        else g ⟨{rep e, T.nextF (rep e), T.prevF (rep e)}, Finset.mem_image_of_mem _ (hrep_mem e)⟩) = 0 := congrFun hg e
      rcases hdart_or d hd with h1 | h2
      · have htw' : T.twin (rep e) ∈ S := h1 ▸ htw
        rw [dite_eq_left_of_eq_true (eq_true htw')] at h0
        have hf1 : (⟨{d, T.nextF d, T.prevF d}, Finset.mem_image_of_mem _ hd⟩ : faceClasses) =
            ⟨{rep e, T.nextF (rep e), T.prevF (rep e)}, Finset.mem_image_of_mem _ (hrep_mem e)⟩ :=
          Subtype.ext (show ({d, T.nextF d, T.prevF d} : Finset D) = {rep e, T.nextF (rep e), T.prevF (rep e)} by rw [h1])
        have hf2 : (⟨{T.twin d, T.nextF (T.twin d), T.prevF (T.twin d)}, Finset.mem_image_of_mem _ htw⟩ : faceClasses) =
            ⟨{T.twin (rep e), T.nextF (T.twin (rep e)), T.prevF (T.twin (rep e))}, Finset.mem_image_of_mem _ htw'⟩ :=
          Subtype.ext (show ({T.twin d, T.nextF (T.twin d), T.prevF (T.twin d)} : Finset D) =
            {T.twin (rep e), T.nextF (T.twin (rep e)), T.prevF (T.twin (rep e))} by rw [h1])
        rw [hf1, hf2]; linarith
      · have htw' : T.twin (rep e) ∈ S := h2 ▸ hd
        rw [dite_eq_left_of_eq_true (eq_true htw')] at h0
        have htw_eq : T.twin d = rep e := by rw [h2, T.twin_invol]
        have hf1 : (⟨{d, T.nextF d, T.prevF d}, Finset.mem_image_of_mem _ hd⟩ : faceClasses) =
            ⟨{T.twin (rep e), T.nextF (T.twin (rep e)), T.prevF (T.twin (rep e))}, Finset.mem_image_of_mem _ htw'⟩ :=
          Subtype.ext (show ({d, T.nextF d, T.prevF d} : Finset D) =
            {T.twin (rep e), T.nextF (T.twin (rep e)), T.prevF (T.twin (rep e))} by rw [h2])
        have hf2 : (⟨{T.twin d, T.nextF (T.twin d), T.prevF (T.twin d)}, Finset.mem_image_of_mem _ htw⟩ : faceClasses) =
            ⟨{rep e, T.nextF (rep e), T.prevF (rep e)}, Finset.mem_image_of_mem _ (hrep_mem e)⟩ :=
          Subtype.ext (show ({T.twin d, T.nextF (T.twin d), T.prevF (T.twin d)} : Finset D) =
            {rep e, T.nextF (rep e), T.prevF (rep e)} by rw [htw_eq])
        rw [hf1, hf2]; linarith
    -- Value of `g` at boundary face `d_b` is `0`:
    have hb0 : g ⟨{d_b, T.nextF d_b, T.prevF d_b}, Finset.mem_image_of_mem _ hd_b⟩ = 0 := by
      set e : ES := ⟨s(d_b, T.twin d_b), Finset.mem_image_of_mem _ hd_b⟩
      have hrep_db : rep e = d_b := by
        rcases hdart_or d_b hd_b with h1 | h2
        · exact h1.symm
        · exfalso; exact htw_b (by have := congrArg T.twin h2; rw [T.twin_invol] at this; rw [this]; exact hrep_mem e)
      have h0 : (if htw' : T.twin (rep e) ∈ S then
          g ⟨{rep e, T.nextF (rep e), T.prevF (rep e)}, Finset.mem_image_of_mem _ (hrep_mem e)⟩ -
          g ⟨{T.twin (rep e), T.nextF (T.twin (rep e)), T.prevF (T.twin (rep e))}, Finset.mem_image_of_mem _ htw'⟩
        else g ⟨{rep e, T.nextF (rep e), T.prevF (rep e)}, Finset.mem_image_of_mem _ (hrep_mem e)⟩) = 0 := congrFun hg e
      have hntw_rep : T.twin (rep e) ∉ S := hrep_db.symm ▸ htw_b
      rw [dite_eq_right_of_eq_false (eq_false hntw_rep)] at h0
      have hfe : (⟨{rep e, T.nextF (rep e), T.prevF (rep e)}, Finset.mem_image_of_mem _ (hrep_mem e)⟩ : faceClasses) =
          ⟨{d_b, T.nextF d_b, T.prevF d_b}, Finset.mem_image_of_mem _ hd_b⟩ :=
        Subtype.ext (show ({rep e, T.nextF (rep e), T.prevF (rep e)} : Finset D) = {d_b, T.nextF d_b, T.prevF d_b} by rw [hrep_db])
      rwa [hfe] at h0
    let g_ext : Finset D → ℚ := fun f => if hf : f ∈ faceClasses then g ⟨f, hf⟩ else 0
    have hdw : ∀ {d : D} {w : List DartStep},
        DualWalkValid T S (S.filter (fun x => T.twin x ∈ S)) d w →
        g_ext {walkDart T d w, T.nextF (walkDart T d w), T.prevF (walkDart T d w)} =
          g_ext {d, T.nextF d, T.prevF d} := by
      intro d w hv; induction w generalizing d with
      | nil => rfl
      | cons s ss ih => cases s with
        | nextF => simp only [walkDart, stepDart]; rw [ih hv.2, faceSet_eq_nf]
        | prevF => simp only [walkDart, stepDart]; rw [ih hv.2, faceSet_eq_pf]
        | twin =>
          simp only [walkDart, stepDart]; rw [ih hv.2]
          have hmem := Finset.mem_filter.mp hv.1
          dsimp only [g_ext]
          rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_image_of_mem _ hmem.2)),
              dite_eq_left_of_eq_true (eq_true (Finset.mem_image_of_mem _ hmem.1))]
          exact hstep d hmem.1 hmem.2
    ext f
    obtain ⟨w, hv, hw⟩ := hDual d_b hd_b (frep f) (hfrep_mem f)
    have h1 := hdw hv; rw [hw] at h1
    dsimp only [g_ext] at h1
    rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_image_of_mem _ (hfrep_mem f))),
        dite_eq_left_of_eq_true (eq_true (Finset.mem_image_of_mem _ hd_b)), hb0] at h1
    have hfe : (⟨{frep f, T.nextF (frep f), T.prevF (frep f)}, Finset.mem_image_of_mem _ (hfrep_mem f)⟩ : faceClasses) = f :=
      Subtype.ext (hfrep_eq f)
    rwa [hfe] at h1
  -- From `hadj` + `hbd2_inj`: `d1` is surjective (if `g ⊥ range d1`, then `∀ c, ∑ c * bd2 g = 0` ⇒ `bd2 g = 0` ⇒ `g = 0`)!
  have hd1_surj : Function.Surjective d1 := by
    rw [← LinearMap.range_eq_top]
    -- Show `finrank (range d1) = faceClasses.card` by showing `ker (dualMap d1) = ⊥`? Even simpler: `d1` surjective iff `finrank (range d1) = finrank (faceClasses → ℚ)`!
    -- Wait: `bd2` maps `faceClasses → ℚ` injectively into `ES → ℚ`, AND `range bd2 ⊓ ker d1 = ⊥`!
    -- Indeed if `bd2 g ∈ ker d1` then `0 = ∑ f, d1 (bd2 g) f * g f = ∑ e, (bd2 g e)^2` ⇒ `bd2 g = 0`!
    have hdisj : LinearMap.range bd2 ⊓ LinearMap.ker d1 = ⊥ := by
      rw [Submodule.eq_bot_iff]; rintro _ ⟨⟨g, rfl⟩, hker⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hker
      have hsum := hadj (bd2 g) g
      rw [hker] at hsum; simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hsum
      have hall0 : ∀ e : ES, bd2 g e = 0 := fun e => by
        have hnn : ∀ x ∈ (Finset.univ : Finset ES), (0 : ℚ) ≤ bd2 g x * bd2 g x := fun x _ => mul_self_nonneg _
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum.symm e (Finset.mem_univ e)
        exact mul_self_eq_zero.mp h0
      ext e; exact hall0 e
    have hfr_bd2 : Module.finrank ℚ (LinearMap.range bd2) = faceClasses.card := by
      rw [LinearMap.finrank_range_of_inj hbd2_inj]; simp
    have hfr_ker : Module.finrank ℚ (LinearMap.ker d1) = VS.card - 1 := by
      rw [← hrange_eq_ker]; exact hrank_d0
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range bd2) (LinearMap.ker d1)
    rw [hdisj, finrank_bot, add_zero] at hsup
    have hle_E : Module.finrank ℚ ↥(LinearMap.range bd2 ⊔ LinearMap.ker d1) ≤ ES.card := by
      simpa using Submodule.finrank_le (LinearMap.range bd2 ⊔ LinearMap.ker d1)
    have hrn1 := LinearMap.finrank_range_add_finrank_ker d1
    have hdomE : Module.finrank ℚ (ES → ℚ) = ES.card := by simp
    have hle_F : Module.finrank ℚ (LinearMap.range d1) ≤ faceClasses.card := by
      simpa using Submodule.finrank_le (LinearMap.range d1)
    have htop : Module.finrank ℚ (LinearMap.range d1) = Module.finrank ℚ (faceClasses → ℚ) := by simp; omega
    exact Submodule.eq_top_of_finrank_eq htop
  -- Finally read off `VS.card - ES.card + faceClasses.card = 1`!
  have hrn1 := LinearMap.finrank_range_add_finrank_ker d1
  have hdomE : Module.finrank ℚ (ES → ℚ) = ES.card := by simp
  have hran1 : Module.finrank ℚ (LinearMap.range d1) = faceClasses.card := by
    rw [LinearMap.range_eq_top.mpr hd1_surj]; simp
  have hker1 : Module.finrank ℚ (LinearMap.ker d1) = VS.card - 1 := by
    rw [← hrange_eq_ker]; exact hrank_d0
  have hVpos : 1 ≤ VS.card := Finset.card_pos.mpr ⟨_, hv0⟩
  omega

end SubdiskEuler

/-! ### Part 2: Combinatorial Jordan separation for simple cycles inside `HomotopyDiskPlane` -/

section JordanSeparation

variable {D V : Type*}

/-- Uniqueness of a dual potential on a dual-connected disk: two `nextF`-invariant functions
having the same `twin`-jumps and agreeing at one base dart `d_bd ∈ DiskD` are equal on `DiskD`. -/
lemma dual_potential_unique (T : DartTri D V) (DiskD : Finset D)
    (hD_nf : ∀ d ∈ DiskD, T.nextF d ∈ DiskD)
    (hD_conn : ∀ d₁ ∈ DiskD, ∀ d₂ ∈ DiskD,
      DualReach T DiskD (DiskD.filter (fun x => T.twin x ∈ DiskD)) d₁ d₂)
    (Φ₁ Φ₂ ψ : D → ℤ) (d_bd : D) (hd_bd : d_bd ∈ DiskD)
    (h0 : Φ₁ d_bd = Φ₂ d_bd)
    (h1_nf : ∀ d ∈ DiskD, Φ₁ (T.nextF d) = Φ₁ d)
    (h2_nf : ∀ d ∈ DiskD, Φ₂ (T.nextF d) = Φ₂ d)
    (h1_tw : ∀ d ∈ DiskD, T.twin d ∈ DiskD → Φ₁ (T.twin d) = Φ₁ d + ψ d)
    (h2_tw : ∀ d ∈ DiskD, T.twin d ∈ DiskD → Φ₂ (T.twin d) = Φ₂ d + ψ d) :
    ∀ d ∈ DiskD, Φ₁ d = Φ₂ d := by
  have h1_pf : ∀ d ∈ DiskD, Φ₁ (T.prevF d) = Φ₁ d := fun d hd => by
    unfold DartTri.prevF; rw [h1_nf _ (hD_nf d hd), h1_nf d hd]
  have h2_pf : ∀ d ∈ DiskD, Φ₂ (T.prevF d) = Φ₂ d := fun d hd => by
    unfold DartTri.prevF; rw [h2_nf _ (hD_nf d hd), h2_nf d hd]
  intro d hd
  obtain ⟨w, hv, hw⟩ := hD_conn d_bd hd_bd d hd
  suffices ∀ (x : D) (wl : List DartStep),
      DualWalkValid T DiskD (DiskD.filter (fun z => T.twin z ∈ DiskD)) x wl →
      Φ₁ x = Φ₂ x → Φ₁ (walkDart T x wl) = Φ₂ (walkDart T x wl) from hw ▸ this d_bd w hv h0
  intro x wl; induction wl generalizing x with
  | nil => exact fun _ h => h
  | cons st ss ih =>
    intro hvw hx; cases st with
    | nextF => simp only [walkDart, stepDart]; exact ih _ hvw.2 (by rw [h1_nf x hvw.1, h2_nf x hvw.1, hx])
    | prevF => simp only [walkDart, stepDart]; exact ih _ hvw.2 (by rw [h1_pf x hvw.1, h2_pf x hvw.1, hx])
    | twin =>
      simp only [walkDart, stepDart]
      have hm := Finset.mem_filter.mp hvw.1
      exact ih _ hvw.2 (by rw [h1_tw x hm.1 hm.2, h2_tw x hm.1 hm.2, hx])

set_option maxHeartbeats 800000 in
/-- Given a simple cycle `C` (`3 ≤ C.length`, `C.Nodup`, consecutive `adj`) lying strictly inside
a fixed enclosing disk `(DiskD, d_bd)` of a simple `HomotopyDiskPlane G`, produce its canonical
Jordan interior dart subcomplex `S_in ⊆ DiskD`, cut potential `Φ : D → ℤ`, and sign `s ∈ {±1}`! -/
theorem jordan_disk_in_disk (G : HomotopyDiskPlane D V)
    (hno_loop : ∀ d : D, G.T.vert d ≠ G.T.head d)
    (hno_par : ∀ d₁ d₂ : D, G.T.vert d₁ = G.T.vert d₂ → G.T.head d₁ = G.T.head d₂ → d₁ = d₂)
    (DiskD : Finset D) (d_bd : D)
    (hD_nf : ∀ d ∈ DiskD, G.T.nextF d ∈ DiskD)
    (hH1 : PrimalH1Zero G.T DiskD)
    (hD_conn : ∀ d₁ ∈ DiskD, ∀ d₂ ∈ DiskD,
      DualReach G.T DiskD (DiskD.filter (fun x => G.T.twin x ∈ DiskD)) d₁ d₂)
    (hd_bd_B : d_bd ∈ DiskD.filter (fun x => G.T.twin x ∉ DiskD))
    (hcollar :
      let B_big := DiskD.filter (fun x => G.T.twin x ∉ DiskD)
      let C_all := DiskD.filter (fun x => G.T.twin x ∈ DiskD)
      let V_bd := B_big.image G.T.vert
      ∀ b ∈ B_big, ∃ w : List DartStep,
        DualWalkValid G.T
          (DiskD.filter (fun d => G.T.vert d ∈ V_bd ∨ G.T.head d ∈ V_bd ∨ G.T.vert (G.T.prevF d) ∈ V_bd))
          (C_all.filter (fun d => G.T.vert d ∈ V_bd ∨ G.T.head d ∈ V_bd)) d_bd w ∧
        walkDart G.T d_bd w = b)
    (C : List V) (hC3 : 3 ≤ C.length) (hCnod : C.Nodup)
    (hCadj : ∀ i : Fin C.length,
      G.toPlaneTri.adj C[i] (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega))))
    (hC_vert_int : ∀ i : Fin C.length, ∀ d : D, G.T.vert d = C[i] → d ∈ DiskD ∧ G.T.twin d ∈ DiskD) :
    ∃ (S_in : Finset D) (Φ : D → ℤ) (s : ℤ),
      (s = 1 ∨ s = -1) ∧
      S_in ⊆ DiskD ∧ S_in.Nonempty ∧
      d_bd ∉ S_in ∧
      (∀ d ∈ S_in, G.T.nextF d ∈ S_in) ∧
      (∀ d ∈ DiskD, Φ (G.T.nextF d) = Φ d) ∧
      (∀ d ∈ DiskD, G.T.twin d ∈ DiskD → Φ (G.T.twin d) = Φ d +
        (if ∃ i : Fin C.length, G.T.vert d = C[i] ∧ G.T.head d = C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) then 1
         else if ∃ i : Fin C.length, G.T.head d = C[i] ∧ G.T.vert d = C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) then -1
         else 0)) ∧
      (Φ d_bd = 0) ∧
      (∀ d ∈ DiskD, Φ d = 0 ∨ Φ d = s) ∧
      (S_in = DiskD.filter (fun d => Φ d ≠ 0)) ∧
      (∀ d ∈ S_in, G.T.twin d ∉ S_in →
        ∃ i : Fin C.length,
          (G.T.vert d = C[i] ∧ G.T.head d = C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega))) ∨
          (G.T.head d = C[i] ∧ G.T.vert d = C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega)))) ∧
      (S_in.filter (fun d => G.T.twin d ∉ S_in)).card = C.length ∧
      (C.toFinset ⊆ S_in.image G.T.vert) ∧
      (∀ u ∈ (S_in.image G.T.vert) \ C.toFinset, ∀ d : D, G.T.vert d = u → d ∈ S_in ∧ G.T.twin d ∈ S_in) ∧
      (∀ d₁ ∈ S_in, ∀ d₂ ∈ S_in, DualReach G.T S_in (S_in.filter (fun x => G.T.twin x ∈ S_in)) d₁ d₂) ∧
      (((S_in.image G.T.vert).card : ℤ) -
       ((S_in.image (fun d => s(d, G.T.twin d))).card : ℤ) +
       ((S_in.image (fun d => ({d, G.T.nextF d, G.T.prevF d} : Finset D))).card : ℤ) = 1) := by
  set T := G.T
  set m := C.length
  have hm0 : 0 < m := by omega
  let nextI (i : Fin m) : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ hm0⟩
  let prevI (i : Fin m) : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm0⟩
  have hnext_prev : ∀ i : Fin m, prevI (nextI i) = i := fun i => by
    ext; dsimp only [prevI, nextI]
    by_cases hl : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt hl, show i.val + 1 + m - 1 = i.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · have : i.val + 1 = m := by have := i.isLt; omega
      rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]; omega
  have hprev_next : ∀ i : Fin m, nextI (prevI i) = i := fun i => by
    ext; dsimp only [prevI, nextI]
    by_cases h0 : i.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m), show m - 1 + 1 = m by omega, Nat.mod_self]
    · rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : i.val - 1 < m), show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
  -- Unique forward darts `ce i : C[i] → C[nextI i]`:
  let ce : Fin m → D := fun i => (hCadj i).choose
  have hce_v : ∀ i : Fin m, T.vert (ce i) = C[i] := fun i => (hCadj i).choose_spec.1
  have hce_h : ∀ i : Fin m, T.head (ce i) = C[nextI i] := fun i => (hCadj i).choose_spec.2
  have hce_inj : Function.Injective ce := fun i j h =>
    Fin.ext ((List.Nodup.getElem_inj_iff hCnod).mp ((hce_v i).symm.trans (congrArg T.vert h |>.trans (hce_v j))))
  have hce_ne_tw : ∀ i j : Fin m, ce i ≠ T.twin (ce j) := fun i j h => by
    have h1 : C[i] = C[nextI j] := (hce_v i).symm.trans (congrArg T.vert h |>.trans (hce_h j))
    have h2 : C[nextI i] = C[j] := (hce_h i).symm.trans (congrArg T.head h |>.trans (by unfold DartTri.head; rw [T.twin_invol]; exact hce_v j))
    have hi : i = nextI j := Fin.ext ((List.Nodup.getElem_inj_iff hCnod).mp h1)
    have hj : nextI i = j := Fin.ext ((List.Nodup.getElem_inj_iff hCnod).mp h2)
    have hstep' : (j.val + 2) % m = j.val := by
      have h' : ((j.val + 1) % m + 1) % m = j.val := congrArg Fin.val (hi ▸ hj)
      rw [Nat.mod_add_mod] at h'; simpa [add_assoc] using h'
    have hjlt : j.val < m := j.isLt
    have hm3 : 3 ≤ m := hC3
    by_cases hlt : j.val + 2 < m
    · rw [Nat.mod_eq_of_lt hlt] at hstep'; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hstep'; omega
  set C_all := DiskD.filter (fun x => T.twin x ∈ DiskD)
  set B_big := DiskD.filter (fun x => T.twin x ∉ DiskD)
  have hD_pf : ∀ d ∈ DiskD, T.prevF d ∈ DiskD := fun d hd => by unfold DartTri.prevF; exact hD_nf _ (hD_nf d hd)
  have hC_sub : C_all ⊆ DiskD := Finset.filter_subset _ _
  have hC_tw : ∀ d ∈ C_all, T.twin d ∈ C_all := fun d hd =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).2, by rw [T.twin_invol]; exact (Finset.mem_filter.mp hd).1⟩
  -- Define the signed cut cochain `ψ : D → ℤ`:
  let ψ : D → ℤ := fun d =>
    if ∃ i : Fin m, T.vert d = C[i] ∧ T.head d = C[nextI i] then 1
    else if ∃ i : Fin m, T.head d = C[i] ∧ T.vert d = C[nextI i] then -1
    else 0
  have hψ_ce : ∀ i : Fin m, ψ (ce i) = 1 := fun i => by
    dsimp only [ψ]; exact ite_eq_left_iff.mpr fun h => absurd ⟨i, hce_v i, hce_h i⟩ h
  have hψ_tw_ce : ∀ i : Fin m, ψ (T.twin (ce i)) = -1 := fun i => by
    have hno : ¬ ∃ j : Fin m, T.vert (T.twin (ce i)) = C[j] ∧ T.head (T.twin (ce i)) = C[nextI j] := by
      rintro ⟨j, hv, hh⟩
      exact hce_ne_tw j i (hno_par (ce j) (T.twin (ce i)) ((hce_v j).trans hv.symm) ((hce_h j).trans hh.symm))
    have hyes : ∃ j : Fin m, T.head (T.twin (ce i)) = C[j] ∧ T.vert (T.twin (ce i)) = C[nextI j] :=
      ⟨i, by unfold DartTri.head; rw [T.twin_invol]; exact hce_v i, hce_h i⟩
    dsimp only [ψ]; simp only [hno, hyes, ↓reduceIte]
  have hψ_other : ∀ d : D, (∀ i : Fin m, d ≠ ce i) → (∀ i : Fin m, d ≠ T.twin (ce i)) → ψ d = 0 := by
    intro d h1 h2
    have hn1 : ¬ ∃ i : Fin m, T.vert d = C[i] ∧ T.head d = C[nextI i] := by
      rintro ⟨i, hv, hh⟩; exact h1 i (hno_par d (ce i) (hv.trans (hce_v i).symm) (hh.trans (hce_h i).symm))
    have hn2 : ¬ ∃ i : Fin m, T.head d = C[i] ∧ T.vert d = C[nextI i] := by
      rintro ⟨i, hh, hv⟩; exact h2 i (hno_par d (T.twin (ce i)) (hv.trans (hce_h i).symm)
        (hh.trans (by unfold DartTri.head; rw [T.twin_invol]; exact (hce_v i).symm)))
    dsimp only [ψ]; simp only [hn1, hn2, ↓reduceIte]
  have hψ_anti : ∀ d : D, ψ (T.twin d) = -ψ d := fun d => by
    by_cases h1 : ∃ i : Fin m, d = ce i
    · rcases h1 with ⟨i, rfl⟩; rw [hψ_ce, hψ_tw_ce]
    · by_cases h2 : ∃ i : Fin m, d = T.twin (ce i)
      · rcases h2 with ⟨i, rfl⟩; rw [T.twin_invol, hψ_ce, hψ_tw_ce]; norm_num
      · push Not at h1 h2
        rw [hψ_other d h1 h2, hψ_other (T.twin d)
          (fun i h => h2 i (by have := congrArg T.twin h; rwa [T.twin_invol] at this))
          (fun i h => h1 i (by have := congrArg T.twin h; rwa [T.twin_invol, T.twin_invol] at this)), neg_zero]
  -- Integrate `ψ` via `PrimalH1Zero` + `edge_sum_coboundary` + `dual_potential_of_cycles_zero`!
  have hcyc_zero : ∀ d ∈ DiskD, ∀ w : List DartStep,
      DualWalkValid T DiskD C_all d w → walkDart T d w = d → dualWalkSum T ψ d w = 0 := by
    intro d hd w hv hcl
    have hc_tw : ∀ x ∈ DiskD, T.twin x ∈ DiskD → dualWalkCycle T d w (T.twin x) = -dualWalkCycle T d w x :=
      fun x _ _ => dualWalkCycle_twin T d w x
    have hc_face : ∀ x ∈ DiskD, dualWalkCycle T d w x + dualWalkCycle T d w (T.nextF x) + dualWalkCycle T d w (T.prevF x) = 0 :=
      fun x _ => by rw [dualWalkCycle_face_sum T d w x, hcl, sub_self]
    obtain ⟨α, hα⟩ := hH1 (dualWalkCycle T d w) hc_tw hc_face
    rw [dualWalkSum_eq_edge_sum T DiskD C_all hC_tw ψ (fun x _ => hψ_anti x) d w hv]
    have hcongr : ∑ E ∈ C_all.image (fun x => s(x, T.twin x)), edgePair (dualWalkCycle T d w) ψ E =
        ∑ E ∈ C_all.image (fun x => s(x, T.twin x)), edgePair (fun x => α (T.head x) - α (T.vert x)) ψ E := by
      refine Finset.sum_congr rfl fun E hE => ?_
      rcases Finset.mem_image.mp hE with ⟨x, hx, rfl⟩
      have hxD := (Finset.mem_filter.mp hx).1
      have htwD := (Finset.mem_filter.mp hx).2
      rw [edgePair_mk (dualWalkCycle_twin T d w x) (hψ_anti x),
          edgePair_mk (by unfold DartTri.head; rw [T.twin_invol]; ring) (hψ_anti x), hα x hxD]
    rw [hcongr, edge_sum_coboundary T C_all hC_tw α ψ (fun x _ => hψ_anti x)]
    -- `∑ x ∈ C_all, α (T.head x) * ψ x = ∑ i : Fin m, (α C[nextI i] * 1 + α C[i] * (-1)) = 0`!
    have hce_in : ∀ i : Fin m, ce i ∈ C_all ∧ T.twin (ce i) ∈ C_all := fun i => by
      have h1 := hC_vert_int i (ce i) (hce_v i)
      exact ⟨Finset.mem_filter.mpr h1, Finset.mem_filter.mpr ⟨h1.2, by rw [T.twin_invol]; exact h1.1⟩⟩
    let Cut : Finset D := Finset.univ.image ce ∪ Finset.univ.image (fun i => T.twin (ce i))
    have hCut_sub : Cut ⊆ C_all := by
      intro x hx; rcases Finset.mem_union.mp hx with h | h
      · rcases Finset.mem_image.mp h with ⟨i, _, rfl⟩; exact (hce_in i).1
      · rcases Finset.mem_image.mp h with ⟨i, _, rfl⟩; exact (hce_in i).2
    have hsum_cut : ∑ x ∈ C_all, α (T.head x) • ψ x = ∑ x ∈ Cut, α (T.head x) • ψ x := by
      symm; refine Finset.sum_subset hCut_sub fun x _ hx => ?_
      have h1 : ∀ i : Fin m, x ≠ ce i := fun i heq => hx (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩))
      have h2 : ∀ i : Fin m, x ≠ T.twin (ce i) := fun i heq => hx (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩))
      rw [hψ_other x h1 h2, smul_zero]
    rw [hsum_cut, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j, _, hj⟩
      exact hce_ne_tw i j hj.symm)]
    rw [Finset.sum_image (fun a _ b _ h => hce_inj h),
        Finset.sum_image (fun a _ b _ h => hce_inj (by have := congrArg T.twin h; rwa [T.twin_invol, T.twin_invol] at this))]
    have h1 : ∑ i : Fin m, α (T.head (ce i)) • ψ (ce i) = ∑ i : Fin m, α C[nextI i] :=
      Finset.sum_congr rfl fun i _ => by rw [hce_h i, hψ_ce i, smul_eq_mul, mul_one]
    have h2 : ∑ i : Fin m, α (T.head (T.twin (ce i))) • ψ (T.twin (ce i)) = -∑ i : Fin m, α C[i] := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        rw [show T.head (T.twin (ce i)) = C[i] by unfold DartTri.head; rw [T.twin_invol]; exact hce_v i,
            hψ_tw_ce i, smul_eq_mul]; ring
    have htel : ∑ i : Fin m, α C[nextI i] = ∑ i : Fin m, α C[i] :=
      Fintype.sum_equiv ⟨nextI, prevI, hnext_prev, hprev_next⟩ _ _ (fun _ => rfl)
    rw [h1, h2, htel, add_neg_cancel]
  have hd_bd_in : d_bd ∈ DiskD := (Finset.mem_filter.mp hd_bd_B).1
  obtain ⟨Φ, hΦ_0, hΦ_nf_r, hΦ_tw_r⟩ := dual_potential_of_cycles_zero T DiskD C_all hD_nf hC_sub hC_tw
    ψ (fun x _ => hψ_anti x) hcyc_zero d_bd hd_bd_in 0
  have hΦ_nf : ∀ d ∈ DiskD, Φ (T.nextF d) = Φ d := fun d hd => hΦ_nf_r d (hD_conn d_bd hd_bd_in d hd) hd
  have hΦ_pf : ∀ d ∈ DiskD, Φ (T.prevF d) = Φ d := fun d hd => by
    unfold DartTri.prevF; rw [hΦ_nf _ (hD_nf d hd), hΦ_nf d hd]
  have hΦ_tw : ∀ d ∈ DiskD, T.twin d ∈ DiskD → Φ (T.twin d) = Φ d + ψ d := fun d hd htw =>
    hΦ_tw_r d (hD_conn d_bd hd_bd_in d hd) (Finset.mem_filter.mpr ⟨hd, htw⟩)
  -- Show `Φ(ce i) = Φ(ce 0)` for ALL `i : Fin m` by walking around the left sector at `C[nextI i]`!
  have hΦ_step_ce : ∀ i : Fin m, Φ (ce (nextI i)) = Φ (ce i) := by
    intro i
    -- Both `ce (nextI i)` and `T.twin (ce i)` have tail `C[nextI i]`.
    -- Start at `d = ce (nextI i)` and iterate `T.rotV`: it hits `T.twin (ce i)` at some `k`, `0 < k < deg`!
    have hv1 : T.vert (ce (nextI i)) = C[nextI i] := hce_v (nextI i)
    have hv2 : T.vert (T.twin (ce i)) = C[nextI i] := hce_h i
    obtain ⟨k, hk_lt, hk_eq⟩ := G.rotV_trans (ce (nextI i)) (T.twin (ce i)) (hv1.trans hv2.symm)
    change k < G.deg (T.vert (ce (nextI i))) at hk_lt
    have hk_pos : 0 < k := by
      by_contra h0; have hk0 : k = 0 := by omega
      rw [hk0] at hk_eq; exact hce_ne_tw (nextI i) i hk_eq
    have hvert_iter : ∀ t : ℕ, T.vert (T.rotV^[t] (ce (nextI i))) = C[nextI i] := by
      intro t; induction t with | zero => exact hv1 | succ t ih => rw [Function.iterate_succ_apply', T.vert_rotV, ih]
    -- For every `0 ≤ t < k - 1`, `T.rotV^[t+1] (ce (nextI i))` is NEITHER `ce j` NOR `T.twin (ce j)`!
    -- Indeed, the ONLY cycle darts with tail `C[nextI i]` are `ce (nextI i)` (at `t = 0`) and `T.twin (ce i)` (at `t = k`)!
    have hΦ_const_iter : ∀ t : ℕ, t < k → Φ (T.rotV^[t] (ce (nextI i))) = Φ (ce (nextI i)) := by
      intro t; induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        have hprev_in : T.rotV^[t] (ce (nextI i)) ∈ DiskD := (hC_vert_int (nextI i) _ (hvert_iter t)).1
        have hpf_in : T.prevF (T.rotV^[t] (ce (nextI i))) ∈ DiskD := hD_pf _ hprev_in
        have hrot_in : T.rotV^[t + 1] (ce (nextI i)) ∈ DiskD := (hC_vert_int (nextI i) _ (hvert_iter (t + 1))).1
        have hrot_eq : T.rotV^[t + 1] (ce (nextI i)) = T.twin (T.prevF (T.rotV^[t] (ce (nextI i)))) := by
          rw [Function.iterate_succ_apply']; rfl
        have hnot1 : ∀ j : Fin m, T.rotV^[t + 1] (ce (nextI i)) ≠ ce j := fun j h => by
          have hj : nextI i = j := Fin.ext ((List.Nodup.getElem_inj_iff hCnod).mp ((hvert_iter (t + 1)).symm.trans (congrArg T.vert h |>.trans (hce_v j))))
          subst hj
          exact G.rotV_inj_lt (ce (nextI i)) (t + 1) (by omega)
            (by change t + 1 < G.deg (T.vert (ce (nextI i))); omega) h
        have hnot2 : ∀ j : Fin m, T.rotV^[t + 1] (ce (nextI i)) ≠ T.twin (ce j) := fun j h => by
          have hj : nextI i = nextI j := Fin.ext ((List.Nodup.getElem_inj_iff hCnod).mp ((hvert_iter (t + 1)).symm.trans (congrArg T.vert h |>.trans (hce_h j))))
          have hij : i = j := by rw [← hnext_prev i, ← hnext_prev j, hj]
          subst hij
          have hcancel := cycle_orbit_inj T.rotV (ce (nextI i)) (G.deg (T.vert (ce (nextI i))))
            (G.rotV_pow_deg _) (G.rotV_inj_lt _) (by omega) hk_lt (h.trans hk_eq.symm)
          omega
        have hψ0 : ψ (T.prevF (T.rotV^[t] (ce (nextI i)))) = 0 := by
          have h0 := hψ_other (T.rotV^[t + 1] (ce (nextI i))) hnot1 hnot2
          rw [hrot_eq, hψ_anti] at h0; linarith
        rw [hrot_eq, hΦ_tw _ hpf_in (hrot_eq ▸ hrot_in), hψ0, add_zero, hΦ_pf _ hprev_in, ih (by omega)]
    -- At `t = k - 1`, `T.prevF (T.rotV^[k - 1] (ce (nextI i))) = ce i`!
    have hpf_last : T.prevF (T.rotV^[k - 1] (ce (nextI i))) = ce i := by
      have h1 : T.twin (T.prevF (T.rotV^[k - 1] (ce (nextI i)))) = T.twin (ce i) := by
        change T.rotV (T.rotV^[k - 1] (ce (nextI i))) = T.twin (ce i)
        rw [← Function.iterate_succ_apply' T.rotV (k - 1), show (k - 1).succ = k by omega]; exact hk_eq
      have := congrArg T.twin h1; rwa [T.twin_invol, T.twin_invol] at this
    have hprev_in : T.rotV^[k - 1] (ce (nextI i)) ∈ DiskD := (hC_vert_int (nextI i) _ (hvert_iter (k - 1))).1
    have h1 := hΦ_pf _ hprev_in
    rw [hpf_last, hΦ_const_iter (k - 1) (by omega)] at h1
    exact h1.symm
  have hΦ_ce_all : ∀ i : Fin m, Φ (ce i) = Φ (ce ⟨0, hm0⟩) := by
    rintro ⟨n, hn⟩; induction n with
    | zero => rfl
    | succ r ih =>
      have h1 := hΦ_step_ce ⟨r, by omega⟩
      have hnext : nextI ⟨r, by omega⟩ = ⟨r + 1, hn⟩ := Fin.ext (Nat.mod_eq_of_lt hn)
      rw [hnext] at h1; exact h1.trans (ih (by omega))
  set cL := Φ (ce ⟨0, hm0⟩)
  have hΦ_tw_all : ∀ i : Fin m, Φ (T.twin (ce i)) = cL + 1 := fun i => by
    have h1 := hC_vert_int i (ce i) (hce_v i)
    rw [hΦ_tw _ h1.1 h1.2, hψ_ce i, hΦ_ce_all i]
  -- Every `d ∈ DiskD` has `Φ d = cL ∨ Φ d = cL + 1`!
  have hΦ_two_vals : ∀ d ∈ DiskD, Φ d = cL ∨ Φ d = cL + 1 := by
    intro d hd
    obtain ⟨w, hv, hw⟩ := hD_conn (ce ⟨0, hm0⟩) (hC_vert_int ⟨0, hm0⟩ _ (hce_v _)).1 d hd
    have hwalk_vals : ∀ (x : D) (wl : List DartStep),
        DualWalkValid T DiskD C_all x wl → (Φ x = cL ∨ Φ x = cL + 1) →
        Φ (walkDart T x wl) = cL ∨ Φ (walkDart T x wl) = cL + 1 := by
      intro x wl; induction wl generalizing x with
      | nil => exact fun _ h => h
      | cons st ss ih =>
        intro hvw hx
        cases st with
        | nextF => simp only [walkDart, stepDart]; exact ih _ hvw.2 (by rwa [hΦ_nf x hvw.1])
        | prevF => simp only [walkDart, stepDart]; exact ih _ hvw.2 (by rwa [hΦ_pf x hvw.1])
        | twin =>
          simp only [walkDart, stepDart]
          have hmem := Finset.mem_filter.mp hvw.1
          apply ih _ hvw.2
          by_cases h1 : ∃ i : Fin m, x = ce i
          · rcases h1 with ⟨i, rfl⟩; right; exact hΦ_tw_all i
          · by_cases h2 : ∃ i : Fin m, x = T.twin (ce i)
            · rcases h2 with ⟨i, rfl⟩; left; rw [T.twin_invol]; exact hΦ_ce_all i
            · push Not at h1 h2
              rw [hΦ_tw x hmem.1 hmem.2, hψ_other x h1 h2, add_zero]; exact hx
    exact hw ▸ hwalk_vals _ w hv (Or.inl rfl)
  -- Since `Φ d_bd = 0 ∈ {cL, cL + 1}`, either `(cL = 0, s = 1)` or `(cL = -1, s = -1)`!
  have h0_in : (0 : ℤ) = cL ∨ (0 : ℤ) = cL + 1 := hΦ_0 ▸ hΦ_two_vals d_bd hd_bd_in
  set s : ℤ := if cL = 0 then 1 else -1
  have hs_pm : s = 1 ∨ s = -1 := by dsimp only [s]; split_ifs <;> simp
  have hΦ_0_or_s : ∀ d ∈ DiskD, Φ d = 0 ∨ Φ d = s := fun d hd => by
    rcases h0_in with h0 | h0
    · have hs1 : s = 1 := by dsimp only [s]; rw [if_pos h0.symm]
      rw [hs1]; rcases hΦ_two_vals d hd with h | h <;> [left; right] <;> omega
    · have hs1 : s = -1 := by dsimp only [s]; rw [if_neg (by omega)]
      rw [hs1]; rcases hΦ_two_vals d hd with h | h <;> [right; left] <;> omega
  set S_in := DiskD.filter (fun d => Φ d ≠ 0)
  have hS_sub : S_in ⊆ DiskD := Finset.filter_subset _ _
  have hS_nf : ∀ d ∈ S_in, T.nextF d ∈ S_in := fun d hd =>
    Finset.mem_filter.mpr ⟨hD_nf d (Finset.mem_filter.mp hd).1, by rw [hΦ_nf d (Finset.mem_filter.mp hd).1]; exact (Finset.mem_filter.mp hd).2⟩
  have hS_bd_iff : ∀ d : D, (d ∈ S_in ∧ T.twin d ∉ S_in) ↔
      ∃ i : Fin m, d = if cL = 0 then T.twin (ce i) else ce i := by
    intro d
    -- First show `d_bd` and all of `B_big` have `Φ = 0` (so `S_in` has NO dart on `B_big`!):
    have hB_zero : ∀ b ∈ B_big, Φ b = 0 := by
      intro b hb
      obtain ⟨w, hvw, hwb⟩ := hcollar b hb
      have hwalk_0 : ∀ (x : D) (wl : List DartStep),
          DualWalkValid T (DiskD.filter (fun z => T.vert z ∈ B_big.image T.vert ∨ T.head z ∈ B_big.image T.vert ∨ T.vert (T.prevF z) ∈ B_big.image T.vert))
            (C_all.filter (fun z => T.vert z ∈ B_big.image T.vert ∨ T.head z ∈ B_big.image T.vert)) x wl →
          Φ x = 0 → Φ (walkDart T x wl) = 0 := by
        intro x wl; induction wl generalizing x with
        | nil => exact fun _ h => h
        | cons st ss ih =>
          intro hw hx; cases st with
          | nextF => simp only [walkDart, stepDart]; exact ih _ hw.2 (by rw [hΦ_nf x (Finset.mem_filter.mp hw.1).1]; exact hx)
          | prevF => simp only [walkDart, stepDart]; exact ih _ hw.2 (by rw [hΦ_pf x (Finset.mem_filter.mp hw.1).1]; exact hx)
          | twin =>
            simp only [walkDart, stepDart]
            have hc := Finset.mem_filter.mp hw.1
            have hm := Finset.mem_filter.mp hc.1
            -- `x` has `vert x ∈ V_bd` or `head x ∈ V_bd`, so `x` cannot be `ce i` or `twin (ce i)` (whose endpoints are strict interior!)
            have hnot_ce : ∀ i : Fin m, x ≠ ce i := fun i heq => by
              subst heq
              rcases hc.2 with hv | hh
              · rcases Finset.mem_image.mp hv with ⟨y, hy, hy_eq⟩
                exact (Finset.mem_filter.mp hy).2 (hC_vert_int i y (hy_eq.trans (hce_v i))).2
              · rcases Finset.mem_image.mp hh with ⟨y, hy, hy_eq⟩
                exact (Finset.mem_filter.mp hy).2 (hC_vert_int (nextI i) y (hy_eq.trans (hce_h i))).2
            have hnot_tw : ∀ i : Fin m, x ≠ T.twin (ce i) := fun i heq => by
              subst heq
              rcases hc.2 with hv | hh
              · rcases Finset.mem_image.mp hv with ⟨y, hy, hy_eq⟩
                exact (Finset.mem_filter.mp hy).2 (hC_vert_int (nextI i) y (hy_eq.trans (hce_h i))).2
              · rcases Finset.mem_image.mp hh with ⟨y, hy, hy_eq⟩
                have hhh : T.head (T.twin (ce i)) = C[i] := by unfold DartTri.head; rw [T.twin_invol]; exact hce_v i
                exact (Finset.mem_filter.mp hy).2 (hC_vert_int i y (hy_eq.trans hhh)).2
            exact ih _ hw.2 (by rw [hΦ_tw x hm.1 hm.2, hψ_other x hnot_ce hnot_tw, add_zero]; exact hx)
      exact hwb ▸ hwalk_0 d_bd w hvw hΦ_0
    constructor
    · rintro ⟨hd_in, htw_out⟩
      have hdD : d ∈ DiskD := (Finset.mem_filter.mp hd_in).1
      have hΦd : Φ d ≠ 0 := (Finset.mem_filter.mp hd_in).2
      have htwD : T.twin d ∈ DiskD := by
        by_contra hnb
        exact hΦd (hB_zero d (Finset.mem_filter.mpr ⟨hdD, hnb⟩))
      have hΦtw : Φ (T.twin d) = 0 := by
        by_contra hne; exact htw_out (Finset.mem_filter.mpr ⟨htwD, hne⟩)
      have hψ_ne : ψ d ≠ 0 := by
        have := hΦ_tw d hdD htwD; omega
      have hcase : (∃ i : Fin m, d = ce i) ∨ (∃ i : Fin m, d = T.twin (ce i)) := by
        by_contra hno; push Not at hno; exact hψ_ne (hψ_other d hno.1 hno.2)
      rcases hcase with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · refine ⟨i, ?_⟩
        by_cases h0 : cL = 0
        · exfalso; exact hΦd (by rw [hΦ_ce_all i]; exact h0)
        · rw [if_neg h0]
      · refine ⟨i, ?_⟩
        by_cases h0 : cL = 0
        · rw [if_pos h0]
        · exfalso; have hcL1 : cL = -1 := by omega
          exact hΦd (by rw [hΦ_tw_all i, hcL1]; norm_num)
    · rintro ⟨i, rfl⟩
      have h1 := hC_vert_int i (ce i) (hce_v i)
      by_cases h0 : cL = 0
      · rw [if_pos h0]
        refine ⟨Finset.mem_filter.mpr ⟨h1.2, by rw [hΦ_tw_all i, h0]; norm_num⟩, fun hm => ?_⟩
        rw [T.twin_invol] at hm
        exact (Finset.mem_filter.mp hm).2 (by rw [hΦ_ce_all i]; exact h0)
      · rw [if_neg h0]
        have hcL1 : cL = -1 := by omega
        refine ⟨Finset.mem_filter.mpr ⟨h1.1, by rw [hΦ_ce_all i, hcL1]; norm_num⟩, fun hm => ?_⟩
        exact (Finset.mem_filter.mp hm).2 (by rw [hΦ_tw_all i, hcL1]; norm_num)
  have hS_ne : S_in.Nonempty := ⟨if cL = 0 then T.twin (ce ⟨0, hm0⟩) else ce ⟨0, hm0⟩,
    ((hS_bd_iff _).mpr ⟨⟨0, hm0⟩, rfl⟩).1⟩
  have hB_in_card : (S_in.filter (fun d => T.twin d ∉ S_in)).card = m := by
    have himg : S_in.filter (fun d => T.twin d ∉ S_in) =
        Finset.univ.image (fun i : Fin m => if cL = 0 then T.twin (ce i) else ce i) := by
      ext d; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact (hS_bd_iff d).trans (exists_congr fun _ => eq_comm)
    rw [himg, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i j h; by_cases h0 : cL = 0
    · simp only [h0, ↓reduceIte] at h; exact hce_inj (by have := congrArg T.twin h; rwa [T.twin_invol, T.twin_invol] at this)
    · simp only [h0, ↓reduceIte] at h; exact hce_inj h
  have hC_sub_V : C.toFinset ⊆ S_in.image T.vert := by
    intro v hv; obtain ⟨i_nat, hi_lt, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
    set i : Fin m := ⟨i_nat, hi_lt⟩
    by_cases h0 : cL = 0
    · refine Finset.mem_image.mpr ⟨T.twin (ce (prevI i)), ?_, ?_⟩
      · exact ((hS_bd_iff (T.twin (ce (prevI i)))).mpr ⟨prevI i, by simp [h0]⟩).1
      · change T.head (ce (prevI i)) = C[i]; rw [hce_h (prevI i), hprev_next i]
    · refine Finset.mem_image.mpr ⟨ce i, ?_, hce_v i⟩
      exact ((hS_bd_iff (ce i)).mpr ⟨i, by simp [h0]⟩).1
  have hint_surr : ∀ u ∈ (S_in.image T.vert) \ C.toFinset, ∀ d : D, T.vert d = u → d ∈ S_in ∧ T.twin d ∈ S_in := by
    intro u hu d hd
    rcases Finset.mem_sdiff.mp hu with ⟨huV, huC⟩
    rcases Finset.mem_image.mp huV with ⟨d₀, hd₀_in, hd₀_v⟩
    -- Walk around `u` via `rotV` from `d₀` to `d`: since `u ∉ C`, NO dart out of `u` is `ce i` or `twin (ce i)`, so `Φ` stays `≠ 0` AND every dart stays in `S_in`!
    obtain ⟨k, _, hk⟩ := G.rotV_trans d₀ d (hd₀_v.trans hd.symm)
    have hstep_rot : ∀ x : D, T.vert x = u → x ∈ S_in → T.rotV x ∈ S_in ∧ T.twin x ∈ S_in := by
      intro x hxu hx_in
      have hxD := (Finset.mem_filter.mp hx_in).1
      have htw_in : T.twin x ∈ S_in := by
        by_contra hntw
        obtain ⟨i, hi⟩ := (hS_bd_iff x).mp ⟨hx_in, hntw⟩
        apply huC; rw [← hxu, hi]
        by_cases h0 : cL = 0
        · rw [if_pos h0]; change T.head (ce i) ∈ C.toFinset; rw [hce_h i]; exact List.mem_toFinset.mpr (List.getElem_mem _)
        · rw [if_neg h0, hce_v i]; exact List.mem_toFinset.mpr (List.getElem_mem _)
      have hpf_in : T.prevF x ∈ S_in := hS_nf _ (hS_nf x hx_in)
      have hrot_in : T.rotV x ∈ S_in := by
        by_contra hnr
        obtain ⟨i, hi⟩ := (hS_bd_iff (T.prevF x)).mp ⟨hpf_in, hnr⟩
        have hhd_pf : T.head (T.prevF x) = u := by unfold DartTri.head; rw [← T.vert_nextF, T.nextF_prevF]; exact hxu
        apply huC; rw [← hhd_pf, hi]
        by_cases h0 : cL = 0
        · rw [if_pos h0]; unfold DartTri.head; rw [T.twin_invol, hce_v i]; exact List.mem_toFinset.mpr (List.getElem_mem _)
        · rw [if_neg h0, hce_h i]; exact List.mem_toFinset.mpr (List.getElem_mem _)
      exact ⟨hrot_in, htw_in⟩
    have hiter_in : ∀ t : ℕ, T.vert (T.rotV^[t] d₀) = u ∧ T.rotV^[t] d₀ ∈ S_in := by
      intro t; induction t with
      | zero => exact ⟨hd₀_v, hd₀_in⟩
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨by rw [T.vert_rotV]; exact ih.1, (hstep_rot _ ih.1 ih.2).1⟩
    have hd_in : d ∈ S_in := hk ▸ (hiter_in k).2
    exact ⟨hd_in, (hstep_rot d hd hd_in).2⟩
  -- Dual connectivity of `S_in`:
  -- Step 1: all boundary darts of `S_in` are mutually `DualReach` inside `S_in` (by walking around `C[i]` in the interior sector!).
  set C_in := S_in.filter (fun x => T.twin x ∈ S_in)
  have hC_in_sub : C_in ⊆ S_in := Finset.filter_subset _ _
  have hC_in_tw : ∀ d ∈ C_in, T.twin d ∈ C_in := fun d hd =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).2, by rw [T.twin_invol]; exact (Finset.mem_filter.mp hd).1⟩
  have hDR_trans : ∀ {a b c : D}, DualReach T S_in C_in a b → DualReach T S_in C_in b c → DualReach T S_in C_in a c :=
    fun ⟨w1, hv1, h1⟩ ⟨w2, hv2, h2⟩ => ⟨w1 ++ w2, dualWalkValid_append hv1 (h1.symm ▸ hv2), by rw [walkDart_append, h1, h2]⟩
  have hDR_symm : ∀ {a b : D}, DualReach T S_in C_in a b → DualReach T S_in C_in b a :=
    fun {a _} ⟨w, hv, h⟩ => ⟨revWalk w, h ▸ dualWalkValid_rev hS_nf hC_in_sub hC_in_tw hv, h ▸ walkDart_rev T a w⟩
  have hDR_mem : ∀ {a b : D}, DualReach T S_in C_in a b → b ∈ S_in := by
    rintro a b ⟨w, hv, rfl⟩
    induction w generalizing a with
    | nil => exact hv
    | cons s ss ih => cases s <;> exact ih hv.2
  have hbd_step_in : ∀ i : Fin m,
      DualReach T S_in C_in (if cL = 0 then T.twin (ce i) else ce i)
        (if cL = 0 then T.twin (ce (nextI i)) else ce (nextI i)) := by
    intro i
    by_cases h0 : cL = 0
    · simp only [h0, ↓reduceIte]
      obtain ⟨k, hk_lt, hk_eq⟩ := G.rotV_trans (T.twin (ce i)) (ce (nextI i)) ((hce_h i).trans (hce_v (nextI i)).symm)
      change k < G.deg (T.vert (T.twin (ce i))) at hk_lt
      have hk_pos : 0 < k := by
        by_contra h0'; have : k = 0 := by omega
        rw [this] at hk_eq; exact hce_ne_tw (nextI i) i hk_eq.symm
      have hvert_it : ∀ t : ℕ, T.vert (T.rotV^[t] (T.twin (ce i))) = C[nextI i] := by
        intro t; induction t with | zero => exact hce_h i | succ t ih => rw [Function.iterate_succ_apply', T.vert_rotV, ih]
      have hwalk : ∀ t : ℕ, t < k → DualReach T S_in C_in (T.twin (ce i)) (T.rotV^[t] (T.twin (ce i))) := by
        intro t; induction t with
        | zero => intro _; exact ⟨[], ((hS_bd_iff (T.twin (ce i))).mpr ⟨i, by simp [h0]⟩).1, rfl⟩
        | succ t ih =>
          intro ht
          have hr_t := ih (by omega)
          have ht_in : T.rotV^[t] (T.twin (ce i)) ∈ S_in := hDR_mem hr_t
          have hpf_in : T.prevF (T.rotV^[t] (T.twin (ce i))) ∈ S_in := hS_nf _ (hS_nf _ ht_in)
          have hrot_in : T.rotV^[t + 1] (T.twin (ce i)) ∈ S_in := by
            by_contra hnr
            have hnr' : T.twin (T.prevF (T.rotV^[t] (T.twin (ce i)))) ∉ S_in := by
              change T.rotV (T.rotV^[t] (T.twin (ce i))) ∉ S_in
              rwa [← Function.iterate_succ_apply' T.rotV t]
            obtain ⟨j, hj⟩ := (hS_bd_iff (T.prevF (T.rotV^[t] (T.twin (ce i))))).mp ⟨hpf_in, hnr'⟩
            simp only [h0, ↓reduceIte] at hj
            have hrot_eq : T.rotV^[t + 1] (T.twin (ce i)) = ce j := by
              rw [Function.iterate_succ_apply']
              change T.twin (T.prevF (T.rotV^[t] (T.twin (ce i)))) = ce j
              rw [hj, T.twin_invol]
            have hjeq : nextI i = j := Fin.ext ((List.Nodup.getElem_inj_iff hCnod).mp
              ((hvert_it (t + 1)).symm.trans (congrArg T.vert hrot_eq |>.trans (hce_v j))))
            subst hjeq
            have hcancel := cycle_orbit_inj T.rotV (T.twin (ce i)) (G.deg (T.vert (T.twin (ce i))))
              (G.rotV_pow_deg _) (G.rotV_inj_lt _) (by omega) hk_lt (hrot_eq.trans hk_eq.symm)
            omega
          have hrot_in' : T.twin (T.prevF (T.rotV^[t] (T.twin (ce i)))) ∈ S_in := by
            change T.rotV (T.rotV^[t] (T.twin (ce i))) ∈ S_in
            rwa [← Function.iterate_succ_apply' T.rotV t]
          have hstep : DualReach T S_in C_in (T.rotV^[t] (T.twin (ce i))) (T.rotV^[t + 1] (T.twin (ce i))) := by
            rw [Function.iterate_succ_apply']
            exact ⟨[.prevF, .twin], ⟨ht_in, Finset.mem_filter.mpr ⟨hpf_in, hrot_in'⟩, hrot_in'⟩, rfl⟩
          exact hDR_trans hr_t hstep
      have hlast := hwalk (k - 1) (by omega)
      have hpf_eq : T.prevF (T.rotV^[k - 1] (T.twin (ce i))) = T.twin (ce (nextI i)) := by
        have h1 : T.twin (T.prevF (T.rotV^[k - 1] (T.twin (ce i)))) = ce (nextI i) := by
          change T.rotV (T.rotV^[k - 1] (T.twin (ce i))) = ce (nextI i)
          rw [← Function.iterate_succ_apply' T.rotV (k - 1), show (k - 1).succ = k by omega]; exact hk_eq
        have := congrArg T.twin h1; rwa [T.twin_invol] at this
      have hlast_in : T.rotV^[k - 1] (T.twin (ce i)) ∈ S_in := hDR_mem hlast
      have hpf_last_in : T.prevF (T.rotV^[k - 1] (T.twin (ce i))) ∈ S_in := hS_nf _ (hS_nf _ hlast_in)
      exact hDR_trans hlast ⟨[.prevF], ⟨hlast_in, hpf_last_in⟩, hpf_eq⟩
    · simp only [h0, ↓reduceIte]
      obtain ⟨k, hk_lt, hk_eq⟩ := G.rotV_trans (ce (nextI i)) (T.twin (ce i)) ((hce_v (nextI i)).trans (hce_h i).symm)
      change k < G.deg (T.vert (ce (nextI i))) at hk_lt
      have hk_pos : 0 < k := by
        by_contra h0'; have : k = 0 := by omega
        rw [this] at hk_eq; exact hce_ne_tw (nextI i) i hk_eq
      have hvert_it : ∀ t : ℕ, T.vert (T.rotV^[t] (ce (nextI i))) = C[nextI i] := by
        intro t; induction t with | zero => exact hce_v (nextI i) | succ t ih => rw [Function.iterate_succ_apply', T.vert_rotV, ih]
      have hwalk : ∀ t : ℕ, t < k → DualReach T S_in C_in (ce (nextI i)) (T.rotV^[t] (ce (nextI i))) := by
        intro t; induction t with
        | zero => intro _; exact ⟨[], ((hS_bd_iff (ce (nextI i))).mpr ⟨nextI i, by simp [h0]⟩).1, rfl⟩
        | succ t ih =>
          intro ht
          have hr_t := ih (by omega)
          have ht_in : T.rotV^[t] (ce (nextI i)) ∈ S_in := hDR_mem hr_t
          have hpf_in : T.prevF (T.rotV^[t] (ce (nextI i))) ∈ S_in := hS_nf _ (hS_nf _ ht_in)
          have hrot_in : T.rotV^[t + 1] (ce (nextI i)) ∈ S_in := by
            by_contra hnr
            have hnr' : T.twin (T.prevF (T.rotV^[t] (ce (nextI i)))) ∉ S_in := by
              change T.rotV (T.rotV^[t] (ce (nextI i))) ∉ S_in
              rwa [← Function.iterate_succ_apply' T.rotV t]
            obtain ⟨j, hj⟩ := (hS_bd_iff (T.prevF (T.rotV^[t] (ce (nextI i))))).mp ⟨hpf_in, hnr'⟩
            simp only [h0, ↓reduceIte] at hj
            have hrot_eq : T.rotV^[t + 1] (ce (nextI i)) = T.twin (ce j) := by
              rw [Function.iterate_succ_apply']
              change T.twin (T.prevF (T.rotV^[t] (ce (nextI i)))) = T.twin (ce j)
              rw [hj]
            have hjeq : nextI i = nextI j := Fin.ext ((List.Nodup.getElem_inj_iff hCnod).mp
              ((hvert_it (t + 1)).symm.trans (congrArg T.vert hrot_eq |>.trans (hce_h j))))
            have hij : i = j := by rw [← hnext_prev i, ← hnext_prev j, hjeq]
            subst hij
            have hcancel := cycle_orbit_inj T.rotV (ce (nextI i)) (G.deg (T.vert (ce (nextI i))))
              (G.rotV_pow_deg _) (G.rotV_inj_lt _) (by omega) hk_lt (hrot_eq.trans hk_eq.symm)
            omega
          have hrot_in' : T.twin (T.prevF (T.rotV^[t] (ce (nextI i)))) ∈ S_in := by
            change T.rotV (T.rotV^[t] (ce (nextI i))) ∈ S_in
            rwa [← Function.iterate_succ_apply' T.rotV t]
          exact hDR_trans hr_t (by rw [Function.iterate_succ_apply']; exact ⟨[.prevF, .twin], ⟨ht_in, Finset.mem_filter.mpr ⟨hpf_in, hrot_in'⟩, hrot_in'⟩, rfl⟩)
      have hlast := hwalk (k - 1) (by omega)
      have hpf_eq : T.prevF (T.rotV^[k - 1] (ce (nextI i))) = ce i := by
        have h1 : T.twin (T.prevF (T.rotV^[k - 1] (ce (nextI i)))) = T.twin (ce i) := by
          change T.rotV (T.rotV^[k - 1] (ce (nextI i))) = T.twin (ce i)
          rw [← Function.iterate_succ_apply' T.rotV (k - 1), show (k - 1).succ = k by omega]; exact hk_eq
        have := congrArg T.twin h1; rwa [T.twin_invol, T.twin_invol] at this
      have hlast_in : T.rotV^[k - 1] (ce (nextI i)) ∈ S_in := hDR_mem hlast
      have hpf_last_in : T.prevF (T.rotV^[k - 1] (ce (nextI i))) ∈ S_in := hS_nf _ (hS_nf _ hlast_in)
      exact hDR_symm (hDR_trans hlast ⟨[.prevF], ⟨hlast_in, hpf_last_in⟩, hpf_eq⟩)
  set db0 : D := if cL = 0 then T.twin (ce ⟨0, hm0⟩) else ce ⟨0, hm0⟩
  have hbd_reach_all : ∀ i : Fin m, DualReach T S_in C_in db0 (if cL = 0 then T.twin (ce i) else ce i) := by
    rintro ⟨n, hn⟩; induction n with
    | zero => exact ⟨[], ((hS_bd_iff _).mpr ⟨⟨0, hm0⟩, rfl⟩).1, rfl⟩
    | succ r ih =>
      have h1 := hbd_step_in ⟨r, by omega⟩
      have hnext : nextI ⟨r, by omega⟩ = ⟨r + 1, hn⟩ := Fin.ext (Nat.mod_eq_of_lt hn)
      rw [hnext] at h1; exact hDR_trans (ih (by omega)) h1
  -- Step 2: EVERY dart `d ∈ S_in` reaches `db0` inside `S_in` (follow any dual walk from `d` to `d_bd` in `DiskD` and stop at the FIRST exit from `S_in`!)
  have hS_dual : ∀ d₁ ∈ S_in, ∀ d₂ ∈ S_in, DualReach T S_in C_in d₁ d₂ := by
    have hall : ∀ d ∈ S_in, DualReach T S_in C_in d db0 := by
      intro d hd
      obtain ⟨w, hv, hw⟩ := hD_conn d (hS_sub hd) d_bd hd_bd_in
      have hfirst_exit : ∀ (x : D) (wl : List DartStep),
          x ∈ S_in → DualWalkValid T DiskD C_all x wl → walkDart T x wl ∉ S_in →
          DualReach T S_in C_in x db0 := by
        intro x wl; induction wl generalizing x with
        | nil => intro hx _ hnot; exact absurd hx hnot
        | cons st ss ih =>
          intro hx hvw hlast
          cases st with
          | nextF =>
            have hnf_in : T.nextF x ∈ S_in := hS_nf x hx
            exact hDR_trans ⟨[.nextF], ⟨hx, hnf_in⟩, rfl⟩ (ih _ hnf_in hvw.2 hlast)
          | prevF =>
            have hpf_in : T.prevF x ∈ S_in := hS_nf _ (hS_nf x hx)
            exact hDR_trans ⟨[.prevF], ⟨hx, hpf_in⟩, rfl⟩ (ih _ hpf_in hvw.2 hlast)
          | twin =>
            by_cases htw_in : T.twin x ∈ S_in
            · exact hDR_trans ⟨[.twin], ⟨Finset.mem_filter.mpr ⟨hx, htw_in⟩, htw_in⟩, rfl⟩
                (ih _ htw_in hvw.2 hlast)
            · obtain ⟨i, hi⟩ := (hS_bd_iff x).mp ⟨hx, htw_in⟩
              rw [hi]; exact hDR_symm (hbd_reach_all i)
      exact hfirst_exit d w hd hv (by rw [hw]; intro hm; exact (Finset.mem_filter.mp hm).2 hΦ_0)
    exact fun d₁ h1 d₂ h2 => hDR_trans (hall d₁ h1) (hDR_symm (hall d₂ h2))
  -- Step 3: `PrimalH1Zero T S_in` (extend any 1-cocycle on `S_in` by `α_C` across `S_out` to `DiskD`, apply `hH1`!):
  have hH1_in : PrimalH1Zero T S_in := by
    intro c hc_tw hc_face
    -- First show `∑ i : Fin m, c (b i) = 0` where `b i = if cL = 0 then T.twin (ce i) else ce i`:
    let b : Fin m → D := fun i => if cL = 0 then T.twin (ce i) else ce i
    have hsum_b : ∑ i : Fin m, c (b i) = 0 := by
      have htot : ∑ d ∈ S_in, c d = 0 := by
        have h3 : 3 * ∑ d ∈ S_in, c d = ∑ d ∈ S_in, (c d + c (T.nextF d) + c (T.prevF d)) := by
          have h1 : ∑ d ∈ S_in, c (T.nextF d) = ∑ d ∈ S_in, c d :=
            Finset.sum_bij (fun d _ => T.nextF d) hS_nf
              (fun a _ b _ h => by have := congrArg (fun x => T.nextF (T.nextF x)) h; rwa [T.nextF_cube, T.nextF_cube] at this)
              (fun d hd => ⟨T.prevF d, hS_nf _ (hS_nf d hd), T.nextF_prevF d⟩) (fun _ _ => rfl)
          have h2 : ∑ d ∈ S_in, c (T.prevF d) = ∑ d ∈ S_in, c d :=
            Finset.sum_bij (fun d _ => T.prevF d) (fun d hd => hS_nf _ (hS_nf d hd))
              (fun a _ b _ h => by have := congrArg T.nextF h; rwa [T.nextF_prevF, T.nextF_prevF] at this)
              (fun d hd => ⟨T.nextF d, hS_nf d hd, T.prevF_nextF d⟩) (fun _ _ => rfl)
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2]; ring
        rw [Finset.sum_congr rfl fun d hd => hc_face d hd, Finset.sum_const_zero] at h3; omega
      have hpart := Finset.sum_filter_add_sum_filter_not S_in (fun d => T.twin d ∈ S_in) c
      have hint0 : ∑ d ∈ C_in, c d = 0 := by
        have hneg : ∑ d ∈ C_in, c d = ∑ d ∈ C_in, (-c d) := by
          calc ∑ d ∈ C_in, c d = ∑ d ∈ C_in, c (T.twin d) :=
                Finset.sum_bij (fun d _ => T.twin d) hC_in_tw
                  (fun a _ b _ h => by have := congrArg T.twin h; rwa [T.twin_invol, T.twin_invol] at this)
                  (fun d hd => ⟨T.twin d, hC_in_tw d hd, T.twin_invol d⟩) (fun d _ => by rw [T.twin_invol])
            _ = ∑ d ∈ C_in, (-c d) := Finset.sum_congr rfl fun d hd =>
                hc_tw d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2
        rw [Finset.sum_neg_distrib] at hneg; omega
      have hB_img : S_in.filter (fun d => T.twin d ∉ S_in) = Finset.univ.image b := by
        ext d; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        exact (hS_bd_iff d).trans (exists_congr fun _ => eq_comm)
      have hb_inj : Function.Injective b := fun i j h => by
        dsimp only [b] at h; by_cases h0 : cL = 0
        · simp only [h0, ↓reduceIte] at h; exact hce_inj (by have := congrArg T.twin h; rwa [T.twin_invol, T.twin_invol] at this)
        · simp only [h0, ↓reduceIte] at h; exact hce_inj h
      have hB_eq : ∑ d ∈ S_in.filter (fun d => T.twin d ∉ S_in), c d = ∑ i : Fin m, c (b i) := by
        rw [hB_img, Finset.sum_image (fun i _ j _ h => hb_inj h)]
      change ∑ d ∈ C_in, c d + ∑ d ∈ S_in.filter (fun d => T.twin d ∉ S_in), c d = ∑ d ∈ S_in, c d at hpart
      omega
    -- Define `α_out : V → ℤ` integrating `c` along `C` (`α_out C[i] = ∑_{j < i} c_fwd j`), `0` off `C`:
    let cfwd : Fin m → ℤ := fun i => if cL = 0 then -c (b i) else c (b i)
    have hsum_cfwd : ∑ i : Fin m, cfwd i = 0 := by
      by_cases h0 : cL = 0
      · simp only [cfwd, h0, ↓reduceIte, Finset.sum_neg_distrib, hsum_b, neg_zero]
      · simp only [cfwd, h0, ↓reduceIte, hsum_b]
    let α_out : V → ℤ := fun v =>
      if h : ∃ i : Fin m, v = C[i] then
        ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => j.val < h.choose.val), cfwd j
      else 0
    have hα_C : ∀ i : Fin m, α_out C[i] =
        ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => j.val < i.val), cfwd j := fun i => by
      have hex : ∃ j : Fin m, C[i] = C[j] := ⟨i, rfl⟩
      dsimp only [α_out]; rw [dite_eq_left_of_eq_true (eq_true hex)]
      have hij : hex.choose = i := Fin.ext ((List.Nodup.getElem_inj_iff hCnod).mp hex.choose_spec.symm)
      rw [hij]
    have hα_step : ∀ i : Fin m, α_out C[nextI i] - α_out C[i] = cfwd i := fun i => by
      rw [hα_C (nextI i), hα_C i]
      by_cases hl : i.val + 1 < m
      · have hnv : (nextI i).val = i.val + 1 := Nat.mod_eq_of_lt hl
        have hins : (Finset.univ : Finset (Fin m)).filter (fun j => j.val < (nextI i).val) =
            insert i ((Finset.univ : Finset (Fin m)).filter (fun j => j.val < i.val)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hnv]
          constructor
          · intro h; by_cases heq : j.val = i.val; left; exact Fin.ext heq; right; omega
          · rintro (rfl | h) <;> omega
        rw [hins, Finset.sum_insert (by simp)]; ring
      · have hi_last : i.val = m - 1 := by have := i.isLt; omega
        have hnv : (nextI i).val = 0 := by dsimp only [nextI]; rw [show i.val + 1 = m by omega, Nat.mod_self]
        have he1 : (Finset.univ : Finset (Fin m)).filter (fun j => j.val < (nextI i).val) = ∅ := by
          ext j; simp [hnv]
        have he2 : insert i ((Finset.univ : Finset (Fin m)).filter (fun j => j.val < i.val)) = Finset.univ := by
          ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          by_cases heq : j.val = i.val; left; exact Fin.ext heq; right; have := j.isLt; omega
        have htot : cfwd i + ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => j.val < i.val), cfwd j = 0 := by
          rw [← Finset.sum_insert (by simp), he2, hsum_cfwd]
        rw [he1, Finset.sum_empty]; omega
    -- Extend `c` to `c_ext` on `DiskD`: `c d` on `S_in`, `α_out (head d) - α_out (vert d)` on `DiskD \ S_in`!
    let c_ext : D → ℤ := fun d => if d ∈ S_in then c d else α_out (T.head d) - α_out (T.vert d)
    have hcext_tw : ∀ d ∈ DiskD, T.twin d ∈ DiskD → c_ext (T.twin d) = -c_ext d := by
      intro d hd htw
      by_cases h1 : d ∈ S_in <;> by_cases h2 : T.twin d ∈ S_in
      · dsimp only [c_ext]; rw [if_pos h2, if_pos h1]; exact hc_tw d h1 h2
      · obtain ⟨i, rfl⟩ := (hS_bd_iff d).mp ⟨h1, h2⟩
        dsimp only [c_ext]; rw [if_neg h2, if_pos h1]
        by_cases h0 : cL = 0
        · simp only [h0, ↓reduceIte, T.twin_invol, hce_h i, hce_v i]
          rw [hα_step i]; simp only [cfwd, b, h0, ↓reduceIte]
        · simp only [h0, ↓reduceIte]
          have hhd : T.head (T.twin (ce i)) = C[i] := by unfold DartTri.head; rw [T.twin_invol]; exact hce_v i
          have hvt : T.vert (T.twin (ce i)) = C[nextI i] := hce_h i
          rw [hhd, hvt]; have := hα_step i; simp only [cfwd, b, h0, ↓reduceIte] at this; omega
      · have htw_bd : T.twin d ∈ S_in ∧ T.twin (T.twin d) ∉ S_in := ⟨h2, by rwa [T.twin_invol]⟩
        obtain ⟨i, hi⟩ := (hS_bd_iff (T.twin d)).mp htw_bd
        dsimp only [c_ext]; rw [if_pos h2, if_neg h1]
        have hd_eq : d = T.twin (if cL = 0 then T.twin (ce i) else ce i) := by rw [← hi, T.twin_invol]
        rw [hi, hd_eq]
        by_cases h0 : cL = 0
        · simp only [h0, ↓reduceIte, T.twin_invol, hce_h i, hce_v i]
          rw [hα_step i]; simp only [cfwd, b, h0, ↓reduceIte]; ring
        · simp only [h0, ↓reduceIte]
          have hhd : T.head (T.twin (ce i)) = C[i] := by unfold DartTri.head; rw [T.twin_invol]; exact hce_v i
          have hvt : T.vert (T.twin (ce i)) = C[nextI i] := hce_h i
          rw [hhd, hvt]; have := hα_step i; simp only [cfwd, b, h0, ↓reduceIte] at this; omega
      · dsimp only [c_ext]; rw [if_neg h2, if_neg h1]
        unfold DartTri.head; rw [T.twin_invol]; ring
    have hcext_face : ∀ d ∈ DiskD, c_ext d + c_ext (T.nextF d) + c_ext (T.prevF d) = 0 := by
      intro d hd
      by_cases h1 : d ∈ S_in
      · have hpf1 : T.prevF d ∈ S_in := hS_nf _ (hS_nf d h1)
        dsimp only [c_ext]; simp only [h1, hS_nf d h1, hpf1, ↓reduceIte]; exact hc_face d h1
      · have h2 : T.nextF d ∉ S_in := fun hm => h1 (by have := hS_nf _ (hS_nf _ hm); rwa [T.nextF_cube] at this)
        have h3 : T.prevF d ∉ S_in := fun hm => h1 (by have := hS_nf _ hm; rwa [T.nextF_prevF] at this)
        dsimp only [c_ext]; rw [if_neg h1, if_neg h2, if_neg h3]
        have hv1 : T.vert (T.nextF d) = T.head d := T.vert_nextF d
        have hv2 : T.vert (T.prevF d) = T.head (T.nextF d) := T.vert_nextF (T.nextF d)
        have hv3 : T.head (T.prevF d) = T.vert d := by unfold DartTri.head; rw [← T.vert_nextF, T.nextF_prevF]
        rw [hv1, hv2, hv3]; ring
    obtain ⟨β, hβ⟩ := hH1 c_ext hcext_tw hcext_face
    exact ⟨β, fun d hd => by have h := hβ d (hS_sub hd); dsimp only [c_ext] at h; rwa [if_pos hd] at h⟩
  -- Step 4: Vertex connectivity of `S_in` from `hS_dual`, then `euler_eq_one_of_primalH1Zero`!
  have hS_vert_conn : ∀ u ∈ S_in.image T.vert, ∀ v ∈ S_in.image T.vert, VertReach T S_in u v := by
    have hVR_trans : ∀ {a b c : V}, VertReach T S_in a b → VertReach T S_in b c → VertReach T S_in a c := by
      intro a b c h1 h2; induction h1 with
      | refl _ => exact h2
      | step_fwd hd ha hb _ ih => exact .step_fwd hd ha hb (ih h2)
      | step_bwd hd ha hb _ ih => exact .step_bwd hd ha hb (ih h2)
    have hVR_of_dual : ∀ {d₁ d₂ : D} {w : List DartStep},
        DualWalkValid T S_in C_in d₁ w → walkDart T d₁ w = d₂ → VertReach T S_in (T.vert d₁) (T.vert d₂) := by
      intro d₁ d₂ w hv hw; induction w generalizing d₁ with
      | nil => subst hw; exact .refl _
      | cons st ss ih => cases st with
        | nextF => exact hVR_trans (.step_fwd hv.1 rfl (T.vert_nextF d₁).symm (.refl _)) (ih hv.2 hw)
        | prevF => exact hVR_trans (.step_bwd (hS_nf _ (hS_nf d₁ hv.1))
            (by unfold DartTri.head; rw [← T.vert_nextF, T.nextF_cube]) rfl (.refl _)) (ih hv.2 hw)
        | twin => exact hVR_trans (.step_fwd (Finset.mem_filter.mp hv.1).1 rfl rfl (.refl _)) (ih hv.2 hw)
    intro u hu v hv
    rcases Finset.mem_image.mp hu with ⟨d1, hd1, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨d2, hd2, rfl⟩
    obtain ⟨w, hwv, hweq⟩ := hS_dual d1 hd1 d2 hd2
    exact hVR_of_dual hwv hweq
  have hEuler := euler_eq_one_of_primalH1Zero T S_in hS_nf
    ⟨db0, ((hS_bd_iff db0).mpr ⟨⟨0, hm0⟩, rfl⟩).1, ((hS_bd_iff db0).mpr ⟨⟨0, hm0⟩, rfl⟩).2⟩
    hS_dual hS_vert_conn hH1_in
  refine ⟨S_in, Φ, s, hs_pm, hS_sub, hS_ne,
    fun hm => (Finset.mem_filter.mp hm).2 hΦ_0, hS_nf, hΦ_nf, hΦ_tw, hΦ_0, hΦ_0_or_s, rfl, ?_,
    hB_in_card, hC_sub_V, hint_surr, hS_dual, hEuler⟩
  intro d hd hntw
  obtain ⟨i, hi⟩ := (hS_bd_iff d).mp ⟨hd, hntw⟩
  refine ⟨i, ?_⟩
  by_cases h0 : cL = 0
  · simp only [h0, ↓reduceIte] at hi; rw [hi]; right
    exact ⟨by unfold DartTri.head; rw [T.twin_invol]; exact hce_v i, hce_h i⟩
  · simp only [h0, ↓reduceIte] at hi; rw [hi]; left; exact ⟨hce_v i, hce_h i⟩

/-- Wrapper: given any simple cycle `C` (`3 ≤ C.length`, `C.Nodup`, consecutive `adj`) in a simple
`HomotopyDiskPlane G`, find an enclosing `DiskD` and apply `jordan_disk_in_disk`. -/
theorem jordan_disk_of_cycle (G : HomotopyDiskPlane D V)
    (hno_loop : ∀ d : D, G.T.vert d ≠ G.T.head d)
    (hno_par : ∀ d₁ d₂ : D, G.T.vert d₁ = G.T.vert d₂ → G.T.head d₁ = G.T.head d₂ → d₁ = d₂)
    (C : List V) (hC3 : 3 ≤ C.length) (hCnod : C.Nodup)
    (hCadj : ∀ i : Fin C.length,
      G.toPlaneTri.adj C[i] (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega)))) :
    ∃ (DiskD S_in : Finset D) (d_bd : D) (Φ : D → ℤ) (s : ℤ),
      (s = 1 ∨ s = -1) ∧
      (∀ d ∈ DiskD, G.T.nextF d ∈ DiskD) ∧
      S_in ⊆ DiskD ∧ S_in.Nonempty ∧
      d_bd ∈ DiskD ∧ G.T.twin d_bd ∉ DiskD ∧ d_bd ∉ S_in ∧
      (∀ d ∈ S_in, G.T.nextF d ∈ S_in) ∧
      (∀ d ∈ DiskD, Φ (G.T.nextF d) = Φ d) ∧
      (∀ d ∈ DiskD, G.T.twin d ∈ DiskD → Φ (G.T.twin d) = Φ d +
        (if ∃ i : Fin C.length, G.T.vert d = C[i] ∧ G.T.head d = C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) then 1
         else if ∃ i : Fin C.length, G.T.head d = C[i] ∧ G.T.vert d = C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) then -1
         else 0)) ∧
      (Φ d_bd = 0) ∧
      (∀ d ∈ DiskD, Φ d = 0 ∨ Φ d = s) ∧
      (S_in = DiskD.filter (fun d => Φ d ≠ 0)) ∧
      (∀ d ∈ S_in, G.T.twin d ∉ S_in →
        ∃ i : Fin C.length,
          (G.T.vert d = C[i] ∧ G.T.head d = C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega))) ∨
          (G.T.head d = C[i] ∧ G.T.vert d = C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega)))) ∧
      (S_in.filter (fun d => G.T.twin d ∉ S_in)).card = C.length ∧
      (C.toFinset ⊆ S_in.image G.T.vert) ∧
      (∀ u ∈ (S_in.image G.T.vert) \ C.toFinset, ∀ d : D, G.T.vert d = u → d ∈ S_in ∧ G.T.twin d ∈ S_in) ∧
      (∀ d₁ ∈ S_in, ∀ d₂ ∈ S_in, DualReach G.T S_in (S_in.filter (fun x => G.T.twin x ∈ S_in)) d₁ d₂) ∧
      (((S_in.image G.T.vert).card : ℤ) -
       ((S_in.image (fun d => s(d, G.T.twin d))).card : ℤ) +
       ((S_in.image (fun d => ({d, G.T.nextF d, G.T.prevF d} : Finset D))).card : ℤ) = 1) := by
  let ce : Fin C.length → D := fun i => (hCadj i).choose
  let F₀ : Finset D := Finset.univ.image ce
  obtain ⟨_, DiskD, _, d_bd, _, _, hD_nf, _, hF0_int, _, hH1, hD_conn,
    _, hd_bd_B, _, _, _, _, _, _, hcollar⟩ := G.large_disk_h1 F₀
  have hC_vert_int : ∀ i : Fin C.length, ∀ d : D, G.T.vert d = C[i] → d ∈ DiskD ∧ G.T.twin d ∈ DiskD :=
    fun i d hd => hF0_int (ce i) (Finset.mem_image_of_mem ce (Finset.mem_univ i)) d
      (Or.inl (hd.trans (hCadj i).choose_spec.1.symm))
  obtain ⟨S_in, Φ, s, hs_pm, hS_sub, hS_ne, hd_bd_ns, hS_nf, hΦ_nf, hΦ_tw, hΦ_0, hΦ_0_or_s,
    hS_eq, hS_bd, hB_card, hC_sub_V, hint_surr, hS_dual, hEuler⟩ :=
    jordan_disk_in_disk G hno_loop hno_par DiskD d_bd hD_nf hH1 hD_conn hd_bd_B
      (fun b hb => let ⟨w, hv, hw, _⟩ := hcollar b hb; ⟨w, hv, hw⟩)
      C hC3 hCnod hCadj hC_vert_int
  exact ⟨DiskD, S_in, d_bd, Φ, s, hs_pm, hD_nf, hS_sub, hS_ne,
    (Finset.mem_filter.mp hd_bd_B).1, (Finset.mem_filter.mp hd_bd_B).2, hd_bd_ns,
    hS_nf, hΦ_nf, hΦ_tw, hΦ_0, hΦ_0_or_s, hS_eq, hS_bd, hB_card, hC_sub_V, hint_surr, hS_dual, hEuler⟩


end JordanSeparation

end Conjectures.ArxivProblems.TriangularMinusOneAux
