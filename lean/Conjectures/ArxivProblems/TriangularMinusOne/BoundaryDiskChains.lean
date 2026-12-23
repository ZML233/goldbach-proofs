import Mathlib.Data.Finset.Sort
import Conjectures.ArxivProblems.TriangularMinusOne.BoundaryDiskBase
import Conjectures.ArxivProblems.TriangularMinusOne.StarPoly

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 2.1 of the Erdős–Oler conjecture proof (G. Wang, J. Yue, and X. Zeng, arXiv:2612.21789v1):
- 3-fold rotational symmetry of `stdTri ℓ` and corner occupation (`occupy_all_corners`).
- Rigid horizontal-frame alignment `toHoriz` / `fromHoriz` and unified star-shapedness
  for both `stdTri ℓ` and `stdRhom ℓ`.
- Ordered boundary chains (`botChain`), exact shoelace trapezoid area loss, star-shaped
  polygon verification (`StarPoly M Q`), and Lemma 2.4 (`counts`: `C_i ∈ {k, k+1}`, at most one `k`).
- Optional reflection across the `C_i = k` side into `stdRhom ℓ`, producing unified `ContainerData`
  with `k` links per side, `0 ≤ E_b ≤ E_0 < 2`, saturation, and every link of length `< √3`.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real Classical

/-! ### 3-fold rotational symmetry of `stdTri ℓ` and corner occupation -/

/-- Counterclockwise 120° rotation of `stdTri ℓ` around its centroid `(ℓ/2, ℓ/(2√3))`,
sending `stdV0 ℓ ↦ stdV1 ℓ ↦ stdV2 ℓ ↦ stdV0 ℓ`. -/
noncomputable def rot120Tri (ℓ : ℝ) (p : Pt) : Pt :=
  mkPt (-p 0 / 2 - Real.sqrt 3 / 2 * p 1 + ℓ) (Real.sqrt 3 / 2 * p 0 - p 1 / 2)

/-- Centroid of `stdTri ℓ`. -/
noncomputable def triCenter (ℓ : ℝ) : Pt := mkPt (ℓ / 2) (ℓ / (2 * Real.sqrt 3))

/-- Center of `stdRhom ℓ`. -/
noncomputable def rhomCenter (ℓ : ℝ) : Pt := mkPt (ℓ / 2) 0

lemma rot120Tri_stdV0 (ℓ : ℝ) : rot120Tri ℓ (stdV0 ℓ) = stdV1 ℓ := by
  apply pt_ext <;> simp [rot120Tri, stdV0, stdV1]

lemma rot120Tri_stdV1 (ℓ : ℝ) : rot120Tri ℓ (stdV1 ℓ) = stdV2 ℓ := by
  apply pt_ext <;> (simp [rot120Tri, stdV1, stdV2]; ring)

lemma rot120Tri_stdV2 (ℓ : ℝ) : rot120Tri ℓ (stdV2 ℓ) = stdV0 ℓ := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply pt_ext
  · simp only [rot120Tri, stdV2, stdV0, mkPt_zero, mkPt_one]; ring_nf; simp only [h3]; ring
  · simp only [rot120Tri, stdV2, stdV0, mkPt_zero, mkPt_one]; ring

lemma rot120Tri_cube (ℓ : ℝ) (p : Pt) : rot120Tri ℓ (rot120Tri ℓ (rot120Tri ℓ p)) = p := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_3 : (Real.sqrt 3) ^ 3 = 3 * Real.sqrt 3 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, h3]
  apply pt_ext <;> (simp only [rot120Tri, mkPt_zero, mkPt_one]; ring_nf; simp only [h3, h3_3]; ring)

lemma rot120Tri_center (ℓ : ℝ) : rot120Tri ℓ (triCenter ℓ) = triCenter ℓ := by
  have hsq3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply pt_ext
  · simp only [rot120Tri, triCenter, mkPt_zero, mkPt_one]; field_simp [hsq3]; ring
  · simp only [rot120Tri, triCenter, mkPt_zero, mkPt_one]; field_simp [hsq3]; ring_nf; simp only [h3]; ring

lemma rot120Tri_dist (ℓ : ℝ) (p q : Pt) : dist (rot120Tri ℓ p) (rot120Tri ℓ q) = dist p q := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : ∀ a b : Pt, dist a b = Real.sqrt (distSq a b) := fun a b => by
    rw [distSq_eq_dist_sq, Real.sqrt_sq dist_nonneg]
  rw [hsq, hsq]
  congr 1; unfold distSq rot120Tri; simp only [mkPt_zero, mkPt_one]
  ring_nf; simp only [h3]; ring

lemma rot120Tri_cross2 (ℓ : ℝ) (a b c : Pt) :
    cross2 (rot120Tri ℓ a) (rot120Tri ℓ b) (rot120Tri ℓ c) = cross2 a b c := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold cross2 rot120Tri; simp only [mkPt_zero, mkPt_one]
  ring_nf; simp [h3]; ring

lemma rot120Tri_mem_stdTri {ℓ : ℝ} {p : Pt} (hp : p ∈ stdTri ℓ) : rot120Tri ℓ p ∈ stdTri ℓ := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases hp with ⟨h1, h2, h3'⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [rot120Tri, mkPt_one]; linarith
  · simp only [rot120Tri, mkPt_zero, mkPt_one]
    have hcalc : Real.sqrt 3 * (-p 0 / 2 - Real.sqrt 3 / 2 * p 1 + ℓ) -
        (Real.sqrt 3 / 2 * p 0 - p 1 / 2) = Real.sqrt 3 * ℓ - (Real.sqrt 3 * p 0 + p 1) := by
      ring_nf; simp [h3]; ring
    linarith
  · simp only [rot120Tri, mkPt_zero, mkPt_one]
    have hcalc : Real.sqrt 3 * (-p 0 / 2 - Real.sqrt 3 / 2 * p 1 + ℓ) +
        (Real.sqrt 3 / 2 * p 0 - p 1 / 2) = Real.sqrt 3 * ℓ - 2 * p 1 := by
      ring_nf; simp [h3]; ring
    linarith

lemma rot120Tri_inj (ℓ : ℝ) : Function.Injective (rot120Tri ℓ) := fun a b h => by
  have := congrArg (fun x => rot120Tri ℓ (rot120Tri ℓ x)) h
  rwa [rot120Tri_cube, rot120Tri_cube] at this

/-- Inside the 60° cone `0 ≤ y ≤ √3 x`, if `‖A‖ ≤ ‖B‖` then `dist A B ≤ ‖B‖`. -/
lemma cone60_dist_le_norm {A B : Pt}
    (hA1 : 0 ≤ A 1) (hA2 : A 1 ≤ Real.sqrt 3 * A 0)
    (hB1 : 0 ≤ B 1) (hB2 : B 1 ≤ Real.sqrt 3 * B 0)
    (hle : normSq A ≤ normSq B) :
    distSq A B ≤ normSq B := by
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set uA := A 0 - A 1 / Real.sqrt 3; set vA := 2 * A 1 / Real.sqrt 3
  set uB := B 0 - B 1 / Real.sqrt 3; set vB := 2 * B 1 / Real.sqrt 3
  have huA : 0 ≤ uA := by dsimp only [uA]; rw [sub_nonneg, div_le_iff₀ hsq3]; linarith
  have hvA : 0 ≤ vA := by dsimp only [vA]; positivity
  have huB : 0 ≤ uB := by dsimp only [uB]; rw [sub_nonneg, div_le_iff₀ hsq3]; linarith
  have hvB : 0 ≤ vB := by dsimp only [vB]; positivity
  have hA0 : A 0 = uA + vA / 2 := by dsimp only [uA, vA]; ring
  have hA1' : A 1 = vA * (Real.sqrt 3 / 2) := by dsimp only [vA]; field_simp [ne_of_gt hsq3]
  have hB0 : B 0 = uB + vB / 2 := by dsimp only [uB, vB]; ring
  have hB1' : B 1 = vB * (Real.sqrt 3 / 2) := by dsimp only [vB]; field_simp [ne_of_gt hsq3]
  have hdot_nn : 0 ≤ A 0 * B 0 + A 1 * B 1 := by
    rw [hA0, hA1', hB0, hB1']; positivity
  have hcs : normSq A * normSq B ≤ 4 * (A 0 * B 0 + A 1 * B 1) ^ 2 := by
    unfold normSq; rw [hA0, hA1', hB0, hB1']
    have hdiff : 4 * ((uA + vA / 2) * (uB + vB / 2) + vA * (Real.sqrt 3 / 2) * (vB * (Real.sqrt 3 / 2))) ^ 2 -
        ((uA + vA / 2) ^ 2 + (vA * (Real.sqrt 3 / 2)) ^ 2) *
        ((uB + vB / 2) ^ 2 + (vB * (Real.sqrt 3 / 2)) ^ 2) =
        3 * (uA * uB + vA * vB) ^ 2 + 3 * uA * uB * vA * vB +
        3 * (uA ^ 2 * uB * vB + uA * vA * uB ^ 2 + vA ^ 2 * uB * vB + uA * vA * vB ^ 2) := by
      have h3_4 : Real.sqrt 3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h3]; norm_num
      ring_nf; simp only [h3, h3_4]; ring
    have hnn : 0 ≤ 3 * (uA * uB + vA * vB) ^ 2 + 3 * uA * uB * vA * vB +
        3 * (uA ^ 2 * uB * vB + uA * vA * uB ^ 2 + vA ^ 2 * uB * vB + uA * vA * vB ^ 2) := by positivity
    linarith
  have hA_nn : 0 ≤ normSq A := by unfold normSq; positivity
  have h2dot : normSq A ≤ 2 * (A 0 * B 0 + A 1 * B 1) := by
    have hsq : (normSq A) ^ 2 ≤ (2 * (A 0 * B 0 + A 1 * B 1)) ^ 2 := by nlinarith only [hle, hA_nn, hcs]
    nlinarith only [hsq, hA_nn, hdot_nn]
  unfold distSq normSq at h2dot ⊢; linarith

/-- Move the nearest point to vacant corner `stdV0 ℓ`, preserving card, unit separation,
containment in `stdTri ℓ`, and any already-occupied corners `stdV1 ℓ` / `stdV2 ℓ`. -/
lemma occupy_corner0 {ℓ : ℝ} (hℓ : 1 ≤ ℓ) {P : Finset Pt}
    (hsep : Set.Pairwise (P : Set Pt) (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri ℓ)
    (hsat : ∀ q ∈ stdTri ℓ, ∃ p ∈ P, dist q p < 1) :
    ∃ P' : Finset Pt,
      P'.card = P.card ∧
      Set.Pairwise (P' : Set Pt) (fun x y => 1 ≤ dist x y) ∧
      (P' : Set Pt) ⊆ stdTri ℓ ∧
      stdV0 ℓ ∈ P' ∧
      (stdV1 ℓ ∈ P → stdV1 ℓ ∈ P') ∧
      (stdV2 ℓ ∈ P → stdV2 ℓ ∈ P') := by
  by_cases h0 : stdV0 ℓ ∈ P
  · exact ⟨P, rfl, hsep, hsub, h0, id, id⟩
  · have hV0_in : stdV0 ℓ ∈ stdTri ℓ := ⟨by simp [stdV0], by simp [stdV0], by simp [stdV0]; positivity⟩
    obtain ⟨p₀, hp₀P, hp₀d⟩ := hsat (stdV0 ℓ) hV0_in
    have hne : P.Nonempty := ⟨p₀, hp₀P⟩
    obtain ⟨A, hAP, hAmin⟩ := P.exists_min_image normSq hne
    have hAnorm_lt : normSq A < 1 := by
      have h1 : normSq A ≤ normSq p₀ := hAmin p₀ hp₀P
      have h2 : distSq (stdV0 ℓ) p₀ < 1 := by
        rw [distSq_eq_dist_sq]; nlinarith only [hp₀d, dist_nonneg (x := stdV0 ℓ) (y := p₀)]
      unfold distSq stdV0 at h2; unfold normSq at h1 ⊢
      simp only [mkPt_zero, mkPt_one, zero_sub, neg_sq] at h2; linarith
    have hA_ne1 : A ≠ stdV1 ℓ := by
      intro h; subst h; unfold normSq stdV1 at hAnorm_lt; simp only [mkPt_zero, mkPt_one] at hAnorm_lt; nlinarith
    have hA_ne2 : A ≠ stdV2 ℓ := by
      intro h; subst h; unfold normSq stdV2 at hAnorm_lt; simp only [mkPt_zero, mkPt_one] at hAnorm_lt
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith [h3]
    set P' := insert (stdV0 ℓ) (P.erase A)
    have h0_not : stdV0 ℓ ∉ P.erase A := fun h => h0 (Finset.mem_of_mem_erase h)
    refine ⟨P', ?_, ?_, ?_, Finset.mem_insert_self _ _, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem h0_not, Finset.card_erase_add_one hAP]
    · intro x hx y hy hxy
      simp only [P', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase] at hx hy
      have hdist_V0 : ∀ B ∈ P, B ≠ A → 1 ≤ dist (stdV0 ℓ) B := by
        intro B hBP hBA
        rw [distSq_ge_one_iff]
        have hAB : 1 ≤ distSq A B := distSq_ge_one_iff.mp (hsep hAP hBP hBA.symm)
        have hle := cone60_dist_le_norm (hsub hAP).1 (hsub hAP).2.1 (hsub hBP).1 (hsub hBP).2.1 (hAmin B hBP)
        have hnormB : distSq (stdV0 ℓ) B = normSq B := by
          unfold distSq normSq stdV0; simp only [mkPt_zero, mkPt_one, zero_sub, neg_sq]
        linarith
      rcases hx with rfl | ⟨hxA, hxP⟩
      · rcases hy with rfl | ⟨hyA, hyP⟩
        · exact absurd rfl hxy
        · exact hdist_V0 y hyP hyA
      · rcases hy with rfl | ⟨hyA, hyP⟩
        · rw [dist_comm]; exact hdist_V0 x hxP hxA
        · exact hsep hxP hyP hxy
    · intro x hx
      simp only [P', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase] at hx
      rcases hx with rfl | ⟨_, hxP⟩
      · exact hV0_in
      · exact hsub hxP
    · intro h1; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hA_ne1.symm, h1⟩)
    · intro h2; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hA_ne2.symm, h2⟩)

/-- Any putative counterexample (`k ≥ 3, ℓ < k, P.card = Tnum k - 1, P ⊆ stdTri ℓ`) can be
adjusted to occupy ALL THREE corners `stdV0 ℓ, stdV1 ℓ, stdV2 ℓ`. -/
theorem occupy_all_corners {k : ℕ} (hk : 3 ≤ k) {ℓ : ℝ} (hℓ_lt : ℓ < k) {P : Finset Pt}
    (hcard : P.card = Tnum k - 1)
    (hsep : Set.Pairwise (P : Set Pt) (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri ℓ) :
    ∃ P' : Finset Pt,
      P'.card = Tnum k - 1 ∧
      Set.Pairwise (P' : Set Pt) (fun x y => 1 ≤ dist x y) ∧
      (P' : Set Pt) ⊆ stdTri ℓ ∧
      stdV0 ℓ ∈ P' ∧ stdV1 ℓ ∈ P' ∧ stdV2 ℓ ∈ P' := by
  have hrot_step : ∀ (Q : Finset Pt),
      Q.card = Tnum k - 1 →
      Set.Pairwise (Q : Set Pt) (fun x y => 1 ≤ dist x y) →
      (Q : Set Pt) ⊆ stdTri ℓ →
      ∃ Q' : Finset Pt,
        Q'.card = Tnum k - 1 ∧
        Set.Pairwise (Q' : Set Pt) (fun x y => 1 ≤ dist x y) ∧
        (Q' : Set Pt) ⊆ stdTri ℓ ∧
        stdV0 ℓ ∈ Q' ∧
        (stdV1 ℓ ∈ Q → stdV1 ℓ ∈ Q') ∧
        (stdV2 ℓ ∈ Q → stdV2 ℓ ∈ Q') := by
    intro Q hQc hQs hQsub
    have hb := counterexample_basic hk hℓ_lt hQc hQs hQsub
    obtain ⟨Q', h1, h2, h3, h4, h5, h6⟩ := occupy_corner0 (by linarith [hb.2.2.2.2.2.2.1]) hQs hQsub hb.2.2.2.2.2.2.2
    exact ⟨Q', h1.trans hQc, h2, h3, h4, h5, h6⟩
  have hrot_img : ∀ (Q : Finset Pt),
      Q.card = Tnum k - 1 →
      Set.Pairwise (Q : Set Pt) (fun x y => 1 ≤ dist x y) →
      (Q : Set Pt) ⊆ stdTri ℓ →
      (Q.image (rot120Tri ℓ)).card = Tnum k - 1 ∧
      Set.Pairwise ((Q.image (rot120Tri ℓ) : Finset Pt) : Set Pt) (fun x y => 1 ≤ dist x y) ∧
      ((Q.image (rot120Tri ℓ) : Finset Pt) : Set Pt) ⊆ stdTri ℓ := by
    intro Q hQc hQs hQsub
    refine ⟨by rw [Finset.card_image_of_injective _ (rot120Tri_inj ℓ), hQc], ?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
      rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
      rw [rot120Tri_dist]; exact hQs ha hb (fun h => hxy (congrArg _ h))
    · intro x hx
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
      rcases hx with ⟨a, ha, rfl⟩; exact rot120Tri_mem_stdTri (hQsub ha)
  -- Step 1: occupy `stdV0 ℓ`.
  obtain ⟨P1, h1c, h1s, h1sub, h1v0, _, _⟩ := hrot_step P hcard hsep hsub
  -- Step 2: rotate `P1` twice (`stdV1 ↦ stdV0`), occupy `stdV0`, rotate once back!
  have ⟨h1rc, h1rs, h1rsub⟩ := hrot_img P1 h1c h1s h1sub
  have ⟨h1r2c, h1r2s, h1r2sub⟩ := hrot_img _ h1rc h1rs h1rsub
  obtain ⟨P2r, h2rc, h2rs, h2rsub, h2rv0, _, h2rv2⟩ := hrot_step _ h1r2c h1r2s h1r2sub
  have h2rv2_in : stdV2 ℓ ∈ P2r := h2rv2 (by
    rw [← rot120Tri_stdV1, ← rot120Tri_stdV0]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ h1v0))
  set P2 := P2r.image (rot120Tri ℓ)
  have ⟨h2c, h2s, h2sub⟩ := hrot_img P2r h2rc h2rs h2rsub
  have h2v0 : stdV0 ℓ ∈ P2 := by rw [← rot120Tri_stdV2]; exact Finset.mem_image_of_mem _ h2rv2_in
  have h2v1 : stdV1 ℓ ∈ P2 := by rw [← rot120Tri_stdV0]; exact Finset.mem_image_of_mem _ h2rv0
  -- Step 3: rotate `P2` once (`stdV2 ↦ stdV0`), occupy `stdV0`, rotate twice back!
  have ⟨h2rc', h2rs', h2rsub'⟩ := hrot_img P2 h2c h2s h2sub
  obtain ⟨P3r, h3rc, h3rs, h3rsub, h3rv0, h3rv1, h3rv2⟩ := hrot_step _ h2rc' h2rs' h2rsub'
  have h3rv1_in : stdV1 ℓ ∈ P3r := h3rv1 (by rw [← rot120Tri_stdV0]; exact Finset.mem_image_of_mem _ h2v0)
  have h3rv2_in : stdV2 ℓ ∈ P3r := h3rv2 (by rw [← rot120Tri_stdV1]; exact Finset.mem_image_of_mem _ h2v1)
  have ⟨h3ac, h3as, h3asub⟩ := hrot_img P3r h3rc h3rs h3rsub
  have ⟨h3bc, h3bs, h3bsub⟩ := hrot_img _ h3ac h3as h3asub
  refine ⟨(P3r.image (rot120Tri ℓ)).image (rot120Tri ℓ), h3bc, h3bs, h3bsub, ?_, ?_, ?_⟩
  · rw [← rot120Tri_stdV2, ← rot120Tri_stdV1]; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ h3rv1_in)
  · rw [← rot120Tri_stdV0, ← rot120Tri_stdV2]; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ h3rv2_in)
  · rw [← rot120Tri_stdV1, ← rot120Tri_stdV0]; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ h3rv0)

/-! ### Rigid horizontal side frames and unified link star-shapedness -/

/-- Orientation-preserving rigid isometry mapping oriented segment `U → V` (of length `ℓ > 0`)
onto `(0, 0) → (ℓ, 0)`, with the left half-plane of `U → V` mapped to `y ≥ 0`. -/
noncomputable def toHoriz (U V : Pt) (ℓ : ℝ) (p : Pt) : Pt :=
  let ex := (V 0 - U 0) / ℓ
  let ey := (V 1 - U 1) / ℓ
  mkPt ((p 0 - U 0) * ex + (p 1 - U 1) * ey)
       (-(p 0 - U 0) * ey + (p 1 - U 1) * ex)

/-- Inverse rigid isometry of `toHoriz U V ℓ`. -/
noncomputable def fromHoriz (U V : Pt) (ℓ : ℝ) (q : Pt) : Pt :=
  let ex := (V 0 - U 0) / ℓ
  let ey := (V 1 - U 1) / ℓ
  mkPt (U 0 + q 0 * ex - q 1 * ey)
       (U 1 + q 0 * ey + q 1 * ex)

lemma toHoriz_fromHoriz {U V : Pt} {ℓ : ℝ} (hℓ : 0 < ℓ) (hd : distSq U V = ℓ ^ 2) (q : Pt) :
    toHoriz U V ℓ (fromHoriz U V ℓ q) = q := by
  have hℓne : ℓ ≠ 0 := ne_of_gt hℓ
  have hsq : ((V 0 - U 0) / ℓ) ^ 2 + ((V 1 - U 1) / ℓ) ^ 2 = 1 := by
    unfold distSq at hd; field_simp [hℓne]; linarith
  apply pt_ext
  · simp only [toHoriz, fromHoriz, mkPt_zero, mkPt_one]; linear_combination q 0 * hsq
  · simp only [toHoriz, fromHoriz, mkPt_zero, mkPt_one]; linear_combination q 1 * hsq

lemma fromHoriz_toHoriz {U V : Pt} {ℓ : ℝ} (hℓ : 0 < ℓ) (hd : distSq U V = ℓ ^ 2) (p : Pt) :
    fromHoriz U V ℓ (toHoriz U V ℓ p) = p := by
  have hℓne : ℓ ≠ 0 := ne_of_gt hℓ
  have hsq : ((V 0 - U 0) / ℓ) ^ 2 + ((V 1 - U 1) / ℓ) ^ 2 = 1 := by
    unfold distSq at hd; field_simp [hℓne]; linarith
  apply pt_ext
  · simp only [toHoriz, fromHoriz, mkPt_zero, mkPt_one]; linear_combination (p 0 - U 0) * hsq
  · simp only [toHoriz, fromHoriz, mkPt_zero, mkPt_one]; linear_combination (p 1 - U 1) * hsq

lemma toHoriz_U (U V : Pt) (ℓ : ℝ) : toHoriz U V ℓ U = mkPt 0 0 := by
  apply pt_ext <;> simp [toHoriz]

lemma toHoriz_V {U V : Pt} {ℓ : ℝ} (hℓ : 0 < ℓ) (hd : distSq U V = ℓ ^ 2) :
    toHoriz U V ℓ V = mkPt ℓ 0 := by
  have hℓne : ℓ ≠ 0 := ne_of_gt hℓ
  unfold distSq at hd
  apply pt_ext <;> (simp only [toHoriz, mkPt_zero, mkPt_one]; field_simp [hℓne]; linarith)

lemma toHoriz_dist {U V : Pt} {ℓ : ℝ} (hℓ : 0 < ℓ) (hd : distSq U V = ℓ ^ 2) (p q : Pt) :
    dist (toHoriz U V ℓ p) (toHoriz U V ℓ q) = dist p q := by
  have hℓne : ℓ ≠ 0 := ne_of_gt hℓ
  have hsq : ((V 0 - U 0) / ℓ) ^ 2 + ((V 1 - U 1) / ℓ) ^ 2 = 1 := by
    unfold distSq at hd; field_simp [hℓne]; linarith
  have hdsq : ∀ a b : Pt, dist a b = Real.sqrt (distSq a b) := fun a b => by
    rw [distSq_eq_dist_sq, Real.sqrt_sq dist_nonneg]
  rw [hdsq, hdsq]
  congr 1; unfold distSq toHoriz; simp only [mkPt_zero, mkPt_one]
  linear_combination ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) * hsq

lemma toHoriz_cross2 {U V : Pt} {ℓ : ℝ} (hℓ : 0 < ℓ) (hd : distSq U V = ℓ ^ 2) (a b c : Pt) :
    cross2 (toHoriz U V ℓ a) (toHoriz U V ℓ b) (toHoriz U V ℓ c) = cross2 a b c := by
  have hℓne : ℓ ≠ 0 := ne_of_gt hℓ
  have hsq : ((V 0 - U 0) / ℓ) ^ 2 + ((V 1 - U 1) / ℓ) ^ 2 = 1 := by
    unfold distSq at hd; field_simp [hℓne]; linarith
  unfold cross2 toHoriz; simp only [mkPt_zero, mkPt_one]
  linear_combination ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) * hsq

lemma toHoriz_y_eq {U V : Pt} {ℓ : ℝ} (hℓ : 0 < ℓ) (p : Pt) :
    (toHoriz U V ℓ p) 1 = cross2 U V p / ℓ := by
  unfold toHoriz cross2; simp only [mkPt_one]; field_simp [ne_of_gt hℓ]; ring

/-- Unified star-shapedness of a horizontal link `A → B` from any center `(Mx, My)` satisfying
either the triangle center (`Mx = ℓ/2, My ≥ ℓ/(2√3), ℓ ≥ 2`) OR the rhombus center
(`ℓ/4 ≤ Mx ≤ 3ℓ/4, My ≥ ℓ√3/4, ℓ > 11/4`). -/
lemma botLink_cross2_pos_rhom {ℓ Mx My : ℝ} (hℓ : 11 / 4 < ℓ)
    (hMx_lo : ℓ / 4 ≤ Mx) (hMx_hi : Mx ≤ 3 * ℓ / 4) (hMy : ℓ * Real.sqrt 3 / 4 ≤ My)
    {A B : Pt} (hdist : 1 ≤ dist A B)
    (hAx0 : 0 ≤ A 0) (hABx : A 0 ≤ B 0) (hBxℓ : B 0 ≤ ℓ)
    (hu0 : 0 ≤ A 1) (hu : A 1 < 1 / 2) (hv0 : 0 ≤ B 1) (hv : B 1 < 1 / 2) :
    0 < cross2 (mkPt Mx My) A B := by
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_gt := sqrt3_gt
  have ⟨_, hg_rt, hg_s3, _, _⟩ := botLink_bounds hdist hu0 hu hv0 hv hABx
  set u := A 1; set v := B 1; set g := B 0 - A 0; set z := |u - v|
  -- Core inequality: for `0 ≤ t < 1/2`, `0 ≤ w < 1/2 - t`:
  -- `(3ℓ/4) t < (ℓ√3/4 - w) √(1 - t²)`.
  have hcore : ∀ w t : ℝ, 0 ≤ t → t < 1 / 2 → 0 ≤ w → w < 1 / 2 - t →
      (3 * ℓ / 4) * t < (ℓ * Real.sqrt 3 / 4 - w) * Real.sqrt (1 - t ^ 2) := by
    intro w t ht0 ht12 hw0 hwt
    have h1mt : 0 < 1 - t ^ 2 := by nlinarith
    have hrt_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1mt
    have hrt_le1 : Real.sqrt (1 - t ^ 2) ≤ 1 := by
      conv_rhs => rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
    have hsum_lt2 : Real.sqrt (1 - t ^ 2) + Real.sqrt 3 * t < 2 := by
      have : Real.sqrt 3 * t < 1 := by nlinarith [sqrt3_lt]
      linarith
    have hsum_pos : 0 < Real.sqrt (1 - t ^ 2) + Real.sqrt 3 * t := by positivity
    have hprod_eq : (Real.sqrt (1 - t ^ 2) - Real.sqrt 3 * t) *
        (Real.sqrt (1 - t ^ 2) + Real.sqrt 3 * t) = 2 * (1 / 2 - t) * (1 + 2 * t) := by
      have hsq1 : (Real.sqrt (1 - t ^ 2)) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (le_of_lt h1mt)
      nlinarith only [hsq1, h3]
    have hdiff_ge : 1 / 2 - t ≤ Real.sqrt (1 - t ^ 2) - Real.sqrt 3 * t := by
      nlinarith only [hprod_eq, hsum_lt2, hsum_pos, ht0, ht12]
    have hℓc : 1 < ℓ * Real.sqrt 3 / 4 := by nlinarith only [hℓ, h3_gt]
    have hstep1 : (1 / 2 - t) * Real.sqrt (1 - t ^ 2) <
        (ℓ * Real.sqrt 3 / 4) * (Real.sqrt (1 - t ^ 2) - Real.sqrt 3 * t) := by
      have h1 : (1 / 2 - t) * Real.sqrt (1 - t ^ 2) ≤ 1 / 2 - t := by nlinarith only [hrt_le1, ht12]
      have h2 : 1 / 2 - t < (ℓ * Real.sqrt 3 / 4) * (1 / 2 - t) := by nlinarith only [hℓc, ht12]
      have h3' : (ℓ * Real.sqrt 3 / 4) * (1 / 2 - t) ≤
          (ℓ * Real.sqrt 3 / 4) * (Real.sqrt (1 - t ^ 2) - Real.sqrt 3 * t) := by
        nlinarith only [hℓc, hdiff_ge]
      linarith
    have hstep2 : (ℓ * Real.sqrt 3 / 4 - (1 / 2 - t)) * Real.sqrt (1 - t ^ 2) <
        (ℓ * Real.sqrt 3 / 4 - w) * Real.sqrt (1 - t ^ 2) := by nlinarith only [hwt, hrt_pos]
    have h3eq : (ℓ * Real.sqrt 3 / 4) * (Real.sqrt 3 * t) = (3 * ℓ / 4) * t := by
      linear_combination (ℓ * t / 4) * h3
    linarith
  have hexp : cross2 (mkPt Mx My) A B = My * g + (A 0 - Mx) * v - (B 0 - Mx) * u := by
    unfold cross2; simp only [mkPt_zero, mkPt_one]; dsimp only [g, u, v]; ring
  rw [hexp]
  have hg0 : 0 ≤ g := by linarith [hsq3]
  have hMy_gt : 1 / 2 < ℓ * Real.sqrt 3 / 4 := by nlinarith only [hℓ, h3_gt]
  rcases le_total u v with huv | hvu
  · have h1 : My * g + (A 0 - Mx) * v - (B 0 - Mx) * u = (My - u) * g + (A 0 - Mx) * (v - u) := by
      dsimp only [g]; ring
    rw [h1]
    have hz_eq : z = v - u := by dsimp only [z]; rw [abs_of_nonpos (by linarith)]; ring
    have hrt : Real.sqrt (1 - (v - u) ^ 2) ≤ g := by rwa [hz_eq] at hg_rt
    have hc := hcore u (v - u) (by linarith) (by linarith) hu0 (by linarith)
    have hMy_u : 0 < ℓ * Real.sqrt 3 / 4 - u := by linarith
    have hterm1 : (ℓ * Real.sqrt 3 / 4 - u) * Real.sqrt (1 - (v - u) ^ 2) ≤ (My - u) * g := by
      nlinarith only [hMy, hrt, hMy_u, hg0]
    have hterm2 : -(3 * ℓ / 4) * (v - u) ≤ (A 0 - Mx) * (v - u) := by nlinarith only [hAx0, hMx_hi, huv]
    linarith
  · have h1 : My * g + (A 0 - Mx) * v - (B 0 - Mx) * u = (My - v) * g + (Mx - B 0) * (u - v) := by
      dsimp only [g]; ring
    rw [h1]
    have hz_eq : z = u - v := by dsimp only [z]; rw [abs_of_nonneg (by linarith)]
    have hrt : Real.sqrt (1 - (u - v) ^ 2) ≤ g := by rwa [hz_eq] at hg_rt
    have hc := hcore v (u - v) (by linarith) (by linarith) hv0 (by linarith)
    have hMy_v : 0 < ℓ * Real.sqrt 3 / 4 - v := by linarith
    have hterm1 : (ℓ * Real.sqrt 3 / 4 - v) * Real.sqrt (1 - (u - v) ^ 2) ≤ (My - v) * g := by
      nlinarith only [hMy, hrt, hMy_v, hg0]
    have hterm2 : -(3 * ℓ / 4) * (u - v) ≤ (Mx - B 0) * (u - v) := by nlinarith only [hBxℓ, hMx_lo, hvu]
    linarith

/-! ### Exact shoelace telescoping identity for a horizontal boundary chain -/

/-- Exact shoelace area-loss identity for any chain `L` starting at `(0, 0)` and ending at `(ℓ, 0)`:
`cross2 M (0,0) (ℓ,0) - ∑_{i=0}^{m-2} cross2 M L[i] L[i+1] = ∑_{i=0}^{m-2} (L[i+1] 0 - L[i] 0) * (L[i] 1 + L[i+1] 1)`. -/
lemma horizontal_chain_area_loss (M : Pt) (ℓ : ℝ) (L : List Pt) (hlen : 2 ≤ L.length)
    (h0 : L[0]'(by omega) = mkPt 0 0) (hlast : L[L.length - 1]'(by omega) = mkPt ℓ 0) :
    cross2 M (mkPt 0 0) (mkPt ℓ 0) -
      ∑ i : Fin (L.length - 1), cross2 M (L[i.val]'(by omega)) (L[i.val + 1]'(by omega)) =
    ∑ i : Fin (L.length - 1),
      ((L[i.val + 1]'(by omega)) 0 - (L[i.val]'(by omega)) 0) *
      ((L[i.val]'(by omega)) 1 + (L[i.val + 1]'(by omega)) 1) := by
  -- Helper telescoping sum on `Fin (L.length - 1)`:
  have htel : ∀ f : Pt → ℝ,
      ∑ i : Fin (L.length - 1), (f (L[i.val + 1]'(by omega)) - f (L[i.val]'(by omega))) =
      f (L[L.length - 1]'(by omega)) - f (L[0]'(by omega)) := by
    intro f
    have hr := Finset.sum_range_sub (fun j => if hj : j < L.length then f (L[j]'hj) else 0) (L.length - 1)
    rw [← Fin.sum_univ_eq_sum_range] at hr
    have hlhs : ∑ i : Fin (L.length - 1), (f (L[i.val + 1]'(by omega)) - f (L[i.val]'(by omega))) =
        ∑ i : Fin (L.length - 1),
          ((if hj : i.val + 1 < L.length then f (L[i.val + 1]'hj) else 0) -
           (if hj : i.val < L.length then f (L[i.val]'hj) else 0)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : i.val + 1 < L.length := by omega
      have h2 : i.val < L.length := by omega
      simp only [h1, h2, ↓reduceDIte]
    rw [hlhs, hr]
    have h1 : L.length - 1 < L.length := by omega
    have h2 : 0 < L.length := by omega
    simp only [h1, h2, ↓reduceDIte]
  have h1 := htel (fun p => p 0)
  have h2 := htel (fun p => p 1)
  have h3 := htel (fun p => p 0 * p 1)
  rw [h0, hlast] at h1 h2 h3
  simp only [mkPt_zero, mkPt_one, sub_zero, mul_zero] at h1 h2 h3
  have hterm : ∀ i : Fin (L.length - 1),
      cross2 M (L[i.val]'(by omega)) (L[i.val + 1]'(by omega)) +
      ((L[i.val + 1]'(by omega)) 0 - (L[i.val]'(by omega)) 0) *
      ((L[i.val]'(by omega)) 1 + (L[i.val + 1]'(by omega)) 1) =
      M 1 * ((L[i.val + 1]'(by omega)) 0 - (L[i.val]'(by omega)) 0) -
      M 0 * ((L[i.val + 1]'(by omega)) 1 - (L[i.val]'(by omega)) 1) +
      ((L[i.val + 1]'(by omega)) 0 * (L[i.val + 1]'(by omega)) 1 -
       (L[i.val]'(by omega)) 0 * (L[i.val]'(by omega)) 1) := by
    intro i; unfold cross2; ring
  have hsum : (∑ i : Fin (L.length - 1), cross2 M (L[i.val]'(by omega)) (L[i.val + 1]'(by omega))) +
      (∑ i : Fin (L.length - 1),
        ((L[i.val + 1]'(by omega)) 0 - (L[i.val]'(by omega)) 0) *
        ((L[i.val]'(by omega)) 1 + (L[i.val + 1]'(by omega)) 1)) =
      M 1 * ℓ := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hterm i,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        h1, h2, h3]
    ring
  have hcr0 : cross2 M (mkPt 0 0) (mkPt ℓ 0) = M 1 * ℓ := by
    unfold cross2; simp only [mkPt_zero, mkPt_one]; ring
  linarith

/-! ### Ordered bottom chain and its link sums -/

/-- Total antisymmetric lexicographic order on `Pt` (`x`, then `y`). -/
def ptLexLe (a b : Pt) : Prop := a 0 < b 0 ∨ (a 0 = b 0 ∧ a 1 ≤ b 1)

instance : IsTrans Pt ptLexLe where
  trans a b c h1 h2 := by
    rcases h1 with h1 | ⟨h1x, h1y⟩ <;> rcases h2 with h2 | ⟨h2x, h2y⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨h1x.trans h2x, le_trans h1y h2y⟩

instance : Std.Antisymm ptLexLe where
  antisymm a b h1 h2 := by
    apply pt_ext
    · rcases h1 with h1 | ⟨h1x, _⟩ <;> rcases h2 with h2 | ⟨h2x, _⟩ <;> linarith
    · rcases h1 with h1 | ⟨h1x, h1y⟩ <;> rcases h2 with h2 | ⟨h2x, h2y⟩ <;> linarith

instance : Std.Total ptLexLe where
  total a b := by
    rcases lt_trichotomy (a 0) (b 0) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total (a 1) (b 1) with hy | hy
      · exact Or.inl (Or.inr ⟨h, hy⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hy⟩)
    · exact Or.inr (Or.inl h)

/-- Sorted list of points in `S` with `p 1 < 1/2`, ordered lexicographically (hence by `x`). -/
noncomputable def botChain (S : Finset Pt) : List Pt :=
  (S.filter (fun p => p 1 < 1 / 2)).sort ptLexLe

lemma botChain_mem_iff (S : Finset Pt) (p : Pt) :
    p ∈ botChain S ↔ p ∈ S ∧ p 1 < 1 / 2 := by
  unfold botChain
  rw [Finset.mem_sort, Finset.mem_filter]

lemma botChain_length (S : Finset Pt) :
    (botChain S).length = (S.filter (fun p => p 1 < 1 / 2)).card := by
  unfold botChain; exact Finset.length_sort ptLexLe

lemma botChain_nodup (S : Finset Pt) : (botChain S).Nodup := by
  unfold botChain; exact Finset.sort_nodup _ ptLexLe

lemma botChain_pairwise_le (S : Finset Pt) :
    (botChain S).Pairwise (fun a b => a 0 ≤ b 0) := by
  unfold botChain
  refine (Finset.pairwise_sort (S.filter (fun p => p 1 < 1 / 2)) ptLexLe).imp ?_
  intro a b hab
  rcases hab with hlt | ⟨heq, _⟩ <;> linarith

lemma botChain_pairwise_lt {S : Finset Pt}
    (hsep : Set.Pairwise (S : Set Pt) (fun x y => 1 ≤ dist x y))
    (hy0 : ∀ p ∈ S, 0 ≤ p 1) :
    (botChain S).Pairwise (fun a b => a 0 < b 0) := by
  have hle := botChain_pairwise_le S
  have hnd := botChain_nodup S
  rw [List.pairwise_iff_getElem] at hle ⊢
  intro i j hi hj hij
  have ha := (botChain_mem_iff S _).mp (List.getElem_mem hi)
  have hb := (botChain_mem_iff S _).mp (List.getElem_mem hj)
  have hne : (botChain S)[i] ≠ (botChain S)[j] := by
    intro heq
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hfin : (⟨i, hi⟩ : Fin (botChain S).length) = ⟨j, hj⟩ := hinj heq
    exact absurd (congrArg Fin.val hfin) (ne_of_lt hij)
  have hbd := botLink_bounds (hsep ha.1 hb.1 hne) (hy0 _ ha.1) ha.2 (hy0 _ hb.1) hb.2 (hle i j hi hj hij)
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith [hbd.2.2.1]

lemma botChain_length_ge_two {ℓ : ℝ} (hℓ : 0 < ℓ) {S : Finset Pt}
    (hV0 : mkPt 0 0 ∈ S) (hV1 : mkPt ℓ 0 ∈ S) : 2 ≤ (botChain S).length := by
  rw [botChain_length]
  have h1 : mkPt 0 0 ∈ S.filter (fun p => p 1 < 1 / 2) := Finset.mem_filter.mpr ⟨hV0, by simp⟩
  have h2 : mkPt ℓ 0 ∈ S.filter (fun p => p 1 < 1 / 2) := Finset.mem_filter.mpr ⟨hV1, by simp⟩
  have hne : mkPt 0 0 ≠ mkPt ℓ 0 := fun h => by
    have := congrArg (fun p : Pt => p 0) h; simp only [mkPt_zero] at this; linarith
  exact Finset.one_lt_card.mpr ⟨_, h1, _, h2, hne⟩

/-- For a unit-separated set `S` in `y ≥ 0` with `x ∈ [0, ℓ]` and `(0,0), (ℓ,0) ∈ S` (`ℓ > 0`)
such that `x = 0 → y = 0` and `x = ℓ → y = 0`: `botChain S` has length `≥ 2`, starts at `(0,0)`,
ends at `(ℓ,0)`, and satisfies the exact height & link-excess estimates of Lemma 2.4 (`counts`). -/
lemma botChain_properties {ℓ : ℝ} (hℓ : 0 < ℓ) {S : Finset Pt}
    (hsep : Set.Pairwise (S : Set Pt) (fun x y => 1 ≤ dist x y))
    (hy0 : ∀ p ∈ S, 0 ≤ p 1)
    (hx0 : ∀ p ∈ S, p 1 < 1 / 2 → 0 ≤ p 0 ∧ (p 0 = 0 → p = mkPt 0 0))
    (hxℓ : ∀ p ∈ S, p 1 < 1 / 2 → p 0 ≤ ℓ ∧ (p 0 = ℓ → p = mkPt ℓ 0))
    (hV0 : mkPt 0 0 ∈ S) (hV1 : mkPt ℓ 0 ∈ S) :
    2 ≤ (botChain S).length ∧
    (botChain S)[0]'(by have := botChain_length_ge_two hℓ hV0 hV1; omega) = mkPt 0 0 ∧
    (botChain S)[(botChain S).length - 1]'(by have := botChain_length_ge_two hℓ hV0 hV1; omega) = mkPt ℓ 0 ∧
    (∑ i : Fin ((botChain S).length - 1), (((botChain S)[i.val + 1]'(by omega)) 0 - ((botChain S)[i.val]'(by omega)) 0) = ℓ) ∧
    (∑ i : Fin ((botChain S).length - 1), (((botChain S)[i.val]'(by omega)) 1 + ((botChain S)[i.val + 1]'(by omega)) 1) =
      2 * ∑ i : Fin (botChain S).length, ((botChain S)[i] 1)) ∧
    ((Real.sqrt 3 - 1) * (∑ i : Fin (botChain S).length, ((botChain S)[i] 1)) ≤
      ∑ i : Fin ((botChain S).length - 1),
        ((((botChain S)[i.val + 1]'(by omega)) 0 - ((botChain S)[i.val]'(by omega)) 0) *
          (((botChain S)[i.val]'(by omega)) 1 + ((botChain S)[i.val + 1]'(by omega)) 1) / Real.sqrt 3 -
         (dist ((botChain S)[i.val]'(by omega)) ((botChain S)[i.val + 1]'(by omega)) -
          (((botChain S)[i.val + 1]'(by omega)) 0 - ((botChain S)[i.val]'(by omega)) 0)) / 2)) ∧
    (∑ i : Fin ((botChain S).length - 1),
        (dist ((botChain S)[i.val]'(by omega)) ((botChain S)[i.val + 1]'(by omega)) -
         (((botChain S)[i.val + 1]'(by omega)) 0 - ((botChain S)[i.val]'(by omega)) 0)) ≤
      2 * (2 - Real.sqrt 3) * (∑ i : Fin (botChain S).length, ((botChain S)[i] 1))) := by
  set L := botChain S with hLdef
  have hlen : 2 ≤ L.length := botChain_length_ge_two hℓ hV0 hV1
  have hpw := List.pairwise_iff_getElem.mp (botChain_pairwise_lt hsep hy0)
  rw [← hLdef] at hpw
  have hfirst : L[0]'(by omega) = mkPt 0 0 := by
    have hmem : mkPt 0 0 ∈ L := (botChain_mem_iff S _).mpr ⟨hV0, by simp⟩
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
    by_cases hj0 : j = 0
    · subst hj0; exact hjeq
    · have hlt := hpw 0 j (by omega) hj (by omega)
      rw [hjeq] at hlt; simp only [mkPt_zero] at hlt
      have h0in : L[0]'(by omega) ∈ botChain S := by rw [← hLdef]; exact List.getElem_mem _
      have h0mem := (botChain_mem_iff S _).mp h0in
      have hge := (hx0 _ h0mem.1 h0mem.2).1
      linarith
  have hlast : L[L.length - 1]'(by omega) = mkPt ℓ 0 := by
    have hmem : mkPt ℓ 0 ∈ L := (botChain_mem_iff S _).mpr ⟨hV1, by simp⟩
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
    by_cases hjl : j = L.length - 1
    · subst hjl; exact hjeq
    · have hlt := hpw j (L.length - 1) hj (by omega) (by omega)
      rw [hjeq] at hlt; simp only [mkPt_zero] at hlt
      have hlin : L[L.length - 1]'(by omega) ∈ botChain S := by rw [← hLdef]; exact List.getElem_mem _
      have hlmem := (botChain_mem_iff S _).mp hlin
      have hle := (hxℓ _ hlmem.1 hlmem.2).1
      linarith
  have hsum_g : ∑ i : Fin (L.length - 1), ((L[i.val + 1]'(by omega)) 0 - (L[i.val]'(by omega)) 0) = ℓ := by
    have hr := Finset.sum_range_sub (fun j => if hj : j < L.length then (L[j]'hj) 0 else 0) (L.length - 1)
    rw [← Fin.sum_univ_eq_sum_range] at hr
    have hlhs : ∑ i : Fin (L.length - 1), ((L[i.val + 1]'(by omega)) 0 - (L[i.val]'(by omega)) 0) =
        ∑ i : Fin (L.length - 1),
          ((if hj : i.val + 1 < L.length then (L[i.val + 1]'hj) 0 else 0) -
           (if hj : i.val < L.length then (L[i.val]'hj) 0 else 0)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : i.val + 1 < L.length := by omega
      have h2 : i.val < L.length := by omega
      simp only [h1, h2, ↓reduceDIte]
    rw [hlhs, hr]
    have h1 : L.length - 1 < L.length := by omega
    have h2 : 0 < L.length := by omega
    simp only [h1, h2, ↓reduceDIte, hlast, hfirst, mkPt_zero, sub_zero]
  have hsum_h : ∑ i : Fin (L.length - 1), ((L[i.val]'(by omega)) 1 + (L[i.val + 1]'(by omega)) 1) =
      2 * ∑ i : Fin L.length, (L[i] 1) := by
    rw [Finset.sum_add_distrib]
    have hfirst_y : (L[0]'(by omega)) 1 = 0 := by rw [hfirst]; simp
    have hlast_y : (L[L.length - 1]'(by omega)) 1 = 0 := by rw [hlast]; simp
    have hs1 : ∑ i : Fin (L.length - 1), (L[i.val]'(by omega)) 1 = ∑ i : Fin L.length, (L[i] 1) := by
      have hsplit : ∑ i : Fin L.length, (L[i] 1) =
          (∑ i : Fin (L.length - 1), (L[i.val]'(by omega)) 1) + (L[L.length - 1]'(by omega)) 1 := by
        have hm : L.length = (L.length - 1) + 1 := by omega
        have h1 := Fin.sum_univ_castSucc (n := L.length - 1) (f := fun j : Fin ((L.length - 1) + 1) => (L[j.val]'(by omega)) 1)
        have heq : ∑ i : Fin L.length, (L[i] 1) =
            ∑ j : Fin ((L.length - 1) + 1), (L[j.val]'(by omega)) 1 := by
          refine Fintype.sum_equiv (finCongr hm) _ _ fun i => rfl
        rw [heq, h1]; rfl
      linarith
    have hs2 : ∑ i : Fin (L.length - 1), (L[i.val + 1]'(by omega)) 1 = ∑ i : Fin L.length, (L[i] 1) := by
      have hsplit : ∑ i : Fin L.length, (L[i] 1) =
          (L[0]'(by omega)) 1 + ∑ i : Fin (L.length - 1), (L[i.val + 1]'(by omega)) 1 := by
        have hm : L.length = (L.length - 1) + 1 := by omega
        have h1 := Fin.sum_univ_succ (n := L.length - 1) (f := fun j : Fin ((L.length - 1) + 1) => (L[j.val]'(by omega)) 1)
        have heq : ∑ i : Fin L.length, (L[i] 1) =
            ∑ j : Fin ((L.length - 1) + 1), (L[j.val]'(by omega)) 1 := by
          refine Fintype.sum_equiv (finCongr hm) _ _ fun i => rfl
        rw [heq, h1]; rfl
      linarith
    linarith
  have hlink_i : ∀ i : Fin (L.length - 1),
      let A := L[i.val]'(by omega)
      let B := L[i.val + 1]'(by omega)
      (Real.sqrt 3 - 1) * ((A 1 + B 1) / 2) ≤
        (B 0 - A 0) * (A 1 + B 1) / Real.sqrt 3 - (dist A B - (B 0 - A 0)) / 2 ∧
      dist A B - (B 0 - A 0) ≤ (2 - Real.sqrt 3) * (A 1 + B 1) := by
    intro i; dsimp only
    set A := L[i.val]'(by omega); set B := L[i.val + 1]'(by omega)
    have hAin : A ∈ botChain S := by rw [← hLdef]; exact List.getElem_mem _
    have hBin : B ∈ botChain S := by rw [← hLdef]; exact List.getElem_mem _
    have hA := (botChain_mem_iff S A).mp hAin
    have hB := (botChain_mem_iff S B).mp hBin
    have hlt := hpw i.val (i.val + 1) (by omega) (by omega) (by omega)
    have hne : A ≠ B := fun h => by change A 0 < B 0 at hlt; rw [h] at hlt; linarith
    have hbd := botLink_bounds (hsep hA.1 hB.1 hne) (hy0 A hA.1) hA.2 (hy0 B hB.1) hB.2 (le_of_lt hlt)
    have h2s3 : 0 ≤ 2 - Real.sqrt 3 := by
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 3]
    have habs : |A 1 - B 1| ≤ A 1 + B 1 := abs_le.mpr ⟨by linarith [hy0 A hA.1, hy0 B hB.1], by linarith [hy0 A hA.1, hy0 B hB.1]⟩
    exact ⟨hbd.2.2.2.2, le_trans hbd.2.2.2.1 (mul_le_mul_of_nonneg_left habs h2s3)⟩
  have hF_bound : (Real.sqrt 3 - 1) * (∑ i : Fin L.length, (L[i] 1)) ≤
      ∑ i : Fin (L.length - 1),
        (((L[i.val + 1]'(by omega)) 0 - (L[i.val]'(by omega)) 0) *
          ((L[i.val]'(by omega)) 1 + (L[i.val + 1]'(by omega)) 1) / Real.sqrt 3 -
         (dist (L[i.val]'(by omega)) (L[i.val + 1]'(by omega)) -
          ((L[i.val + 1]'(by omega)) 0 - (L[i.val]'(by omega)) 0)) / 2) := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hlink_i i).1
    have hlhs : ∑ i : Fin (L.length - 1), (Real.sqrt 3 - 1) * (((L[i.val]'(by omega)) 1 + (L[i.val + 1]'(by omega)) 1) / 2) =
        (Real.sqrt 3 - 1) * (∑ i : Fin L.length, (L[i] 1)) := by
      have : ∀ i : Fin (L.length - 1),
          (Real.sqrt 3 - 1) * (((L[i.val]'(by omega)) 1 + (L[i.val + 1]'(by omega)) 1) / 2) =
          ((Real.sqrt 3 - 1) / 2) * ((L[i.val]'(by omega)) 1 + (L[i.val + 1]'(by omega)) 1) := fun _ => by ring
      rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum, hsum_h]; ring
    linarith
  have hdg_bound : ∑ i : Fin (L.length - 1),
      (dist (L[i.val]'(by omega)) (L[i.val + 1]'(by omega)) -
       ((L[i.val + 1]'(by omega)) 0 - (L[i.val]'(by omega)) 0)) ≤
      2 * (2 - Real.sqrt 3) * (∑ i : Fin L.length, (L[i] 1)) := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hlink_i i).2
    rw [← Finset.mul_sum, hsum_h] at h1; linarith
  exact ⟨hlen, hfirst, hlast, hsum_g, hsum_h, hF_bound, hdg_bound⟩

/-! ### General `StarPoly M Q` verification from sector-monotone boundary chains -/

set_option maxHeartbeats 800000 in
/-- Purely algebraic ray/cone separation for ANY cyclic polygon `Q` partitioned into `s ≥ 3`
strictly-convex (`< 180°`) sectors around `M` whose rays are strictly CCW-monotone in each sector:
directly yields `StarPoly M Q`! -/
lemma starPoly_of_sector_order {M : Pt} {Q : List Pt}
    (hlen : 3 ≤ Q.length) (hnodup : Q.Nodup)
    (hccw : ∀ i : Fin Q.length, 0 < cross2 M Q[i] Q[nextFin i])
    (secOf : Fin Q.length → ℕ) (S_cnt : ℕ) (hS3 : 3 ≤ S_cnt)
    (hsec_lt : ∀ i, secOf i < S_cnt)
    (C : Fin S_cnt → Pt)
    -- Every sector `r` spans a strictly `< 180°` cone from `C r` to `C (r+1)`, covering `ℝ²`,
    -- and pairwise disjointly partitioning `ℝ² \ {M}`:
    (_hC_ccw : ∀ r : Fin S_cnt, 0 < cross2 M (C r) (C ⟨(r.val + 1) % S_cnt, Nat.mod_lt _ (by omega)⟩))
    (hC_cover : ∀ p : Pt, ∃ r : Fin S_cnt,
      0 ≤ cross2 M (C r) p ∧ 0 ≤ cross2 M p (C ⟨(r.val + 1) % S_cnt, Nat.mod_lt _ (by omega)⟩))
    (hC_disj : ∀ r₁ r₂ : Fin S_cnt, r₁ ≠ r₂ → ∀ p : Pt, p ≠ M →
      0 ≤ cross2 M (C r₁) p → 0 ≤ cross2 M p (C ⟨(r₁.val + 1) % S_cnt, Nat.mod_lt _ (by omega)⟩) →
      0 ≤ cross2 M (C r₂) p → 0 ≤ cross2 M p (C ⟨(r₂.val + 1) % S_cnt, Nat.mod_lt _ (by omega)⟩) →
      (r₂.val = (r₁.val + 1) % S_cnt ∧ cross2 M (C r₂) p = 0) ∨
      (r₁.val = (r₂.val + 1) % S_cnt ∧ cross2 M (C r₁) p = 0))
    -- Each edge `i → nextFin i` stays in sector `secOf i`, with `Q[i]` in the half-open sector
    -- `[C r, C (r+1))`, and `Q[i], Q[nextFin i]` in `[C r, C (r+1)]`:
    (hQ_in_sec : ∀ i : Fin Q.length,
      let r : Fin S_cnt := ⟨secOf i, hsec_lt i⟩
      let r1 : Fin S_cnt := ⟨(r.val + 1) % S_cnt, Nat.mod_lt _ (by omega)⟩
      0 ≤ cross2 M (C r) Q[i] ∧ 0 < cross2 M Q[i] (C r1) ∧
      0 < cross2 M (C r) Q[nextFin i] ∧ 0 ≤ cross2 M Q[nextFin i] (C r1))
    -- Within each sector, indices are strictly CCW-monotone (`i < j` ⇒ `cross2 M Q[i] Q[j] > 0`):
    (hmono : ∀ i j : Fin Q.length, secOf i = secOf j → i.val < j.val → 0 < cross2 M Q[i] Q[j])
    -- Sector index is monotone on edges: either `secOf (nextFin i) = secOf i` with `i.val + 1 = (nextFin i).val`,
    -- OR `Q[nextFin i] = C (secOf i + 1)`!
    (hedge_sec : ∀ i : Fin Q.length,
      (secOf (nextFin i) = secOf i ∧ i.val + 1 = (nextFin i).val) ∨
      (Q[nextFin i] = C ⟨(secOf i + 1) % S_cnt, Nat.mod_lt _ (by omega)⟩ ∧
        ∀ j : Fin Q.length, secOf j = secOf i → j.val ≤ i.val))
    (hC_start : ∀ r : Fin S_cnt, ∃ i : Fin Q.length, secOf i = r.val ∧ Q[i] = C r) :
    StarPoly M Q := by
  -- Helper: any point `x` in cone `[M, A, B]` with `cross2 M A B > 0` inherits sector inequalities!
  have hcone_mono : ∀ {A B X Y p : Pt},
      0 < cross2 M A B → 0 ≤ cross2 M X A → 0 ≤ cross2 M X B →
      0 ≤ cross2 M A Y → 0 ≤ cross2 M B Y →
      0 ≤ cross2 M A p → 0 ≤ cross2 M p B →
      0 ≤ cross2 M X p ∧ 0 ≤ cross2 M p Y := by
    intro A B X Y p hAB hXA hXB hAY hBY hAp hpB
    have hcr := cross2_barycentric (a := M) (b := A) (c := B) (p := p) (ne_of_gt hAB)
    set β := cross2 B M p / cross2 M A B
    set γ := cross2 M A p / cross2 M A B
    have hβ : 0 ≤ β := div_nonneg (by unfold cross2 at hpB ⊢; linarith) (le_of_lt hAB)
    have hγ : 0 ≤ γ := div_nonneg hAp (le_of_lt hAB)
    have hX : cross2 M X p = β * cross2 M X A + γ * cross2 M X B := by
      have hp_eq := hcr.2; rw [hp_eq]
      unfold cross2
      change (X 0 - M 0) * (((cross2 A B p / cross2 M A B) * M 1 +
          (cross2 B M p / cross2 M A B) * A 1 + (cross2 M A p / cross2 M A B) * B 1) - M 1) -
        (X 1 - M 1) * (((cross2 A B p / cross2 M A B) * M 0 +
          (cross2 B M p / cross2 M A B) * A 0 + (cross2 M A p / cross2 M A B) * B 0) - M 0) = _
      have hs := hcr.1
      dsimp only [β, γ]
      linear_combination ((X 0 - M 0) * M 1 - (X 1 - M 1) * M 0) * hs
    have hY : cross2 M p Y = β * cross2 M A Y + γ * cross2 M B Y := by
      have hp_eq := hcr.2; rw [hp_eq]
      unfold cross2
      change (((cross2 A B p / cross2 M A B) * M 0 +
          (cross2 B M p / cross2 M A B) * A 0 + (cross2 M A p / cross2 M A B) * B 0) - M 0) * (Y 1 - M 1) -
        (((cross2 A B p / cross2 M A B) * M 1 +
          (cross2 B M p / cross2 M A B) * A 1 + (cross2 M A p / cross2 M A B) * B 1) - M 1) * (Y 0 - M 0) = _
      have hs := hcr.1
      dsimp only [β, γ]
      linear_combination -((Y 0 - M 0) * M 1 - (Y 1 - M 1) * M 0) * hs
    exact ⟨by nlinarith, by nlinarith⟩
  -- Helper: strict version for `p ∈ faceInt {M, A, B}` (so `β > 0, γ > 0`):
  have hcone_strict : ∀ {A B X Y p : Pt},
      0 < cross2 M A B → 0 ≤ cross2 M X A → 0 < cross2 M X B →
      0 < cross2 M A Y → 0 ≤ cross2 M B Y →
      0 < cross2 M A p → 0 < cross2 M p B →
      0 < cross2 M X p ∧ 0 < cross2 M p Y := by
    intro A B X Y p hAB hXA hXB hAY hBY hAp hpB
    have hcr := cross2_barycentric (a := M) (b := A) (c := B) (p := p) (ne_of_gt hAB)
    set β := cross2 B M p / cross2 M A B
    set γ := cross2 M A p / cross2 M A B
    have hβ : 0 < β := div_pos (by unfold cross2 at hpB ⊢; linarith) hAB
    have hγ : 0 < γ := div_pos hAp hAB
    have hX : cross2 M X p = β * cross2 M X A + γ * cross2 M X B := by
      have hp_eq := hcr.2; rw [hp_eq]
      unfold cross2
      change (X 0 - M 0) * (((cross2 A B p / cross2 M A B) * M 1 +
          (cross2 B M p / cross2 M A B) * A 1 + (cross2 M A p / cross2 M A B) * B 1) - M 1) -
        (X 1 - M 1) * (((cross2 A B p / cross2 M A B) * M 0 +
          (cross2 B M p / cross2 M A B) * A 0 + (cross2 M A p / cross2 M A B) * B 0) - M 0) = _
      have hs := hcr.1; dsimp only [β, γ]
      linear_combination ((X 0 - M 0) * M 1 - (X 1 - M 1) * M 0) * hs
    have hY : cross2 M p Y = β * cross2 M A Y + γ * cross2 M B Y := by
      have hp_eq := hcr.2; rw [hp_eq]
      unfold cross2
      change (((cross2 A B p / cross2 M A B) * M 0 +
          (cross2 B M p / cross2 M A B) * A 0 + (cross2 M A p / cross2 M A B) * B 0) - M 0) * (Y 1 - M 1) -
        (((cross2 A B p / cross2 M A B) * M 1 +
          (cross2 B M p / cross2 M A B) * A 1 + (cross2 M A p / cross2 M A B) * B 1) - M 1) * (Y 0 - M 0) = _
      have hs := hcr.1; dsimp only [β, γ]
      linear_combination -((Y 0 - M 0) * M 1 - (Y 1 - M 1) * M 0) * hs
    exact ⟨by nlinarith, by nlinarith⟩
  -- For any `p ∈ openSeg M A`, `cross2 M X p = t * cross2 M X A` (`t > 0`) and `p ≠ M` (if `A ≠ M`):
  have hseg_cr : ∀ {A p : Pt}, p ∈ openSeg M A → ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      (∀ X : Pt, cross2 M X p = t * cross2 M X A) ∧ (∀ Y : Pt, cross2 M p Y = t * cross2 M A Y) ∧
      (A ≠ M → p ≠ M) := by
    rintro A p ⟨t, ht0, ht1, rfl⟩
    refine ⟨t, ht0, ht1, fun X => ?_, fun Y => ?_, fun hAM hEq => ?_⟩
    · unfold cross2
      change (X 0 - M 0) * (((1 - t) * M 1 + t * A 1) - M 1) -
        (X 1 - M 1) * (((1 - t) * M 0 + t * A 0) - M 0) = _; ring
    · unfold cross2
      change (((1 - t) * M 0 + t * A 0) - M 0) * (Y 1 - M 1) -
        (((1 - t) * M 1 + t * A 1) - M 1) * (Y 0 - M 0) = _; ring
    · apply hAM; apply pt_ext
      · have h0 := congrArg (fun q : Pt => q 0) hEq; change (1 - t) * M 0 + t * A 0 = M 0 at h0; nlinarith only [h0, ht0]
      · have h1 := congrArg (fun q : Pt => q 1) hEq; change (1 - t) * M 1 + t * A 1 = M 1 at h1; nlinarith only [h1, ht0]
  have hQ_ne_M : ∀ i : Fin Q.length, Q[i] ≠ M := fun i h => by
    have := hccw i; rw [h] at this; unfold cross2 at this; linarith
  have hfint_ne_M : ∀ (j : Fin Q.length) (p : Pt), p ∈ faceInt ({M, Q[j], Q[nextFin j]} : Finset Pt) → p ≠ M := by
    intro j p hp heq
    rw [heq] at hp
    have h := (mem_faceInt_iff_cross2 (hccw j)).mp hp
    have h0 : cross2 M Q[j] M = 0 := by unfold cross2; ring
    linarith [h.2.2]
  -- Within a sector `r`, `Q[j]` and `Q[nextFin j]` cannot straddle any `Q[i]`!
  have hno_straddle : ∀ i j : Fin Q.length, secOf i = secOf j →
      ¬ (0 < cross2 M Q[j] Q[i] ∧ 0 < cross2 M Q[i] Q[nextFin j]) := by
    intro i j hsec ⟨h1, h2⟩
    have hji : j.val < i.val := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hlt
      · have hfi : i = j := Fin.ext heq; rw [hfi] at h1; unfold cross2 at h1; linarith
      · have := hmono i j hsec hlt; unfold cross2 at h1 this; linarith
    rcases hedge_sec j with ⟨hsec', hval'⟩ | ⟨_, hmax⟩
    · have hlt2 : (nextFin j).val < i.val := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hlt
        · have hfi : i = nextFin j := Fin.ext heq; rw [hfi] at h2; unfold cross2 at h2; linarith
        · omega
      have := hmono (nextFin j) i (hsec'.trans hsec.symm) hlt2
      unfold cross2 at h2 this; linarith
    · have := hmax i hsec; omega
  refine ⟨hlen, hnodup, hccw, ?_, ?_, ?_, ?_⟩
  · -- `disj_ray`:
    intro i j hij
    rw [Set.disjoint_left]; intro p hi hj
    obtain ⟨ti, hti0, _, hXi, hYi, hneM⟩ := hseg_cr hi
    obtain ⟨tj, htj0, _, hXj, hYj, _⟩ := hseg_cr hj
    have hpM : p ≠ M := hneM (hQ_ne_M i)
    by_cases hsec : secOf i = secOf j
    · have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have hc := hmono i j hsec hlt
        have h0 : cross2 M Q[i] p = 0 := by rw [hXi]; unfold cross2; ring
        rw [hXj] at h0; nlinarith only [htj0, hc, h0]
      · have hc := hmono j i hsec.symm hgt
        have h0 : cross2 M Q[j] p = 0 := by rw [hXj]; unfold cross2; ring
        rw [hXi] at h0; nlinarith only [hti0, hc, h0]
    · set ri : Fin S_cnt := ⟨secOf i, hsec_lt i⟩
      set rj : Fin S_cnt := ⟨secOf j, hsec_lt j⟩
      have hrij : ri ≠ rj := fun h => hsec (congrArg Fin.val h)
      have hQi := hQ_in_sec i; have hQj := hQ_in_sec j
      rcases hC_disj ri rj hrij p hpM
          (by rw [hXi]; exact mul_nonneg (le_of_lt hti0) hQi.1)
          (by rw [hYi]; exact mul_nonneg (le_of_lt hti0) (le_of_lt hQi.2.1))
          (by rw [hXj]; exact mul_nonneg (le_of_lt htj0) hQj.1)
          (by rw [hYj]; exact mul_nonneg (le_of_lt htj0) (le_of_lt hQj.2.1)) with ⟨hr, h0⟩ | ⟨hr, h0⟩
      · have hri1 : rj = ⟨(ri.val + 1) % S_cnt, Nat.mod_lt _ (by omega)⟩ := Fin.ext hr
        rw [hri1] at h0
        have : cross2 M p (C ⟨(ri.val + 1) % S_cnt, Nat.mod_lt _ (by omega)⟩) = 0 := by
          unfold cross2 at h0 ⊢; linarith
        rw [hYi] at this; nlinarith only [hti0, hQi.2.1, this]
      · have hrj1 : ri = ⟨(rj.val + 1) % S_cnt, Nat.mod_lt _ (by omega)⟩ := Fin.ext hr
        rw [hrj1] at h0
        have : cross2 M p (C ⟨(rj.val + 1) % S_cnt, Nat.mod_lt _ (by omega)⟩) = 0 := by
          unfold cross2 at h0 ⊢; linarith
        rw [hYj] at this; nlinarith only [htj0, hQj.2.1, this]
  · -- `disj_ray_tri`:
    intro i j
    rw [Set.disjoint_left]; intro p hi hj
    obtain ⟨ti, hti0, _, hXi, hYi, hneM⟩ := hseg_cr hi
    have hpM : p ≠ M := hneM (hQ_ne_M i)
    have hf := (mem_faceInt_iff_cross2 (hccw j)).mp hj
    have hp_j1 : 0 < cross2 M Q[j] p := hf.2.2
    have hp_j2 : 0 < cross2 M p Q[nextFin j] := by unfold cross2 at hf ⊢; linarith [hf.2.1]
    set ri : Fin S_cnt := ⟨secOf i, hsec_lt i⟩
    set rj : Fin S_cnt := ⟨secOf j, hsec_lt j⟩
    have hQi := hQ_in_sec i; have hQj := hQ_in_sec j
    have hp_sec_j := hcone_strict (hccw j) hQj.1 hQj.2.2.1 hQj.2.1 hQj.2.2.2 hp_j1 hp_j2
    by_cases hsec : secOf i = secOf j
    · rw [hXi] at hp_j1; rw [hYi] at hp_j2
      exact hno_straddle i j hsec ⟨by nlinarith only [hti0, hp_j1], by nlinarith only [hti0, hp_j2]⟩
    · have hrij : ri ≠ rj := fun h => hsec (congrArg Fin.val h)
      rcases hC_disj ri rj hrij p hpM
          (by rw [hXi]; exact mul_nonneg (le_of_lt hti0) hQi.1)
          (by rw [hYi]; exact mul_nonneg (le_of_lt hti0) (le_of_lt hQi.2.1))
          (le_of_lt hp_sec_j.1) (le_of_lt hp_sec_j.2) with ⟨hr, h0⟩ | ⟨hr, h0⟩
      · have := hp_sec_j.1; linarith
      · have hrj1 : ri = ⟨(rj.val + 1) % S_cnt, Nat.mod_lt _ (by omega)⟩ := Fin.ext hr
        rw [hrj1] at h0
        have := hp_sec_j.2; unfold cross2 at h0 this; linarith
  · -- `disj_tri`:
    intro i j hij
    rw [Set.disjoint_left]; intro p hi hj
    have hpM := hfint_ne_M i p hi
    have hfi := (mem_faceInt_iff_cross2 (hccw i)).mp hi
    have hfj := (mem_faceInt_iff_cross2 (hccw j)).mp hj
    have hp_i1 : 0 < cross2 M Q[i] p := hfi.2.2
    have hp_i2 : 0 < cross2 M p Q[nextFin i] := by unfold cross2 at hfi ⊢; linarith [hfi.2.1]
    have hp_j1 : 0 < cross2 M Q[j] p := hfj.2.2
    have hp_j2 : 0 < cross2 M p Q[nextFin j] := by unfold cross2 at hfj ⊢; linarith [hfj.2.1]
    set ri : Fin S_cnt := ⟨secOf i, hsec_lt i⟩
    set rj : Fin S_cnt := ⟨secOf j, hsec_lt j⟩
    have hQi := hQ_in_sec i; have hQj := hQ_in_sec j
    have hp_si := hcone_strict (hccw i) hQi.1 hQi.2.2.1 hQi.2.1 hQi.2.2.2 hp_i1 hp_i2
    have hp_sj := hcone_strict (hccw j) hQj.1 hQj.2.2.1 hQj.2.1 hQj.2.2.2 hp_j1 hp_j2
    by_cases hsec : secOf i = secOf j
    · have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hsep_lt : ∀ a b : Fin Q.length, secOf a = secOf b → a.val < b.val →
          0 < cross2 M Q[a] p → 0 < cross2 M p Q[nextFin a] →
          0 < cross2 M Q[b] p → 0 < cross2 M p Q[nextFin b] → False := by
        intro a b hab hlt ha1 ha2 hb1 hb2
        rcases hedge_sec a with ⟨hsa, hna⟩ | ⟨_, hmax⟩
        · have hle : (nextFin a).val ≤ b.val := by omega
          have hcr_ab : 0 ≤ cross2 M Q[nextFin a] Q[b] := by
            rcases eq_or_lt_of_le hle with heq | hlt'
            · rw [show Q[nextFin a] = Q[b] from congrArg (fun k : Fin Q.length => Q[k]) (Fin.ext heq)]
              unfold cross2; linarith
            · exact le_of_lt (hmono (nextFin a) b (hsa.trans hab) hlt')
          -- `p` has `cross2 M p Q[nextFin a] > 0` AND `cross2 M Q[b] p > 0`, impossible inside `[C r, C (r+1)]`!
          set r : Fin S_cnt := ⟨secOf a, hsec_lt a⟩
          set r1 : Fin S_cnt := ⟨(r.val + 1) % S_cnt, Nat.mod_lt _ (by omega)⟩
          have hQa := hQ_in_sec a
          have hQb := hQ_in_sec b
          -- Express `Q[nextFin a]` in the basis `(M → C r, M → C r1)` or directly use `hcone_mono` on `[C r, Q[nextFin a]]` and `[Q[b], C r1]`!
          have h1 : cross2 M Q[nextFin a] p < 0 := by unfold cross2 at ha2 ⊢; linarith
          have h2 : 0 ≤ cross2 M Q[nextFin a] Q[b] := hcr_ab
          have h3 : 0 < cross2 M Q[nextFin a] (C r1) := by
            have := (hQ_in_sec (nextFin a)).2.1
            have hr_eq : (⟨secOf (nextFin a), hsec_lt (nextFin a)⟩ : Fin S_cnt) = r := Fin.ext hsa
            have hr1_eq : (⟨(secOf (nextFin a) + 1) % S_cnt, Nat.mod_lt _ (by omega)⟩ : Fin S_cnt) = r1 :=
              Fin.ext (congrArg (fun x => (x + 1) % S_cnt) hsa)
            rwa [hr1_eq] at this
          -- Since `p` lies in cone `[Q[b], C r1]` (with `cross2 M Q[b] (C r1) > 0`), `cross2 M Q[nextFin a] p ≥ 0`!
          have hQb_r1 : 0 < cross2 M Q[b] (C r1) := by
            have := hQb.2.1
            have hr1_eq : (⟨(secOf b + 1) % S_cnt, Nat.mod_lt _ (by omega)⟩ : Fin S_cnt) = r1 :=
              Fin.ext (congrArg (fun x => (x + 1) % S_cnt) hab.symm)
            rwa [hr1_eq] at this
          have hp_r1 : 0 ≤ cross2 M p (C r1) := by
            have := hcone_strict (hccw b) hQb.1 hQb.2.2.1 hQb.2.1 hQb.2.2.2 hb1 hb2
            have hr1_eq : (⟨(secOf b + 1) % S_cnt, Nat.mod_lt _ (by omega)⟩ : Fin S_cnt) = r1 :=
              Fin.ext (congrArg (fun x => (x + 1) % S_cnt) hab.symm)
            rw [← hr1_eq]; exact le_of_lt this.2
          have hnn := (hcone_mono hQb_r1 h2 (le_of_lt h3) (le_of_lt hQb_r1)
            (by unfold cross2; linarith) (le_of_lt hb1) hp_r1).1
          linarith
        · have := hmax b hab.symm; omega
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · exact hsep_lt i j hsec hlt hp_i1 hp_i2 hp_j1 hp_j2
      · exact hsep_lt j i hsec.symm hgt hp_j1 hp_j2 hp_i1 hp_i2
    · have hrij : ri ≠ rj := fun h => hsec (congrArg Fin.val h)
      rcases hC_disj ri rj hrij p hpM (le_of_lt hp_si.1) (le_of_lt hp_si.2)
          (le_of_lt hp_sj.1) (le_of_lt hp_sj.2) with ⟨_, h0⟩ | ⟨_, h0⟩
      · linarith [hp_sj.1]
      · linarith [hp_si.1]
  · -- `cover_rays`: for any `p`, pick sector `r` covering `p` and maximize `i` in sector `r` with `0 ≤ cross2 M Q[i] p`!
    intro p
    obtain ⟨r, hr1, hr2⟩ := hC_cover p
    set Sr : Finset (Fin Q.length) := Finset.univ.filter (fun i => secOf i = r.val ∧ 0 ≤ cross2 M Q[i] p)
    have hSr_ne : Sr.Nonempty := by
      obtain ⟨i₀, hi₀_sec, hi₀_eq⟩ := hC_start r
      exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_sec, by rw [hi₀_eq]; exact hr1⟩⟩
    obtain ⟨i, hiSr, himax⟩ := Finset.exists_max_image Sr (fun j : Fin Q.length => j.val) hSr_ne
    have ⟨hi_sec, hi_cr⟩ := (Finset.mem_filter.mp hiSr).2
    refine ⟨i, hi_cr, ?_⟩
    rcases hedge_sec i with ⟨hsec_next, hval_next⟩ | ⟨hnext_C, _⟩
    · by_contra hneg; push Not at hneg
      have hcr_next : 0 ≤ cross2 M Q[nextFin i] p := by unfold cross2 at hneg ⊢; linarith
      have hmem_next : nextFin i ∈ Sr :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsec_next.trans hi_sec, hcr_next⟩
      have hle := himax (nextFin i) hmem_next
      omega
    · have hr1_eq : (⟨(secOf i + 1) % S_cnt, Nat.mod_lt _ (by omega)⟩ : Fin S_cnt) =
          ⟨(r.val + 1) % S_cnt, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by rw [hi_sec])
      rw [hnext_C, hr1_eq]; exact hr2

/-! ### Shared star-polygon Oler bound, shoelace identity, and containment lemmas -/

lemma botChain_no_between {S : Finset Pt}
    (hsep : Set.Pairwise (S : Set Pt) (fun x y => 1 ≤ dist x y))
    (hy0 : ∀ p ∈ S, 0 ≤ p 1)
    {i : ℕ} (hi : i + 1 < (botChain S).length)
    {p : Pt} (hpS : p ∈ S) (hpy : p 1 < 1 / 2) :
    p 0 ≤ ((botChain S)[i]'(by omega)) 0 ∨ ((botChain S)[i + 1]'hi) 0 ≤ p 0 := by
  have hmem : p ∈ botChain S := (botChain_mem_iff S p).mpr ⟨hpS, hpy⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
  have hpw := List.pairwise_iff_getElem.mp (botChain_pairwise_lt hsep hy0)
  by_cases hji : j ≤ i
  · left
    rcases eq_or_lt_of_le hji with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hpw j i hj (by omega) hlt)
  · right
    rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hpw (i + 1) j hi hj hlt)

lemma botChain_x_inj {S : Finset Pt}
    (hsep : Set.Pairwise (S : Set Pt) (fun x y => 1 ≤ dist x y))
    (hy0 : ∀ p ∈ S, 0 ≤ p 1)
    {a b : Pt} (ha : a ∈ botChain S) (hb : b ∈ botChain S) (hx : a 0 = b 0) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  have hpw := List.pairwise_iff_getElem.mp (botChain_pairwise_lt hsep hy0)
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · linarith [hpw i j hi hj hlt]
  · rfl
  · linarith [hpw j i hj hi hgt]

lemma toHoriz_affine_y (U W : Pt) (ℓ t : ℝ) (A B : Pt) :
    (toHoriz U W ℓ ((1 - t) • A + t • B)) 1 =
      (1 - t) * (toHoriz U W ℓ A) 1 + t * (toHoriz U W ℓ B) 1 := by
  unfold toHoriz; simp only [mkPt_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

lemma toHoriz_inj {U W : Pt} {ℓ : ℝ} (hℓ : 0 < ℓ) (hd : distSq U W = ℓ ^ 2) :
    Function.Injective (toHoriz U W ℓ) := fun a b h => by
  have := congrArg (fromHoriz U W ℓ) h
  rwa [fromHoriz_toHoriz hℓ hd, fromHoriz_toHoriz hℓ hd] at this

lemma fromHoriz_inj {U W : Pt} {ℓ : ℝ} (hℓ : 0 < ℓ) (hd : distSq U W = ℓ ^ 2) :
    Function.Injective (fromHoriz U W ℓ) := fun a b h => by
  have := congrArg (toHoriz U W ℓ) h
  rwa [toHoriz_fromHoriz hℓ hd, toHoriz_fromHoriz hℓ hd] at this

lemma two_mul_polySignedArea_eq_sum_cross2 (M : Pt) (Q : List Pt) :
    2 * polySignedArea Q = ∑ i : Fin Q.length, cross2 M Q[i] Q[nextFin i] := by
  unfold polySignedArea
  have htel : ∀ f : Pt → ℝ, ∑ i : Fin Q.length, (f Q[nextFin i] - f Q[i]) = 0 := by
    intro f
    rw [Finset.sum_sub_distrib]
    have hbij : ∑ i : Fin Q.length, f Q[nextFin i] = ∑ i : Fin Q.length, f Q[i] := by
      by_cases hm : Q.length = 0
      · exact Finset.sum_congr rfl fun i _ => absurd i.isLt (by omega)
      · have hpos : 0 < Q.length := Nat.pos_of_ne_zero hm
        refine Finset.sum_bij (fun i _ => nextFin i) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro a _ b _ hab
          have hv := congrArg Fin.val hab; dsimp only [nextFin] at hv
          apply Fin.ext
          have ha := a.isLt; have hb := b.isLt
          by_cases ha1 : a.val + 1 < Q.length <;> by_cases hb1 : b.val + 1 < Q.length
          · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hv; omega
          · rw [Nat.mod_eq_of_lt ha1, show b.val + 1 = Q.length by omega, Nat.mod_self] at hv; omega
          · rw [show a.val + 1 = Q.length by omega, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hv; omega
          · omega
        · intro b _
          refine ⟨⟨(b.val + Q.length - 1) % Q.length, Nat.mod_lt _ hpos⟩, Finset.mem_univ _, ?_⟩
          apply Fin.ext; dsimp only [nextFin]
          have hb := b.isLt
          by_cases hb0 : b.val = 0
          · rw [hb0, zero_add, Nat.mod_eq_of_lt (by omega : Q.length - 1 < Q.length),
                Nat.sub_add_cancel (by omega : 1 ≤ Q.length), Nat.mod_self]
          · rw [show b.val + Q.length - 1 = (b.val - 1) + Q.length by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : b.val - 1 < Q.length),
                Nat.sub_add_cancel (by omega : 1 ≤ b.val), Nat.mod_eq_of_lt hb]
    linarith
  have h0 := htel (fun p => p 0)
  have h1 := htel (fun p => p 1)
  have hdiff : ∑ i : Fin Q.length, cross2 M Q[i] Q[nextFin i] -
      ∑ i : Fin Q.length, (Q[i] 0 * Q[nextFin i] 1 - Q[i] 1 * Q[nextFin i] 0) =
      M 1 * (∑ i : Fin Q.length, (Q[nextFin i] 0 - Q[i] 0)) -
      M 0 * (∑ i : Fin Q.length, (Q[nextFin i] 1 - Q[i] 1)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by unfold cross2; ring
  rw [h0, h1, mul_zero, mul_zero, sub_self] at hdiff
  linarith

/-- Polygonal Oler inequality for any strictly star-shaped polygon `Q` enclosing a unit-separated
point set `V ⊇ Q.toFinset`. -/
lemma oler_star_poly {M : Pt} {Q : List Pt} {V : Finset Pt}
    (hstar : StarPoly M Q) (hsub : Q.toFinset ⊆ V)
    (hsep : Set.Pairwise (V : Set Pt) (fun x y => 1 ≤ dist x y))
    (hVin : ∀ p ∈ V, p ∈ starRegion M Q) :
    (V.card : ℝ) ≤ 2 * polySignedArea Q / Real.sqrt 3 + polyPerim Q / 2 + 1 := by
  obtain ⟨K0, _, hreg0, _, harea0, hper0⟩ := triangulate_star_poly hstar
  obtain ⟨K, _, harea, hper, _⟩ :=
    insert_finset_into_diskTri K0 hsub (fun p hp => hreg0.symm ▸ hVin p hp)
  have hol := K.oler_bound hsep
  rw [harea, harea0, hper, hper0] at hol
  have h1 : 1 / 2 * (4 * polySignedArea Q / Real.sqrt 3) = 2 * polySignedArea Q / Real.sqrt 3 := by ring
  linarith

/-- Unified proof of `∀ p ∈ V, p ∈ starRegion M Q` and `∀ p ∈ V \ Q.toFinset, ∀ e ∈ polyEdgeSet Q,
p ∉ edgeInt e` for any `StarPoly M Q` whose edges are consecutive links of horizontal side chains. -/
lemma mem_starRegion_of_sideChains {M : Pt} {Q : List Pt} {V : Finset Pt} {ℓ : ℝ}
    (hℓ : 0 < ℓ) (hstar : StarPoly M Q)
    (hedge : ∀ i : Fin Q.length, ∃ U W : Pt, distSq U W = ℓ ^ 2 ∧
      let f := toHoriz U W ℓ
      1 / 2 < (f M) 1 ∧
      (f Q[i]) 1 < 1 / 2 ∧ (f Q[nextFin i]) 1 < 1 / 2 ∧
      (∀ p ∈ V, (f p) 1 < 1 / 2 →
        p ∈ Q.toFinset ∧
        ((f p) 0 < (f Q[i]) 0 → cross2 M Q[i] p < 0) ∧
        ((f Q[nextFin i]) 0 < (f p) 0 → cross2 M p Q[nextFin i] < 0) ∧
        ((f p) 0 ≤ (f Q[i]) 0 ∨ (f Q[nextFin i]) 0 ≤ (f p) 0) ∧
        ((f p) 0 = (f Q[i]) 0 → p = Q[i]) ∧
        ((f p) 0 = (f Q[nextFin i]) 0 → p = Q[nextFin i]))) :
    (∀ p ∈ V, p ∈ starRegion M Q) ∧
    (∀ p ∈ V \ Q.toFinset, ∀ e ∈ polyEdgeSet Q, p ∉ edgeInt e) := by
  constructor
  · intro p hpV
    obtain ⟨i, hi1, hi2⟩ := hstar.cover_rays p
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rw [mem_closedTri_iff_cross2 (hstar.ccw i)]
    refine ⟨?_, by unfold cross2 at hi2 ⊢; linarith, hi1⟩
    by_contra hneg; push Not at hneg
    obtain ⟨U, W, hdUW, hMy, hAy, hBy, hprop⟩ := hedge i
    set f := toHoriz U W ℓ
    have hcrM : 0 < cross2 (f M) (f Q[i]) (f Q[nextFin i]) := by
      rw [toHoriz_cross2 hℓ hdUW]; exact hstar.ccw i
    have hcr1 : 0 ≤ cross2 (f M) (f Q[i]) (f p) := by rw [toHoriz_cross2 hℓ hdUW]; exact hi1
    have hcr2 : 0 ≤ cross2 (f M) (f p) (f Q[nextFin i]) := by rw [toHoriz_cross2 hℓ hdUW]; exact hi2
    have hcr3 : cross2 (f Q[i]) (f Q[nextFin i]) (f p) < 0 := by rw [toHoriz_cross2 hℓ hdUW]; exact hneg
    have hbar := cross2_barycentric (a := f M) (b := f Q[i]) (c := f Q[nextFin i]) (p := f p) (ne_of_gt hcrM)
    set α := cross2 (f Q[i]) (f Q[nextFin i]) (f p) / cross2 (f M) (f Q[i]) (f Q[nextFin i])
    set β := cross2 (f Q[nextFin i]) (f M) (f p) / cross2 (f M) (f Q[i]) (f Q[nextFin i])
    set γ := cross2 (f M) (f Q[i]) (f p) / cross2 (f M) (f Q[i]) (f Q[nextFin i])
    have hα : α < 0 := div_neg_of_neg_of_pos hcr3 hcrM
    have hβ : 0 ≤ β := div_nonneg (by unfold cross2 at hcr2 ⊢; linarith) (le_of_lt hcrM)
    have hγ : 0 ≤ γ := div_nonneg hcr1 (le_of_lt hcrM)
    have hpy : (f p) 1 < 1 / 2 := by
      have h1 := congrArg (fun q : Pt => q 1) hbar.2
      change (f p) 1 = α * (f M) 1 + β * (f Q[i]) 1 + γ * (f Q[nextFin i]) 1 at h1
      have hsum : α + β + γ = 1 := hbar.1
      nlinarith only [h1, hsum, hα, hβ, hγ, hMy, hAy, hBy]
    obtain ⟨_, hltA, hgtB, hle_or_ge, heqA, heqB⟩ := hprop p hpV hpy
    rcases hle_or_ge with hle | hge
    · rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heqA heq] at hneg; unfold cross2 at hneg; linarith
      · linarith [hltA hlt]
    · rcases eq_or_lt_of_le hge with heq | hgt
      · rw [heqB heq.symm] at hneg; unfold cross2 at hneg; linarith
      · linarith [hgtB hgt]
  · intro p hpS e he hpe
    have ⟨hpV, hpnotQ⟩ := Finset.mem_sdiff.mp hpS
    unfold polyEdgeSet at he
    rw [Finset.mem_image] at he
    rcases he with ⟨i, _, rfl⟩
    unfold edgeInt at hpe
    rw [Sym2.lift_mk] at hpe
    rcases hpe with ⟨t, ht0, ht1, rfl⟩
    obtain ⟨U, W, _, _, hAy, hBy, hprop⟩ := hedge i
    have hpy : (toHoriz U W ℓ ((1 - t) • Q[i] + t • Q[nextFin i])) 1 < 1 / 2 := by
      rw [toHoriz_affine_y]; nlinarith only [ht0, ht1, hAy, hBy]
    exact hpnotQ (hprop _ hpV hpy).1

end Conjectures.ArxivProblems.TriangularMinusOneAux
