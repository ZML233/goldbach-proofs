import Conjectures.ArxivProblems.TriangularMinusOne.BoundaryDiskRhom

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 2.1 (unified ContainerData & build_container_data) of the Erdős–Oler conjecture proof
(G. Wang, J. Yue, and X. Zeng, arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real Classical

/-! ### Unified `ContainerData` structure and master constructor `build_container_data` -/

/-- Unified Section 2.1 container (either `stdTri ℓ` if all `C_i = k + 1`, or reflected `stdRhom ℓ`
if one `C_i = k`), carrying all geometric and quantitative invariants needed by Section 2.2
(`BoundaryDisk.lean`), Section 2.3 (`GluedPlane.lean`), and Section 9 (`Assembly.lean`). -/
structure ContainerData where
  isRhom : Bool
  k : ℕ
  hk : 3 ≤ k
  ℓ : ℝ
  hℓ_pos : 0 < ℓ
  hℓ_gt : 11 / 4 < ℓ
  hℓ_lt : ℓ < k
  V : Finset Pt
  hsep : Set.Pairwise (V : Set Pt) (fun x y => 1 ≤ dist x y)
  M : Pt
  C : List Pt
  hC_eq : C = if isRhom then stdRhomPoly ℓ else [stdV0 ℓ, stdV1 ℓ, stdV2 ℓ]
  hC_len : C.length = if isRhom then 4 else 3
  hC_sub : C.toFinset ⊆ V
  container : Set Pt
  hcontainer_eq : container = convexHull ℝ (C.toFinset : Set Pt)
  hV_sub_container : (V : Set Pt) ⊆ container
  hsat : ∀ q ∈ container, ∃ p ∈ V, dist q p < 1
  Q : List Pt
  hQ_len : Q.length = C.length * k
  hQ_sub : Q.toFinset ⊆ V
  hstar : StarPoly M Q
  hV_in_star : ∀ p ∈ V, p ∈ starRegion M Q
  hno_bdry_int : ∀ p ∈ V \ Q.toFinset, ∀ e ∈ polyEdgeSet Q, p ∉ edgeInt e
  hQ_corners : ∀ (r : ℕ) (hr : r < C.length),
    Q[r * k]'(by rw [hQ_len]; exact Nat.mul_lt_mul_of_pos_right hr (by omega)) = C[r]'hr
  hside_len : ∀ (r : ℕ) (hr : r < C.length),
    distSq (C[r]'hr) (C[(r + 1) % C.length]'(Nat.mod_lt _ (by rw [hC_len]; cases isRhom <;> omega))) = ℓ ^ 2
  hside_y_nn : ∀ (r : ℕ) (hr : r < C.length), ∀ p ∈ V,
    0 ≤ (toHoriz (C[r]'hr) (C[(r + 1) % C.length]'(Nat.mod_lt _ (by rw [hC_len]; cases isRhom <;> omega))) ℓ p) 1
  hside_chain_x_lt : ∀ (r : ℕ) (hr : r < C.length) (j : ℕ) (hj : j < k),
    let U := C[r]'hr
    let W := C[(r + 1) % C.length]'(Nat.mod_lt _ (by rw [hC_len]; cases isRhom <;> omega))
    let A := Q[r * k + j]'(by rw [hQ_len]; exact lt_of_lt_of_le (show r * k + j < (r + 1) * k by nlinarith) (Nat.mul_le_mul_right k hr))
    let B := Q[(r * k + j + 1) % Q.length]'(Nat.mod_lt _ (by rw [hQ_len, hC_len]; cases isRhom <;> simp <;> omega))
    0 ≤ (toHoriz U W ℓ A) 0 ∧ (toHoriz U W ℓ A) 0 < (toHoriz U W ℓ B) 0 ∧ (toHoriz U W ℓ B) 0 ≤ ℓ ∧
    0 ≤ (toHoriz U W ℓ A) 1 ∧ (toHoriz U W ℓ A) 1 < 1 / 2 ∧
    0 ≤ (toHoriz U W ℓ B) 1 ∧ (toHoriz U W ℓ B) 1 < 1 / 2 ∧
    (∀ p ∈ V, (toHoriz U W ℓ p) 1 < 1 / 2 →
      (toHoriz U W ℓ p) 0 ≤ (toHoriz U W ℓ A) 0 ∨ (toHoriz U W ℓ B) 0 ≤ (toHoriz U W ℓ p) 0)
  hlink_lt_sqrt3 : ∀ i : Fin Q.length, dist Q[i] Q[nextFin i] < Real.sqrt 3
  E0 : ℝ
  Eb : ℝ
  Hsum : ℝ
  hE0_nn : 0 ≤ E0
  hE0_lt2 : E0 < 2
  hEb_nn : 0 ≤ Eb
  hEb_le : Eb ≤ E0
  hHsum_nn : 0 ≤ Hsum
  hHsum_eq : Hsum = ∑ i : Fin Q.length,
    let r : ℕ := i.val / k
    have hr : r < C.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hQ_len]; exact i.isLt)
    (toHoriz (C[r]'hr) (C[(r + 1) % C.length]'(Nat.mod_lt _ (by rw [hC_len]; cases isRhom <;> simp))) ℓ Q[i]) 1
  hEb_ge_Hsum : 2 * (Real.sqrt 3 - 1) * Hsum ≤ Eb
  hperim_le_Hsum : polyPerim Q - (C.length : ℝ) * ℓ ≤ 2 * (2 - Real.sqrt 3) * Hsum
  hbudget_poly :
    4 * polySignedArea Q / Real.sqrt 3 - (2 * (V.card : ℝ) - (Q.length : ℝ) - 2) =
      E0 - Eb - (polyPerim Q - (Q.length : ℝ))
  hV_card : V.card = if isRhom then (k + 1) ^ 2 - 1 else Tnum k - 1

/-- Reindex a `Fin n` sum to `Fin m` via `h : n = m` without triggering `whnf` on `Finset.sum`. -/
private lemma sum_fin_congr_len {n m : ℕ} (h : n = m) (f : Fin n → ℝ) (g : Fin m → ℝ)
    (hfg : ∀ (j : ℕ) (hn : j < n) (hm : j < m), f ⟨j, hn⟩ = g ⟨j, hm⟩) :
    (∑ i : Fin n, f i) = ∑ j : Fin m, g j :=
  Fintype.sum_equiv (finCongr h) f g (fun i => hfg i.val i.isLt (h ▸ i.isLt))

/-- Opaque-parameter proof of `hside_chain_x_lt` (prevents `whnf` unfolding of `Q`/`C`/`botChain`). -/
private lemma chain_x_lt_from_botChain {V : Finset Pt} {ℓ : ℝ} (hℓp : 0 < ℓ)
    {U W U' W' A B : Pt} (hU : U = U') (hW : W = W') (hUW : distSq U' W' = ℓ ^ 2)
    (hV_sep : Set.Pairwise (V : Set Pt) (fun x y => 1 ≤ dist x y))
    (hV_y : ∀ p ∈ V, 0 ≤ (toHoriz U' W' ℓ p) 1)
    {k j : ℕ} (hj : j < k)
    (hBlen : (botChain (V.image (toHoriz U' W' ℓ))).length = k + 1)
    (hA_eq : toHoriz U' W' ℓ A = (botChain (V.image (toHoriz U' W' ℓ)))[j]'(by rw [hBlen]; omega))
    (hB_eq : toHoriz U' W' ℓ B = (botChain (V.image (toHoriz U' W' ℓ)))[j + 1]'(by rw [hBlen]; omega))
    (hx_bnds : ∀ p ∈ V, (toHoriz U' W' ℓ p) 1 < 1 / 2 →
      0 ≤ (toHoriz U' W' ℓ p) 0 ∧ (toHoriz U' W' ℓ p) 0 ≤ ℓ) :
    0 ≤ (toHoriz U W ℓ A) 0 ∧ (toHoriz U W ℓ A) 0 < (toHoriz U W ℓ B) 0 ∧ (toHoriz U W ℓ B) 0 ≤ ℓ ∧
    0 ≤ (toHoriz U W ℓ A) 1 ∧ (toHoriz U W ℓ A) 1 < 1 / 2 ∧
    0 ≤ (toHoriz U W ℓ B) 1 ∧ (toHoriz U W ℓ B) 1 < 1 / 2 ∧
    (∀ p ∈ V, (toHoriz U W ℓ p) 1 < 1 / 2 →
      (toHoriz U W ℓ p) 0 ≤ (toHoriz U W ℓ A) 0 ∨ (toHoriz U W ℓ B) 0 ≤ (toHoriz U W ℓ p) 0) := by
  subst hU; subst hW
  rw [hA_eq, hB_eq]
  set fr := toHoriz U W ℓ
  set Br := botChain (V.image fr)
  have hSr_sep : Set.Pairwise ((V.image fr : Finset Pt) : Set Pt) (fun x y => 1 ≤ dist x y) := by
    intro x hx y hy hxy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb', rfl⟩
    rw [toHoriz_dist hℓp hUW]; exact hV_sep ha hb' (fun h => hxy (congrArg fr h))
  have hSr_y0 : ∀ q ∈ V.image fr, 0 ≤ q 1 := fun q hq => by
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact hV_y p hp
  have hBa := (botChain_mem_iff (V.image fr) _).mp (List.getElem_mem (by rw [hBlen]; omega : j < Br.length))
  have hBb := (botChain_mem_iff (V.image fr) _).mp (List.getElem_mem (by rw [hBlen]; omega : j + 1 < Br.length))
  have hpw := List.pairwise_iff_getElem.mp (botChain_pairwise_lt hSr_sep hSr_y0)
  refine ⟨?_, hpw j (j + 1) (by rw [hBlen]; omega) (by rw [hBlen]; omega) (by omega), ?_,
    hSr_y0 _ hBa.1, hBa.2, hSr_y0 _ hBb.1, hBb.2,
    fun p hpV hpy => botChain_no_between hSr_sep hSr_y0 (by rw [hBlen]; omega) (Finset.mem_image_of_mem _ hpV) hpy⟩
  · rcases Finset.mem_image.mp hBa.1 with ⟨p, hp, hfp⟩
    rw [← hfp]; exact (hx_bnds p hp (hfp.symm ▸ hBa.2)).1
  · rcases Finset.mem_image.mp hBb.1 with ⟨p, hp, hfp⟩
    rw [← hfp]; exact (hx_bnds p hp (hfp.symm ▸ hBb.2)).2

/-- Opaque-parameter proof of `hHsum_eq` for the 4-sided rhombus container. -/
private lemma sum_fin_heights_rhom {k : ℕ} (hk : 1 ≤ k) {ℓ : ℝ}
    {C Q : List Pt} {L : Fin 4 → List Pt}
    (hClen : C.length = 4)
    (hQlen : Q.length = C.length * k)
    (hLlen : ∀ r : Fin 4, (L r).length = k + 1)
    (hC_get : ∀ (r : ℕ) (hr : r < C.length), C[r]'hr = rhomCorner ℓ ⟨r, by omega⟩)
    (hQ_get : ∀ (r : Fin 4) (j : ℕ) (hj : j < k),
      Q[r.val * k + j]'(by rw [hQlen, hClen]; have := r.isLt; nlinarith) =
        (L r)[j]'(by rw [hLlen r]; omega)) :
    (∑ r : Fin 4, ∑ j : Fin k,
      (toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ
        ((L r)[j.val]'(by rw [hLlen r]; omega))) 1) =
    ∑ i : Fin Q.length,
      let r : ℕ := i.val / k
      have hr : r < C.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hQlen]; exact i.isLt)
      (toHoriz (C[r]'hr) (C[(r + 1) % C.length]'(Nat.mod_lt _ (by omega))) ℓ Q[i]) 1 := by
  have hQ4 : Q.length = 4 * k := by rw [hQlen, hClen]
  symm
  refine (sum_fin_congr_len hQ4 _
    (fun i : Fin (4 * k) =>
      (toHoriz (rhomCorner ℓ ⟨i.val / k, Nat.div_lt_of_lt_mul (by have := i.isLt; omega)⟩)
        (rhomCorner ℓ (rhomNext ⟨i.val / k, Nat.div_lt_of_lt_mul (by have := i.isLt; omega)⟩)) ℓ
        (Q[i.val]'(by omega))) 1)
    (fun j hj1 hj2 => ?_)).trans ?_
  · dsimp only
    have hfr : toHoriz (C[j / k]'(by rw [hClen]; exact Nat.div_lt_of_lt_mul (by omega)))
        (C[(j / k + 1) % C.length]'(Nat.mod_lt _ (by omega))) ℓ =
        toHoriz (rhomCorner ℓ ⟨j / k, Nat.div_lt_of_lt_mul (by omega)⟩)
          (rhomCorner ℓ (rhomNext ⟨j / k, Nat.div_lt_of_lt_mul (by omega)⟩)) ℓ := by
      rw [hC_get (j / k) _, hC_get ((j / k + 1) % C.length) _]
      congr 1; exact congrArg (rhomCorner ℓ) (Fin.ext (by simp [rhomNext, hClen]))
    exact congrArg (fun f => (f (Q[j]'hj1)) 1) hfr
  · rw [sum_fin_four_mul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    have hdiv : (r.val * k + j.val) / k = r.val := mul_add_div_right r.val j.val k (by omega) j.isLt
    have hr_fin : (⟨(r.val * k + j.val) / k, Nat.div_lt_of_lt_mul (by have := r.isLt; have := j.isLt; nlinarith)⟩ : Fin 4) = r :=
      Fin.ext hdiv
    simp only [hr_fin]
    rw [hQ_get r j.val j.isLt]

/-- Opaque-parameter proof of `hHsum_eq` for the 3-sided triangle container. -/
private lemma sum_fin_heights_tri {k : ℕ} (hk : 1 ≤ k) {ℓ : ℝ}
    {C Q : List Pt} {L : Fin 3 → List Pt}
    (hClen : C.length = 3)
    (hQlen : Q.length = C.length * k)
    (hLlen : ∀ r : Fin 3, (L r).length = k + 1)
    (hC_get : ∀ (r : ℕ) (hr : r < C.length), C[r]'hr = triCorner ℓ ⟨r, by omega⟩)
    (hQ_get : ∀ (r : Fin 3) (j : ℕ) (hj : j < k),
      Q[r.val * k + j]'(by rw [hQlen, hClen]; have := r.isLt; nlinarith) =
        (L r)[j]'(by rw [hLlen r]; omega)) :
    (∑ j : Fin k, (toHoriz (triCorner ℓ 0) (triCorner ℓ (triNext 0)) ℓ ((L 0)[j.val]'(by rw [hLlen 0]; omega))) 1) +
    (∑ j : Fin k, (toHoriz (triCorner ℓ 1) (triCorner ℓ (triNext 1)) ℓ ((L 1)[j.val]'(by rw [hLlen 1]; omega))) 1) +
    (∑ j : Fin k, (toHoriz (triCorner ℓ 2) (triCorner ℓ (triNext 2)) ℓ ((L 2)[j.val]'(by rw [hLlen 2]; omega))) 1) =
    ∑ i : Fin Q.length,
      let r : ℕ := i.val / k
      have hr : r < C.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hQlen]; exact i.isLt)
      (toHoriz (C[r]'hr) (C[(r + 1) % C.length]'(Nat.mod_lt _ (by omega))) ℓ Q[i]) 1 := by
  have hQ3 : Q.length = k + k + k := by rw [hQlen, hClen]; omega
  symm
  refine (sum_fin_congr_len hQ3 _
    (fun i : Fin (k + k + k) =>
      (toHoriz (triCorner ℓ ⟨i.val / k, Nat.div_lt_of_lt_mul (by have := i.isLt; omega)⟩)
        (triCorner ℓ (triNext ⟨i.val / k, Nat.div_lt_of_lt_mul (by have := i.isLt; omega)⟩)) ℓ
        (Q[i.val]'(by omega))) 1)
    (fun j hj1 hj2 => ?_)).trans ?_
  · dsimp only
    have hfr : toHoriz (C[j / k]'(by rw [hClen]; exact Nat.div_lt_of_lt_mul (by omega)))
        (C[(j / k + 1) % C.length]'(Nat.mod_lt _ (by omega))) ℓ =
        toHoriz (triCorner ℓ ⟨j / k, Nat.div_lt_of_lt_mul (by omega)⟩)
          (triCorner ℓ (triNext ⟨j / k, Nat.div_lt_of_lt_mul (by omega)⟩)) ℓ := by
      rw [hC_get (j / k) _, hC_get ((j / k + 1) % C.length) _]
      congr 1; exact congrArg (triCorner ℓ) (Fin.ext (by simp [triNext, hClen]))
    exact congrArg (fun f => (f (Q[j]'hj1)) 1) hfr
  · rw [sum_fin_add3]
    have hterm : ∀ (r : Fin 3) (j : Fin k) (m : ℕ) (hm : m = r.val * k + j.val),
        (toHoriz (triCorner ℓ ⟨m / k, Nat.div_lt_of_lt_mul (by rw [hm]; have := r.isLt; have := j.isLt; nlinarith)⟩)
          (triCorner ℓ (triNext ⟨m / k, Nat.div_lt_of_lt_mul (by rw [hm]; have := r.isLt; have := j.isLt; nlinarith)⟩)) ℓ
          (Q[m]'(by rw [hm, hQlen, hClen]; have := r.isLt; have := j.isLt; nlinarith))) 1 =
        (toHoriz (triCorner ℓ r) (triCorner ℓ (triNext r)) ℓ ((L r)[j.val]'(by rw [hLlen r]; omega))) 1 := by
      intro r j m hm
      subst hm
      have hdiv : (r.val * k + j.val) / k = r.val := mul_add_div_right r.val j.val k (by omega) j.isLt
      have hr_fin : (⟨(r.val * k + j.val) / k, Nat.div_lt_of_lt_mul (by have := r.isLt; have := j.isLt; nlinarith)⟩ : Fin 3) = r :=
        Fin.ext hdiv
      simp only [hr_fin]
      rw [hQ_get r j.val j.isLt]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · exact Finset.sum_congr rfl fun j _ => hterm 0 j j.val (by simp)
    · exact Finset.sum_congr rfl fun j _ => hterm 1 j (k + j.val) (by simp)
    · exact Finset.sum_congr rfl fun j _ => hterm 2 j (k + k + j.val) (by simp; omega)

/-- Opaque-parameter constructor for the rhombus `ContainerData` (avoids any `whnf` unfolding of
`rhomPoly`/`rhomSideChain`/`rhomReflSet`/`stdRhomPoly`). -/
private noncomputable def mk_rhom_container_opaque {k : ℕ} (hk : 3 ≤ k) {ℓ : ℝ}
    (hℓp : 0 < ℓ) (hℓgt : 11 / 4 < ℓ) (hℓ_lt : ℓ < k)
    (S : Finset Pt) (C Q : List Pt) (L : Fin 4 → List Pt)
    (E0 Eb Hsum : ℝ)
    (hScard : S.card = (k + 1) ^ 2 - 1)
    (hS_sep : Set.Pairwise (S : Set Pt) (fun x y => 1 ≤ dist x y))
    (hS_sub : (S : Set Pt) ⊆ stdRhom ℓ)
    (hE0_nn : 0 ≤ E0) (hE0_lt2 : E0 < 2)
    (hsat : ∀ q ∈ stdRhom ℓ, ∃ p ∈ S, dist q p < 1)
    (hC_eq_std : C = stdRhomPoly ℓ)
    (hC_len : C.length = 4)
    (hC_sub : C.toFinset ⊆ S)
    (hC_get : ∀ (r : ℕ) (hr : r < C.length), C[r]'hr = rhomCorner ℓ ⟨r, by omega⟩)
    (hQlen : Q.length = 4 * k)
    (hQ_sub : Q.toFinset ⊆ S) (hstar : StarPoly (rhomCenter ℓ) Q)
    (hVin : ∀ p ∈ S, p ∈ starRegion (rhomCenter ℓ) Q)
    (hnobd : ∀ p ∈ S \ Q.toFinset, ∀ e ∈ polyEdgeSet Q, p ∉ edgeInt e)
    (hLlen : ∀ r : Fin 4, (L r).length = k + 1)
    (hBlen : ∀ r : Fin 4, (botChain (S.image (toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ))).length = k + 1)
    (hS_y : ∀ r : Fin 4, ∀ p ∈ S, 0 ≤ (toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ p) 1)
    (hfL : ∀ (r : Fin 4) (m : ℕ) (hm : m < k + 1),
      toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ ((L r)[m]'(by rw [hLlen r]; exact hm)) =
        (botChain (S.image (toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ)))[m]'(by rw [hBlen r]; exact hm))
    (hOpp : ∀ (r : Fin 4) (p : Pt), p ∈ S →
      (toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ p) 1 < 1 / 2 →
      0 ≤ (toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ p) 0 ∧
      (toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ p) 0 ≤ ℓ)
    (hfirst : ∀ r : Fin 4, (L r)[0]'(by rw [hLlen r]; omega) = rhomCorner ℓ r)
    (hQ_at : ∀ (r : Fin 4) (j : ℕ) (hj : j < k),
      Q[r.val * k + j]'(by rw [hQlen]; have := r.isLt; nlinarith) = (L r)[j]'(by rw [hLlen r]; omega) ∧
      Q[(r.val * k + j + 1) % Q.length]'(Nat.mod_lt _ (by rw [hQlen]; omega)) = (L r)[j + 1]'(by rw [hLlen r]; omega))
    (hEb_nn : 0 ≤ Eb) (hEb_le : Eb ≤ E0) (hHsum_nn : 0 ≤ Hsum)
    (hHsum_def : Hsum = ∑ r : Fin 4, ∑ j : Fin k,
      (toHoriz (rhomCorner ℓ r) (rhomCorner ℓ (rhomNext r)) ℓ ((L r)[j.val]'(by rw [hLlen r]; omega))) 1)
    (hEb_ge : 2 * (Real.sqrt 3 - 1) * Hsum ≤ Eb)
    (hper_le : polyPerim Q - 4 * ℓ ≤ 2 * (2 - Real.sqrt 3) * Hsum)
    (hbudg : 4 * polySignedArea Q / Real.sqrt 3 - (2 * (S.card : ℝ) - (Q.length : ℝ) - 2) =
      E0 - Eb - (polyPerim Q - (Q.length : ℝ)))
    (hlink_lt : ∀ i : Fin Q.length, dist Q[i] Q[nextFin i] < Real.sqrt 3) :
    ContainerData :=
  { isRhom := true, k := k, hk := hk, ℓ := ℓ, hℓ_pos := hℓp, hℓ_gt := hℓgt, hℓ_lt := hℓ_lt
    V := S, hsep := hS_sep, M := rhomCenter ℓ, C := C, hC_eq := hC_eq_std, hC_len := hC_len
    hC_sub := hC_sub, container := stdRhom ℓ, hcontainer_eq := by rw [hC_eq_std]; rfl
    hV_sub_container := hS_sub, hsat := hsat
    Q := Q, hQ_len := by rw [hC_len, hQlen], hQ_sub := hQ_sub, hstar := hstar
    hV_in_star := hVin, hno_bdry_int := hnobd
    hQ_corners := fun r hr => by
      have hr4 : r < 4 := by omega
      rw [hC_get r hr]
      exact (list_get_eq (Nat.add_zero (r * k)).symm).trans ((hQ_at ⟨r, hr4⟩ 0 (by omega)).1.trans (hfirst ⟨r, hr4⟩))
    hside_len := fun r hr => by
      have hr4 : r < 4 := by omega
      rw [hC_get r hr, hC_get ((r + 1) % C.length) _]
      have hnxt : (⟨(r + 1) % C.length, by rw [hC_len]; exact Nat.mod_lt _ (by omega)⟩ : Fin 4) = rhomNext ⟨r, hr4⟩ :=
        Fin.ext (by simp [rhomNext, hC_len])
      rw [hnxt]; exact rhomCorner_distSq ℓ ⟨r, hr4⟩
    hside_y_nn := fun r hr p hp => by
      have hr4 : r < 4 := by omega
      rw [hC_get r hr, hC_get ((r + 1) % C.length) _]
      have hnxt : (⟨(r + 1) % C.length, by rw [hC_len]; exact Nat.mod_lt _ (by omega)⟩ : Fin 4) = rhomNext ⟨r, hr4⟩ :=
        Fin.ext (by simp [rhomNext, hC_len])
      rw [hnxt]; exact hS_y ⟨r, hr4⟩ p hp
    hside_chain_x_lt := fun r hr j hj => by
      have hr4 : r < 4 := by omega
      let rF : Fin 4 := ⟨r, hr4⟩
      have hAB := hQ_at rF j hj
      exact chain_x_lt_from_botChain hℓp
        (hC_get r hr)
        ((hC_get ((r + 1) % C.length) _).trans (congrArg (rhomCorner ℓ) (Fin.ext (by simp [rhomNext, hC_len, rF]))))
        (rhomCorner_distSq ℓ rF) hS_sep (hS_y rF) hj (hBlen rF)
        (by rw [hAB.1]; exact hfL rF j (by omega))
        (by rw [hAB.2]; exact hfL rF (j + 1) (by omega))
        (hOpp rF)
    hlink_lt_sqrt3 := hlink_lt, E0 := E0, Eb := Eb, Hsum := Hsum
    hE0_nn := hE0_nn, hE0_lt2 := hE0_lt2, hEb_nn := hEb_nn, hEb_le := hEb_le, hHsum_nn := hHsum_nn
    hHsum_eq := hHsum_def.trans (sum_fin_heights_rhom (by omega) hC_len (by rw [hC_len, hQlen]) hLlen hC_get
      (fun r j hj => (hQ_at r j hj).1))
    hEb_ge_Hsum := hEb_ge
    hperim_le_Hsum := by rw [hC_len]; norm_num; linarith only [hper_le]
    hbudget_poly := hbudg
    hV_card := hScard }

/-- Package the reflected-rhombus case (`C_0 = k, C_1 = C_2 = k + 1`) into `ContainerData`. -/
private noncomputable def build_rhom_container {k : ℕ} (hk : 3 ≤ k) {ℓ : ℝ} (hℓ_lt : ℓ < k)
    {P : Finset Pt} (hcard : P.card = Tnum k - 1)
    (hsep : Set.Pairwise (P : Set Pt) (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri ℓ)
    (hV0 : stdV0 ℓ ∈ P) (hV1 : stdV1 ℓ ∈ P) (hV2 : stdV2 ℓ ∈ P)
    (hC0 : triSideCount ℓ P 0 = k) (hC1 : triSideCount ℓ P 1 = k + 1) (hC2 : triSideCount ℓ P 2 = k + 1) :
    ContainerData :=
  let hbc := counterexample_basic hk hℓ_lt hcard hsep hsub
  let hrb := rhomReflSet_basic hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0
  let hb := fun r => rhomSideChain_info hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0 hC1 hC2 r
  let hQlen := rhomPoly_length_eq hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0 hC1 hC2
  let hQ_edge := (rhomPoly_indexing hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0 hC1 hC2).2
  let hsp := rhomPoly_starPoly hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0 hC1 hC2
  let hap := rhomPoly_area_perim hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0 hC1 hC2
  let hsp_spec := hap.choose_spec.choose_spec
  mk_rhom_container_opaque hk hbc.1 hbc.2.2.2.2.2.2.1 hℓ_lt
    (rhomReflSet P) (stdRhomPoly ℓ) (rhomPoly ℓ (rhomReflSet P) k) (rhomSideChain ℓ (rhomReflSet P))
    (rhomSurplus ℓ (rhomReflSet P).card) hap.choose hap.choose_spec.choose
    hrb.1 hrb.2.1 hrb.2.2.1 hrb.2.2.2.1 hrb.2.2.2.2.1 hrb.2.2.2.2.2.1 rfl (by simp [stdRhomPoly])
    (fun x hx => by
      have hC_eq : stdRhomPoly ℓ = [rhomCorner ℓ 0, rhomCorner ℓ 1, rhomCorner ℓ 2, rhomCorner ℓ 3] := by
        unfold stdRhomPoly; simp only [rhomCorner_zero, rhomCorner_one, rhomCorner_two, rhomCorner_three]
      rw [List.mem_toFinset, hC_eq] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact hrb.2.2.2.2.2.2 _)
    (fun r hr => by
      have hr4 : r < 4 := by simp [stdRhomPoly] at hr; exact hr
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
      · rfl
      · simp only [stdRhomPoly, rhomCorner_mk1, List.getElem_cons_succ, List.getElem_cons_zero]
      · rfl
      · rfl)
    hQlen hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2
    (fun r => (hb r).hLlen) (fun r => (hb r).hBlen) (fun r => (hb r).hS_y)
    (fun r => (hb r).hfL) (fun r p hp hpy => ⟨((hb r).hOpp p hp hpy).1, ((hb r).hOpp p hp hpy).2.2.1⟩)
    (fun r => (hb r).hfirst)
    (fun r j hj => by
      have hltQ : r.val * k + j < (rhomPoly ℓ (rhomReflSet P) k).length := by rw [hQlen]; have := r.isLt; nlinarith
      have hge := hQ_edge ⟨r.val * k + j, hltQ⟩
      have hr_fin : (⟨(r.val * k + j) / k, Nat.div_lt_of_lt_mul (by have := r.isLt; nlinarith)⟩ : Fin 4) = r :=
        Fin.ext (mul_add_div_right r.val j k (by omega) hj)
      refine ⟨?_, ?_⟩
      · have h1 := hge.1; simp only [hr_fin] at h1; exact h1.trans (list_get_eq (mul_add_mod_right r.val j k hj))
      · have h2 := hge.2; simp only [hr_fin] at h2; exact h2.trans (list_get_eq (by rw [mul_add_mod_right r.val j k hj])))
    hsp_spec.1 hsp_spec.2.1 hsp_spec.2.2.1 hsp_spec.2.2.2.1 hsp_spec.2.2.2.2.1
    hsp_spec.2.2.2.2.2.1 hsp_spec.2.2.2.2.2.2.1 hsp_spec.2.2.2.2.2.2.2

/-- Opaque-parameter constructor for the triangle `ContainerData` (avoids any `whnf` unfolding of
`triPoly`/`triSideChain`). -/
private noncomputable def mk_tri_container_opaque {k : ℕ} (hk : 3 ≤ k) {ℓ : ℝ}
    (hℓp : 0 < ℓ) (hℓgt : 11 / 4 < ℓ) (hℓ_lt : ℓ < k)
    (P : Finset Pt) (C Q : List Pt) (L : Fin 3 → List Pt)
    (E0 Eb Hsum : ℝ)
    (hcard : P.card = Tnum k - 1)
    (hsep : Set.Pairwise (P : Set Pt) (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri ℓ)
    (hE0_nn : 0 ≤ E0) (hE0_lt2 : E0 < 2)
    (hsat : ∀ q ∈ stdTri ℓ, ∃ p ∈ P, dist q p < 1)
    (hC_eq_std : C = [stdV0 ℓ, stdV1 ℓ, stdV2 ℓ])
    (hC_len : C.length = 3)
    (hC_sub : C.toFinset ⊆ P)
    (hC_get : ∀ (r : ℕ) (hr : r < C.length), C[r]'hr = triCorner ℓ ⟨r, by omega⟩)
    (hQlen : Q.length = 3 * k)
    (hQ_sub : Q.toFinset ⊆ P) (hstar : StarPoly (triCenter ℓ) Q)
    (hVin : ∀ p ∈ P, p ∈ starRegion (triCenter ℓ) Q)
    (hnobd : ∀ p ∈ P \ Q.toFinset, ∀ e ∈ polyEdgeSet Q, p ∉ edgeInt e)
    (hLlen : ∀ r : Fin 3, (L r).length = k + 1)
    (hBlen : ∀ r : Fin 3, (botChain (P.image (toHoriz (triCorner ℓ r) (triCorner ℓ (triNext r)) ℓ))).length = k + 1)
    (hfL : ∀ (r : Fin 3) (m : ℕ) (hm : m < k + 1),
      toHoriz (triCorner ℓ r) (triCorner ℓ (triNext r)) ℓ ((L r)[m]'(by rw [hLlen r]; exact hm)) =
        (botChain (P.image (toHoriz (triCorner ℓ r) (triCorner ℓ (triNext r)) ℓ)))[m]'(by rw [hBlen r]; exact hm))
    (hfirst : ∀ r : Fin 3, (L r)[0]'(by rw [hLlen r]; omega) = triCorner ℓ r)
    (hQ_at : ∀ (r : Fin 3) (j : ℕ) (hj : j < k),
      Q[r.val * k + j]'(by rw [hQlen]; have := r.isLt; nlinarith) = (L r)[j]'(by rw [hLlen r]; omega) ∧
      Q[(r.val * k + j + 1) % Q.length]'(Nat.mod_lt _ (by rw [hQlen]; omega)) = (L r)[j + 1]'(by rw [hLlen r]; omega))
    (hEb_nn : 0 ≤ Eb) (hEb_le : Eb ≤ E0) (hHsum_nn : 0 ≤ Hsum)
    (hHsum_def : Hsum =
      (∑ j : Fin k, (toHoriz (triCorner ℓ 0) (triCorner ℓ (triNext 0)) ℓ ((L 0)[j.val]'(by rw [hLlen 0]; omega))) 1) +
      (∑ j : Fin k, (toHoriz (triCorner ℓ 1) (triCorner ℓ (triNext 1)) ℓ ((L 1)[j.val]'(by rw [hLlen 1]; omega))) 1) +
      (∑ j : Fin k, (toHoriz (triCorner ℓ 2) (triCorner ℓ (triNext 2)) ℓ ((L 2)[j.val]'(by rw [hLlen 2]; omega))) 1))
    (hEb_ge : 2 * (Real.sqrt 3 - 1) * Hsum ≤ Eb)
    (hper_le : polyPerim Q - 3 * ℓ ≤ 2 * (2 - Real.sqrt 3) * Hsum)
    (hbudg : 4 * polySignedArea Q / Real.sqrt 3 - (2 * (P.card : ℝ) - (Q.length : ℝ) - 2) =
      E0 - Eb - (polyPerim Q - (Q.length : ℝ)))
    (hlink_lt : ∀ i : Fin Q.length, dist Q[i] Q[nextFin i] < Real.sqrt 3) :
    ContainerData :=
  { isRhom := false, k := k, hk := hk, ℓ := ℓ, hℓ_pos := hℓp, hℓ_gt := hℓgt, hℓ_lt := hℓ_lt
    V := P, hsep := hsep, M := triCenter ℓ, C := C, hC_eq := hC_eq_std, hC_len := hC_len
    hC_sub := hC_sub, container := stdTri ℓ
    hcontainer_eq := by rw [stdTri_eq_convexHull hℓp, hC_eq_std]; congr 1; ext x; simp
    hV_sub_container := hsub, hsat := hsat
    Q := Q, hQ_len := by rw [hC_len, hQlen], hQ_sub := hQ_sub, hstar := hstar
    hV_in_star := hVin, hno_bdry_int := hnobd
    hQ_corners := fun r hr => by
      have hr3 : r < 3 := by omega
      rw [hC_get r hr]
      exact (list_get_eq (Nat.add_zero (r * k)).symm).trans ((hQ_at ⟨r, hr3⟩ 0 (by omega)).1.trans (hfirst ⟨r, hr3⟩))
    hside_len := fun r hr => by
      have hr3 : r < 3 := by omega
      rw [hC_get r hr, hC_get ((r + 1) % C.length) _]
      have hnxt : (⟨(r + 1) % C.length, by rw [hC_len]; exact Nat.mod_lt _ (by omega)⟩ : Fin 3) = triNext ⟨r, hr3⟩ :=
        Fin.ext (by simp [triNext, hC_len])
      rw [hnxt]; exact triCorner_distSq ℓ ⟨r, hr3⟩
    hside_y_nn := fun r hr p hp => by
      have hr3 : r < 3 := by omega
      rw [hC_get r hr, hC_get ((r + 1) % C.length) _]
      have hnxt : (⟨(r + 1) % C.length, by rw [hC_len]; exact Nat.mod_lt _ (by omega)⟩ : Fin 3) = triNext ⟨r, hr3⟩ :=
        Fin.ext (by simp [triNext, hC_len])
      rw [hnxt, toHoriz_triCorner_eq_triAlign hℓp]
      exact (triAlign_mem_stdTri ⟨r, hr3⟩ (hsub hp)).1
    hside_chain_x_lt := fun r hr j hj => by
      have hr3 : r < 3 := by omega
      let rF : Fin 3 := ⟨r, hr3⟩
      have hAB := hQ_at rF j hj
      exact chain_x_lt_from_botChain hℓp
        (hC_get r hr)
        ((hC_get ((r + 1) % C.length) _).trans (congrArg (triCorner ℓ) (Fin.ext (by simp [triNext, hC_len, rF]))))
        (triCorner_distSq ℓ rF) hsep
        (fun p hp => by rw [toHoriz_triCorner_eq_triAlign hℓp]; exact (triAlign_mem_stdTri rF (hsub hp)).1)
        hj (hBlen rF)
        (by rw [hAB.1]; exact hfL rF j (by omega))
        (by rw [hAB.2]; exact hfL rF (j + 1) (by omega))
        (fun p hp _ => by
          rw [toHoriz_triCorner_eq_triAlign hℓp]
          have hm := mem_stdTri_x_bounds (triAlign_mem_stdTri rF (hsub hp))
          exact ⟨hm.2.1, hm.2.2.2.1⟩)
    hlink_lt_sqrt3 := hlink_lt, E0 := E0, Eb := Eb, Hsum := Hsum
    hE0_nn := hE0_nn, hE0_lt2 := hE0_lt2, hEb_nn := hEb_nn, hEb_le := hEb_le, hHsum_nn := hHsum_nn
    hHsum_eq := hHsum_def.trans (sum_fin_heights_tri (by omega) hC_len (by rw [hC_len, hQlen]) hLlen hC_get
      (fun r j hj => (hQ_at r j hj).1))
    hEb_ge_Hsum := hEb_ge
    hperim_le_Hsum := by rw [hC_len]; norm_num; linarith only [hper_le]
    hbudget_poly := hbudg
    hV_card := hcard }

set_option maxHeartbeats 400000 in
/-- Package the triangle case (`C_0 = C_1 = C_2 = k + 1`) into `ContainerData`. -/
private noncomputable def build_tri_container_aux {k : ℕ} (hk : 3 ≤ k) {ℓ : ℝ} (hℓ_lt : ℓ < k)
    {P : Finset Pt} (hcard : P.card = Tnum k - 1)
    (hsep : Set.Pairwise (P : Set Pt) (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri ℓ)
    (hV0 : stdV0 ℓ ∈ P) (hV1 : stdV1 ℓ ∈ P) (hV2 : stdV2 ℓ ∈ P)
    (hC0 : triSideCount ℓ P 0 = k + 1) (hC1 : triSideCount ℓ P 1 = k + 1) (hC2 : triSideCount ℓ P 2 = k + 1)
    (F H DG : Fin 3 → ℝ)
    (hside : ∀ r : Fin 3,
      H r = ∑ j : Fin (triSideChain ℓ P r).length,
        (toHoriz (triCorner ℓ r) (triCorner ℓ (triNext r)) ℓ (triSideChain ℓ P r)[j]) 1 ∧
      0 ≤ H r ∧ (Real.sqrt 3 - 1) * H r ≤ F r ∧ DG r ≤ 2 * (2 - Real.sqrt 3) * H r ∧
      ∑ j : Fin ((triSideChain ℓ P r).length - 1),
        dist ((triSideChain ℓ P r)[j.val]'(by omega)) ((triSideChain ℓ P r)[j.val + 1]'(by omega)) = ℓ + DG r)
    (hQ_area : 4 * polySignedArea (triPoly ℓ P) / Real.sqrt 3 =
      ℓ ^ 2 - (2 * (F 0 + F 1 + F 2) + (DG 0 + DG 1 + DG 2)))
    (hQ_perim : polyPerim (triPoly ℓ P) = 3 * ℓ + (DG 0 + DG 1 + DG 2))
    (hEb_le : 2 * (F 0 + F 1 + F 2) ≤ triSurplus ℓ P.card) :
    ContainerData := by
  have hbc := counterexample_basic hk hℓ_lt hcard hsep hsub
  have hℓp : 0 < ℓ := hbc.1; have hℓgt : 11 / 4 < ℓ := hbc.2.2.2.2.2.2.1; have hℓ2 : 2 ≤ ℓ := by linarith only [hℓgt]
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs31 : 0 < Real.sqrt 3 - 1 := by nlinarith only [h3, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hb := fun r => triSideChain_basic hℓ2 hsep hsub hV0 hV1 hV2 r
  have hLlen : ∀ r : Fin 3, (triSideChain ℓ P r).length = k + 1 := fun r => by
    fin_cases r
    · exact hC0
    · exact hC1
    · exact hC2
  have hQlen : (triPoly ℓ P).length = 3 * k := by
    rw [triPoly_length, hLlen 0, hLlen 1, hLlen 2]; omega
  have hQ_edge := (triPoly_indexing hℓ2 hsep hsub hV0 hV1 hV2).2
  have hsp := triPoly_starPoly hℓ2 hsep hsub hV0 hV1 hV2
  have hF_nn : ∀ r : Fin 3, 0 ≤ F r := fun r => by nlinarith only [(hside r).2.1, (hside r).2.2.1, hs31]
  have hH_eq_k : ∀ r : Fin 3, H r = ∑ j : Fin k,
      (toHoriz (triCorner ℓ r) (triCorner ℓ (triNext r)) ℓ ((triSideChain ℓ P r)[j.val]'(by rw [hLlen r]; omega))) 1 := by
    intro r
    refine ((hside r).1).trans ?_
    refine (sum_fin_congr_len (hLlen r) _
      (fun j : Fin (k + 1) => (toHoriz (triCorner ℓ r) (triCorner ℓ (triNext r)) ℓ ((triSideChain ℓ P r)[j.val]'(by rw [hLlen r]; exact j.isLt))) 1)
      (fun _ _ _ => rfl)).trans ?_
    rw [Fin.sum_univ_castSucc]
    have hlast0 : (toHoriz (triCorner ℓ r) (triCorner ℓ (triNext r)) ℓ ((triSideChain ℓ P r)[k]'(by rw [hLlen r]; omega))) 1 = 0 := by
      rw [show (triSideChain ℓ P r)[k]'(by rw [hLlen r]; omega) =
          (triSideChain ℓ P r)[(triSideChain ℓ P r).length - 1]'(by rw [hLlen r]; omega) from list_get_eq (by rw [hLlen r]; omega),
          (hb r).2.2.2.2.2.1, toHoriz_V hℓp (triCorner_distSq ℓ r)]; simp
    simp only [Fin.val_last]; rw [hlast0, add_zero]; rfl
  have hlink_lt : ∀ i : Fin (triPoly ℓ P).length, dist (triPoly ℓ P)[i] (triPoly ℓ P)[nextFin i] < Real.sqrt 3 := by
    intro i
    have hside_lt : ∀ (r : Fin 3) (j : ℕ) (hj : j < k),
        dist ((triSideChain ℓ P r)[j]'(by rw [hLlen r]; omega)) ((triSideChain ℓ P r)[j + 1]'(by rw [hLlen r]; omega)) < Real.sqrt 3 := by
      intro r j hj
      have hFr_lt : 2 * F r < 2 := by
        have h0 := hF_nn 0; have h1 := hF_nn 1; have h2 := hF_nn 2
        have hlt2 := hbc.2.2.2.1
        fin_cases r
        · change 2 * F 0 < 2; linarith only [h0, h1, h2, hEb_le, hlt2]
        · change 2 * F 1 < 2; linarith only [h0, h1, h2, hEb_le, hlt2]
        · change 2 * F 2 < 2; linarith only [h0, h1, h2, hEb_le, hlt2]
      have hHr_lt : (Real.sqrt 3 - 1) * H r < 1 := by linarith only [(hside r).2.2.1, hFr_lt]
      have hDG_lt : DG r < Real.sqrt 3 - 1 := by
        have hcoef : 2 * (2 - Real.sqrt 3) = (Real.sqrt 3 - 1) * (Real.sqrt 3 - 1) := by nlinarith only [h3]
        nlinarith only [(hside r).2.2.2.1, hcoef, hHr_lt, hs31]
      have hsum_k : ∑ m : Fin k, dist ((triSideChain ℓ P r)[m.val]'(by rw [hLlen r]; omega))
          ((triSideChain ℓ P r)[m.val + 1]'(by rw [hLlen r]; omega)) = ℓ + DG r := by
        have heq_k : k = (triSideChain ℓ P r).length - 1 := by rw [hLlen r]; omega
        exact (sum_fin_congr_len heq_k _ _ (fun _ _ _ => rfl)).trans (hside r).2.2.2.2
      exact link_lt_sqrt3_of_sum_le hℓ_lt hDG_lt (hLlen r) (fun m hm => by
        have hcc := (hb r).2.2.2.2.2.2 m (m + 1) (by rw [hLlen r]; omega) (by rw [hLlen r]; omega) (by omega)
        have hne : (triSideChain ℓ P r)[m]'(by rw [hLlen r]; omega) ≠ (triSideChain ℓ P r)[m + 1]'(by rw [hLlen r]; omega) := fun h => by
          rw [h] at hcc; unfold cross2 at hcc; linarith
        exact hsep ((hb r).2.2.2.1 m (by rw [hLlen r]; omega)) ((hb r).2.2.2.1 (m + 1) (by rw [hLlen r]; omega)) hne)
        hsum_k j hj
    have hge := hQ_edge i
    have hL0 := hLlen 0; have hL1 := hLlen 1; have hL2 := hLlen 2
    by_cases h0 : i.val < (triSideChain ℓ P 0).length - 1
    · rw [(hge.1 h0).1, (hge.1 h0).2]; exact hside_lt 0 i.val (by omega)
    · by_cases h1 : i.val < (triSideChain ℓ P 0).length - 1 + ((triSideChain ℓ P 1).length - 1)
      · rw [(hge.2.1 (by omega) h1).1, (hge.2.1 (by omega) h1).2]
        exact hside_lt 1 (i.val - ((triSideChain ℓ P 0).length - 1)) (by omega)
      · rw [(hge.2.2 (by omega)).1, (hge.2.2 (by omega)).2]
        exact hside_lt 2 (i.val - ((triSideChain ℓ P 0).length - 1) - ((triSideChain ℓ P 1).length - 1))
          (by have := i.isLt; omega)
  have hQ_at : ∀ (r : Fin 3) (j : ℕ) (hj : j < k),
      (triPoly ℓ P)[r.val * k + j]'(by rw [hQlen]; have := r.isLt; nlinarith) = (triSideChain ℓ P r)[j]'(by rw [hLlen r]; omega) ∧
      (triPoly ℓ P)[(r.val * k + j + 1) % (triPoly ℓ P).length]'(Nat.mod_lt _ (by rw [hQlen]; omega)) =
        (triSideChain ℓ P r)[j + 1]'(by rw [hLlen r]; omega) := by
    intro r j hj
    have hL0 := hLlen 0; have hL1 := hLlen 1; have hL2 := hLlen 2
    fin_cases r
    · have hlt : 0 * k + j < (triPoly ℓ P).length := by rw [hQlen]; omega
      have hge := (hQ_edge ⟨0 * k + j, hlt⟩).1 (by dsimp only; omega)
      exact ⟨hge.1.trans (list_get_eq (by dsimp only; omega)), hge.2.trans (list_get_eq (by dsimp only; omega))⟩
    · have hlt : 1 * k + j < (triPoly ℓ P).length := by rw [hQlen]; omega
      have hge := (hQ_edge ⟨1 * k + j, hlt⟩).2.1 (by dsimp only; omega) (by dsimp only; omega)
      exact ⟨hge.1.trans (list_get_eq (by dsimp only; omega)), hge.2.trans (list_get_eq (by dsimp only; omega))⟩
    · have hlt : 2 * k + j < (triPoly ℓ P).length := by rw [hQlen]; omega
      have hge := (hQ_edge ⟨2 * k + j, hlt⟩).2.2 (by dsimp only; omega)
      exact ⟨hge.1.trans (list_get_eq (by dsimp only; omega)), hge.2.trans (list_get_eq (by dsimp only; omega))⟩
  exact mk_tri_container_opaque hk hℓp hℓgt hℓ_lt P [stdV0 ℓ, stdV1 ℓ, stdV2 ℓ] (triPoly ℓ P) (triSideChain ℓ P)
    (triSurplus ℓ P.card) (2 * (F 0 + F 1 + F 2)) (H 0 + H 1 + H 2)
    hcard hsep hsub hbc.2.1 hbc.2.2.2.1 hbc.2.2.2.2.2.2.2 rfl (by simp)
    (fun x hx => by
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption)
    (fun r hr => by
      have hr3 : r < 3 := by simp at hr; exact hr
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> rfl)
    hQlen hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2 hLlen
    (fun r => by rw [← (hb r).1, hLlen r])
    (fun r m hm => (hb r).2.2.1 m (by rw [hLlen r]; exact hm))
    (fun r => (hb r).2.2.2.2.1) hQ_at
    (by have h0 := hF_nn 0; have h1 := hF_nn 1; have h2 := hF_nn 2; linarith only [h0, h1, h2])
    hEb_le
    (by have h0 := (hside 0).2.1; have h1 := (hside 1).2.1; have h2 := (hside 2).2.1; linarith only [h0, h1, h2])
    (by rw [hH_eq_k 0, hH_eq_k 1, hH_eq_k 2])
    (by have h0 := (hside 0).2.2.1; have h1 := (hside 1).2.2.1; have h2 := (hside 2).2.2.1; linarith only [h0, h1, h2])
    (by have h0 := (hside 0).2.2.2.1; have h1 := (hside 1).2.2.2.1; have h2 := (hside 2).2.2.2.1; rw [hQ_perim]; linarith only [h0, h1, h2])
    (by rw [hQ_area, hQ_perim]; unfold triSurplus; ring)
    hlink_lt

private noncomputable def build_tri_container {k : ℕ} (hk : 3 ≤ k) {ℓ : ℝ} (hℓ_lt : ℓ < k)
    {P : Finset Pt} (hcard : P.card = Tnum k - 1)
    (hsep : Set.Pairwise (P : Set Pt) (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri ℓ)
    (hV0 : stdV0 ℓ ∈ P) (hV1 : stdV1 ℓ ∈ P) (hV2 : stdV2 ℓ ∈ P)
    (hC0 : triSideCount ℓ P 0 = k + 1) (hC1 : triSideCount ℓ P 1 = k + 1) (hC2 : triSideCount ℓ P 2 = k + 1) :
    ContainerData :=
  let hℓ2 : 2 ≤ ℓ := by linarith only [(counterexample_basic hk hℓ_lt hcard hsep hsub).2.2.2.2.2.2.1]
  let hap := triPoly_area_perim hℓ2 hsep hsub hV0 hV1 hV2
  let hs := hap.choose_spec.choose_spec.choose_spec
  build_tri_container_aux hk hℓ_lt hcard hsep hsub hV0 hV1 hV2 hC0 hC1 hC2
    hap.choose hap.choose_spec.choose hap.choose_spec.choose_spec.choose
    hs.1 hs.2.1 hs.2.2.1 hs.2.2.2

/-- Master Section 2.1 theorem: ANY putative counterexample (`k ≥ 3`, `ℓ < k`, `P.card = Tnum k - 1`,
`P ⊆ stdTri ℓ`) yields a valid unified `ContainerData` (either `stdTri ℓ` or `stdRhom ℓ`). -/
noncomputable def build_container_data {k : ℕ} (hk : 3 ≤ k) {ℓ : ℝ} (hℓ_lt : ℓ < k)
    {P : Finset Pt} (hcard : P.card = Tnum k - 1)
    (hsep : Set.Pairwise (P : Set Pt) (fun x y => 1 ≤ dist x y))
    (hsub : (P : Set Pt) ⊆ stdTri ℓ) : ContainerData := by
  have hex := occupy_all_corners hk hℓ_lt hcard hsep hsub
  let P' := hex.choose
  have ⟨hcard', hsep', hsub', hV0, hV1, hV2⟩ :
      P'.card = Tnum k - 1 ∧ Set.Pairwise (P' : Set Pt) (fun x y => 1 ≤ dist x y) ∧
      (P' : Set Pt) ⊆ stdTri ℓ ∧ stdV0 ℓ ∈ P' ∧ stdV1 ℓ ∈ P' ∧ stdV2 ℓ ∈ P' := hex.choose_spec
  have hcnt := lemma_counts hk hℓ_lt hcard' hsep' hsub' hV0 hV1 hV2
  by_cases hall : triSideCount ℓ P' 0 = k + 1 ∧ triSideCount ℓ P' 1 = k + 1 ∧ triSideCount ℓ P' 2 = k + 1
  · exact build_tri_container hk hℓ_lt hcard' hsep' hsub' hV0 hV1 hV2 hall.1 hall.2.1 hall.2.2
  · have hex_k : ∃ r₀ : Fin 3, triSideCount ℓ P' r₀ = k := by
      rcases hcnt.1 0 with h0 | h0; exact ⟨0, h0⟩
      rcases hcnt.1 1 with h1 | h1; exact ⟨1, h1⟩
      rcases hcnt.1 2 with h2 | h2; exact ⟨2, h2⟩
      exact absurd ⟨h0, h1, h2⟩ hall
    let r₀ : Fin 3 := hex_k.choose
    have hr0 : triSideCount ℓ P' r₀ = k := hex_k.choose_spec
    have hℓp : 0 < ℓ := (counterexample_basic hk hℓ_lt hcard' hsep' hsub').1
    set P'' := P'.image (triAlign ℓ r₀)
    have hcard'' : P''.card = Tnum k - 1 := by rw [Finset.card_image_of_injective _ (triAlign_inj ℓ r₀), hcard']
    have hsep'' : Set.Pairwise (P'' : Set Pt) (fun x y => 1 ≤ dist x y) := by
      intro x hx y hy hxy; simp only [P'', Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
      rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb', rfl⟩
      rw [triAlign_dist]; exact hsep' ha hb' (fun h => hxy (congrArg _ h))
    have hsub'' : (P'' : Set Pt) ⊆ stdTri ℓ := fun x hx => by
      simp only [P'', Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
      rcases hx with ⟨a, ha, rfl⟩; exact triAlign_mem_stdTri r₀ (hsub' ha)
    have hV_all'' : stdV0 ℓ ∈ P'' ∧ stdV1 ℓ ∈ P'' ∧ stdV2 ℓ ∈ P'' := by
      have hC : ∀ s : Fin 3, triCorner ℓ s ∈ P' := fun s => by
        fin_cases s
        · simpa using hV0
        · simpa using hV1
        · simpa using hV2
      have him : ∀ s : Fin 3, triAlign ℓ r₀ (triCorner ℓ s) ∈ P'' := fun s => Finset.mem_image_of_mem _ (hC s)
      have hV_rot : ∀ r : Fin 3, stdV0 ℓ ∈ P'.image (triAlign ℓ r) ∧ stdV1 ℓ ∈ P'.image (triAlign ℓ r) ∧ stdV2 ℓ ∈ P'.image (triAlign ℓ r) := by
        intro r
        have him' : ∀ s : Fin 3, triAlign ℓ r (triCorner ℓ s) ∈ P'.image (triAlign ℓ r) := fun s => Finset.mem_image_of_mem _ (hC s)
        fin_cases r
        · exact ⟨him' 0, him' 1, him' 2⟩
        · exact ⟨by simpa [triAlign, rot120Tri_stdV1, rot120Tri_stdV2] using him' 1,
                 by simpa [triAlign, rot120Tri_stdV2, rot120Tri_stdV0] using him' 2,
                 by simpa [triAlign, rot120Tri_stdV0, rot120Tri_stdV1] using him' 0⟩
        · exact ⟨by simpa [triAlign, rot120Tri_stdV2] using him' 2,
                 by simpa [triAlign, rot120Tri_stdV0] using him' 0,
                 by simpa [triAlign, rot120Tri_stdV1] using him' 1⟩
      exact hV_rot r₀
    have hC_shift : ∀ s : Fin 3,
        triSideCount ℓ P'' s = triSideCount ℓ P' ⟨(r₀.val + s.val) % 3, Nat.mod_lt _ (by omega)⟩ := by
      intro s; rw [triSideCount_eq_card hℓp, triSideCount_eq_card hℓp]
      have hcomp_gen : ∀ (r s : Fin 3) (p : Pt), triAlign ℓ s (triAlign ℓ r p) =
          triAlign ℓ ⟨(r.val + s.val) % 3, Nat.mod_lt _ (by omega)⟩ p := fun r s p => by
        fin_cases r <;> fin_cases s <;> dsimp only [triAlign] <;> simp only [rot120Tri_cube]
      have hcomp := hcomp_gen r₀ s
      have hfilt : P''.filter (fun p => (triAlign ℓ s p) 1 < 1 / 2) =
          (P'.filter (fun p => (triAlign ℓ ⟨(r₀.val + s.val) % 3, Nat.mod_lt _ (by omega)⟩ p) 1 < 1 / 2)).image (triAlign ℓ r₀) := by
        ext q; simp only [P'', Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨p, hp, rfl⟩, hq⟩; exact ⟨p, ⟨hp, by rwa [← hcomp p]⟩, rfl⟩
        · rintro ⟨p, ⟨hp, hq⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, by rwa [hcomp p]⟩
      rw [hfilt, Finset.card_image_of_injective _ (triAlign_inj ℓ r₀)]
    have hC0'' : triSideCount ℓ P'' 0 = k := by
      rw [hC_shift 0]
      have heq0 : (⟨(r₀.val + (0 : Fin 3).val) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = r₀ :=
        Fin.ext (by simp [Nat.mod_eq_of_lt r₀.isLt])
      rw [heq0, hr0]
    have hC1'' : triSideCount ℓ P'' 1 = k + 1 := by
      let r1 : Fin 3 := ⟨(r₀.val + (1 : Fin 3).val) % 3, Nat.mod_lt _ (by omega)⟩
      have hne : r₀ ≠ r1 := fun h => by have := congrArg Fin.val h; dsimp only [r1] at this; simp at this; omega
      have h1 : 2 * k + 1 ≤ triSideCount ℓ P' r₀ + triSideCount ℓ P' r1 := hcnt.2 r₀ r1 hne
      have h2 : triSideCount ℓ P' r1 = k ∨ triSideCount ℓ P' r1 = k + 1 := hcnt.1 r1
      rw [hC_shift 1]; change triSideCount ℓ P' r1 = k + 1; omega
    have hC2'' : triSideCount ℓ P'' 2 = k + 1 := by
      let r2 : Fin 3 := ⟨(r₀.val + (2 : Fin 3).val) % 3, Nat.mod_lt _ (by omega)⟩
      have hne : r₀ ≠ r2 := fun h => by have := congrArg Fin.val h; dsimp only [r2] at this; simp at this; omega
      have h1 : 2 * k + 1 ≤ triSideCount ℓ P' r₀ + triSideCount ℓ P' r2 := hcnt.2 r₀ r2 hne
      have h2 : triSideCount ℓ P' r2 = k ∨ triSideCount ℓ P' r2 = k + 1 := hcnt.1 r2
      rw [hC_shift 2]; change triSideCount ℓ P' r2 = k + 1; omega
    exact build_rhom_container hk hℓ_lt hcard'' hsep'' hsub'' hV_all''.1 hV_all''.2.1 hV_all''.2.2 hC0'' hC1'' hC2''

end Conjectures.ArxivProblems.TriangularMinusOneAux
