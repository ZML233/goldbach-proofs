import Conjectures.ArxivProblems.TriangularMinusOne.ExcessTwoStrip

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 6.4 (`ExcessTwo`):
- Local 7-link helpers (`nbr7`, `nbr7_inj`, `nbr7_adj_iff`, `nbr7_opp_of_radial`).
- **Lemma 6.5 (`no_nonadj_7755`)**: on a `HomotopyDiskPlane` with underlying `PhysPlane` having
  `(7, 7, 5, 5)` exceptional vertices `{u₁, u₂, v₁, v₂}` and edges `u₁ ~ v₁`, `u₂ ~ v₂`,
  we MUST have `u₁ ~ u₂`!
- **Proposition 6.6 (`prop_p2` and `prop_p2_glued`)**: complete classification of `totalP = 2`
  into **Fan `(8, 5, 5)`** or **Zigzag `(7, 7, 5, 5)`** (with physicality of the central
  vertices and 4 zigzag triangles on `gluedPhysPlane`).

Following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1), Section 6.4.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section ExcessTwo

variable {D V : Type*}

/-! ### Part 1: Local 7-link helpers on `SimplePlaneTri D V` -/

private lemma asym7W_bounds (i : Fin 7) : 0 ≤ asym7W i ∧ asym7W i ≤ 8 := by
  fin_cases i <;> decide

private lemma asym7W_0 : asym7W 0 = 0 := by decide
private lemma asym7W_1 : asym7W 1 = 2 := by decide
private lemma asym7W_2 : asym7W 2 = 6 := by decide
private lemma asym7W_3 : asym7W 3 = 8 := by decide
private lemma asym7W_4 : asym7W 4 = 8 := by decide
private lemma asym7W_5 : asym7W 5 = 6 := by decide
private lemma asym7W_6 : asym7W 6 = 2 := by decide

private lemma asym7W_ge_three_of_ne (i : Fin 7) (h0 : i ≠ 0) (h1 : i ≠ 1) (h6 : i ≠ 6) :
    3 ≤ asym7W i := by
  fin_cases i <;> simp_all [asym7W]

private lemma asym7W_ge_two_of_ne0 (i : Fin 7) (h0 : i ≠ 0) : 2 ≤ asym7W i := by
  fin_cases i <;> simp_all [asym7W]

private lemma asym7W_le_six_of_ne34 (i : Fin 7) (h3 : i ≠ 3) (h4 : i ≠ 4) :
    asym7W i ≤ 6 := by
  fin_cases i <;> simp_all [asym7W]

private lemma asym7W_in_set (i : Fin 7) : asym7W i ∈ ({0, 2, 3, 6, 8} : Finset ℤ) := by
  fin_cases i <;> decide

private lemma fin7_add6_add1 (i : Fin 7) : (i + 6) + 1 = i := by fin_cases i <;> decide
private lemma fin7_add3_add4 (i : Fin 7) : (3 : Fin 7) + (i + 4) = i := by fin_cases i <;> decide
private lemma fin7_add4_add3 (i : Fin 7) : (i + 4) + 3 = i := by fin_cases i <;> decide
private lemma fin7_no_tri (i j k : Fin 7)
    (h1 : j = i + 1 ∨ j = i + 6) (h2 : k = j + 1 ∨ k = j + 6) (h3 : i = k + 1 ∨ i = k + 6) :
    False := by revert i j k; decide
private lemma asym7_edge_bg_one (i i' : Fin 7) (h : i' = i + 1 ∨ i' = i + 6) :
    asym7W i + 3 - 3 - asym7W i' ≤ 6 := by revert i i'; decide
private lemma fin7_25_not_adj (a b : Fin 7)
    (ha : a = 5 ∨ a = 2) (hb : b = 5 ∨ b = 2) (h : b = a + 1 ∨ b = a + 6) : False := by
  revert a b; decide
private lemma asym7W_eq8_iff (i : Fin 7) (h : asym7W i = 8) : i = 3 ∨ i = 4 := by
  revert i; decide
private lemma asym7_i0_ne2_eq8 (i₀ i : Fin 7)
    (h0 : i₀ = 5 ∨ i₀ = 2) (hi : i = i₀ + 1 ∨ i = i₀ + 6) (hne2 : asym7W i ≠ 2) :
    asym7W i = 8 := by revert i₀ i; decide
private lemma fin7_i0_adj_ge3 (i₀ i i' : Fin 7)
    (h0 : i₀ = 5 ∨ i₀ = 2) (hi : i = i₀ + 1 ∨ i = i₀ + 6) (h8 : asym7W i = 8)
    (hi' : i' = i + 1 ∨ i' = i + 6) : 3 ≤ asym7W i' := by
  revert i₀ i i'; decide
private lemma fin7_add6_ne (i : Fin 7) : i + 6 ≠ i := by revert i; decide
private lemma fin7_add1_ne (i : Fin 7) : i + 1 ≠ i := by revert i; decide
private lemma fin7_cross_B_not_adj (i₀ a b : Fin 7)
    (h0 : i₀ = 5 ∨ i₀ = 2) (ha : a = i₀ + 1 ∨ a = i₀ + 6) (hb : b = i₀ + 1 ∨ b = i₀ + 6)
    (hab : b = a + 1 ∨ b = a + 6) : False := by
  revert i₀ a b; decide
private lemma vert_rotV_iter_local (T : DartTri D V) (n : ℕ) (d : D) :
    T.vert (T.rotV^[n] d) = T.vert d := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', T.vert_rotV, ih]
private lemma rotV_pow_deg_local (G : PlaneTri D V) (d : D) :
    G.T.rotV^[G.deg (G.T.vert d)] d = d := by
  have hc : ∀ n : ℕ, ∀ x : D, G.T.rotV^[n] (G.T.rotVInv^[n] x) = x := fun n => by
    induction n with
    | zero => intro _; rfl
    | succ m ihm =>
      intro x; rw [Function.iterate_succ_apply' G.T.rotVInv, Function.iterate_succ_apply G.T.rotV, G.T.rotV_rotVInv, ihm]
  have h := congrArg (G.T.rotV^[G.deg (G.T.vert d)]) (rotVInv_pow_deg G d)
  rw [hc] at h; exact h.symm
private lemma rotV_trans_local (G : PlaneTri D V) (d₁ d₂ : D) (hv : G.T.vert d₁ = G.T.vert d₂) :
    ∃ k < G.deg (G.T.vert d₁), G.T.rotV^[k] d₁ = d₂ := by
  obtain ⟨r, hr, hreq⟩ := rotVInv_trans G d₂ d₁ hv.symm
  have hc : ∀ n : ℕ, ∀ x : D, G.T.rotV^[n] (G.T.rotVInv^[n] x) = x := fun n => by
    induction n with
    | zero => intro _; rfl
    | succ m ihm =>
      intro x; rw [Function.iterate_succ_apply' G.T.rotVInv, Function.iterate_succ_apply G.T.rotV, G.T.rotV_rotVInv, ihm]
  refine ⟨r, by rw [hv]; exact hr, ?_⟩
  rw [← hreq, hc r d₂]

private lemma rotVInv_iter_mod (G : PlaneTri D V) (d : D) (n : ℕ) :
    G.T.rotVInv^[n] d = G.T.rotVInv^[n % G.deg (G.T.vert d)] d := by
  have hpow : ∀ q : ℕ, G.T.rotVInv^[q * G.deg (G.T.vert d)] d = d := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, rotVInv_pow_deg G d, ih]
  have hdiv : n = n % G.deg (G.T.vert d) + (n / G.deg (G.T.vert d)) * G.deg (G.T.vert d) := by
    have := Nat.div_add_mod n (G.deg (G.T.vert d)); rw [mul_comm] at this; omega
  conv_lhs => rw [hdiv, Function.iterate_add_apply, hpow]

private lemma rotVInv_add_fin7 (G : PlaneTri D V) {u : V} (hdu : G.deg u = 7)
    {e₀ : D} (he0 : G.T.vert e₀ = u) (i j : Fin 7) :
    G.T.rotVInv^[i.val] (G.T.rotVInv^[j.val] e₀) = G.T.rotVInv^[(i + j).val] e₀ := by
  rw [← Function.iterate_add_apply, rotVInv_iter_mod G e₀ (i.val + j.val), he0, hdu]
  rfl

/-- The `i`-th neighbor in CW (`rotVInv`) order around a degree-7 vertex, starting at `e₀`. -/
def nbr7 (T : DartTri D V) (e₀ : D) (i : Fin 7) : V :=
  T.head (T.rotVInv^[i.val] e₀)

lemma nbr7_ne_center (G : SimplePlaneTri D V) {u : V} {e₀ : D}
    (he0 : G.T.vert e₀ = u) (i : Fin 7) : nbr7 G.T e₀ i ≠ u := fun h => by
  have hv : G.T.vert (G.T.rotVInv^[i.val] e₀) = u := by rw [vert_rotVInv_iter, he0]
  exact G.no_loop _ (hv.trans h.symm)

lemma nbr7_inj (G : SimplePlaneTri D V) {u : V} (hdu : G.deg u = 7)
    {e₀ : D} (he0 : G.T.vert e₀ = u) : Function.Injective (nbr7 G.T e₀) := by
  intro i j hij
  have hv1 : G.T.vert (G.T.rotVInv^[i.val] e₀) = u := by rw [vert_rotVInv_iter, he0]
  have hv2 : G.T.vert (G.T.rotVInv^[j.val] e₀) = u := by rw [vert_rotVInv_iter, he0]
  have hdeq : G.T.rotVInv^[i.val] e₀ = G.T.rotVInv^[j.val] e₀ :=
    G.no_parallel _ _ (hv1.trans hv2.symm) hij
  by_contra hne
  have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have hstep : G.T.rotVInv^[j.val - i.val] (G.T.rotVInv^[i.val] e₀) = G.T.rotVInv^[i.val] e₀ := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), hdeq]
    exact rotVInv_inj_lt G.toPlaneTri _ (by omega) (by rw [hv1, hdu]; omega) hstep
  · have hstep : G.T.rotVInv^[i.val - j.val] (G.T.rotVInv^[j.val] e₀) = G.T.rotVInv^[j.val] e₀ := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt), ← hdeq]
    exact rotVInv_inj_lt G.toPlaneTri _ (by omega) (by rw [hv2, hdu]; omega) hstep

private lemma nbr7_adj_center (G : SimplePlaneTri D V) {u : V} {e₀ : D}
    (he0 : G.T.vert e₀ = u) (i : Fin 7) : G.toPlaneTri.adj u (nbr7 G.T e₀ i) :=
  ⟨G.T.rotVInv^[i.val] e₀, by rw [vert_rotVInv_iter, he0], rfl⟩

private lemma adj_center_iff_nbr7 (G : SimplePlaneTri D V) {u : V} (hdu : G.deg u = 7)
    {e₀ : D} (he0 : G.T.vert e₀ = u) (x : V) :
    G.toPlaneTri.adj u x ↔ ∃ i : Fin 7, nbr7 G.T e₀ i = x := by
  constructor
  · rintro ⟨d, hdv, hdh⟩
    obtain ⟨k, hk, hkeq⟩ := rotVInv_trans G.toPlaneTri e₀ d (he0.trans hdv.symm)
    rw [he0, hdu] at hk
    exact ⟨⟨k, hk⟩, by unfold nbr7; rw [hkeq]; exact hdh⟩
  · rintro ⟨i, rfl⟩; exact nbr7_adj_center G he0 i

lemma oppRight_eq_nbr7 (G : SimplePlaneTri D V) {u : V} (hdu : G.deg u = 7)
    {e₀ : D} (he0 : G.T.vert e₀ = u) (i : Fin 7) :
    G.toPlaneTri.oppRight (G.T.rotVInv^[i.val] e₀) = nbr7 G.T e₀ (i + 1) := by
  have h1 : G.toPlaneTri.oppRight (G.T.rotVInv^[i.val] e₀) =
      G.T.head (G.T.rotVInv (G.T.rotVInv^[i.val] e₀)) := by
    unfold PlaneTri.oppRight DartTri.rotVInv DartTri.head
    rw [← G.T.vert_nextF]; rfl
  rw [h1]
  have h2 : G.T.rotVInv (G.T.rotVInv^[i.val] e₀) = G.T.rotVInv^[(1 + i).val] e₀ :=
    rotVInv_add_fin7 G.toPlaneTri hdu he0 1 i
  rw [h2, add_comm (1 : Fin 7) i]; rfl

lemma oppLeft_eq_nbr7 (G : SimplePlaneTri D V) {u : V} (hdu : G.deg u = 7)
    {e₀ : D} (he0 : G.T.vert e₀ = u) (i : Fin 7) :
    G.toPlaneTri.oppLeft (G.T.rotVInv^[i.val] e₀) = nbr7 G.T e₀ (i + 6) := by
  have h1 : G.toPlaneTri.oppLeft (G.T.rotVInv^[i.val] e₀) =
      G.T.head (G.T.rotV (G.T.rotVInv^[i.val] e₀)) := by
    unfold PlaneTri.oppLeft DartTri.rotV DartTri.head; rw [G.T.twin_invol]
  rw [h1]
  have h2 : G.T.rotVInv (G.T.rotVInv^[(i + 6).val] e₀) = G.T.rotVInv^[i.val] e₀ := by
    have := rotVInv_add_fin7 G.toPlaneTri hdu he0 1 (i + 6)
    have hsum : (1 : Fin 7) + (i + 6) = i := by fin_cases i <;> decide
    rwa [hsum] at this
  have h3 : G.T.rotV (G.T.rotVInv^[i.val] e₀) = G.T.rotVInv^[(i + 6).val] e₀ := by
    rw [← h2, G.T.rotV_rotVInv]
  rw [h3]; rfl

lemma nbr7_adj_iff (G : SimplePlaneTri D V) {u : V} (hdu : G.deg u = 7)
    {e₀ : D} (he0 : G.T.vert e₀ = u) (i j : Fin 7) :
    G.toPlaneTri.adj (nbr7 G.T e₀ i) (nbr7 G.T e₀ j) ↔ j = i + 1 ∨ j = i + 6 := by
  constructor
  · intro hij
    have hL := oppLeft_eq_nbr7 G hdu he0 i
    have hR := oppRight_eq_nbr7 G hdu he0 i
    have hor := G.common_nbr_of_adj_eq_opp (by rw [vert_rotVInv_iter, he0] : G.T.vert (G.T.rotVInv^[i.val] e₀) = u) rfl
      (nbr7_adj_center G he0 j) hij
    rcases hor with h | h
    · right; exact nbr7_inj G hdu he0 (h.trans hL)
    · left; exact nbr7_inj G hdu he0 (h.trans hR)
  · rintro (rfl | rfl)
    · rw [← oppRight_eq_nbr7 G hdu he0 i]; exact G.toPlaneTri.adj_head_oppRight _
    · rw [← oppLeft_eq_nbr7 G hdu he0 i]; exact G.toPlaneTri.adj_head_oppLeft _

lemma oppLeft_twin (G : PlaneTri D V) (d : D) :
    G.oppLeft (G.T.twin d) = G.oppRight d := rfl

lemma oppRight_twin (G : PlaneTri D V) (d : D) :
    G.oppRight (G.T.twin d) = G.oppLeft d := by
  unfold PlaneTri.oppRight PlaneTri.oppLeft; rw [G.T.twin_invol]

private lemma oppRight_eq_head_rotVInv (G : PlaneTri D V) (d : D) :
    G.oppRight d = G.T.head (G.T.rotVInv d) := by
  unfold PlaneTri.oppRight DartTri.rotVInv DartTri.head; rw [← G.T.vert_nextF]; rfl

private lemma oppLeft_eq_head_rotV (G : PlaneTri D V) (d : D) :
    G.oppLeft d = G.T.head (G.T.rotV d) := by
  unfold PlaneTri.oppLeft DartTri.rotV DartTri.head; rw [G.T.twin_invol]

/-! ### Part 2: Lemma 6.5 (`no_nonadj_7755`) — `u₁ ~ u₂` -/

private lemma face_bound_asym (w1 w2 w3 : ℤ) (h1 : w1 ∈ ({0, 2, 3, 6, 8} : Finset ℤ))
    (h2 : w2 ∈ ({0, 2, 3, 6, 8} : Finset ℤ)) (h3 : w3 = 3) :
    w1 + w2 - 2 * w3 ≤ 12 ∧ w1 + w3 - 2 * w2 ≤ 12 ∧ w2 + w3 - 2 * w1 ≤ 12 := by
  subst h3
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl | rfl <;> omega

set_option maxHeartbeats 800000 in
/-- **Lemma 6.5 (`opp`)** of Wang–Yue–Zeng (arXiv:2612.21789v1):
on a `HomotopyDiskPlane` with underlying `PhysPlane` whose exceptional vertices are exactly
`{u₁, u₂, v₁, v₂}` of degrees `(7, 7, 5, 5)` with `u₁ ~ v₁` and `u₂ ~ v₂`, we MUST have
`u₁ ~ u₂`! -/
theorem no_nonadj_7755 (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri)
    (u₁ u₂ v₁ v₂ : V)
    (hu12 : u₁ ≠ u₂) (hu1v1 : u₁ ≠ v₁) (hu1v2 : u₁ ≠ v₂)
    (hu2v1 : u₂ ≠ v₁) (hu2v2 : u₂ ≠ v₂) (hv12 : v₁ ≠ v₂)
    (hdu1 : G.deg u₁ = 7) (hdu2 : G.deg u₂ = 7) (hdv1 : G.deg v₁ = 5) (hdv2 : G.deg v₂ = 5)
    (honly : ∀ w : V, G.deg w ≠ 6 → w = u₁ ∨ w = u₂ ∨ w = v₁ ∨ w = v₂)
    (e₁ e₂ : D) (he1v : G.T.vert e₁ = u₁) (he1h : G.T.head e₁ = v₁)
    (he2v : G.T.vert e₂ = u₂) (he2h : G.T.head e₂ = v₂) :
    G.toPlaneTri.adj u₁ u₂ := by
  by_contra hno12
  set T := G.T
  have hdeg_eq : ∀ w : V, G_p.deg w = G.deg w := fun w => by rw [PlaneTri.deg, PlaneTri.deg, hG]
  have hT_eq : G_p.T = G.T := by rw [PlaneTri.T, PlaneTri.T, hG]
  have hdeg5 : ∀ w : V, 5 ≤ G_p.deg w := fun w => by
    by_cases h6 : G_p.deg w = 6; · omega
    rcases honly w (by rwa [← hdeg_eq]) with rfl | rfl | rfl | rfl <;> (rw [hdeg_eq]; omega)
  have hdeg4 : ∀ w : V, 4 ≤ G_p.deg w := fun w => by have := hdeg5 w; omega
  let hGS : SimplePlaneTri D V := G_p.toSimplePlaneTri
  have hnbr1_inj := nbr7_inj hGS (u := u₁) (e₀ := e₁) (by rw [hdeg_eq]; exact hdu1) (by rw [hT_eq]; exact he1v)
  have hnbr2_inj := nbr7_inj hGS (u := u₂) (e₀ := e₂) (by rw [hdeg_eq]; exact hdu2) (by rw [hT_eq]; exact he2v)
  have hnbr1_adj_u1 := nbr7_adj_center hGS (u := u₁) (e₀ := e₁) (by rw [hT_eq]; exact he1v)
  have hnbr2_adj_u2 := nbr7_adj_center hGS (u := u₂) (e₀ := e₂) (by rw [hT_eq]; exact he2v)
  have hnbr1_ne_u1 := nbr7_ne_center hGS (u := u₁) (e₀ := e₁) (by rw [hT_eq]; exact he1v)
  have hnbr2_ne_u2 := nbr7_ne_center hGS (u := u₂) (e₀ := e₂) (by rw [hT_eq]; exact he2v)
  have hadj1_iff : ∀ x, G_p.toPlaneTri.adj u₁ x ↔ ∃ i : Fin 7, nbr7 G_p.T e₁ i = x :=
    adj_center_iff_nbr7 hGS (u := u₁) (e₀ := e₁) (by rw [hdeg_eq]; exact hdu1) (by rw [hT_eq]; exact he1v)
  have hadj2_iff : ∀ x, G_p.toPlaneTri.adj u₂ x ↔ ∃ i : Fin 7, nbr7 G_p.T e₂ i = x :=
    adj_center_iff_nbr7 hGS (u := u₂) (e₀ := e₂) (by rw [hdeg_eq]; exact hdu2) (by rw [hT_eq]; exact he2v)
  have hnbr1_chord := nbr7_adj_iff hGS (u := u₁) (e₀ := e₁) (by rw [hdeg_eq]; exact hdu1) (by rw [hT_eq]; exact he1v)
  have hnbr2_chord := nbr7_adj_iff hGS (u := u₂) (e₀ := e₂) (by rw [hdeg_eq]; exact hdu2) (by rw [hT_eq]; exact he2v)
  have hnbr1_0 : nbr7 G_p.T e₁ 0 = v₁ := by unfold nbr7; rw [hT_eq]; exact he1h
  have hnbr2_0 : nbr7 G_p.T e₂ 0 = v₂ := by unfold nbr7; rw [hT_eq]; exact he2h
  have hno12_p : ¬ G_p.toPlaneTri.adj u₁ u₂ := by rwa [← hG]
  have hu1_not_nbr2 : ∀ j : Fin 7, nbr7 G_p.T e₂ j ≠ u₁ := fun j h =>
    hno12_p (G_p.toPlaneTri.adj_symm ((hadj2_iff u₁).mpr ⟨j, h⟩))
  have hu2_not_nbr1 : ∀ i : Fin 7, nbr7 G_p.T e₁ i ≠ u₂ := fun i h =>
    hno12_p ((hadj1_iff u₂).mpr ⟨i, h⟩)
  -- Helper: weight `W x` assigned by a star around `u₁` and `u₂` (well-defined whenever `N(u₁) ∩ N(u₂)` only hits `6`-weights!):
  let W : V → ℤ := fun x =>
    if x = u₁ ∨ x = u₂ then 10
    else if h1 : ∃ i : Fin 7, nbr7 G_p.T e₁ i = x then asym7W h1.choose
    else if h2 : ∃ j : Fin 7, nbr7 G_p.T e₂ j = x then asym7W h2.choose
    else 3
  have hW_u1 : W u₁ = 10 := by dsimp only [W]; simp
  have hW_u2 : W u₂ = 10 := by dsimp only [W]; simp
  have hW_n1 : ∀ i : Fin 7, W (nbr7 G_p.T e₁ i) = asym7W i := fun i => by
    have hne : ¬ (nbr7 G_p.T e₁ i = u₁ ∨ nbr7 G_p.T e₁ i = u₂) := by
      rintro (h | h); exact hnbr1_ne_u1 i h; exact hu2_not_nbr1 i h
    have hex : ∃ k : Fin 7, nbr7 G_p.T e₁ k = nbr7 G_p.T e₁ i := ⟨i, rfl⟩
    dsimp only [W]; rw [ite_eq_right hne, dite_eq_left_of_eq_true (eq_true hex)]
    exact congrArg asym7W (hnbr1_inj hex.choose_spec)
  have hW_n2 : ∀ j : Fin 7,
      (∀ i : Fin 7, nbr7 G_p.T e₁ i = nbr7 G_p.T e₂ j → asym7W i = asym7W j) →
      W (nbr7 G_p.T e₂ j) = asym7W j := fun j hagree => by
    have hne : ¬ (nbr7 G_p.T e₂ j = u₁ ∨ nbr7 G_p.T e₂ j = u₂) := by
      rintro (h | h); exact hu1_not_nbr2 j h; exact hnbr2_ne_u2 j h
    dsimp only [W]; rw [ite_eq_right hne]
    by_cases h1 : ∃ i : Fin 7, nbr7 G_p.T e₁ i = nbr7 G_p.T e₂ j
    · rw [dite_eq_left_of_eq_true (eq_true h1)]; exact hagree h1.choose h1.choose_spec
    · have h2 : ∃ k : Fin 7, nbr7 G_p.T e₂ k = nbr7 G_p.T e₂ j := ⟨j, rfl⟩
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
      exact congrArg asym7W (hnbr2_inj h2.choose_spec)
  have hW_bg : ∀ x : V, x ≠ u₁ → x ≠ u₂ →
      (∀ i : Fin 7, nbr7 G_p.T e₁ i ≠ x) → (∀ j : Fin 7, nbr7 G_p.T e₂ j ≠ x) → W x = 3 := by
    intro x h1 h2 hn1 hn2
    dsimp only [W]
    rw [ite_eq_right (by rintro (h | h); exact h1 h; exact h2 h),
        dite_eq_right_of_eq_false (eq_false (by rintro ⟨i, hi⟩; exact hn1 i hi)),
        dite_eq_right_of_eq_false (eq_false (by rintro ⟨j, hj⟩; exact hn2 j hj))]
  have hW_bounds : ∀ x : V, 0 ≤ W x ∧ W x ≤ 10 := fun x => by
    dsimp only [W]; split_ifs with hx h1 h2
    · exact ⟨by norm_num, by norm_num⟩
    · have := asym7W_bounds h1.choose; omega
    · have := asym7W_bounds h2.choose; omega
    · exact ⟨by norm_num, by norm_num⟩
  have hW_ne10_of_ne : ∀ x : V, x ≠ u₁ → x ≠ u₂ → W x ∈ ({0, 2, 3, 6, 8} : Finset ℤ) := fun x hx1 hx2 => by
    dsimp only [W]
    rw [ite_eq_right (by rintro (h | h); exact hx1 h; exact hx2 h)]
    split_ifs with h1 h2
    · exact asym7W_in_set h1.choose
    · exact asym7W_in_set h2.choose
    · simp
  have hW_in_set : ∀ x : V, W x ∈ ({0, 2, 3, 6, 8, 10} : Finset ℤ) := fun x => by
    by_cases hx1 : x = u₁; · subst hx1; rw [hW_u1]; simp
    by_cases hx2 : x = u₂; · subst hx2; rw [hW_u2]; simp
    have h := hW_ne10_of_ne x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; tauto
  have hW_sigma : ∀ (hagree : ∀ i j : Fin 7, nbr7 G_p.T e₁ i = nbr7 G_p.T e₂ j → asym7W i = asym7W j),
      G_p.toPlaneTri.sigma (fun x => (W x : ℝ)) = 20 := fun hagree => by
    have hsub : ({u₁, u₂, v₁, v₂} : Finset V) ⊆ G_p.suppV := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      by_contra hnot; have h6 := G_p.deg_eq_six_of_notMem w hnot; rw [hdeg_eq] at h6
      rcases hw with rfl | rfl | rfl | rfl <;> omega
    have heq_s : G_p.toPlaneTri.sigma (fun x => (W x : ℝ)) =
        ∑ w ∈ ({u₁, u₂, v₁, v₂} : Finset V), (W w : ℝ) * (G_p.toPlaneTri.defc w : ℝ) := by
      unfold PlaneTri.sigma; symm
      refine Finset.sum_subset hsub fun w _ hw => ?_
      have h6 : G.deg w = 6 := by
        by_contra hne; rcases honly w hne with rfl | rfl | rfl | rfl <;> exact hw (by simp)
      unfold PlaneTri.defc; rw [hdeg_eq, h6]; norm_num
    rw [heq_s, Finset.sum_insert (by simp [hu12, hu1v1, hu1v2]),
        Finset.sum_insert (by simp [hu2v1, hu2v2]),
        Finset.sum_insert (by simp [hv12]), Finset.sum_singleton]
    have hwv1 : W v₁ = 0 := by rw [← hnbr1_0, hW_n1, asym7W_0]
    have hwv2 : W v₂ = 0 := by rw [← hnbr2_0, hW_n2 0 (fun i hi => hagree i 0 hi), asym7W_0]
    rw [hW_u1, hW_u2, hwv1, hwv2]
    unfold PlaneTri.defc; rw [hdeg_eq, hdeg_eq, hdeg_eq, hdeg_eq, hdu1, hdu2, hdv1, hdv2]
    norm_num
  -- Helper to contradict `weight_lt_scaled (m := 6)`:
  have hcontra : (∀ i j : Fin 7, nbr7 G_p.T e₁ i = nbr7 G_p.T e₂ j → asym7W i = asym7W j) →
      (∀ d : D, W (G_p.T.vert d) + W (G_p.T.head d) - 2 * W (G_p.toPlaneTri.oppLeft d) ≤ 12) →
      (∀ d : D, W (G_p.T.vert d) + W (G_p.T.head d) - W (G_p.toPlaneTri.oppLeft d) - W (G_p.toPlaneTri.oppRight d) ≤ 6) →
      (∀ x ∈ G_p.wallV, max 0 (W x - W (G_p.wNext x)) + max 0 (W x - W (G_p.wPrev x)) ≤ 14) →
      False := fun hagree hf he hw => by
    have hlt := G_p.weight_lt_scaled (m := 6) (by norm_num) (fun x => (W x : ℝ))
      (fun d => by
        unfold PlaneTri.faceExpr; dsimp only
        have h : ((W (G_p.T.vert d) + W (G_p.T.head d) - 2 * W (G_p.toPlaneTri.oppLeft d) : ℤ) : ℝ) ≤ 12 := by
          exact_mod_cast hf d
        push_cast at h; linarith)
      (fun d => by
        unfold PlaneTri.edgeExpr; dsimp only
        have h : ((W (G_p.T.vert d) + W (G_p.T.head d) - W (G_p.toPlaneTri.oppLeft d) - W (G_p.toPlaneTri.oppRight d) : ℤ) : ℝ) ≤ 6 := by
          exact_mod_cast he d
        push_cast at h; linarith)
      (fun x hx => by
        have h := hw x hx
        have hcast : max (0 : ℝ) ((W x : ℝ) - (W (G_p.wNext x) : ℝ)) +
            max (0 : ℝ) ((W x : ℝ) - (W (G_p.wPrev x) : ℝ)) =
            ((max 0 (W x - W (G_p.wNext x)) + max 0 (W x - W (G_p.wPrev x)) : ℤ) : ℝ) := by
          push_cast; rfl
        rw [hcast]
        have hr : ((max 0 (W x - W (G_p.wNext x)) + max 0 (W x - W (G_p.wPrev x)) : ℤ) : ℝ) ≤ 14 := by exact_mod_cast h
        linarith)
    rw [hW_sigma hagree] at hlt; norm_num at hlt
  -- Helper: radial face and edge checks around `u₁` / `u₂` using `asym7_ineqs`:
  have hface_u : ∀ (e₀ : D) (uc : V), G_p.T.vert e₀ = uc → G_p.deg uc = 7 → W uc = 10 →
      (∀ i : Fin 7, W (nbr7 G_p.T e₀ i) = asym7W i) →
      ∀ (a b c : V), (a = uc ∨ b = uc ∨ c = uc) → G_p.toPlaneTri.isFace a b c →
        W a + W b - 2 * W c ≤ 12 := by
    intro e₀ uc he0 hduc hWuc hWn a b c hor hf
    have hcyc : ∀ x y z : V, G_p.toPlaneTri.isFace x y z → x = uc →
        W x + W y - 2 * W z ≤ 12 ∧ W y + W z - 2 * W x ≤ 12 ∧ W z + W x - 2 * W y ≤ 12 := by
      rintro x y z ⟨d, hd1, hd2, hd3⟩ rfl
      obtain ⟨k, hk, hkeq⟩ := rotVInv_trans G_p.toPlaneTri e₀ d (he0.trans hd1.symm)
      rw [he0, hduc] at hk
      set i : Fin 7 := ⟨k, hk⟩
      have hy : y = nbr7 G_p.T e₀ i := by rw [← hd2, ← hkeq]; rfl
      have hz : z = nbr7 G_p.T e₀ (i + 6) := by
        rw [← hd3, ← hkeq]; exact oppLeft_eq_nbr7 hGS hduc he0 i
      have hbi := asym7W_bounds i
      have hbi6 := asym7W_bounds (i + 6)
      have hq := (asym7_ineqs (i + 6)).2.1
      have hsucc : (i + 6) + 1 = i := fin7_add6_add1 i
      rw [hsucc] at hq
      rw [hWuc, hy, hz, hWn, hWn]
      have hm1 : min (asym7W (i + 6)) (asym7W i) ≤ asym7W i := min_le_right _ _
      have hm2 : min (asym7W (i + 6)) (asym7W i) ≤ asym7W (i + 6) := min_le_left _ _
      refine ⟨by omega, by omega, by omega⟩
    rcases hor with rfl | rfl | rfl
    · exact (hcyc a b c hf rfl).1
    · exact (hcyc b c a (G_p.toPlaneTri.isFace_cyc hf) rfl).2.2
    · exact (hcyc c a b (G_p.toPlaneTri.isFace_cyc (G_p.toPlaneTri.isFace_cyc hf)) rfl).2.1
  have hedge_u_rad : ∀ (e₀ : D) (uc : V), G_p.T.vert e₀ = uc → G_p.deg uc = 7 → W uc = 10 →
      (∀ i : Fin 7, W (nbr7 G_p.T e₀ i) = asym7W i) →
      ∀ (d : D), (G_p.T.vert d = uc ∨ G_p.T.head d = uc) →
        W (G_p.T.vert d) + W (G_p.T.head d) - W (G_p.toPlaneTri.oppLeft d) - W (G_p.toPlaneTri.oppRight d) ≤ 6 := by
    intro e₀ uc he0 hduc hWuc hWn d hor
    have haux : ∀ d' : D, G_p.T.vert d' = uc →
        W (G_p.T.vert d') + W (G_p.T.head d') - W (G_p.toPlaneTri.oppLeft d') - W (G_p.toPlaneTri.oppRight d') ≤ 6 := by
      intro d' hd'
      obtain ⟨k, hk, hkeq⟩ := rotVInv_trans G_p.toPlaneTri e₀ d' (he0.trans hd'.symm)
      rw [he0, hduc] at hk
      set i : Fin 7 := ⟨k, hk⟩
      rw [hd', hWuc, ← hkeq]
      change 10 + W (nbr7 G_p.T e₀ i) - W (G_p.toPlaneTri.oppLeft (G_p.T.rotVInv^[i.val] e₀)) -
        W (G_p.toPlaneTri.oppRight (G_p.T.rotVInv^[i.val] e₀)) ≤ 6
      rw [oppLeft_eq_nbr7 hGS hduc he0 i, oppRight_eq_nbr7 hGS hduc he0 i, hWn, hWn, hWn]
      exact (asym7_ineqs i).1
    rcases hor with hv | hh
    · exact haux d hv
    · have := haux (G_p.T.twin d) hh
      have ht1 : G_p.T.head (G_p.T.twin d) = G_p.T.vert d := by unfold DartTri.head; rw [G_p.T.twin_invol]
      rw [ht1, oppLeft_twin, oppRight_twin] at this
      change W (G_p.T.head d) + W (G_p.T.vert d) - _ - _ ≤ 6 at this; omega
  have hedge_u_rim : ∀ (e₀ : D) (uc : V), G_p.T.vert e₀ = uc → G_p.deg uc = 7 → W uc = 10 →
      (∀ i : Fin 7, W (nbr7 G_p.T e₀ i) = asym7W i) →
      ∀ (d : D) (i j : Fin 7), G_p.T.vert d = nbr7 G_p.T e₀ i → G_p.T.head d = nbr7 G_p.T e₀ j →
        W (G_p.T.vert d) + W (G_p.T.head d) - W (G_p.toPlaneTri.oppLeft d) - W (G_p.toPlaneTri.oppRight d) ≤ 6 := by
    intro e₀ uc he0 hduc hWuc hWn d i j hv hh
    have huc_opp : G_p.toPlaneTri.oppLeft d = uc ∨ G_p.toPlaneTri.oppRight d = uc := by
      have hor := G_p.common_nbr_of_adj_eq_opp hv hh
        (G_p.toPlaneTri.adj_symm (nbr7_adj_center hGS he0 i))
        (G_p.toPlaneTri.adj_symm (nbr7_adj_center hGS he0 j))
      exact hor.imp Eq.symm Eq.symm
    have hi_le : asym7W i ≤ 8 := (asym7W_bounds i).2
    have hj_le : asym7W j ≤ 8 := (asym7W_bounds j).2
    have hnnL := (hW_bounds (G_p.toPlaneTri.oppLeft d)).1
    have hnnR := (hW_bounds (G_p.toPlaneTri.oppRight d)).1
    rw [hv, hh, hWn, hWn]
    rcases huc_opp with hL | hR
    · rw [hL, hWuc]; omega
    · rw [hR, hWuc]; omega
  -- Helper: wall drop at `u₁` / `u₂` using `asym7_ineqs.4`:
  have hwall_u : ∀ (e₀ : D) (uc : V), G_p.T.vert e₀ = uc → G_p.deg uc = 7 → W uc = 10 →
      (∀ i : Fin 7, W (nbr7 G_p.T e₀ i) = asym7W i) →
      uc ∈ G_p.wallV →
      max 0 (W uc - W (G_p.wNext uc)) + max 0 (W uc - W (G_p.wPrev uc)) ≤ 14 := by
    intro e₀ uc he0 hduc hWuc hWn huc_w
    obtain ⟨dw, hdwv, hdwp, hdwn, _, _⟩ := G_p.wall_three_sectors uc huc_w
    obtain ⟨k, hk, hkeq⟩ := rotVInv_trans G_p.toPlaneTri e₀ dw (he0.trans hdwv.symm)
    rw [he0, hduc] at hk
    set i : Fin 7 := ⟨k, hk⟩
    have hp : G_p.wPrev uc = nbr7 G_p.T e₀ i := by rw [← hdwp, ← hkeq]; rfl
    have hrot3_eq : G_p.T.rotV^[3] (G_p.T.rotVInv^[i.val] e₀) = G_p.T.rotVInv^[(i + 4).val] e₀ := by
      have h1 : G_p.T.rotVInv^[3] (G_p.T.rotVInv^[(i + 4).val] e₀) = G_p.T.rotVInv^[i.val] e₀ := by
        have := rotVInv_add_fin7 G_p.toPlaneTri hduc he0 3 (i + 4)
        have hsum : (3 : Fin 7) + (i + 4) = i := fin7_add3_add4 i
        rwa [hsum] at this
      have hc : ∀ n : ℕ, ∀ x : D, G_p.T.rotV^[n] (G_p.T.rotVInv^[n] x) = x := fun n => by
        induction n with | zero => intro _; rfl | succ m ihm =>
          intro x; rw [Function.iterate_succ_apply' G_p.T.rotVInv, Function.iterate_succ_apply G_p.T.rotV, G_p.T.rotV_rotVInv, ihm]
      rw [← h1, hc 3]
    have hn : G_p.wNext uc = nbr7 G_p.T e₀ (i + 4) := by rw [← hdwn, ← hkeq, hrot3_eq]; rfl
    rw [hWuc, hp, hn, hWn, hWn]
    have hq := (asym7_ineqs (i + 4)).2.2.2
    have hsum : (i + 4) + 3 = i := fin7_add4_add3 i
    rw [hsum] at hq
    unfold posDrop at hq; omega
  -- Take a shortest path `P` from `u₁` to `u₂` and apply `lemma_strip`:
  obtain ⟨P, hP⟩ := exists_shortest_path_of_homotopy G hu12
  have hP_ge2 : 2 ≤ P.length := by
    by_contra hlt
    have h1 : P.length = 1 := by have := List.length_pos_of_ne_nil hP.1.1; omega
    have hgl : P.getLast hP.1.1 = P[0]'(by omega) := by rw [List.getLast_eq_getElem hP.1.1]; congr 1; omega
    have hh : T.head (P[0]'(by omega)) = u₂ := by rw [← hP.2.2.1]; unfold dartPathEnd; rw [hgl]
    exact hno12 ⟨P[0]'(by omega), hP.2.1, hh⟩
  obtain ⟨hP_no_v12, _, _, hP_gaps⟩ := lemma_strip G u₁ u₂ v₁ v₂ hu12 hu1v1 hu1v2 hu2v1 hu2v2 hv12
    hdu1 hdu2 hdv1 hdv2 honly e₁ e₂ he1v he1h he2v he2h P hP
  by_cases hL3 : 3 ≤ P.length
  · -- ### Case A: `3 ≤ P.length`
    have hdisj : ∀ i j : Fin 7, nbr7 G_p.T e₁ i ≠ nbr7 G_p.T e₂ j := fun i j heq => by
      obtain ⟨da, ha1, ha2⟩ := hnbr1_adj_u1 i
      obtain ⟨db, hb1, hb2⟩ := G_p.toPlaneTri.adj_symm (hnbr2_adj_u2 j)
      have heq' : nbr7 T e₁ i = nbr7 T e₂ j := by rwa [show T = G_p.T from hT_eq.symm]
      rw [hT_eq] at ha1 ha2 hb1 hb2
      have hQ : DartPath T [da, db] := ⟨by simp, fun ⟨t, ht⟩ => by
        have ht0 : t = 0 := by simp at ht; omega
        subst ht0; exact ha2.trans (heq'.trans hb1.symm)⟩
      have := hP.2.2.2 [da, db] hQ ha1 hb2
      simp at this; omega
    have hagree : ∀ i j : Fin 7, nbr7 G_p.T e₁ i = nbr7 G_p.T e₂ j → asym7W i = asym7W j :=
      fun i j h => absurd h (hdisj i j)
    have hcross_only : ∀ i j : Fin 7, G_p.toPlaneTri.adj (nbr7 G_p.T e₁ i) (nbr7 G_p.T e₂ j) →
        (i = 5 ∧ j = 5) ∨ (i = 2 ∧ j = 2) := by
      intro i j hij
      obtain ⟨da, ha1, ha2⟩ := hnbr1_adj_u1 i
      obtain ⟨dm, hm1, hm2⟩ := hij
      obtain ⟨db, hb1, hb2⟩ := G_p.toPlaneTri.adj_symm (hnbr2_adj_u2 j)
      rw [hT_eq] at ha1 ha2 hm1 hm2 hb1 hb2
      have hQdp : DartPath T [da, dm, db] := ⟨by simp, fun ⟨t, ht⟩ => by
        rcases (by simp at ht; omega : t = 0 ∨ t = 1) with rfl | rfl
        · exact ha2.trans hm1.symm
        · exact hm2.trans hb1.symm⟩
      have hQlen_le := hP.2.2.2 [da, dm, db] hQdp ha1 hb2
      have hQ_short : IsShortestDartPath T u₁ u₂ [da, dm, db] :=
        ⟨hQdp, ha1, hb2, fun R hR hRs hRe => by
          have := hP.2.2.2 R hR hRs hRe; simp at hQlen_le ⊢; omega⟩
      obtain ⟨_, _, _, hQ_gaps⟩ := lemma_strip G u₁ u₂ v₁ v₂ hu12 hu1v1 hu1v2 hu2v1 hu2v2 hv12
        hdu1 hdu2 hdv1 hdv2 honly e₁ e₂ he1v he1h he2v he2h [da, dm, db] hQ_short
      have hda_eq : da = G_p.T.rotVInv^[i.val] e₁ :=
        hGS.no_parallel da _ (by rw [hT_eq]; rw [ha1, vert_rotVInv_iter, he1v])
          (by rw [hT_eq]; exact ha2)
      have htdb_eq : G_p.T.twin db = G_p.T.rotVInv^[j.val] e₂ :=
        hGS.no_parallel (G_p.T.twin db) _
          (by change G_p.T.head db = _; rw [hT_eq, hb2, vert_rotVInv_iter, he2v])
          (by unfold DartTri.head; rw [G_p.T.twin_invol, hT_eq]; exact hb1)
      have hgl : ([da, dm, db] : List D).getLast hQdp.1 = db := rfl
      rcases hQ_gaps with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
      · left
        have hi5 : i = 5 := by
          have h1 : G_p.T.rotVInv^[5] e₁ = G_p.T.rotVInv^[i.val] e₁ := by
            rw [← hda_eq]; simpa [hT_eq] using hg1
          exact hnbr1_inj (by unfold nbr7; exact congrArg G_p.T.head h1.symm)
        have hj5 : j = 5 := by
          rw [hgl, ← hT_eq] at hg2
          have h2 := congrArg (G_p.T.rotVInv^[5]) hg2
          rw [← Function.iterate_add_apply, show 5 + 2 = G_p.deg (G_p.T.vert (G_p.T.twin db)) by
            rw [hdeg_eq, hT_eq, show T.vert (T.twin db) = u₂ from hb2, hdu2], rotVInv_pow_deg] at h2
          rw [htdb_eq] at h2
          exact hnbr2_inj (by unfold nbr7; exact congrArg G_p.T.head h2)
        exact ⟨hi5, hj5⟩
      · right
        have hi2 : i = 2 := by
          have h1 : G_p.T.rotVInv^[2] e₁ = G_p.T.rotVInv^[i.val] e₁ := by
            rw [← hda_eq]; simpa [hT_eq] using hg1
          exact hnbr1_inj (by unfold nbr7; exact congrArg G_p.T.head h1.symm)
        have hj2 : j = 2 := by
          rw [hgl, ← hT_eq] at hg2
          have h2 := congrArg (G_p.T.rotVInv^[2]) hg2
          rw [← Function.iterate_add_apply, show 2 + 5 = G_p.deg (G_p.T.vert (G_p.T.twin db)) by
            rw [hdeg_eq, hT_eq, show T.vert (T.twin db) = u₂ from hb2, hdu2], rotVInv_pow_deg] at h2
          rw [htdb_eq] at h2
          exact hnbr2_inj (by unfold nbr7; exact congrArg G_p.T.head h2)
        exact ⟨hi2, hj2⟩
    have hWn1 := hW_n1
    have hWn2 : ∀ j : Fin 7, W (nbr7 G_p.T e₂ j) = asym7W j := fun j => hW_n2 j (fun i hi => absurd hi (hdisj i j))
    apply hcontra hagree
    · intro d
      by_cases hu : G_p.T.vert d = u₁ ∨ G_p.T.head d = u₁ ∨ G_p.toPlaneTri.oppLeft d = u₁
      · exact hface_u e₁ u₁ (by rwa [hT_eq]) (by rwa [hdeg_eq]) hW_u1 hWn1 _ _ _ hu ⟨d, rfl, rfl, rfl⟩
      by_cases hu2 : G_p.T.vert d = u₂ ∨ G_p.T.head d = u₂ ∨ G_p.toPlaneTri.oppLeft d = u₂
      · exact hface_u e₂ u₂ (by rwa [hT_eq]) (by rwa [hdeg_eq]) hW_u2 hWn2 _ _ _ hu2 ⟨d, rfl, rfl, rfl⟩
      push Not at hu hu2
      have hv_ok := hW_ne10_of_ne _ hu.1 hu2.1
      have hh_ok := hW_ne10_of_ne _ hu.2.1 hu2.2.1
      have ho_ok := hW_ne10_of_ne _ hu.2.2 hu2.2.2
      -- If at least one is `3`, `face_bound_asym` finishes immediately; else all 3 lie in `N(u₁) ∪ N(u₂)` (so some cross-edge forces two `6`s)!
      by_cases h3 : W (G_p.T.vert d) = 3 ∨ W (G_p.T.head d) = 3 ∨ W (G_p.toPlaneTri.oppLeft d) = 3
      · rcases h3 with h3 | h3 | h3
        · have := (face_bound_asym _ _ _ hh_ok ho_ok h3).2.1; linarith
        · have := (face_bound_asym _ _ _ hv_ok ho_ok h3).2.1; linarith
        · exact (face_bound_asym _ _ _ hv_ok hh_ok h3).1
      · push Not at h3
        have hmem_12 : ∀ x : V, W x ≠ 3 → x ≠ u₁ → x ≠ u₂ →
            (∃ i : Fin 7, nbr7 G_p.T e₁ i = x) ∨ (∃ j : Fin 7, nbr7 G_p.T e₂ j = x) := by
          intro x hx3 hx1 hx2; by_contra hnone; push Not at hnone; exact hx3 (hW_bg x hx1 hx2 hnone.1 hnone.2)
        have hno_tri_1 : ∀ i j k : Fin 7, G_p.toPlaneTri.adj (nbr7 G_p.T e₁ i) (nbr7 G_p.T e₁ j) →
            G_p.toPlaneTri.adj (nbr7 G_p.T e₁ j) (nbr7 G_p.T e₁ k) →
            G_p.toPlaneTri.adj (nbr7 G_p.T e₁ k) (nbr7 G_p.T e₁ i) → False := fun i j k h1 h2 h3' =>
          fin7_no_tri i j k ((hnbr1_chord i j).mp h1) ((hnbr1_chord j k).mp h2) ((hnbr1_chord k i).mp h3')
        have hno_tri_2 : ∀ i j k : Fin 7, G_p.toPlaneTri.adj (nbr7 G_p.T e₂ i) (nbr7 G_p.T e₂ j) →
            G_p.toPlaneTri.adj (nbr7 G_p.T e₂ j) (nbr7 G_p.T e₂ k) →
            G_p.toPlaneTri.adj (nbr7 G_p.T e₂ k) (nbr7 G_p.T e₂ i) → False := fun i j k h1 h2 h3' =>
          fin7_no_tri i j k ((hnbr2_chord i j).mp h1) ((hnbr2_chord j k).mp h2) ((hnbr2_chord k i).mp h3')
        have h12 := G_p.toPlaneTri.adj_symm (show G_p.toPlaneTri.adj (G_p.T.head d) (G_p.T.vert d) from G_p.toPlaneTri.adj_symm ⟨d, rfl, rfl⟩)
        have h23 := G_p.toPlaneTri.adj_head_oppLeft d
        have h31 := G_p.toPlaneTri.adj_symm (G_p.toPlaneTri.adj_vert_oppLeft d)
        rcases hmem_12 _ h3.1 hu.1 hu2.1 with ⟨i1, hi1⟩ | ⟨j1, hj1⟩ <;>
        rcases hmem_12 _ h3.2.1 hu.2.1 hu2.2.1 with ⟨i2, hi2⟩ | ⟨j2, hj2⟩ <;>
        rcases hmem_12 _ h3.2.2 hu.2.2 hu2.2.2 with ⟨i3, hi3⟩ | ⟨j3, hj3⟩
        · exfalso; simp only [← hi1, ← hi2, ← hi3] at h12 h23 h31; exact hno_tri_1 i1 i2 i3 h12 h23 h31
        · exfalso; simp only [← hi1, ← hi2, ← hj3] at h12 h23 h31
          have h1 := hcross_only i1 j3 (G_p.toPlaneTri.adj_symm h31)
          have h2 := hcross_only i2 j3 h23
          exact fin7_25_not_adj i1 i2 (h1.imp And.left And.left) (h2.imp And.left And.left) ((hnbr1_chord i1 i2).mp h12)
        · exfalso; simp only [← hi1, ← hj2, ← hi3] at h12 h23 h31
          have h1 := hcross_only i1 j2 h12
          have h2 := hcross_only i3 j2 (G_p.toPlaneTri.adj_symm h23)
          exact fin7_25_not_adj i3 i1 (h2.imp And.left And.left) (h1.imp And.left And.left) ((hnbr1_chord i3 i1).mp h31)
        · exfalso; simp only [← hi1, ← hj2, ← hj3] at h12 h23 h31
          have h1 := hcross_only i1 j2 h12
          have h2 := hcross_only i1 j3 (G_p.toPlaneTri.adj_symm h31)
          exact fin7_25_not_adj j2 j3 (h1.imp And.right And.right) (h2.imp And.right And.right) ((hnbr2_chord j2 j3).mp h23)
        · exfalso; simp only [← hj1, ← hi2, ← hi3] at h12 h23 h31
          have h1 := hcross_only i2 j1 (G_p.toPlaneTri.adj_symm h12)
          have h2 := hcross_only i3 j1 h31
          exact fin7_25_not_adj i2 i3 (h1.imp And.left And.left) (h2.imp And.left And.left) ((hnbr1_chord i2 i3).mp h23)
        · exfalso; simp only [← hj1, ← hi2, ← hj3] at h12 h23 h31
          have h1 := hcross_only i2 j1 (G_p.toPlaneTri.adj_symm h12)
          have h2 := hcross_only i2 j3 h23
          exact fin7_25_not_adj j3 j1 (h2.imp And.right And.right) (h1.imp And.right And.right) ((hnbr2_chord j3 j1).mp h31)
        · exfalso; simp only [← hj1, ← hj2, ← hi3] at h12 h23 h31
          have h1 := hcross_only i3 j1 h31
          have h2 := hcross_only i3 j2 (G_p.toPlaneTri.adj_symm h23)
          exact fin7_25_not_adj j1 j2 (h1.imp And.right And.right) (h2.imp And.right And.right) ((hnbr2_chord j1 j2).mp h12)
        · exfalso; simp only [← hj1, ← hj2, ← hj3] at h12 h23 h31; exact hno_tri_2 j1 j2 j3 h12 h23 h31
    · intro d
      by_cases hu : G_p.T.vert d = u₁ ∨ G_p.T.head d = u₁
      · exact hedge_u_rad e₁ u₁ (by rwa [hT_eq]) (by rwa [hdeg_eq]) hW_u1 hWn1 d hu
      by_cases hu2 : G_p.T.vert d = u₂ ∨ G_p.T.head d = u₂
      · exact hedge_u_rad e₂ u₂ (by rwa [hT_eq]) (by rwa [hdeg_eq]) hW_u2 hWn2 d hu2
      push Not at hu hu2
      have hmem_12 : ∀ x : V, W x ≠ 3 → x ≠ u₁ → x ≠ u₂ →
          (∃ i : Fin 7, nbr7 G_p.T e₁ i = x) ∨ (∃ j : Fin 7, nbr7 G_p.T e₂ j = x) := by
        intro x hx3 hx1 hx2; by_contra hnone; push Not at hnone; exact hx3 (hW_bg x hx1 hx2 hnone.1 hnone.2)
      by_cases hv1 : ∃ i : Fin 7, nbr7 G_p.T e₁ i = G_p.T.vert d
      · rcases hv1 with ⟨i, hi⟩
        by_cases hh1 : ∃ i' : Fin 7, nbr7 G_p.T e₁ i' = G_p.T.head d
        · rcases hh1 with ⟨i', hi'⟩; exact hedge_u_rim e₁ u₁ (by rwa [hT_eq]) (by rwa [hdeg_eq]) hW_u1 hWn1 d i i' hi.symm hi'.symm
        · by_cases hh2 : ∃ j : Fin 7, nbr7 G_p.T e₂ j = G_p.T.head d
          · rcases hh2 with ⟨j, hj⟩
            have hcr := hcross_only i j (by rw [hi, hj]; exact ⟨d, rfl, rfl⟩)
            have hopp_ge3 : ∀ o : V, G_p.toPlaneTri.adj (nbr7 G_p.T e₁ i) o → G_p.toPlaneTri.adj (nbr7 G_p.T e₂ j) o → 3 ≤ W o := by
              intro o ho1 ho2
              have ho_u1 : o ≠ u₁ := fun h => by
                rw [h] at ho2; obtain ⟨k, hk⟩ := (hadj1_iff _).mp (G_p.toPlaneTri.adj_symm ho2); exact hdisj k j hk
              have ho_u2 : o ≠ u₂ := fun h => by
                rw [h] at ho1; obtain ⟨k, hk⟩ := (hadj2_iff _).mp (G_p.toPlaneTri.adj_symm ho1); exact hdisj i k hk.symm
              by_cases ho3 : W o = 3; · omega
              rcases hmem_12 o ho3 ho_u1 ho_u2 with ⟨i', hi'⟩ | ⟨j', hj'⟩
              · exfalso; rw [← hi'] at ho1 ho2
                exact fin7_25_not_adj i i' (hcr.imp And.left And.left) ((hcross_only i' j (G_p.toPlaneTri.adj_symm ho2)).imp And.left And.left) ((hnbr1_chord i i').mp ho1)
              · exfalso; rw [← hj'] at ho1 ho2
                exact fin7_25_not_adj j j' (hcr.imp And.right And.right) ((hcross_only i j' ho1).imp And.right And.right) ((hnbr2_chord j j').mp ho2)
            have hL3' := hopp_ge3 _ (by rw [hi]; exact G_p.toPlaneTri.adj_vert_oppLeft d) (by rw [hj]; exact G_p.toPlaneTri.adj_head_oppLeft d)
            have hR3' := hopp_ge3 _ (by rw [hi]; exact G_p.toPlaneTri.adj_vert_oppRight d) (by rw [hj]; exact G_p.toPlaneTri.adj_head_oppRight d)
            rw [← hi, ← hj, hWn1, hWn2]
            have hwi : asym7W i = 6 := by rcases hcr with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
            have hwj : asym7W j = 6 := by rcases hcr with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
            omega
          · have hhw : W (G_p.T.head d) = 3 := hW_bg _ hu.2 hu2.2 (fun i' h => hh1 ⟨i', h⟩) (fun j h => hh2 ⟨j, h⟩)
            rw [← hi, hWn1, hhw]
            by_cases hi25 : i = 2 ∨ i = 5
            · have hwi : asym7W i = 6 := by rcases hi25 with rfl | rfl <;> decide
              have hne_opp := hGS.oppLeft_ne_oppRight hdeg4 d
              have hno_u1 : G_p.toPlaneTri.oppLeft d ≠ u₁ ∧ G_p.toPlaneTri.oppRight d ≠ u₁ :=
                ⟨fun h => hh1 ((hadj1_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_head_oppLeft d))),
                 fun h => hh1 ((hadj1_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_head_oppRight d)))⟩
              have hno_u2 : G_p.toPlaneTri.oppLeft d ≠ u₂ ∧ G_p.toPlaneTri.oppRight d ≠ u₂ :=
                ⟨fun h => hh2 ((hadj2_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_head_oppLeft d))),
                 fun h => hh2 ((hadj2_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_head_oppRight d)))⟩
              have hge_ok : ∀ o : V, G_p.toPlaneTri.adj (nbr7 G_p.T e₁ i) o → o ≠ u₁ → o ≠ u₂ →
                  2 ≤ W o ∧ (W o = 2 → o = nbr7 G_p.T e₁ (if i = 2 then 1 else 6)) := by
                intro o ho h1 h2
                by_cases h3 : W o = 3; · exact ⟨by omega, fun h => by omega⟩
                rcases hmem_12 o h3 h1 h2 with ⟨i', hi'⟩ | ⟨j', hj'⟩
                · rw [← hi'] at ho; rw [← hi', hWn1]
                  rcases (hnbr1_chord i i').mp ho with rfl | rfl <;>
                    rcases hi25 with rfl | rfl <;>
                    refine ⟨by decide, fun h => by first | rfl | exact absurd h (by decide)⟩
                · rw [← hj'] at ho; rw [← hj', hWn2]
                  rcases hcross_only i j' ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
                    exact ⟨by decide, fun h => absurd h (by decide)⟩
              have hL' := hge_ok _ (by rw [hi]; exact G_p.toPlaneTri.adj_vert_oppLeft d) hno_u1.1 hno_u2.1
              have hR' := hge_ok _ (by rw [hi]; exact G_p.toPlaneTri.adj_vert_oppRight d) hno_u1.2 hno_u2.2
              have hsum5 : 5 ≤ W (G_p.toPlaneTri.oppLeft d) + W (G_p.toPlaneTri.oppRight d) := by
                by_cases hL2 : W (G_p.toPlaneTri.oppLeft d) = 2
                · have hR_ne2 : W (G_p.toPlaneTri.oppRight d) ≠ 2 := fun hR2 => hne_opp ((hL'.2 hL2).trans (hR'.2 hR2).symm)
                  omega
                · omega
              omega
            · push Not at hi25
              have hno_u1 : G_p.toPlaneTri.oppLeft d ≠ u₁ ∧ G_p.toPlaneTri.oppRight d ≠ u₁ :=
                ⟨fun h => hh1 ((hadj1_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_head_oppLeft d))),
                 fun h => hh1 ((hadj1_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_head_oppRight d)))⟩
              have hno_u2 : G_p.toPlaneTri.oppLeft d ≠ u₂ ∧ G_p.toPlaneTri.oppRight d ≠ u₂ :=
                ⟨fun h => hh2 ((hadj2_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_head_oppLeft d))),
                 fun h => hh2 ((hadj2_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_head_oppRight d)))⟩
              have hno_adj_nbr : ∀ o : V, o ≠ u₁ → o ≠ u₂ → G_p.toPlaneTri.adj (nbr7 G_p.T e₁ i) o →
                  W o = 3 ∨ (∃ i' : Fin 7, nbr7 G_p.T e₁ i' = o ∧ (i' = i + 1 ∨ i' = i + 6)) := by
                intro o h1 h2 ho
                by_cases h3 : W o = 3; · exact Or.inl h3
                rcases hmem_12 o h3 h1 h2 with ⟨i', hi'⟩ | ⟨j', hj'⟩
                · exact Or.inr ⟨i', hi', (hnbr1_chord i i').mp (by rwa [hi'])⟩
                · exfalso; rcases hcross_only i j' (by rwa [hj']) with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact hi25.2 rfl
                  · exact hi25.1 rfl
              have hL_o := hno_adj_nbr _ hno_u1.1 hno_u2.1 (by rw [hi]; exact G_p.toPlaneTri.adj_vert_oppLeft d)
              have hR_o := hno_adj_nbr _ hno_u1.2 hno_u2.2 (by rw [hi]; exact G_p.toPlaneTri.adj_vert_oppRight d)
              have hne_opp := hGS.oppLeft_ne_oppRight hdeg4 d
              have hq := (asym7_ineqs i).2.2.1
              have hsum_ok : asym7W (i + 6) + asym7W (i + 1) ≤ W (G_p.toPlaneTri.oppLeft d) + W (G_p.toPlaneTri.oppRight d) ∨
                  asym7W i + 3 - W (G_p.toPlaneTri.oppLeft d) - W (G_p.toPlaneTri.oppRight d) ≤ 6 := by
                rcases hL_o with hL3 | ⟨iL, hiL, hL16⟩ <;> rcases hR_o with hR3 | ⟨iR, hiR, hR16⟩
                · right; rw [hL3, hR3]; have := (asym7W_bounds i).2; omega
                · right; rw [hL3, ← hiR, hWn1]; exact asym7_edge_bg_one i iR hR16
                · right; rw [hR3, ← hiL, hWn1]; have := asym7_edge_bg_one i iL hL16; omega
                · left; rw [← hiL, ← hiR, hWn1, hWn1]
                  rcases hL16 with rfl | rfl <;> rcases hR16 with rfl | rfl
                  · exact absurd (hiL.symm.trans hiR) hne_opp
                  · omega
                  · omega
                  · exact absurd (hiL.symm.trans hiR) hne_opp
              rcases hsum_ok with h | h <;> omega
      · -- Symmetric: `vert d ∉ N(u₁)`:
        by_cases hv2 : ∃ j : Fin 7, nbr7 G_p.T e₂ j = G_p.T.vert d
        · rcases hv2 with ⟨j, hj⟩
          by_cases hh2 : ∃ j' : Fin 7, nbr7 G_p.T e₂ j' = G_p.T.head d
          · rcases hh2 with ⟨j', hj'⟩; exact hedge_u_rim e₂ u₂ (by rwa [hT_eq]) (by rwa [hdeg_eq]) hW_u2 hWn2 d j j' hj.symm hj'.symm
          · by_cases hh1 : ∃ i : Fin 7, nbr7 G_p.T e₁ i = G_p.T.head d
            · rcases hh1 with ⟨i, hi⟩
              have hcr := hcross_only i j (G_p.toPlaneTri.adj_symm (by rw [hj, hi]; exact ⟨d, rfl, rfl⟩))
              have hopp_ge3 : ∀ o : V, G_p.toPlaneTri.adj (nbr7 G_p.T e₁ i) o → G_p.toPlaneTri.adj (nbr7 G_p.T e₂ j) o → 3 ≤ W o := by
                intro o ho1 ho2
                have ho_u1 : o ≠ u₁ := fun h => by
                  rw [h] at ho2; obtain ⟨k, hk⟩ := (hadj1_iff _).mp (G_p.toPlaneTri.adj_symm ho2); exact hdisj k j hk
                have ho_u2 : o ≠ u₂ := fun h => by
                  rw [h] at ho1; obtain ⟨k, hk⟩ := (hadj2_iff _).mp (G_p.toPlaneTri.adj_symm ho1); exact hdisj i k hk.symm
                by_cases ho3 : W o = 3; · omega
                rcases hmem_12 o ho3 ho_u1 ho_u2 with ⟨i', hi'⟩ | ⟨j', hj'⟩
                · exfalso; rw [← hi'] at ho1 ho2
                  exact fin7_25_not_adj i i' (hcr.imp And.left And.left) ((hcross_only i' j (G_p.toPlaneTri.adj_symm ho2)).imp And.left And.left) ((hnbr1_chord i i').mp ho1)
                · exfalso; rw [← hj'] at ho1 ho2
                  exact fin7_25_not_adj j j' (hcr.imp And.right And.right) ((hcross_only i j' ho1).imp And.right And.right) ((hnbr2_chord j j').mp ho2)
              have hL3' := hopp_ge3 _ (by rw [hi]; exact G_p.toPlaneTri.adj_head_oppLeft d) (by rw [hj]; exact G_p.toPlaneTri.adj_vert_oppLeft d)
              have hR3' := hopp_ge3 _ (by rw [hi]; exact G_p.toPlaneTri.adj_head_oppRight d) (by rw [hj]; exact G_p.toPlaneTri.adj_vert_oppRight d)
              rw [← hj, ← hi, hWn1, hWn2]
              have hwi : asym7W i = 6 := by rcases hcr with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
              have hwj : asym7W j = 6 := by rcases hcr with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
              omega
            · have hhw : W (G_p.T.head d) = 3 := hW_bg _ hu.2 hu2.2 (fun i h => hh1 ⟨i, h⟩) (fun j' h => hh2 ⟨j', h⟩)
              rw [← hj, hWn2, hhw]
              have hno_u1 : G_p.toPlaneTri.oppLeft d ≠ u₁ ∧ G_p.toPlaneTri.oppRight d ≠ u₁ :=
                ⟨fun h => hh1 ((hadj1_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_head_oppLeft d))),
                 fun h => hh1 ((hadj1_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_head_oppRight d)))⟩
              have hno_u2 : G_p.toPlaneTri.oppLeft d ≠ u₂ ∧ G_p.toPlaneTri.oppRight d ≠ u₂ :=
                ⟨fun h => hh2 ((hadj2_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_head_oppLeft d))),
                 fun h => hh2 ((hadj2_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_head_oppRight d)))⟩
              by_cases hj25 : j = 2 ∨ j = 5
              · have hwj : asym7W j = 6 := by rcases hj25 with rfl | rfl <;> decide
                have hne_opp := hGS.oppLeft_ne_oppRight hdeg4 d
                have hge_ok : ∀ o : V, G_p.toPlaneTri.adj (nbr7 G_p.T e₂ j) o → o ≠ u₁ → o ≠ u₂ →
                    2 ≤ W o ∧ (W o = 2 → o = nbr7 G_p.T e₂ (if j = 2 then 1 else 6)) := by
                  intro o ho h1 h2
                  by_cases h3 : W o = 3; · exact ⟨by omega, fun h => by omega⟩
                  rcases hmem_12 o h3 h1 h2 with ⟨i', hi'⟩ | ⟨j', hj'⟩
                  · rw [← hi'] at ho; rw [← hi', hWn1]
                    rcases hcross_only i' j (G_p.toPlaneTri.adj_symm ho) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
                      exact ⟨by decide, fun h => absurd h (by decide)⟩
                  · rw [← hj'] at ho; rw [← hj', hWn2]
                    rcases (hnbr2_chord j j').mp ho with rfl | rfl <;>
                      rcases hj25 with rfl | rfl <;>
                      refine ⟨by decide, fun h => by first | rfl | exact absurd h (by decide)⟩
                have hL' := hge_ok _ (by rw [hj]; exact G_p.toPlaneTri.adj_vert_oppLeft d) hno_u1.1 hno_u2.1
                have hR' := hge_ok _ (by rw [hj]; exact G_p.toPlaneTri.adj_vert_oppRight d) hno_u1.2 hno_u2.2
                have hsum5 : 5 ≤ W (G_p.toPlaneTri.oppLeft d) + W (G_p.toPlaneTri.oppRight d) := by
                  by_cases hL2 : W (G_p.toPlaneTri.oppLeft d) = 2
                  · have hR_ne2 : W (G_p.toPlaneTri.oppRight d) ≠ 2 := fun hR2 => hne_opp ((hL'.2 hL2).trans (hR'.2 hR2).symm)
                    omega
                  · omega
                omega
              · push Not at hj25
                have hno_adj_nbr : ∀ o : V, o ≠ u₁ → o ≠ u₂ → G_p.toPlaneTri.adj (nbr7 G_p.T e₂ j) o →
                    W o = 3 ∨ (∃ j' : Fin 7, nbr7 G_p.T e₂ j' = o ∧ (j' = j + 1 ∨ j' = j + 6)) := by
                  intro o h1 h2 ho
                  by_cases h3 : W o = 3; · exact Or.inl h3
                  rcases hmem_12 o h3 h1 h2 with ⟨i', hi'⟩ | ⟨j', hj'⟩
                  · exfalso; rcases hcross_only i' j (G_p.toPlaneTri.adj_symm (by rwa [hi'])) with ⟨_, rfl⟩ | ⟨_, rfl⟩
                    · exact hj25.2 rfl
                    · exact hj25.1 rfl
                  · exact Or.inr ⟨j', hj', (hnbr2_chord j j').mp (by rwa [hj'])⟩
                have hL_o := hno_adj_nbr _ hno_u1.1 hno_u2.1 (by rw [hj]; exact G_p.toPlaneTri.adj_vert_oppLeft d)
                have hR_o := hno_adj_nbr _ hno_u1.2 hno_u2.2 (by rw [hj]; exact G_p.toPlaneTri.adj_vert_oppRight d)
                have hne_opp := hGS.oppLeft_ne_oppRight hdeg4 d
                have hq := (asym7_ineqs j).2.2.1
                have hsum_ok : asym7W (j + 6) + asym7W (j + 1) ≤ W (G_p.toPlaneTri.oppLeft d) + W (G_p.toPlaneTri.oppRight d) ∨
                    asym7W j + 3 - W (G_p.toPlaneTri.oppLeft d) - W (G_p.toPlaneTri.oppRight d) ≤ 6 := by
                  rcases hL_o with hL3 | ⟨jL, hjL, hL16⟩ <;> rcases hR_o with hR3 | ⟨jR, hjR, hR16⟩
                  · right; rw [hL3, hR3]; have := (asym7W_bounds j).2; omega
                  · right; rw [hL3, ← hjR, hWn2]; exact asym7_edge_bg_one j jR hR16
                  · right; rw [hR3, ← hjL, hWn2]; have := asym7_edge_bg_one j jL hL16; omega
                  · left; rw [← hjL, ← hjR, hWn2, hWn2]
                    rcases hL16 with rfl | rfl <;> rcases hR16 with rfl | rfl
                    · exact absurd (hjL.symm.trans hjR) hne_opp
                    · omega
                    · omega
                    · exact absurd (hjL.symm.trans hjR) hne_opp
                rcases hsum_ok with h | h <;> omega
        · -- `vert d` is background (`W = 3`)!
          have hvw : W (G_p.T.vert d) = 3 := hW_bg _ hu.1 hu2.1 (fun i h => hv1 ⟨i, h⟩) (fun j h => hv2 ⟨j, h⟩)
          by_cases hh_bg : W (G_p.T.head d) = 3
          · rw [hvw, hh_bg]; have := (hW_bounds (G_p.toPlaneTri.oppLeft d)).1; have := (hW_bounds (G_p.toPlaneTri.oppRight d)).1; omega
          · -- `head d ∈ N(u₁) ∪ N(u₂)`: flip to `twin d` and reuse the `vert ∈ N` argument via direct symmetry!
            have hhead_12 := hmem_12 _ hh_bg hu.2 hu2.2
            have hne_opp := hGS.oppLeft_ne_oppRight hdeg4 d
            have hno_u1 : G_p.toPlaneTri.oppLeft d ≠ u₁ ∧ G_p.toPlaneTri.oppRight d ≠ u₁ :=
              ⟨fun h => hv1 ((hadj1_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_vert_oppLeft d))),
               fun h => hv1 ((hadj1_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_vert_oppRight d)))⟩
            have hno_u2 : G_p.toPlaneTri.oppLeft d ≠ u₂ ∧ G_p.toPlaneTri.oppRight d ≠ u₂ :=
              ⟨fun h => hv2 ((hadj2_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_vert_oppLeft d))),
               fun h => hv2 ((hadj2_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_vert_oppRight d)))⟩
            rw [hvw]
            rcases hhead_12 with ⟨i, hi⟩ | ⟨j, hj⟩
            · rw [← hi, hWn1]
              by_cases hi25 : i = 2 ∨ i = 5
              · have hwi : asym7W i = 6 := by rcases hi25 with rfl | rfl <;> decide
                have hge_ok : ∀ o : V, G_p.toPlaneTri.adj (nbr7 G_p.T e₁ i) o → o ≠ u₁ → o ≠ u₂ →
                    2 ≤ W o ∧ (W o = 2 → o = nbr7 G_p.T e₁ (if i = 2 then 1 else 6)) := by
                  intro o ho h1 h2
                  by_cases h3 : W o = 3; · exact ⟨by omega, fun h => by omega⟩
                  rcases hmem_12 o h3 h1 h2 with ⟨i', hi'⟩ | ⟨j', hj'⟩
                  · rw [← hi'] at ho; rw [← hi', hWn1]
                    rcases (hnbr1_chord i i').mp ho with rfl | rfl <;> rcases hi25 with rfl | rfl <;>
                      refine ⟨by decide, fun h => by first | rfl | exact absurd h (by decide)⟩
                  · rw [← hj'] at ho; rw [← hj', hWn2]
                    rcases hcross_only i j' ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨by decide, fun h => absurd h (by decide)⟩
                have hL' := hge_ok _ (by rw [hi]; exact G_p.toPlaneTri.adj_head_oppLeft d) hno_u1.1 hno_u2.1
                have hR' := hge_ok _ (by rw [hi]; exact G_p.toPlaneTri.adj_head_oppRight d) hno_u1.2 hno_u2.2
                have hsum5 : 5 ≤ W (G_p.toPlaneTri.oppLeft d) + W (G_p.toPlaneTri.oppRight d) := by
                  by_cases hL2 : W (G_p.toPlaneTri.oppLeft d) = 2
                  · have hR_ne2 : W (G_p.toPlaneTri.oppRight d) ≠ 2 := fun hR2 => hne_opp ((hL'.2 hL2).trans (hR'.2 hR2).symm)
                    omega
                  · omega
                omega
              · push Not at hi25
                have hno_adj_nbr : ∀ o : V, o ≠ u₁ → o ≠ u₂ → G_p.toPlaneTri.adj (nbr7 G_p.T e₁ i) o →
                    W o = 3 ∨ (∃ i' : Fin 7, nbr7 G_p.T e₁ i' = o ∧ (i' = i + 1 ∨ i' = i + 6)) := by
                  intro o h1 h2 ho
                  by_cases h3 : W o = 3; · exact Or.inl h3
                  rcases hmem_12 o h3 h1 h2 with ⟨i', hi'⟩ | ⟨j', hj'⟩
                  · exact Or.inr ⟨i', hi', (hnbr1_chord i i').mp (by rwa [hi'])⟩
                  · exfalso; rcases hcross_only i j' (by rwa [hj']) with ⟨rfl, _⟩ | ⟨rfl, _⟩
                    · exact hi25.2 rfl
                    · exact hi25.1 rfl
                have hL_o := hno_adj_nbr _ hno_u1.1 hno_u2.1 (by rw [hi]; exact G_p.toPlaneTri.adj_head_oppLeft d)
                have hR_o := hno_adj_nbr _ hno_u1.2 hno_u2.2 (by rw [hi]; exact G_p.toPlaneTri.adj_head_oppRight d)
                have hq := (asym7_ineqs i).2.2.1
                rcases hL_o with hL3 | ⟨iL, hiL, hL16⟩ <;> rcases hR_o with hR3 | ⟨iR, hiR, hR16⟩
                · rw [hL3, hR3]; have := (asym7W_bounds i).2; omega
                · rw [hL3, ← hiR, hWn1]; have := asym7_edge_bg_one i iR hR16; omega
                · rw [hR3, ← hiL, hWn1]; have := asym7_edge_bg_one i iL hL16; omega
                · rw [← hiL, ← hiR, hWn1, hWn1]
                  rcases hL16 with rfl | rfl <;> rcases hR16 with rfl | rfl
                  · exact absurd (hiL.symm.trans hiR) hne_opp
                  · omega
                  · omega
                  · exact absurd (hiL.symm.trans hiR) hne_opp
            · rw [← hj, hWn2]
              by_cases hj25 : j = 2 ∨ j = 5
              · have hwj : asym7W j = 6 := by rcases hj25 with rfl | rfl <;> decide
                have hge_ok : ∀ o : V, G_p.toPlaneTri.adj (nbr7 G_p.T e₂ j) o → o ≠ u₁ → o ≠ u₂ →
                    2 ≤ W o ∧ (W o = 2 → o = nbr7 G_p.T e₂ (if j = 2 then 1 else 6)) := by
                  intro o ho h1 h2
                  by_cases h3 : W o = 3; · exact ⟨by omega, fun h => by omega⟩
                  rcases hmem_12 o h3 h1 h2 with ⟨i', hi'⟩ | ⟨j', hj'⟩
                  · rw [← hi'] at ho; rw [← hi', hWn1]
                    rcases hcross_only i' j (G_p.toPlaneTri.adj_symm ho) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact ⟨by decide, fun h => absurd h (by decide)⟩
                  · rw [← hj'] at ho; rw [← hj', hWn2]
                    rcases (hnbr2_chord j j').mp ho with rfl | rfl <;> rcases hj25 with rfl | rfl <;>
                      refine ⟨by decide, fun h => by first | rfl | exact absurd h (by decide)⟩
                have hL' := hge_ok _ (by rw [hj]; exact G_p.toPlaneTri.adj_head_oppLeft d) hno_u1.1 hno_u2.1
                have hR' := hge_ok _ (by rw [hj]; exact G_p.toPlaneTri.adj_head_oppRight d) hno_u1.2 hno_u2.2
                have hsum5 : 5 ≤ W (G_p.toPlaneTri.oppLeft d) + W (G_p.toPlaneTri.oppRight d) := by
                  by_cases hL2 : W (G_p.toPlaneTri.oppLeft d) = 2
                  · have hR_ne2 : W (G_p.toPlaneTri.oppRight d) ≠ 2 := fun hR2 => hne_opp ((hL'.2 hL2).trans (hR'.2 hR2).symm)
                    omega
                  · omega
                omega
              · push Not at hj25
                have hno_adj_nbr : ∀ o : V, o ≠ u₁ → o ≠ u₂ → G_p.toPlaneTri.adj (nbr7 G_p.T e₂ j) o →
                    W o = 3 ∨ (∃ j' : Fin 7, nbr7 G_p.T e₂ j' = o ∧ (j' = j + 1 ∨ j' = j + 6)) := by
                  intro o h1 h2 ho
                  by_cases h3 : W o = 3; · exact Or.inl h3
                  rcases hmem_12 o h3 h1 h2 with ⟨i', hi'⟩ | ⟨j', hj'⟩
                  · exfalso; rcases hcross_only i' j (G_p.toPlaneTri.adj_symm (by rwa [hi'])) with ⟨_, rfl⟩ | ⟨_, rfl⟩
                    · exact hj25.2 rfl
                    · exact hj25.1 rfl
                  · exact Or.inr ⟨j', hj', (hnbr2_chord j j').mp (by rwa [hj'])⟩
                have hL_o := hno_adj_nbr _ hno_u1.1 hno_u2.1 (by rw [hj]; exact G_p.toPlaneTri.adj_head_oppLeft d)
                have hR_o := hno_adj_nbr _ hno_u1.2 hno_u2.2 (by rw [hj]; exact G_p.toPlaneTri.adj_head_oppRight d)
                have hq := (asym7_ineqs j).2.2.1
                rcases hL_o with hL3 | ⟨jL, hjL, hL16⟩ <;> rcases hR_o with hR3 | ⟨jR, hjR, hR16⟩
                · rw [hL3, hR3]; have := (asym7W_bounds j).2; omega
                · rw [hL3, ← hjR, hWn2]; have := asym7_edge_bg_one j jR hR16; omega
                · rw [hR3, ← hjL, hWn2]; have := asym7_edge_bg_one j jL hL16; omega
                · rw [← hjL, ← hjR, hWn2, hWn2]
                  rcases hL16 with rfl | rfl <;> rcases hR16 with rfl | rfl
                  · exact absurd (hjL.symm.trans hjR) hne_opp
                  · omega
                  · omega
                  · exact absurd (hjL.symm.trans hjR) hne_opp
    · intro x hx
      by_cases hx1 : x = u₁; · rw [hx1] at hx ⊢; exact hwall_u e₁ u₁ (by rwa [hT_eq]) (by rwa [hdeg_eq]) hW_u1 hWn1 hx
      by_cases hx2 : x = u₂; · rw [hx2] at hx ⊢; exact hwall_u e₂ u₂ (by rwa [hT_eq]) (by rwa [hdeg_eq]) hW_u2 hWn2 hx
      have hW_le8 : W x ≤ 8 := by
        have h := hW_ne10_of_ne x hx1 hx2; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
      by_cases h8 : W x = 8
      · have hge3 : ∀ y : V, G_p.toPlaneTri.adj x y → 3 ≤ W y := by
          intro y hxy
          by_cases hy1 : y = u₁; · rw [hy1, hW_u1]; norm_num
          by_cases hy2 : y = u₂; · rw [hy2, hW_u2]; norm_num
          by_cases hy3 : W y = 3; · omega
          have hmem : ∀ z : V, W z ≠ 3 → z ≠ u₁ → z ≠ u₂ →
              (∃ i : Fin 7, nbr7 G_p.T e₁ i = z) ∨ (∃ j : Fin 7, nbr7 G_p.T e₂ j = z) := by
            intro z hz3 hz1 hz2; by_contra hnone; push Not at hnone; exact hz3 (hW_bg z hz1 hz2 hnone.1 hnone.2)
          rcases hmem x (by omega) hx1 hx2 with ⟨i, hi⟩ | ⟨j, hj⟩
          · rw [← hi, hWn1] at h8
            have hi34 : i = 3 ∨ i = 4 := asym7W_eq8_iff i h8
            rcases hmem y hy3 hy1 hy2 with ⟨i', hi'⟩ | ⟨j', hj'⟩
            · rw [← hi', hWn1]; have := (hnbr1_chord i i').mp (by rwa [hi, hi'])
              rcases hi34 with rfl | rfl <;> rcases this with rfl | rfl <;> decide
            · exfalso; rcases hcross_only i j' (by rwa [hi, hj']) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hi34 with h | h <;> exact absurd h (by decide)
          · rw [← hj, hWn2] at h8
            have hj34 : j = 3 ∨ j = 4 := asym7W_eq8_iff j h8
            rcases hmem y hy3 hy1 hy2 with ⟨i', hi'⟩ | ⟨j', hj'⟩
            · exfalso; rcases hcross_only i' j (G_p.toPlaneTri.adj_symm (by rwa [hj, hi'])) with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hj34 with h | h <;> exact absurd h (by decide)
            · rw [← hj', hWn2]; have := (hnbr2_chord j j').mp (by rwa [hj, hj'])
              rcases hj34 with rfl | rfl <;> rcases this with rfl | rfl <;> decide
        obtain ⟨dw, hdwv, hdwp, hdwn, _, _⟩ := G_p.wall_three_sectors x hx
        have h3n := hge3 _ ⟨G_p.T.rotV^[3] dw, by rw [vert_rotV_iter_local, hdwv], hdwn⟩
        have h3p := hge3 _ ⟨dw, hdwv, hdwp⟩
        omega
      · have hle6 : W x ≤ 6 := by
          have h := hW_in_set x; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
        have := (hW_bounds (G_p.wNext x)).1; have := (hW_bounds (G_p.wPrev x)).1; omega
  · -- ### Case B: `P.length = 2`
    have hL2 : P.length = 2 := by omega
    set ea := P[0]'(by omega); set eb := P[1]'(by omega)
    set m := T.head ea
    have hgl : P.getLast hP.1.1 = eb := by rw [List.getLast_eq_getElem hP.1.1]; congr 1; omega
    have hea_v : T.vert ea = u₁ := hP.2.1
    have heb_v : T.vert eb = m := (hP.1.2 ⟨0, by omega⟩).symm
    have heb_h : T.head eb = u₂ := by rw [← hP.2.2.1]; unfold dartPathEnd; rw [hgl]
    have hdeg_m : G.deg m = 6 := by
      by_contra hne
      rcases honly m hne with h | h | h | h
      · exact G_p.no_loop ea (by rw [hT_eq]; exact hea_v.trans h.symm)
      · exact G_p.no_loop eb (by rw [hT_eq]; exact heb_v.trans (h.trans heb_h.symm))
      · exact (hP_no_v12 eb (List.getElem_mem (by omega))).1 (heb_v.trans h)
      · exact (hP_no_v12 eb (List.getElem_mem (by omega))).2 (heb_v.trans h)
    have hdeg_m_p : G_p.deg m = 6 := by rw [hdeg_eq]; exact hdeg_m
    obtain ⟨i₀, hi0_vals, hea_eq, hteb_eq⟩ :
        ∃ i₀ : Fin 7, (i₀ = 5 ∨ i₀ = 2) ∧
          G_p.T.rotVInv^[i₀.val] e₁ = ea ∧ G_p.T.rotVInv^[i₀.val] e₂ = G_p.T.twin eb := by
      rcases hP_gaps with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
      · refine ⟨5, Or.inl rfl, by simpa [hT_eq] using hg1, ?_⟩
        rw [hgl, ← hT_eq] at hg2
        have h2 := congrArg (G_p.T.rotVInv^[5]) hg2
        rw [← Function.iterate_add_apply, show 5 + 2 = G_p.deg (G_p.T.vert (G_p.T.twin eb)) by
          rw [hdeg_eq, hT_eq, show T.vert (T.twin eb) = u₂ from heb_h, hdu2], rotVInv_pow_deg] at h2
        exact h2.symm
      · refine ⟨2, Or.inr rfl, by simpa [hT_eq] using hg1, ?_⟩
        rw [hgl, ← hT_eq] at hg2
        have h2 := congrArg (G_p.T.rotVInv^[2]) hg2
        rw [← Function.iterate_add_apply, show 2 + 5 = G_p.deg (G_p.T.vert (G_p.T.twin eb)) by
          rw [hdeg_eq, hT_eq, show T.vert (T.twin eb) = u₂ from heb_h, hdu2], rotVInv_pow_deg] at h2
        exact h2.symm
    have hm1 : nbr7 G_p.T e₁ i₀ = m := by unfold nbr7; rw [hea_eq, hT_eq]
    have hm2 : nbr7 G_p.T e₂ i₀ = m := by
      unfold nbr7; rw [hteb_eq]; unfold DartTri.head; rw [G_p.T.twin_invol, hT_eq, heb_v]
    -- Re-extract `hP_str` at index 0 directly from `lemma_strip`:
    have hP_str0 : T.rotV^[3] (T.twin ea) = eb := by
      obtain ⟨_, _, hstr, _⟩ := lemma_strip G u₁ u₂ v₁ v₂ hu12 hu1v1 hu1v2 hu2v1 hu2v2 hv12
        hdu1 hdu2 hdv1 hdv2 honly e₁ e₂ he1v he1h he2v he2h P hP
      exact hstr ⟨0, by omega⟩
    -- The 6 neighbors of `m` in `rotV` order starting at `dm := twin ea`: `u₁, aL, bR, u₂, bL, aR`!
    set dm := G_p.T.twin ea
    have hdm_v : G_p.T.vert dm = m := by dsimp only [dm]; rw [hT_eq]; rfl
    have hrot_inj : ∀ a b : Fin 6, G_p.T.head (G_p.T.rotV^[a.val] dm) = G_p.T.head (G_p.T.rotV^[b.val] dm) → a = b := by
      intro a b hab
      have hva : G_p.T.vert (G_p.T.rotV^[a.val] dm) = m := by rw [vert_rotV_iter_local, hdm_v]
      have hvb : G_p.T.vert (G_p.T.rotV^[b.val] dm) = m := by rw [vert_rotV_iter_local, hdm_v]
      have hdeq := G_p.no_parallel _ _ (hva.trans hvb.symm) hab
      by_contra hne
      have hne' : a.val ≠ b.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have hstep : G_p.T.rotV^[b.val - a.val] (G_p.T.rotV^[a.val] dm) = G_p.T.rotV^[a.val] dm := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), hdeq]
        exact G_p.rotV_inj_lt _ _ (by omega) (by rw [hva, hdeg_m_p]; omega) hstep
      · have hstep : G_p.T.rotV^[a.val - b.val] (G_p.T.rotV^[b.val] dm) = G_p.T.rotV^[b.val] dm := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt), ← hdeq]
        exact G_p.rotV_inj_lt _ _ (by omega) (by rw [hvb, hdeg_m_p]; omega) hstep
    let nm : Fin 6 → V := fun k => G_p.T.head (G_p.T.rotV^[k.val] dm)
    have hnm_0 : nm 0 = u₁ := by
      dsimp only [nm]; change G_p.T.vert (G_p.T.twin (G_p.T.twin ea)) = u₁
      rw [G_p.T.twin_invol, hT_eq, hea_v]
    have hrot3_dm : G_p.T.rotV^[3] dm = eb := by
      dsimp only [dm]; rw [hT_eq]; exact hP_str0
    have hnm_3 : nm 3 = u₂ := by
      dsimp only [nm]; change G_p.T.head (G_p.T.rotV^[3] dm) = u₂
      rw [hrot3_dm, hT_eq, heb_h]
    have hnm_1' : nm 1 = nbr7 G_p.T e₁ (i₀ + 1) := by
      dsimp only [nm]; change G_p.T.head (G_p.T.rotV dm) = _
      rw [← oppLeft_eq_head_rotV G_p.toPlaneTri dm, oppLeft_twin, ← hea_eq]
      exact oppRight_eq_nbr7 hGS (u := u₁) (e₀ := e₁) (by rw [hdeg_eq]; exact hdu1) (by rw [hT_eq]; exact he1v) i₀
    have hnm_5' : nm 5 = nbr7 G_p.T e₁ (i₀ + 6) := by
      have h5 : G_p.T.rotV^[5] dm = G_p.T.rotVInv dm := by
        have hpow : G_p.T.rotV^[6] dm = dm := by rw [← hdeg_m_p, ← hdm_v]; exact rotV_pow_deg_local G_p.toPlaneTri dm
        have : G_p.T.rotV (G_p.T.rotV^[5] dm) = dm := by rwa [← Function.iterate_succ_apply' G_p.T.rotV]
        exact (G_p.T.rotVInv_rotV _).symm.trans (congrArg G_p.T.rotVInv this)
      dsimp only [nm]; change G_p.T.head (G_p.T.rotV^[5] dm) = _
      rw [h5, ← oppRight_eq_head_rotVInv G_p.toPlaneTri dm, oppRight_twin, ← hea_eq]
      exact oppLeft_eq_nbr7 hGS (u := u₁) (e₀ := e₁) (by rw [hdeg_eq]; exact hdu1) (by rw [hT_eq]; exact he1v) i₀
    have hnm_2' : nm 2 = nbr7 G_p.T e₂ (i₀ + 6) := by
      have h2 : G_p.T.rotV^[2] dm = G_p.T.rotVInv eb := by
        have : G_p.T.rotV (G_p.T.rotV^[2] dm) = eb := by
          rw [← Function.iterate_succ_apply' G_p.T.rotV]; exact hrot3_dm
        rw [← this, G_p.T.rotVInv_rotV]
      dsimp only [nm]; change G_p.T.head (G_p.T.rotV^[2] dm) = _
      rw [h2, ← oppRight_eq_head_rotVInv G_p.toPlaneTri eb, ← oppLeft_twin, ← hteb_eq]
      exact oppLeft_eq_nbr7 hGS (u := u₂) (e₀ := e₂) (by rw [hdeg_eq]; exact hdu2) (by rw [hT_eq]; exact he2v) i₀
    have hnm_4' : nm 4 = nbr7 G_p.T e₂ (i₀ + 1) := by
      have h4 : G_p.T.rotV^[4] dm = G_p.T.rotV eb := by
        change G_p.T.rotV (G_p.T.rotV^[3] dm) = G_p.T.rotV eb; rw [hrot3_dm]
      dsimp only [nm]; change G_p.T.head (G_p.T.rotV^[4] dm) = _
      rw [h4, ← oppLeft_eq_head_rotV G_p.toPlaneTri eb, ← oppRight_twin, ← hteb_eq]
      exact oppRight_eq_nbr7 hGS (u := u₂) (e₀ := e₂) (by rw [hdeg_eq]; exact hdu2) (by rw [hT_eq]; exact he2v) i₀
    -- Consecutive neighbors around `m` are adjacent:
    have hnm_adj : ∀ k : Fin 6, G_p.toPlaneTri.adj (nm k) (nm (k + 1)) := fun k => by
      have hstep : G_p.T.rotV^[(k + 1).val] dm = G_p.T.rotV (G_p.T.rotV^[k.val] dm) := by
        have hpow : G_p.T.rotV^[6] dm = dm := by rw [← hdeg_m_p, ← hdm_v]; exact rotV_pow_deg_local G_p.toPlaneTri dm
        fin_cases k
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · change dm = G_p.T.rotV^[6] dm; exact hpow.symm
      dsimp only [nm]; rw [hstep, ← oppLeft_eq_head_rotV G_p.toPlaneTri]
      exact G_p.toPlaneTri.adj_head_oppLeft _
    have hnm_iff : ∀ x : V, G_p.toPlaneTri.adj m x ↔ ∃ k : Fin 6, nm k = x := fun x => by
      constructor
      · rintro ⟨d, hdv, hdh⟩
        obtain ⟨k, hk, hkeq⟩ := rotV_trans_local G_p.toPlaneTri dm d (hdm_v.trans hdv.symm)
        rw [hdm_v, hdeg_m_p] at hk
        exact ⟨⟨k, hk⟩, by dsimp only [nm]; rw [hkeq]; exact hdh⟩
      · rintro ⟨k, rfl⟩; exact ⟨G_p.T.rotV^[k.val] dm, by rw [vert_rotV_iter_local, hdm_v], rfl⟩
    -- Common neighbors of `u₁` and `u₂` are ONLY `{m}`!
    have hN12_eq : ∀ i j : Fin 7, nbr7 G_p.T e₁ i = nbr7 G_p.T e₂ j → i = i₀ ∧ j = i₀ := by
      intro i j hij
      by_contra hne
      have hi_ne : i ≠ i₀ := fun h => hne ⟨h, hnbr2_inj (by rw [← hij, h, hm1, hm2])⟩
      have hm'_ne : nbr7 G_p.T e₁ i ≠ m := fun h => hi_ne (hnbr1_inj (h.trans hm1.symm))
      have hS_ex : ∀ (S' : Finset V), (∀ w, w ∈ S' ↔ G_p.toPlaneTri.adj u₁ w ∧ G_p.toPlaneTri.adj u₂ w) → S'.card ≤ 1 := by
        intro S' hS'
        have hcn := G_p.lemma_common_neighbors hu12 hno12_p S' hS'
        by_contra hgt
        have hcard : S'.card = 2 ∨ S'.card = 3 := by omega
        rcases hcard with hc2 | hc3
        · obtain ⟨x, hxS, y, hyS, hxy, hxya⟩ := hcn.2.1 hc2
          have hpair : S' = {x, y} := (Finset.eq_of_subset_of_card_le (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption) (by rw [Finset.card_pair hxy, hc2])).symm
          have hmS : m ∈ S' := (hS' m).mpr ⟨by rw [← hm1]; exact hnbr1_adj_u1 i₀, by rw [← hm2]; exact hnbr2_adj_u2 i₀⟩
          rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hmS
          have hcm_ex : ∃ z ∈ S', z ≠ m ∧ G_p.toPlaneTri.adj m z := by
            rcases hmS with rfl | rfl
            · exact ⟨y, hyS, hxy.symm, hxya⟩
            · exact ⟨x, hxS, hxy, G_p.toPlaneTri.adj_symm hxya⟩
          obtain ⟨z, hzS, hzm, hmz⟩ := hcm_ex
          obtain ⟨k, hk⟩ := (hnm_iff z).mp hmz
          obtain ⟨iu, hiu⟩ := (hadj1_iff z).mp ((hS' z).mp hzS).1
          obtain ⟨jv, hjv⟩ := (hadj2_iff z).mp ((hS' z).mp hzS).2
          fin_cases k
          · exact hnbr1_ne_u1 iu (hiu.trans (hk.symm.trans hnm_0))
          · -- `z = nm 1`: `u₂` is adjacent to `m` and `z`, so around `m`, `u₂ ∈ {nm 2, nm 0}`, contradiction!
            have hu2_opp : u₂ = nm 2 ∨ u₂ = nm 0 := by
              have h := hGS.common_nbr_of_adj_eq_opp (by rw [vert_rotV_iter_local, hdm_v] : G_p.T.vert (G_p.T.rotV^[1] dm) = m) rfl
                ⟨G_p.T.rotV^[3] dm, by rw [vert_rotV_iter_local, hdm_v], rfl⟩
                (by rw [show G_p.T.head (G_p.T.rotV^[1] dm) = z from hk, show G_p.T.head (G_p.T.rotV^[3] dm) = u₂ from hnm_3]
                    exact G_p.toPlaneTri.adj_symm ((hS' z).mp hzS).2)
              rcases h with h | h
              · left; exact hnm_3.symm.trans (h.trans (by rw [oppLeft_eq_head_rotV]; rfl))
              · right; exact hnm_3.symm.trans (h.trans (by
                  rw [oppRight_eq_head_rotVInv]
                  change G_p.T.head (G_p.T.rotVInv (G_p.T.rotV dm)) = nm 0
                  rw [G_p.T.rotVInv_rotV]; rfl))
            rcases hu2_opp with h | h
            · exact absurd (hrot_inj 3 2 (hnm_3.trans h)) (by decide)
            · exact absurd (hrot_inj 3 0 (hnm_3.trans h)) (by decide)
          · have hu1_opp : u₁ = nm 3 ∨ u₁ = nm 1 := by
              have h := hGS.common_nbr_of_adj_eq_opp (by rw [vert_rotV_iter_local, hdm_v] : G_p.T.vert (G_p.T.rotV^[2] dm) = m) rfl
                ⟨dm, hdm_v, rfl⟩
                (by rw [show G_p.T.head (G_p.T.rotV^[2] dm) = z from hk, show G_p.T.head dm = u₁ from hnm_0]
                    exact G_p.toPlaneTri.adj_symm ((hS' z).mp hzS).1)
              rcases h with h | h
              · left; exact hnm_0.symm.trans (h.trans (by rw [oppLeft_eq_head_rotV]; rfl))
              · right; exact hnm_0.symm.trans (h.trans (by
                  rw [oppRight_eq_head_rotVInv]
                  change G_p.T.head (G_p.T.rotVInv (G_p.T.rotV (G_p.T.rotV dm))) = nm 1
                  rw [G_p.T.rotVInv_rotV]; rfl))
            rcases hu1_opp with h | h
            · exact absurd (hrot_inj 0 3 (hnm_0.trans h)) (by decide)
            · exact absurd (hrot_inj 0 1 (hnm_0.trans h)) (by decide)
          · exact hnbr2_ne_u2 jv (hjv.trans (hk.symm.trans hnm_3))
          · have hu1_opp : u₁ = nm 5 ∨ u₁ = nm 3 := by
              have h := hGS.common_nbr_of_adj_eq_opp (by rw [vert_rotV_iter_local, hdm_v] : G_p.T.vert (G_p.T.rotV^[4] dm) = m) rfl
                ⟨dm, hdm_v, rfl⟩
                (by rw [show G_p.T.head (G_p.T.rotV^[4] dm) = z from hk, show G_p.T.head dm = u₁ from hnm_0]
                    exact G_p.toPlaneTri.adj_symm ((hS' z).mp hzS).1)
              rcases h with h | h
              · left; exact hnm_0.symm.trans (h.trans (by rw [oppLeft_eq_head_rotV]; rfl))
              · right; exact hnm_0.symm.trans (h.trans (by
                  rw [oppRight_eq_head_rotVInv]
                  change G_p.T.head (G_p.T.rotVInv (G_p.T.rotV (G_p.T.rotV^[3] dm))) = nm 3
                  rw [G_p.T.rotVInv_rotV]; rfl))
            rcases hu1_opp with h | h
            · exact absurd (hrot_inj 0 5 (hnm_0.trans h)) (by decide)
            · exact absurd (hrot_inj 0 3 (hnm_0.trans h)) (by decide)
          · have hu2_opp : u₂ = nm 0 ∨ u₂ = nm 4 := by
              have h := hGS.common_nbr_of_adj_eq_opp (by rw [vert_rotV_iter_local, hdm_v] : G_p.T.vert (G_p.T.rotV^[5] dm) = m) rfl
                ⟨G_p.T.rotV^[3] dm, by rw [vert_rotV_iter_local, hdm_v], rfl⟩
                (by rw [show G_p.T.head (G_p.T.rotV^[5] dm) = z from hk, show G_p.T.head (G_p.T.rotV^[3] dm) = u₂ from hnm_3]
                    exact G_p.toPlaneTri.adj_symm ((hS' z).mp hzS).2)
              rcases h with h | h
              · left; exact hnm_3.symm.trans (h.trans (by
                  rw [oppLeft_eq_head_rotV]
                  have hpow : G_p.T.rotV^[6] dm = dm := by rw [← hdeg_m_p, ← hdm_v]; exact rotV_pow_deg_local G_p.toPlaneTri dm
                  change G_p.T.head (G_p.T.rotV^[6] dm) = nm 0; rw [hpow]; rfl))
              · right; exact hnm_3.symm.trans (h.trans (by
                  rw [oppRight_eq_head_rotVInv]
                  change G_p.T.head (G_p.T.rotVInv (G_p.T.rotV (G_p.T.rotV^[4] dm))) = nm 4
                  rw [G_p.T.rotVInv_rotV]; rfl))
            rcases hu2_opp with h | h
            · exact absurd (hrot_inj 3 0 (hnm_3.trans h)) (by decide)
            · exact absurd (hrot_inj 3 4 (hnm_3.trans h)) (by decide)
        · obtain ⟨_, mm, _, _, _, _, _, hmm4, _, _, _⟩ := hcn.2.2 hc3
          have := hdeg5 mm; omega
      let S_all : Finset V := ((Finset.univ : Finset (Fin 7)).image (nbr7 G_p.T e₁)).filter (fun w => G_p.toPlaneTri.adj u₂ w)
      have hcard_le := hS_ex S_all (fun w => by
        simp only [S_all, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨k, hk⟩, h2⟩ => ⟨(hadj1_iff w).mpr ⟨k, hk⟩, h2⟩, fun ⟨h1, h2⟩ => ⟨(hadj1_iff w).mp h1, h2⟩⟩)
      have h2_mem : ({m, nbr7 G_p.T e₁ i} : Finset V) ⊆ S_all := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        simp only [S_all, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        rcases hw with rfl | rfl
        · exact ⟨⟨i₀, hm1⟩, by rw [← hm2]; exact hnbr2_adj_u2 i₀⟩
        · exact ⟨⟨i, rfl⟩, by rw [hij]; exact hnbr2_adj_u2 j⟩
      have := Finset.card_le_card h2_mem
      rw [Finset.card_pair hm'_ne.symm] at this; omega
    have hagree : ∀ i j : Fin 7, nbr7 G_p.T e₁ i = nbr7 G_p.T e₂ j → asym7W i = asym7W j := fun i j h => by
      obtain ⟨rfl, rfl⟩ := hN12_eq i j h; rfl
    have hWn1 := hW_n1
    have hWn2 : ∀ j : Fin 7, W (nbr7 G_p.T e₂ j) = asym7W j := fun j => hW_n2 j (fun i hi => hagree i j hi)
    -- Only cross-edges between `N(u₁) \ {m}` and `N(u₂) \ {m}` are `nm 1 ~ nm 2` and `nm 5 ~ nm 4`!
    have hcross_B : ∀ i j : Fin 7, i ≠ i₀ → j ≠ i₀ →
        G_p.toPlaneTri.adj (nbr7 G_p.T e₁ i) (nbr7 G_p.T e₂ j) →
        (i = i₀ + 1 ∧ j = i₀ + 6) ∨ (i = i₀ + 6 ∧ j = i₀ + 1) := by
      intro i j hi_ne hj_ne hij
      set x := nbr7 G_p.T e₁ i; set y := nbr7 G_p.T e₂ j
      have hxm : x ≠ m := fun h => hi_ne (hnbr1_inj (h.trans hm1.symm))
      have hym : y ≠ m := fun h => hj_ne (hnbr2_inj (h.trans hm2.symm))
      have hxy : x ≠ y := fun h => by obtain ⟨d, h1, h2⟩ := hij; exact G_p.no_loop d (h1.trans (h.trans h2.symm))
      have hxu1 : x ≠ u₁ := hnbr1_ne_u1 i
      have hxu2 : x ≠ u₂ := hu2_not_nbr1 i
      have hyu1 : y ≠ u₁ := hu1_not_nbr2 j
      have hyu2 : y ≠ u₂ := hnbr2_ne_u2 j
      have hmu1 : m ≠ u₁ := by rw [← hm1]; exact hnbr1_ne_u1 i₀
      have hmu2 : m ≠ u₂ := by rw [← hm2]; exact hnbr2_ne_u2 i₀
      have hno_u1y : ¬ G_p.toPlaneTri.adj u₁ y := fun h => by
        obtain ⟨k, hk⟩ := (hadj1_iff y).mp h; exact hj_ne (hN12_eq k j hk).2
      have hno_u2x : ¬ G_p.toPlaneTri.adj u₂ x := fun h => by
        obtain ⟨k, hk⟩ := (hadj2_iff x).mp h; exact hi_ne (hN12_eq i k hk.symm).1
      by_cases hmx : G_p.toPlaneTri.adj m x <;> by_cases hmy : G_p.toPlaneTri.adj m y
      · obtain ⟨kx, hkx⟩ := (hnm_iff x).mp hmx
        obtain ⟨ky, hky⟩ := (hnm_iff y).mp hmy
        have hx15 : kx = 1 ∨ kx = 5 := by
          fin_cases kx
          · exact absurd (hkx.symm.trans hnm_0) hxu1
          · exact Or.inl rfl
          · exfalso; exact fin7_add6_ne i₀ (hN12_eq i (i₀ + 6) (hkx.symm.trans hnm_2')).2
          · exact absurd (hkx.symm.trans hnm_3) hxu2
          · exfalso; exact fin7_add1_ne i₀ (hN12_eq i (i₀ + 1) (hkx.symm.trans hnm_4')).2
          · exact Or.inr rfl
        have hy24 : ky = 2 ∨ ky = 4 := by
          fin_cases ky
          · exact absurd (hky.symm.trans hnm_0) hyu1
          · exfalso; exact fin7_add1_ne i₀ (hN12_eq (i₀ + 1) j (hnm_1'.symm.trans hky)).1
          · exact Or.inl rfl
          · exact absurd (hky.symm.trans hnm_3) hyu2
          · exact Or.inr rfl
          · exfalso; exact fin7_add6_ne i₀ (hN12_eq (i₀ + 6) j (hnm_5'.symm.trans hky)).1
        rcases hx15 with rfl | rfl <;> rcases hy24 with rfl | rfl
        · left; exact ⟨hnbr1_inj (hkx.symm.trans hnm_1'), hnbr2_inj (hky.symm.trans hnm_2')⟩
        · exfalso
          have hor := hGS.common_nbr_of_adj_eq_opp (by rw [vert_rotV_iter_local, hdm_v] : G_p.T.vert (G_p.T.rotV^[1] dm) = m) rfl
            (w := y) hmy (by rw [show G_p.T.head (G_p.T.rotV^[1] dm) = x from hkx]; exact hij)
          have hnm4_opp : nm 4 = nm 2 ∨ nm 4 = nm 0 := by
            rcases hor with h | h
            · left; exact hky.trans (h.trans (by rw [oppLeft_eq_head_rotV]; rfl))
            · right; exact hky.trans (h.trans (by
                rw [oppRight_eq_head_rotVInv]
                change G_p.T.head (G_p.T.rotVInv (G_p.T.rotV dm)) = nm 0
                rw [G_p.T.rotVInv_rotV]; rfl))
          rcases hnm4_opp with h | h
          · exact absurd (hrot_inj 4 2 h) (by decide)
          · exact absurd (hrot_inj 4 0 h) (by decide)
        · exfalso
          have hor := hGS.common_nbr_of_adj_eq_opp (by rw [vert_rotV_iter_local, hdm_v] : G_p.T.vert (G_p.T.rotV^[5] dm) = m) rfl
            (w := y) hmy (by rw [show G_p.T.head (G_p.T.rotV^[5] dm) = x from hkx]; exact hij)
          have hnm2_opp : nm 2 = nm 0 ∨ nm 2 = nm 4 := by
            rcases hor with h | h
            · left; exact hky.trans (h.trans (by
                rw [oppLeft_eq_head_rotV]
                have hpow : G_p.T.rotV^[6] dm = dm := by rw [← hdeg_m_p, ← hdm_v]; exact rotV_pow_deg_local G_p.toPlaneTri dm
                change G_p.T.head (G_p.T.rotV^[6] dm) = nm 0; rw [hpow]; rfl))
            · right; exact hky.trans (h.trans (by
                rw [oppRight_eq_head_rotVInv]
                change G_p.T.head (G_p.T.rotVInv (G_p.T.rotV (G_p.T.rotV^[4] dm))) = nm 4
                rw [G_p.T.rotVInv_rotV]; rfl))
          rcases hnm2_opp with h | h
          · exact absurd (hrot_inj 2 0 h) (by decide)
          · exact absurd (hrot_inj 2 4 h) (by decide)
        · right; exact ⟨hnbr1_inj (hkx.symm.trans hnm_5'), hnbr2_inj (hky.symm.trans hnm_4')⟩
      · exfalso
        exact G_p.no_chordless_four_cycle_of_deg_ge_five hdeg5 hmu2 hym.symm hxm.symm hyu2.symm hxu2.symm hxy.symm
          (by rw [← hm2]; exact G_p.toPlaneTri.adj_symm (hnbr2_adj_u2 i₀))
          (hnbr2_adj_u2 j) (G_p.toPlaneTri.adj_symm hij) (G_p.toPlaneTri.adj_symm hmx)
          hmy hno_u2x
      · exfalso
        exact G_p.no_chordless_four_cycle_of_deg_ge_five hdeg5 hmu1.symm hyu1.symm hxu1.symm hym.symm hxm.symm hxy.symm
          (by rw [← hm1]; exact hnbr1_adj_u1 i₀) hmy (G_p.toPlaneTri.adj_symm hij)
          (G_p.toPlaneTri.adj_symm (hnbr1_adj_u1 i))
          hno_u1y hmx
      · exfalso
        let C5 : List V := [u₁, m, u₂, y, x]
        have hC5 : G_p.toPlaneTri.isChordless C5 := by
          refine ⟨by simp [C5], by simp [C5, hmu1.symm, hu12, hyu1.symm, hxu1.symm, hmu2, hym.symm, hxm.symm, hyu2.symm, hxu2.symm, hxy.symm], ?_, ?_⟩
          · rintro ⟨a, ha⟩; have ha5 : a < 5 := ha
            rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4) with rfl | rfl | rfl | rfl | rfl
            · change G_p.toPlaneTri.adj u₁ m; rw [← hm1]; exact hnbr1_adj_u1 i₀
            · change G_p.toPlaneTri.adj m u₂; rw [← hm2]; exact G_p.toPlaneTri.adj_symm (hnbr2_adj_u2 i₀)
            · exact hnbr2_adj_u2 j
            · exact G_p.toPlaneTri.adj_symm hij
            · simp only [C5, List.length_cons, List.length_nil]; exact G_p.toPlaneTri.adj_symm (hnbr1_adj_u1 i)
          · rintro ⟨a, ha⟩ ⟨b, hb⟩ h1 h2
            have ha5 : a < 5 := ha; have hb5 : b < 5 := hb
            have h1' : (a + 1) % 5 ≠ b := h1; have h2' : (b + 1) % 5 ≠ a := h2
            rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4) with rfl | rfl | rfl | rfl | rfl <;>
            rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) with rfl | rfl | rfl | rfl | rfl
            all_goals try exact absurd rfl h1'
            all_goals try exact absurd rfl h2'
            all_goals try exact fun h => by rcases h with ⟨e, he1, he2⟩; exact G_p.no_loop e (he1.trans he2.symm)
            · change ¬ G_p.toPlaneTri.adj u₁ u₂; exact hno12_p
            · change ¬ G_p.toPlaneTri.adj u₁ y; exact hno_u1y
            · change ¬ G_p.toPlaneTri.adj m y; exact hmy
            · change ¬ G_p.toPlaneTri.adj m x; exact hmx
            · change ¬ G_p.toPlaneTri.adj u₂ u₁; exact fun h => hno12_p (G_p.toPlaneTri.adj_symm h)
            · change ¬ G_p.toPlaneTri.adj u₂ x; exact hno_u2x
            · change ¬ G_p.toPlaneTri.adj y u₁; exact fun h => hno_u1y (G_p.toPlaneTri.adj_symm h)
            · change ¬ G_p.toPlaneTri.adj y m; exact fun h => hmy (G_p.toPlaneTri.adj_symm h)
            · change ¬ G_p.toPlaneTri.adj x m; exact fun h => hmx (G_p.toPlaneTri.adj_symm h)
            · change ¬ G_p.toPlaneTri.adj x u₂; exact fun h => hno_u2x (G_p.toPlaneTri.adj_symm h)
        rcases (G_p.lemma_cycles_4_5 hC5).2 (by simp [C5]) with ⟨w, hw_not, hdw5, hwall⟩ | ⟨w, _, _, _, _, _, hdw4, _⟩
        · have hw1 := hwall u₁ (by simp [C5])
          have hw2 := hwall u₂ (by simp [C5])
          obtain ⟨iw, hiw⟩ := (hadj1_iff w).mp (G_p.toPlaneTri.adj_symm hw1)
          obtain ⟨jw, hjw⟩ := (hadj2_iff w).mp (G_p.toPlaneTri.adj_symm hw2)
          have hiw0 := (hN12_eq iw jw (hiw.trans hjw.symm)).1
          have hwm : w = m := by rw [← hiw, hiw0, hm1]
          exact hw_not (by rw [hwm]; simp [C5])
        · have := hdeg5 w; omega
    -- Now verify all 3 conditions of `hcontra` for Case B:
    have hmem_12 : ∀ x : V, W x ≠ 3 → x ≠ u₁ → x ≠ u₂ →
        (∃ i : Fin 7, nbr7 G_p.T e₁ i = x) ∨ (∃ j : Fin 7, nbr7 G_p.T e₂ j = x) := by
      intro x hx3 hx1 hx2; by_contra hnone; push Not at hnone; exact hx3 (hW_bg x hx1 hx2 hnone.1 hnone.2)
    have hno_tri_1 : ∀ i j k : Fin 7, G_p.toPlaneTri.adj (nbr7 G_p.T e₁ i) (nbr7 G_p.T e₁ j) →
        G_p.toPlaneTri.adj (nbr7 G_p.T e₁ j) (nbr7 G_p.T e₁ k) →
        G_p.toPlaneTri.adj (nbr7 G_p.T e₁ k) (nbr7 G_p.T e₁ i) → False := fun i j k h1 h2 h3' =>
      fin7_no_tri i j k ((hnbr1_chord i j).mp h1) ((hnbr1_chord j k).mp h2) ((hnbr1_chord k i).mp h3')
    have hno_tri_2 : ∀ i j k : Fin 7, G_p.toPlaneTri.adj (nbr7 G_p.T e₂ i) (nbr7 G_p.T e₂ j) →
        G_p.toPlaneTri.adj (nbr7 G_p.T e₂ j) (nbr7 G_p.T e₂ k) →
        G_p.toPlaneTri.adj (nbr7 G_p.T e₂ k) (nbr7 G_p.T e₂ i) → False := fun i j k h1 h2 h3' =>
      fin7_no_tri i j k ((hnbr2_chord i j).mp h1) ((hnbr2_chord j k).mp h2) ((hnbr2_chord k i).mp h3')
    have hcross_B_w : ∀ i j : Fin 7, i ≠ i₀ → j ≠ i₀ →
        G_p.toPlaneTri.adj (nbr7 G_p.T e₁ i) (nbr7 G_p.T e₂ j) →
        (asym7W i = 8 ∧ asym7W j = 2) ∨ (asym7W i = 2 ∧ asym7W j = 8) := fun i j hi hj hadj => by
      rcases hcross_B i j hi hj hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hi0_vals with rfl | rfl <;> decide
    have hface_628 : ∀ a b c : ℤ,
        ((a = 6 ∧ b = 8 ∧ c = 2) ∨ (a = 6 ∧ b = 2 ∧ c = 8) ∨
         (a = 8 ∧ b = 6 ∧ c = 2) ∨ (a = 8 ∧ b = 2 ∧ c = 6) ∨
         (a = 2 ∧ b = 6 ∧ c = 8) ∨ (a = 2 ∧ b = 8 ∧ c = 6)) →
        a + b - 2 * c ≤ 12 := by
      intro a b c h; rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
    have hWm : W m = 6 := by rw [← hm1, hWn1]; rcases hi0_vals with rfl | rfl <;> decide
    have hm_no_bg : ∀ x : V, G_p.toPlaneTri.adj m x → W x ≠ 3 := by
      intro x hmx
      obtain ⟨k, rfl⟩ := (hnm_iff x).mp hmx
      have hall : ∀ k' : Fin 6, W (nm k') ≠ 3 := fun k' => by
        fin_cases k'
        · change W (nm 0) ≠ 3; rw [hnm_0, hW_u1]; norm_num
        · change W (nm 1) ≠ 3; rw [hnm_1', hWn1]; rcases hi0_vals with rfl | rfl <;> decide
        · change W (nm 2) ≠ 3; rw [hnm_2', hWn2]; rcases hi0_vals with rfl | rfl <;> decide
        · change W (nm 3) ≠ 3; rw [hnm_3, hW_u2]; norm_num
        · change W (nm 4) ≠ 3; rw [hnm_4', hWn2]; rcases hi0_vals with rfl | rfl <;> decide
        · change W (nm 5) ≠ 3; rw [hnm_5', hWn1]; rcases hi0_vals with rfl | rfl <;> decide
      exact hall k
    have hcross_pair_tri : ∀ (i1 i2 : Fin 7) (j : Fin 7),
        G_p.toPlaneTri.adj (nbr7 G_p.T e₁ i1) (nbr7 G_p.T e₁ i2) →
        G_p.toPlaneTri.adj (nbr7 G_p.T e₁ i1) (nbr7 G_p.T e₂ j) →
        G_p.toPlaneTri.adj (nbr7 G_p.T e₁ i2) (nbr7 G_p.T e₂ j) →
        i1 = i₀ ∨ i2 = i₀ ∨ j = i₀ := by
      intro i1 i2 j h12 h1j h2j
      by_contra hall; push Not at hall
      have c1 := hcross_B i1 j hall.1 hall.2.2 h1j
      have c2 := hcross_B i2 j hall.2.1 hall.2.2 h2j
      have h12' := (hnbr1_chord i1 i2).mp h12
      exact fin7_cross_B_not_adj i₀ i1 i2 hi0_vals (c1.imp And.left And.left) (c2.imp And.left And.left) h12'
    have hcross_pair_tri2 : ∀ (i : Fin 7) (j1 j2 : Fin 7),
        G_p.toPlaneTri.adj (nbr7 G_p.T e₂ j1) (nbr7 G_p.T e₂ j2) →
        G_p.toPlaneTri.adj (nbr7 G_p.T e₁ i) (nbr7 G_p.T e₂ j1) →
        G_p.toPlaneTri.adj (nbr7 G_p.T e₁ i) (nbr7 G_p.T e₂ j2) →
        i = i₀ ∨ j1 = i₀ ∨ j2 = i₀ := by
      intro i j1 j2 h12 h1j h2j
      by_contra hall; push Not at hall
      have c1 := hcross_B i j1 hall.1 hall.2.1 h1j
      have c2 := hcross_B i j2 hall.1 hall.2.2 h2j
      have h12' := (hnbr2_chord j1 j2).mp h12
      exact fin7_cross_B_not_adj i₀ j1 j2 hi0_vals
        (c1.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2))
        (c2.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)) h12'
    apply hcontra hagree
    · intro d
      by_cases hu : G_p.T.vert d = u₁ ∨ G_p.T.head d = u₁ ∨ G_p.toPlaneTri.oppLeft d = u₁
      · exact hface_u e₁ u₁ (by rwa [hT_eq]) (by rwa [hdeg_eq]) hW_u1 hWn1 _ _ _ hu ⟨d, rfl, rfl, rfl⟩
      by_cases hu2 : G_p.T.vert d = u₂ ∨ G_p.T.head d = u₂ ∨ G_p.toPlaneTri.oppLeft d = u₂
      · exact hface_u e₂ u₂ (by rwa [hT_eq]) (by rwa [hdeg_eq]) hW_u2 hWn2 _ _ _ hu2 ⟨d, rfl, rfl, rfl⟩
      push Not at hu hu2
      have hv_ok := hW_ne10_of_ne _ hu.1 hu2.1
      have hh_ok := hW_ne10_of_ne _ hu.2.1 hu2.2.1
      have ho_ok := hW_ne10_of_ne _ hu.2.2 hu2.2.2
      by_cases h3 : W (G_p.T.vert d) = 3 ∨ W (G_p.T.head d) = 3 ∨ W (G_p.toPlaneTri.oppLeft d) = 3
      · rcases h3 with h3 | h3 | h3
        · have := (face_bound_asym _ _ _ hh_ok ho_ok h3).2.1; linarith
        · have := (face_bound_asym _ _ _ hv_ok ho_ok h3).2.1; linarith
        · exact (face_bound_asym _ _ _ hv_ok hh_ok h3).1
      · push Not at h3
        have h12 : G_p.toPlaneTri.adj (G_p.T.vert d) (G_p.T.head d) := ⟨d, rfl, rfl⟩
        have h23 := G_p.toPlaneTri.adj_head_oppLeft d
        have h31 := G_p.toPlaneTri.adj_symm (G_p.toPlaneTri.adj_vert_oppLeft d)
        have htri_m1 : ∀ (i j : Fin 7), i ≠ i₀ → j ≠ i₀ →
            G_p.toPlaneTri.adj (nbr7 G_p.T e₁ i) (nbr7 G_p.T e₂ j) →
            W (nbr7 G_p.T e₁ i) + W (nbr7 G_p.T e₂ j) - 2 * W m ≤ 12 ∧
            W (nbr7 G_p.T e₁ i) + W m - 2 * W (nbr7 G_p.T e₂ j) ≤ 12 ∧
            W m + W (nbr7 G_p.T e₂ j) - 2 * W (nbr7 G_p.T e₁ i) ≤ 12 := fun i j hi hj hcr => by
          rw [hWn1, hWn2, hWm]
          rcases hcross_B_w i j hi hj hcr with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;> norm_num
        have htri_only_m : ∀ (i1 i2 j : Fin 7),
            G_p.toPlaneTri.adj (nbr7 G_p.T e₁ i1) (nbr7 G_p.T e₁ i2) →
            G_p.toPlaneTri.adj (nbr7 G_p.T e₁ i1) (nbr7 G_p.T e₂ j) →
            G_p.toPlaneTri.adj (nbr7 G_p.T e₁ i2) (nbr7 G_p.T e₂ j) →
            W (nbr7 G_p.T e₁ i1) + W (nbr7 G_p.T e₁ i2) - 2 * W (nbr7 G_p.T e₂ j) ≤ 12 ∧
            W (nbr7 G_p.T e₁ i1) + W (nbr7 G_p.T e₂ j) - 2 * W (nbr7 G_p.T e₁ i2) ≤ 12 ∧
            W (nbr7 G_p.T e₁ i2) + W (nbr7 G_p.T e₂ j) - 2 * W (nbr7 G_p.T e₁ i1) ≤ 12 := fun i1 i2 j h12' h1j h2j => by
          rcases hcross_pair_tri i1 i2 j h12' h1j h2j with h | h | h
          · rw [h] at h12' ⊢
            by_cases hi20 : i2 = i₀
            · rw [hi20] at h12'; exact absurd h12' (by rintro ⟨e, he1, he2⟩; exact G_p.no_loop e (he1.trans he2.symm))
            · by_cases hj0 : j = i₀
              · rw [h, hj0, hm2, ← hm1] at h1j; exact absurd h1j (by rintro ⟨e, he1, he2⟩; exact G_p.no_loop e (he1.trans he2.symm))
              · have := htri_m1 i2 j hi20 hj0 h2j; rw [hm1]; exact ⟨by linarith, by linarith, by linarith⟩
          · rw [h] at h12' ⊢
            by_cases hi10 : i1 = i₀
            · rw [hi10] at h12'; exact absurd h12' (by rintro ⟨e, he1, he2⟩; exact G_p.no_loop e (he1.trans he2.symm))
            · by_cases hj0 : j = i₀
              · rw [h, hj0, hm2, ← hm1] at h2j; exact absurd h2j (by rintro ⟨e, he1, he2⟩; exact G_p.no_loop e (he1.trans he2.symm))
              · have := htri_m1 i1 j hi10 hj0 h1j; rw [hm1]; exact ⟨by linarith, by linarith, by linarith⟩
          · exfalso; rw [h, hm2, ← hm1] at h1j h2j; exact hno_tri_1 i1 i2 i₀ h12' h2j (G_p.toPlaneTri.adj_symm h1j)
        have htri_only_m2 : ∀ (i j1 j2 : Fin 7),
            G_p.toPlaneTri.adj (nbr7 G_p.T e₂ j1) (nbr7 G_p.T e₂ j2) →
            G_p.toPlaneTri.adj (nbr7 G_p.T e₁ i) (nbr7 G_p.T e₂ j1) →
            G_p.toPlaneTri.adj (nbr7 G_p.T e₁ i) (nbr7 G_p.T e₂ j2) →
            W (nbr7 G_p.T e₁ i) + W (nbr7 G_p.T e₂ j1) - 2 * W (nbr7 G_p.T e₂ j2) ≤ 12 ∧
            W (nbr7 G_p.T e₁ i) + W (nbr7 G_p.T e₂ j2) - 2 * W (nbr7 G_p.T e₂ j1) ≤ 12 ∧
            W (nbr7 G_p.T e₂ j1) + W (nbr7 G_p.T e₂ j2) - 2 * W (nbr7 G_p.T e₁ i) ≤ 12 := fun i j1 j2 h12' h1j h2j => by
          rcases hcross_pair_tri2 i j1 j2 h12' h1j h2j with h | h | h
          · exfalso; rw [h, hm1, ← hm2] at h1j h2j; exact hno_tri_2 j1 j2 i₀ h12' (G_p.toPlaneTri.adj_symm h2j) h1j
          · rw [h] at h12' ⊢
            by_cases hi0 : i = i₀
            · rw [hi0, hm1, ← hm2] at h1j; rw [h] at h1j; exact absurd h1j (by rintro ⟨e, he1, he2⟩; exact G_p.no_loop e (he1.trans he2.symm))
            · by_cases hj20 : j2 = i₀
              · rw [hj20] at h12'; exact absurd h12' (by rintro ⟨e, he1, he2⟩; exact G_p.no_loop e (he1.trans he2.symm))
              · have := htri_m1 i j2 hi0 hj20 h2j; rw [hm2]; exact ⟨by linarith, by linarith, by linarith⟩
          · rw [h] at h12' ⊢
            by_cases hi0 : i = i₀
            · rw [hi0, hm1, ← hm2] at h2j; rw [h] at h2j; exact absurd h2j (by rintro ⟨e, he1, he2⟩; exact G_p.no_loop e (he1.trans he2.symm))
            · by_cases hj10 : j1 = i₀
              · rw [hj10] at h12'; exact absurd h12' (by rintro ⟨e, he1, he2⟩; exact G_p.no_loop e (he1.trans he2.symm))
              · have := htri_m1 i j1 hi0 hj10 h1j; rw [hm2]; exact ⟨by linarith, by linarith, by linarith⟩
        rcases hmem_12 _ h3.1 hu.1 hu2.1 with ⟨i1, hi1⟩ | ⟨j1, hj1⟩ <;>
        rcases hmem_12 _ h3.2.1 hu.2.1 hu2.2.1 with ⟨i2, hi2⟩ | ⟨j2, hj2⟩ <;>
        rcases hmem_12 _ h3.2.2 hu.2.2 hu2.2.2 with ⟨i3, hi3⟩ | ⟨j3, hj3⟩
        · exfalso; simp only [← hi1, ← hi2, ← hi3] at h12 h23 h31; exact hno_tri_1 i1 i2 i3 h12 h23 h31
        · simp only [← hi1, ← hi2, ← hj3] at h12 h23 h31 ⊢
          have := (htri_only_m i1 i2 j3 h12 (G_p.toPlaneTri.adj_symm h31) h23).1; linarith
        · simp only [← hi1, ← hj2, ← hi3] at h12 h23 h31 ⊢
          have := (htri_only_m i1 i3 j2 (G_p.toPlaneTri.adj_symm h31) h12 (G_p.toPlaneTri.adj_symm h23)).2.1; linarith
        · simp only [← hi1, ← hj2, ← hj3] at h12 h23 h31 ⊢
          have := (htri_only_m2 i1 j2 j3 h23 h12 (G_p.toPlaneTri.adj_symm h31)).1; linarith
        · simp only [← hj1, ← hi2, ← hi3] at h12 h23 h31 ⊢
          have := (htri_only_m i2 i3 j1 h23 (G_p.toPlaneTri.adj_symm h12) h31).2.1; linarith
        · simp only [← hj1, ← hi2, ← hj3] at h12 h23 h31 ⊢
          have := (htri_only_m2 i2 j1 j3 (G_p.toPlaneTri.adj_symm h31) (G_p.toPlaneTri.adj_symm h12) h23).1; linarith
        · simp only [← hj1, ← hj2, ← hi3] at h12 h23 h31 ⊢
          have := (htri_only_m2 i3 j1 j2 h12 h31 (G_p.toPlaneTri.adj_symm h23)).2.2; linarith
        · exfalso; simp only [← hj1, ← hj2, ← hj3] at h12 h23 h31; exact hno_tri_2 j1 j2 j3 h12 h23 h31
    · intro d
      by_cases hu : G_p.T.vert d = u₁ ∨ G_p.T.head d = u₁
      · exact hedge_u_rad e₁ u₁ (by rwa [hT_eq]) (by rwa [hdeg_eq]) hW_u1 hWn1 d hu
      by_cases hu2 : G_p.T.vert d = u₂ ∨ G_p.T.head d = u₂
      · exact hedge_u_rad e₂ u₂ (by rwa [hT_eq]) (by rwa [hdeg_eq]) hW_u2 hWn2 d hu2
      push Not at hu hu2
      have hne_opp := hGS.oppLeft_ne_oppRight hdeg4 d
      -- Clean direct edge helper for any `x ∈ N(u₁) \ {m}` adjacent to background `y` (`W y = 3`):
      have hedge_1_bg : ∀ (i : Fin 7) (y oL oR : V), i ≠ i₀ → W y = 3 →
          oL ≠ oR → oL ≠ u₁ → oL ≠ u₂ → oR ≠ u₁ → oR ≠ u₂ →
          G_p.toPlaneTri.adj (nbr7 G_p.T e₁ i) oL → G_p.toPlaneTri.adj (nbr7 G_p.T e₁ i) oR →
          W (nbr7 G_p.T e₁ i) + W y - W oL - W oR ≤ 6 := by
        intro i y oL oR hi_ne hwy hne hL1 hL2 hR1 hR2 hLo hRo
        rw [hWn1, hwy]
        have hinfo : ∀ o : V, o ≠ u₁ → o ≠ u₂ → G_p.toPlaneTri.adj (nbr7 G_p.T e₁ i) o →
            W o = 3 ∨
            (∃ i' : Fin 7, nbr7 G_p.T e₁ i' = o ∧ (i' = i + 1 ∨ i' = i + 6)) ∨
            (∃ j' : Fin 7, nbr7 G_p.T e₂ j' = o ∧ j' ≠ i₀ ∧ ((i = i₀ + 1 ∧ j' = i₀ + 6) ∨ (i = i₀ + 6 ∧ j' = i₀ + 1))) := by
          intro o h1 h2 ho
          by_cases h3 : W o = 3; · exact Or.inl h3
          rcases hmem_12 o h3 h1 h2 with ⟨i', hi'⟩ | ⟨j', hj'⟩
          · exact Or.inr (Or.inl ⟨i', hi', (hnbr1_chord i i').mp (by rwa [hi'])⟩)
          · by_cases hj0 : j' = i₀
            · rw [hj0] at hj'
              exact Or.inr (Or.inl ⟨i₀, by rw [hm1, ← hm2, hj'], (hnbr1_chord i i₀).mp (by rwa [hm1, ← hm2, hj'])⟩)
            · exact Or.inr (Or.inr ⟨j', hj', hj0, hcross_B i j' hi_ne hj0 (by rwa [hj'])⟩)
        have hL' := hinfo oL hL1 hL2 hLo
        have hR' := hinfo oR hR1 hR2 hRo
        have hq := (asym7_ineqs i).2.2.1
        by_cases hi16 : i = i₀ + 1 ∨ i = i₀ + 6
        · by_cases hwi2 : asym7W i = 2
          · have := (hW_bounds oL).1; have := (hW_bounds oR).1; omega
          · have hge2_unique : ∀ o : V,
                (W o = 3 ∨ (∃ i' : Fin 7, nbr7 G_p.T e₁ i' = o ∧ (i' = i + 1 ∨ i' = i + 6)) ∨
                  (∃ j' : Fin 7, nbr7 G_p.T e₂ j' = o ∧ j' ≠ i₀ ∧ ((i = i₀ + 1 ∧ j' = i₀ + 6) ∨ (i = i₀ + 6 ∧ j' = i₀ + 1)))) →
                2 ≤ W o ∧ (W o = 2 → o = nbr7 G_p.T e₂ (if i = i₀ + 1 then i₀ + 6 else i₀ + 1)) := by
              rintro o (h3 | ⟨i', rfl, h16⟩ | ⟨j', rfl, _, hcr⟩)
              · exact ⟨by omega, fun h => by omega⟩
              · rw [hWn1]
                have hge3 : 3 ≤ asym7W i' :=
                  fin7_i0_adj_ge3 i₀ i i' hi0_vals hi16 (asym7_i0_ne2_eq8 i₀ i hi0_vals hi16 hwi2) h16
                exact ⟨by omega, fun h => by omega⟩
              · rw [hWn2]
                refine ⟨by rcases hcr with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hi0_vals with rfl | rfl <;> decide, fun _ => ?_⟩
                congr 1; rcases hcr with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
                · simp [h1]
                · have hne' : ¬ (i = i₀ + 1) := by rw [h1]; rcases hi0_vals with rfl | rfl <;> decide
                  simp [hne']
            have hL2u := hge2_unique oL hL'
            have hR2u := hge2_unique oR hR'
            have hsum5 : 5 ≤ W oL + W oR := by
              by_cases h2 : W oL = 2
              · have : W oR ≠ 2 := fun h2' => hne ((hL2u.2 h2).trans (hR2u.2 h2').symm); omega
              · omega
            have hwi8 : asym7W i ≤ 8 := (asym7W_bounds i).2; omega
        · rcases hL' with hL3 | ⟨iL, rfl, hL16⟩ | ⟨_, _, _, hc⟩ <;>
          rcases hR' with hR3 | ⟨iR, rfl, hR16⟩ | ⟨_, _, _, hc⟩
          all_goals try (rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩; exact absurd (Or.inl h1) hi16; exact absurd (Or.inr h1) hi16)
          · rw [hL3, hR3]; have := (asym7W_bounds i).2; omega
          · rw [hL3, hWn1]; have := asym7_edge_bg_one i iR hR16; omega
          · rw [hR3, hWn1]; have := asym7_edge_bg_one i iL hL16; omega
          · rw [hWn1, hWn1]; rcases hL16 with rfl | rfl <;> rcases hR16 with rfl | rfl
            · exact absurd rfl hne
            · omega
            · omega
            · exact absurd rfl hne
      have hedge_2_bg : ∀ (j : Fin 7) (y oL oR : V), j ≠ i₀ → W y = 3 →
          oL ≠ oR → oL ≠ u₁ → oL ≠ u₂ → oR ≠ u₁ → oR ≠ u₂ →
          G_p.toPlaneTri.adj (nbr7 G_p.T e₂ j) oL → G_p.toPlaneTri.adj (nbr7 G_p.T e₂ j) oR →
          W (nbr7 G_p.T e₂ j) + W y - W oL - W oR ≤ 6 := by
        intro j y oL oR hj_ne hwy hne hL1 hL2 hR1 hR2 hLo hRo
        rw [hWn2, hwy]
        have hinfo : ∀ o : V, o ≠ u₁ → o ≠ u₂ → G_p.toPlaneTri.adj (nbr7 G_p.T e₂ j) o →
            W o = 3 ∨
            (∃ j' : Fin 7, nbr7 G_p.T e₂ j' = o ∧ (j' = j + 1 ∨ j' = j + 6)) ∨
            (∃ i' : Fin 7, nbr7 G_p.T e₁ i' = o ∧ i' ≠ i₀ ∧ ((i' = i₀ + 1 ∧ j = i₀ + 6) ∨ (i' = i₀ + 6 ∧ j = i₀ + 1))) := by
          intro o h1 h2 ho
          by_cases h3 : W o = 3; · exact Or.inl h3
          rcases hmem_12 o h3 h1 h2 with ⟨i', hi'⟩ | ⟨j', hj'⟩
          · by_cases hi0 : i' = i₀
            · rw [hi0] at hi'
              exact Or.inr (Or.inl ⟨i₀, by rw [hm2, ← hm1, hi'], (hnbr2_chord j i₀).mp (by rwa [hm2, ← hm1, hi'])⟩)
            · exact Or.inr (Or.inr ⟨i', hi', hi0, hcross_B i' j hi0 hj_ne (G_p.toPlaneTri.adj_symm (by rwa [hi']))⟩)
          · exact Or.inr (Or.inl ⟨j', hj', (hnbr2_chord j j').mp (by rwa [hj'])⟩)
        have hL' := hinfo oL hL1 hL2 hLo
        have hR' := hinfo oR hR1 hR2 hRo
        have hq := (asym7_ineqs j).2.2.1
        by_cases hj16 : j = i₀ + 1 ∨ j = i₀ + 6
        · by_cases hwj2 : asym7W j = 2
          · have := (hW_bounds oL).1; have := (hW_bounds oR).1; omega
          · have hge2_unique : ∀ o : V,
                (W o = 3 ∨ (∃ j' : Fin 7, nbr7 G_p.T e₂ j' = o ∧ (j' = j + 1 ∨ j' = j + 6)) ∨
                  (∃ i' : Fin 7, nbr7 G_p.T e₁ i' = o ∧ i' ≠ i₀ ∧ ((i' = i₀ + 1 ∧ j = i₀ + 6) ∨ (i' = i₀ + 6 ∧ j = i₀ + 1)))) →
                2 ≤ W o ∧ (W o = 2 → o = nbr7 G_p.T e₁ (if j = i₀ + 1 then i₀ + 6 else i₀ + 1)) := by
              rintro o (h3 | ⟨j', rfl, h16⟩ | ⟨i', rfl, _, hcr⟩)
              · exact ⟨by omega, fun h => by omega⟩
              · rw [hWn2]
                have hge3 : 3 ≤ asym7W j' :=
                  fin7_i0_adj_ge3 i₀ j j' hi0_vals hj16 (asym7_i0_ne2_eq8 i₀ j hi0_vals hj16 hwj2) h16
                exact ⟨by omega, fun h => by omega⟩
              · rw [hWn1]
                refine ⟨by rcases hcr with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hi0_vals with rfl | rfl <;> decide, fun _ => ?_⟩
                congr 1; rcases hcr with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
                · have hne' : ¬ (j = i₀ + 1) := by rw [h2]; rcases hi0_vals with rfl | rfl <;> decide
                  simp [hne']
                · simp [h2]
            have hL2u := hge2_unique oL hL'
            have hR2u := hge2_unique oR hR'
            have hsum5 : 5 ≤ W oL + W oR := by
              by_cases h2 : W oL = 2
              · have : W oR ≠ 2 := fun h2' => hne ((hL2u.2 h2).trans (hR2u.2 h2').symm); omega
              · omega
            have hwj8 : asym7W j ≤ 8 := (asym7W_bounds j).2; omega
        · rcases hL' with hL3 | ⟨jL, rfl, hL16⟩ | ⟨_, _, _, hc⟩ <;>
          rcases hR' with hR3 | ⟨jR, rfl, hR16⟩ | ⟨_, _, _, hc⟩
          all_goals try (rcases hc with ⟨_, h2⟩ | ⟨_, h2⟩; exact absurd (Or.inr h2) hj16; exact absurd (Or.inl h2) hj16)
          · rw [hL3, hR3]; have := (asym7W_bounds j).2; omega
          · rw [hL3, hWn2]; have := asym7_edge_bg_one j jR hR16; omega
          · rw [hR3, hWn2]; have := asym7_edge_bg_one j jL hL16; omega
          · rw [hWn2, hWn2]; rcases hL16 with rfl | rfl <;> rcases hR16 with rfl | rfl
            · exact absurd rfl hne
            · omega
            · omega
            · exact absurd rfl hne
      have hedge_cross : ∀ (i j : Fin 7), i ≠ i₀ → j ≠ i₀ →
          G_p.T.vert d = nbr7 G_p.T e₁ i → G_p.T.head d = nbr7 G_p.T e₂ j →
          W (G_p.T.vert d) + W (G_p.T.head d) - W (G_p.toPlaneTri.oppLeft d) - W (G_p.toPlaneTri.oppRight d) ≤ 6 := by
        intro i j hi hj hv hh
        have hcr := hcross_B i j hi hj (by rw [← hv, ← hh]; exact ⟨d, rfl, rfl⟩)
        have hcw := hcross_B_w i j hi hj (by rw [← hv, ← hh]; exact ⟨d, rfl, rfl⟩)
        have hm_adj1 : G_p.toPlaneTri.adj (nbr7 G_p.T e₁ i) m := by
          rw [← hm1]; exact (hnbr1_chord i i₀).mpr (by rcases hcr with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hi0_vals with rfl | rfl <;> decide)
        have hm_adj2 : G_p.toPlaneTri.adj (nbr7 G_p.T e₂ j) m := by
          rw [← hm2]; exact (hnbr2_chord j i₀).mpr (by rcases hcr with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hi0_vals with rfl | rfl <;> decide)
        have hm_opp := hGS.common_nbr_of_adj_eq_opp hv hh hm_adj1 hm_adj2
        rw [hv, hh, hWn1, hWn2]
        have hsum10 : asym7W i + asym7W j = 10 := by rcases hcw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        have hnnL := (hW_bounds (G_p.toPlaneTri.oppLeft d)).1
        have hnnR := (hW_bounds (G_p.toPlaneTri.oppRight d)).1
        rcases hm_opp with h | h <;> (rw [← h, hWm]; omega)
      by_cases hv1 : ∃ i : Fin 7, nbr7 G_p.T e₁ i = G_p.T.vert d
      · rcases hv1 with ⟨i, hi⟩
        by_cases hh1 : ∃ i' : Fin 7, nbr7 G_p.T e₁ i' = G_p.T.head d
        · rcases hh1 with ⟨i', hi'⟩; exact hedge_u_rim e₁ u₁ (by rwa [hT_eq]) (by rwa [hdeg_eq]) hW_u1 hWn1 d i i' hi.symm hi'.symm
        · by_cases hh2 : ∃ j : Fin 7, nbr7 G_p.T e₂ j = G_p.T.head d
          · rcases hh2 with ⟨j, hj⟩
            by_cases hi0 : i = i₀
            · rw [hi0] at hi; exact hedge_u_rim e₂ u₂ (by rwa [hT_eq]) (by rwa [hdeg_eq]) hW_u2 hWn2 d i₀ j (hi.symm.trans (hm1.trans hm2.symm)) hj.symm
            · by_cases hj0 : j = i₀
              · rw [hj0] at hj; exact hedge_u_rim e₁ u₁ (by rwa [hT_eq]) (by rwa [hdeg_eq]) hW_u1 hWn1 d i i₀ hi.symm (hj.symm.trans (hm2.trans hm1.symm))
              · exact hedge_cross i j hi0 hj0 hi.symm hj.symm
          · have hi_ne : i ≠ i₀ := fun h => by
              subst h; have hmd : G_p.toPlaneTri.adj m (G_p.T.head d) := by rw [← hm1, hi]; exact ⟨d, rfl, rfl⟩
              exact hm_no_bg _ hmd (hW_bg _ hu.2 hu2.2 (fun i' h' => hh1 ⟨i', h'⟩) (fun j h' => hh2 ⟨j, h'⟩))
            have hno_u1 : G_p.toPlaneTri.oppLeft d ≠ u₁ ∧ G_p.toPlaneTri.oppRight d ≠ u₁ :=
              ⟨fun h => hh1 ((hadj1_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_head_oppLeft d))),
               fun h => hh1 ((hadj1_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_head_oppRight d)))⟩
            have hno_u2 : G_p.toPlaneTri.oppLeft d ≠ u₂ ∧ G_p.toPlaneTri.oppRight d ≠ u₂ :=
              ⟨fun h => hh2 ((hadj2_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_head_oppLeft d))),
               fun h => hh2 ((hadj2_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_head_oppRight d)))⟩
            rw [← hi]
            exact hedge_1_bg i (G_p.T.head d) _ _ hi_ne
              (hW_bg _ hu.2 hu2.2 (fun i' h' => hh1 ⟨i', h'⟩) (fun j h' => hh2 ⟨j, h'⟩))
              hne_opp hno_u1.1 hno_u2.1 hno_u1.2 hno_u2.2
              (by rw [hi]; exact G_p.toPlaneTri.adj_vert_oppLeft d)
              (by rw [hi]; exact G_p.toPlaneTri.adj_vert_oppRight d)
      · by_cases hv2 : ∃ j : Fin 7, nbr7 G_p.T e₂ j = G_p.T.vert d
        · rcases hv2 with ⟨j, hj⟩
          by_cases hh2 : ∃ j' : Fin 7, nbr7 G_p.T e₂ j' = G_p.T.head d
          · rcases hh2 with ⟨j', hj'⟩; exact hedge_u_rim e₂ u₂ (by rwa [hT_eq]) (by rwa [hdeg_eq]) hW_u2 hWn2 d j j' hj.symm hj'.symm
          · by_cases hh1 : ∃ i : Fin 7, nbr7 G_p.T e₁ i = G_p.T.head d
            · rcases hh1 with ⟨i, hi⟩
              by_cases hj0 : j = i₀
              · rw [hj0] at hj; exact hedge_u_rim e₁ u₁ (by rwa [hT_eq]) (by rwa [hdeg_eq]) hW_u1 hWn1 d i₀ i (hj.symm.trans (hm2.trans hm1.symm)) hi.symm
              · by_cases hi0 : i = i₀
                · rw [hi0] at hi; exact hedge_u_rim e₂ u₂ (by rwa [hT_eq]) (by rwa [hdeg_eq]) hW_u2 hWn2 d j i₀ hj.symm (hi.symm.trans (hm1.trans hm2.symm))
                · have hcr := hcross_B i j hi0 hj0 (G_p.toPlaneTri.adj_symm (by rw [hj, hi]; exact ⟨d, rfl, rfl⟩))
                  have hcw := hcross_B_w i j hi0 hj0 (G_p.toPlaneTri.adj_symm (by rw [hj, hi]; exact ⟨d, rfl, rfl⟩))
                  have hm_adj2 : G_p.toPlaneTri.adj (nbr7 G_p.T e₂ j) m := by
                    rw [← hm2]; exact (hnbr2_chord j i₀).mpr (by rcases hcr with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hi0_vals with rfl | rfl <;> decide)
                  have hm_adj1 : G_p.toPlaneTri.adj (nbr7 G_p.T e₁ i) m := by
                    rw [← hm1]; exact (hnbr1_chord i i₀).mpr (by rcases hcr with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hi0_vals with rfl | rfl <;> decide)
                  have hm_opp := hGS.common_nbr_of_adj_eq_opp hj.symm hi.symm hm_adj2 hm_adj1
                  rw [← hj, ← hi, hWn1, hWn2]
                  have hsum10 : asym7W i + asym7W j = 10 := by rcases hcw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
                  have hnnL := (hW_bounds (G_p.toPlaneTri.oppLeft d)).1
                  have hnnR := (hW_bounds (G_p.toPlaneTri.oppRight d)).1
                  rcases hm_opp with h | h <;> (rw [← h, hWm]; omega)
            · have hj_ne : j ≠ i₀ := fun h => by
                subst h; have hmd : G_p.toPlaneTri.adj m (G_p.T.head d) := by rw [← hm2, hj]; exact ⟨d, rfl, rfl⟩
                exact hm_no_bg _ hmd (hW_bg _ hu.2 hu2.2 (fun i h' => hh1 ⟨i, h'⟩) (fun j' h' => hh2 ⟨j', h'⟩))
              have hno_u1 : G_p.toPlaneTri.oppLeft d ≠ u₁ ∧ G_p.toPlaneTri.oppRight d ≠ u₁ :=
                ⟨fun h => hh1 ((hadj1_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_head_oppLeft d))),
                 fun h => hh1 ((hadj1_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_head_oppRight d)))⟩
              have hno_u2 : G_p.toPlaneTri.oppLeft d ≠ u₂ ∧ G_p.toPlaneTri.oppRight d ≠ u₂ :=
                ⟨fun h => hh2 ((hadj2_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_head_oppLeft d))),
                 fun h => hh2 ((hadj2_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_head_oppRight d)))⟩
              rw [← hj]
              exact hedge_2_bg j (G_p.T.head d) _ _ hj_ne
                (hW_bg _ hu.2 hu2.2 (fun i h' => hh1 ⟨i, h'⟩) (fun j' h' => hh2 ⟨j', h'⟩))
                hne_opp hno_u1.1 hno_u2.1 hno_u1.2 hno_u2.2
                (by rw [hj]; exact G_p.toPlaneTri.adj_vert_oppLeft d)
                (by rw [hj]; exact G_p.toPlaneTri.adj_vert_oppRight d)
        · have hvw : W (G_p.T.vert d) = 3 := hW_bg _ hu.1 hu2.1 (fun i h => hv1 ⟨i, h⟩) (fun j h => hv2 ⟨j, h⟩)
          by_cases hh_bg : W (G_p.T.head d) = 3
          · rw [hvw, hh_bg]; have := (hW_bounds (G_p.toPlaneTri.oppLeft d)).1; have := (hW_bounds (G_p.toPlaneTri.oppRight d)).1; omega
          · have hno_u1 : G_p.toPlaneTri.oppLeft d ≠ u₁ ∧ G_p.toPlaneTri.oppRight d ≠ u₁ :=
              ⟨fun h => hv1 ((hadj1_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_vert_oppLeft d))),
               fun h => hv1 ((hadj1_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_vert_oppRight d)))⟩
            have hno_u2 : G_p.toPlaneTri.oppLeft d ≠ u₂ ∧ G_p.toPlaneTri.oppRight d ≠ u₂ :=
              ⟨fun h => hv2 ((hadj2_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_vert_oppLeft d))),
               fun h => hv2 ((hadj2_iff _).mp (G_p.toPlaneTri.adj_symm (h ▸ G_p.toPlaneTri.adj_vert_oppRight d)))⟩
            rcases hmem_12 _ hh_bg hu.2 hu2.2 with ⟨i, hi⟩ | ⟨j, hj⟩
            · have hi_ne : i ≠ i₀ := fun h => by
                subst h; exact hm_no_bg _ (by rw [← hm1, hi]; exact G_p.toPlaneTri.adj_symm ⟨d, rfl, rfl⟩) hvw
              rw [← hi, add_comm]
              exact hedge_1_bg i (G_p.T.vert d) _ _ hi_ne hvw hne_opp hno_u1.1 hno_u2.1 hno_u1.2 hno_u2.2
                (by rw [hi]; exact G_p.toPlaneTri.adj_head_oppLeft d)
                (by rw [hi]; exact G_p.toPlaneTri.adj_head_oppRight d)
            · have hj_ne : j ≠ i₀ := fun h => by
                subst h; exact hm_no_bg _ (by rw [← hm2, hj]; exact G_p.toPlaneTri.adj_symm ⟨d, rfl, rfl⟩) hvw
              rw [← hj, add_comm]
              exact hedge_2_bg j (G_p.T.vert d) _ _ hj_ne hvw hne_opp hno_u1.1 hno_u2.1 hno_u1.2 hno_u2.2
                (by rw [hj]; exact G_p.toPlaneTri.adj_head_oppLeft d)
                (by rw [hj]; exact G_p.toPlaneTri.adj_head_oppRight d)
    · intro x hx
      by_cases hx1 : x = u₁; · rw [hx1] at hx ⊢; exact hwall_u e₁ u₁ (by rwa [hT_eq]) (by rwa [hdeg_eq]) hW_u1 hWn1 hx
      by_cases hx2 : x = u₂; · rw [hx2] at hx ⊢; exact hwall_u e₂ u₂ (by rwa [hT_eq]) (by rwa [hdeg_eq]) hW_u2 hWn2 hx
      have hW_le8 : W x ≤ 8 := by
        have h := hW_ne10_of_ne x hx1 hx2; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
      by_cases h8 : W x = 8
      · have hge2 : ∀ y : V, G_p.toPlaneTri.adj x y → 2 ≤ W y := by
          intro y hxy
          by_cases hy1 : y = u₁; · rw [hy1, hW_u1]; norm_num
          by_cases hy2 : y = u₂; · rw [hy2, hW_u2]; norm_num
          by_cases hy3 : W y = 3; · omega
          rcases hmem_12 x (by omega) hx1 hx2 with ⟨i, hi⟩ | ⟨j, hj⟩
          · rw [← hi, hWn1] at h8
            have hi34 : i = 3 ∨ i = 4 := asym7W_eq8_iff i h8
            rcases hmem_12 y hy3 hy1 hy2 with ⟨i', hi'⟩ | ⟨j', hj'⟩
            · rw [← hi', hWn1]; have := (hnbr1_chord i i').mp (by rwa [hi, hi'])
              rcases hi34 with rfl | rfl <;> rcases this with rfl | rfl <;> decide
            · by_cases hj0 : j' = i₀
              · subst hj0; rw [← hj', hm2, hWm]; norm_num
              · have hi0 : i ≠ i₀ := by rcases hi34 with rfl | rfl <;> rcases hi0_vals with rfl | rfl <;> decide
                rw [← hj', hWn2]
                rcases hcross_B_w i j' hi0 hj0 (by rwa [hi, hj']) with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
          · rw [← hj, hWn2] at h8
            have hj34 : j = 3 ∨ j = 4 := asym7W_eq8_iff j h8
            rcases hmem_12 y hy3 hy1 hy2 with ⟨i', hi'⟩ | ⟨j', hj'⟩
            · by_cases hi0 : i' = i₀
              · subst hi0; rw [← hi', hm1, hWm]; norm_num
              · have hj0 : j ≠ i₀ := by rcases hj34 with rfl | rfl <;> rcases hi0_vals with rfl | rfl <;> decide
                rw [← hi', hWn1]
                rcases hcross_B_w i' j hi0 hj0 (G_p.toPlaneTri.adj_symm (by rwa [hj, hi'])) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega
            · rw [← hj', hWn2]; have := (hnbr2_chord j j').mp (by rwa [hj, hj'])
              rcases hj34 with rfl | rfl <;> rcases this with rfl | rfl <;> decide
        obtain ⟨dw, hdwv, hdwp, hdwn, _, _⟩ := G_p.wall_three_sectors x hx
        have h2n := hge2 _ ⟨G_p.T.rotV^[3] dw, by rw [vert_rotV_iter_local, hdwv], hdwn⟩
        have h2p := hge2 _ ⟨dw, hdwv, hdwp⟩
        omega
      · have hle6 : W x ≤ 6 := by
          have h := hW_ne10_of_ne x hx1 hx2; simp only [Finset.mem_insert, Finset.mem_singleton] at h; omega
        have := (hW_bounds (G_p.wNext x)).1; have := (hW_bounds (G_p.wPrev x)).1; omega

end ExcessTwo

end Conjectures.ArxivProblems.TriangularMinusOneAux
