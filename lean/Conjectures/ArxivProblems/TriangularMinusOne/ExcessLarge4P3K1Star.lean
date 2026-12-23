import Conjectures.ArxivProblems.TriangularMinusOne.ExcessLarge4P4End

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section ExcessLarge4P3K1

variable {D V : Type*}

def p0122W (i : Fin 7) : ℤ :=
  match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 2 | 5 => 2 | _ => 1

private lemma p3k1_nbr7_opp_face (G : PhysPlane D V) {u : V} (hdu : G.deg u = 7)
    {e₀ : D} (he₀ : G.T.vert e₀ = u) {a b c : V} (hor : a = u ∨ b = u ∨ c = u)
    (hf : G.toPlaneTri.isFace a b c) (W : V → ℤ) (cW : ℤ) (pW : Fin 7 → ℤ)
    (hWuc : W u = cW) (hWn : ∀ i : Fin 7, W (nbr7 G.T e₀ i) = pW i)
    (hpface : ∀ i : Fin 7,
      cW + pW i - 2 * pW (i + 6) ≤ 12 ∧
      pW i + pW (i + 6) - 2 * cW ≤ 12 ∧
      pW (i + 6) + cW - 2 * pW i ≤ 12) :
    W a + W b - 2 * W c ≤ 12 := by
  have hcyc : ∀ x y z : V, G.toPlaneTri.isFace x y z → x = u →
      W x + W y - 2 * W z ≤ 12 ∧ W y + W z - 2 * W x ≤ 12 ∧ W z + W x - 2 * W y ≤ 12 := by
    rintro x y z ⟨d, hd1, hd2, hd3⟩ rfl
    obtain ⟨k, hk, hkeq⟩ := rotVInv_trans G.toPlaneTri e₀ d (he₀.trans hd1.symm)
    rw [he₀, hdu] at hk
    set i : Fin 7 := ⟨k, hk⟩
    have hy : y = nbr7 G.T e₀ i := by rw [← hd2, ← hkeq]; rfl
    have hz : z = nbr7 G.T e₀ (i + 6) := by
      rw [← hd3, ← hkeq]; exact oppLeft_eq_nbr7 G.toSimplePlaneTri hdu he₀ i
    rw [hWuc, hy, hz, hWn, hWn]; exact hpface i
  rcases hor with rfl | rfl | rfl
  · exact (hcyc a b c hf rfl).1
  · exact (hcyc b c a (G.toPlaneTri.isFace_cyc hf) rfl).2.2
  · exact (hcyc c a b (G.toPlaneTri.isFace_cyc (G.toPlaneTri.isFace_cyc hf)) rfl).2.1

private lemma p3k1_nbr7_rad_edge (G : PhysPlane D V) {u : V} (hdu : G.deg u = 7)
    {e₀ : D} (he₀ : G.T.vert e₀ = u) (d : D) (hor : G.T.vert d = u ∨ G.T.head d = u)
    (W : V → ℤ) (cW : ℤ) (pW : Fin 7 → ℤ)
    (hWuc : W u = cW) (hWn : ∀ i : Fin 7, W (nbr7 G.T e₀ i) = pW i)
    (hpedge : ∀ i : Fin 7, cW + pW i - pW (i + 6) - pW (i + 1) ≤ 6) :
    W (G.T.vert d) + W (G.T.head d) - W (G.toPlaneTri.oppLeft d) - W (G.toPlaneTri.oppRight d) ≤ 6 := by
  have haux : ∀ d' : D, G.T.vert d' = u →
      W (G.T.vert d') + W (G.T.head d') - W (G.toPlaneTri.oppLeft d') - W (G.toPlaneTri.oppRight d') ≤ 6 := by
    intro d' hd'
    obtain ⟨k, hk, hkeq⟩ := rotVInv_trans G.toPlaneTri e₀ d' (he₀.trans hd'.symm)
    rw [he₀, hdu] at hk
    set i : Fin 7 := ⟨k, hk⟩
    rw [hd', hWuc, ← hkeq]
    change cW + W (nbr7 G.T e₀ i) - W (G.toPlaneTri.oppLeft (G.T.rotVInv^[i.val] e₀)) -
      W (G.toPlaneTri.oppRight (G.T.rotVInv^[i.val] e₀)) ≤ 6
    rw [oppLeft_eq_nbr7 G.toSimplePlaneTri hdu he₀ i, oppRight_eq_nbr7 G.toSimplePlaneTri hdu he₀ i,
        hWn, hWn, hWn]
    exact hpedge i
  rcases hor with hv | hh
  · exact haux d hv
  · have := haux (G.T.twin d) hh
    have ht1 : G.T.head (G.T.twin d) = G.T.vert d := by unfold DartTri.head; rw [G.T.twin_invol]
    rw [ht1, oppLeft_twin, oppRight_twin] at this
    change W (G.T.head d) + W (G.T.vert d) - _ - _ ≤ 6 at this; omega

private lemma p3k1_nbr7_wall (G : PhysPlane D V) {u : V} (hdu : G.deg u = 7)
    {e₀ : D} (he₀ : G.T.vert e₀ = u) (hu : u ∈ G.wallV)
    (W : V → ℤ) (cW : ℤ) (pW : Fin 7 → ℤ)
    (hWuc : W u = cW) (hWn : ∀ i : Fin 7, W (nbr7 G.T e₀ i) = pW i)
    (hpwall : ∀ i : Fin 7, max 0 (cW - pW i) + max 0 (cW - pW (i + 3)) ≤ 14) :
    max 0 (W u - W (G.wNext u)) + max 0 (W u - W (G.wPrev u)) ≤ 14 := by
  obtain ⟨dw, hdwv, hdwp, hdwn, _, _⟩ := G.wall_three_sectors u hu
  obtain ⟨k, hk, hkeq⟩ := rotVInv_trans G.toPlaneTri e₀ dw (he₀.trans hdwv.symm)
  rw [he₀, hdu] at hk
  set i : Fin 7 := ⟨k, hk⟩
  have hp : G.wPrev u = nbr7 G.T e₀ i := by rw [← hdwp, ← hkeq]; rfl
  have hrot3_eq : G.T.rotV^[3] (G.T.rotVInv^[i.val] e₀) = G.T.rotVInv^[(i + 4).val] e₀ := by
    have h1 : G.T.rotVInv^[3] (G.T.rotVInv^[(i + 4).val] e₀) = G.T.rotVInv^[i.val] e₀ := by
      have := rotVInv_add_fin7' G.toPlaneTri hdu he₀ 3 (i + 4)
      have hsum : (3 : Fin 7) + (i + 4) = i := (by decide : ∀ j : Fin 7, 3 + (j + 4) = j) i
      rwa [hsum] at this
    have hc : ∀ n : ℕ, ∀ x : D, G.T.rotV^[n] (G.T.rotVInv^[n] x) = x := fun n => by
      induction n with | zero => intro _; rfl | succ m ihm =>
        intro x; rw [Function.iterate_succ_apply' G.T.rotVInv, Function.iterate_succ_apply G.T.rotV, G.T.rotV_rotVInv, ihm]
    rw [← h1, hc 3]
  have hn : G.wNext u = nbr7 G.T e₀ (i + 4) := by rw [← hdwn, ← hkeq, hrot3_eq]; rfl
  rw [hWuc, hp, hn, hWn, hWn]
  have h := hpwall (i + 4)
  rwa [(by decide : ∀ j : Fin 7, j + 4 + 3 = j) i] at h

/-- Helper: apply `weight_lt_scaled (m := 6)` to an integer weight function `W`. -/
private lemma p3k1_weight_contra (G : PhysPlane D V) (W : V → ℤ)
    (hface : ∀ d : D, W (G.T.vert d) + W (G.T.head d) - 2 * W (G.toPlaneTri.oppLeft d) ≤ 12)
    (hedge : ∀ d : D, W (G.T.vert d) + W (G.T.head d) - W (G.toPlaneTri.oppLeft d) - W (G.toPlaneTri.oppRight d) ≤ 6)
    (hwall : ∀ x ∈ G.wallV, max 0 (W x - W (G.wNext x)) + max 0 (W x - W (G.wPrev x)) ≤ 14)
    (hsum : 20 ≤ G.toPlaneTri.sigma (fun x => (W x : ℝ))) : False := by
  have hlt := G.weight_lt_scaled (m := 6) (by norm_num) (fun x => (W x : ℝ))
    (fun d => by
      unfold PlaneTri.faceExpr; dsimp only
      have h : ((W (G.T.vert d) + W (G.T.head d) - 2 * W (G.toPlaneTri.oppLeft d) : ℤ) : ℝ) ≤ 12 := by
        exact_mod_cast hface d
      push_cast at h; linarith)
    (fun d => by
      unfold PlaneTri.edgeExpr; dsimp only
      have h : ((W (G.T.vert d) + W (G.T.head d) - W (G.toPlaneTri.oppLeft d) - W (G.toPlaneTri.oppRight d) : ℤ) : ℝ) ≤ 6 := by
        exact_mod_cast hedge d
      push_cast at h; linarith)
    (fun x hx => by
      have h := hwall x hx
      have hcast : max (0 : ℝ) ((W x : ℝ) - (W (G.wNext x) : ℝ)) +
          max (0 : ℝ) ((W x : ℝ) - (W (G.wPrev x) : ℝ)) =
          ((max 0 (W x - W (G.wNext x)) + max 0 (W x - W (G.wPrev x)) : ℤ) : ℝ) := by
        push_cast; rfl
      rw [hcast]
      have hr : ((max 0 (W x - W (G.wNext x)) + max 0 (W x - W (G.wPrev x)) : ℤ) : ℝ) ≤ 14 := by exact_mod_cast h
      linarith)
  linarith


def P3StarValid (C : ℤ) (w : Fin 7 → ℤ) : Prop :=
  (∀ i, C + w i - 2 * w (i + 6) ≤ 12 ∧
    w i + w (i + 6) - 2 * C ≤ 12 ∧ w (i + 6) + C - 2 * w i ≤ 12) ∧
  (∀ i, C + w i - w (i + 6) - w (i + 1) ≤ 6) ∧
  (∀ i, max 0 (C - w i) + max 0 (C - w (i + 3)) ≤ 14)

lemma p3Star_small : P3StarValid 7 p0122W := by
  unfold P3StarValid
  decide

lemma p3Star_asym : P3StarValid 10 asym7W := by
  unfold P3StarValid
  decide

/-- Check all radial constraints simultaneously. Only darts with both ends outside
the centers and wall vertices outside the centers require separate estimates. -/
theorem p3_star_contra (G : PhysPlane D V) (W : V → ℤ) (S : V → Prop)
    (hstar : ∀ u, S u → ∃ e : D, G.T.vert e = u ∧ G.deg u = 7 ∧
      P3StarValid (W u) (fun i => W (nbr7 G.T e i)))
    (hf : ∀ e, ¬ S (G.T.vert e) → ¬ S (G.T.head e) →
      W (G.T.vert e) + W (G.T.head e) - 2 * W (G.toPlaneTri.oppLeft e) ≤ 12)
    (he : ∀ e, ¬ S (G.T.vert e) → ¬ S (G.T.head e) →
      W (G.T.vert e) + W (G.T.head e) - W (G.toPlaneTri.oppLeft e) - W (G.toPlaneTri.oppRight e) ≤ 6)
    (hw : ∀ x ∈ G.wallV, ¬ S x →
      max 0 (W x - W (G.wNext x)) + max 0 (W x - W (G.wPrev x)) ≤ 14)
    (hs : 20 ≤ G.toPlaneTri.sigma (fun x => (W x : ℝ))) : False := by
  apply p3k1_weight_contra G W _ _ _ hs
  · intro e
    by_cases h : ∃ u, S u ∧ (G.T.vert e = u ∨ G.T.head e = u)
    · obtain ⟨u, hu, hor⟩ := h
      obtain ⟨d, hd, h7, hv⟩ := hstar u hu
      exact p3k1_nbr7_opp_face G h7 hd (hor.imp_right Or.inl) ⟨e, rfl, rfl, rfl⟩ W
        (W u) (fun i => W (nbr7 G.T d i)) rfl (fun _ => rfl) hv.1
    exact hf e (fun ha => h ⟨_, ha, Or.inl rfl⟩) (fun hb => h ⟨_, hb, Or.inr rfl⟩)
  · intro e
    by_cases h : ∃ u, S u ∧ (G.T.vert e = u ∨ G.T.head e = u)
    · obtain ⟨u, hu, hor⟩ := h
      obtain ⟨d, hd, h7, hv⟩ := hstar u hu
      exact p3k1_nbr7_rad_edge G h7 hd e hor W (W u) (fun i => W (nbr7 G.T d i))
        rfl (fun _ => rfl) hv.2.1
    exact he e (fun ha => h ⟨_, ha, Or.inl rfl⟩) (fun hb => h ⟨_, hb, Or.inr rfl⟩)
  · intro x hx
    by_cases h : S x
    · obtain ⟨d, hd, h7, hv⟩ := hstar x h
      exact p3k1_nbr7_wall G h7 hd hx W (W x) (fun i => W (nbr7 G.T d i))
        rfl (fun _ => rfl) hv.2.2
    exact hw x hx h

end ExcessLarge4P3K1
end Conjectures.ArxivProblems.TriangularMinusOneAux
