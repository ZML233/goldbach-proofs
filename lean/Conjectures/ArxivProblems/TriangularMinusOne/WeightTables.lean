import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.FinCases
import Conjectures.ArxivProblems.TriangularMinusOne.FiniteChecks

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Exact finite weight-table verifications (Appendix B, anc/verify.py) and positive-graph
classifications (Lemma 7.1 `posgraph`, König's property on C_6 and Θ(1,3,3), ring profiles
(eq:profiles), and vacancy-exterior weight tables for zigzag, central triangle, and fan)
for the Erdős–Oler conjecture proof, following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### Standard triangular lattice coordinates and adjacency -/

/-- Add two axial lattice points. -/
def latAdd (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 + q.1, p.2 + q.2)

/-- Neighbor of `p` in unit lattice direction `d : Fin 6`. -/
def latNbr (p : ℤ × ℤ) (d : Fin 6) : ℤ × ℤ := latAdd p (dirVec d)

/-- Maximum coordinate magnitude `max |x| |y|`. -/
def latBox (p : ℤ × ℤ) : ℕ := max p.1.natAbs p.2.natAbs

private lemma dirVec_box (d : Fin 6) : (dirVec d).1.natAbs ≤ 1 ∧ (dirVec d).2.natAbs ≤ 1 := by
  fin_cases d <;> decide

private lemma latNbr_box_ge {p : ℤ × ℤ} {d : Fin 6} {R : ℕ} (h : R + 1 ≤ latBox p) :
    R ≤ latBox (latNbr p d) := by
  have ⟨h1, h2⟩ := dirVec_box d
  unfold latBox at h ⊢
  unfold latNbr latAdd
  omega

/-- Auxiliary: `max 0 (a - b)` on `ℤ`. -/
def posDrop (a b : ℤ) : ℤ := max 0 (a - b)

/-! ### Vacancy-exterior weight table for hexagonal vacancy (Zigzag & Central Triangle, Appendix B) -/

/-- Scaled weight `6 a_v` on the exterior of the deleted origin `(0, 0)` in the triangular lattice,
parameterized by `rim3 : Fin 6 → ℤ` (the rim weights `3 a_i`) and `central : Bool`. -/
def tipWeight3 (a b : ℤ) : ℤ :=
  let lo := min a b
  let hi := max a b
  if lo = 5 ∧ hi = 5 then 5
  else if lo = 3 ∧ hi = 5 then 4
  else if lo = 0 ∧ hi = 5 then 1
  else if lo = 0 ∧ hi = 3 then 2
  else 2

def hexExtWeight (rim3 : Fin 6 → ℤ) (central : Bool) (p : ℤ × ℤ) : ℤ :=
  -- Rim vertices `u_i = dirVec i`
  if p = (1, 0) then 2 * rim3 0
  else if p = (0, 1) then 2 * rim3 1
  else if p = (-1, 1) then 2 * rim3 2
  else if p = (-1, 0) then 2 * rim3 3
  else if p = (0, -1) then 2 * rim3 4
  else if p = (1, -1) then 2 * rim3 5
  -- Radial vertices `2 u_i`
  else if p = (2, 0) then if rim3 0 = 0 then 4 else 6
  else if p = (0, 2) then if rim3 1 = 0 then 4 else 6
  else if p = (-2, 2) then if rim3 2 = 0 then 4 else 6
  else if p = (-2, 0) then if rim3 3 = 0 then 4 else 6
  else if p = (0, -2) then if rim3 4 = 0 then 4 else 6
  else if p = (2, -2) then if rim3 5 = 0 then 4 else 6
  -- Exterior tips `u_i + u_{i+1}`
  else if p = (1, 1) then if central then 4 else 2 * tipWeight3 (rim3 0) (rim3 1)
  else if p = (-1, 2) then if central then 4 else 2 * tipWeight3 (rim3 1) (rim3 2)
  else if p = (-2, 1) then if central then 4 else 2 * tipWeight3 (rim3 2) (rim3 3)
  else if p = (-1, -1) then if central then 4 else 2 * tipWeight3 (rim3 3) (rim3 4)
  else if p = (1, -2) then if central then 4 else 2 * tipWeight3 (rim3 4) (rim3 5)
  else if p = (2, -1) then if central then 4 else 2 * tipWeight3 (rim3 5) (rim3 0)
  -- Background weight `3` (`= 6 * (1/2)`)
  else 3

lemma hexExtWeight_bg (rim3 : Fin 6 → ℤ) (central : Bool) {p : ℤ × ℤ} (h : 3 ≤ latBox p) :
    hexExtWeight rim3 central p = 3 := by
  rcases p with ⟨x, y⟩
  unfold latBox at h
  unfold hexExtWeight
  have hne : ∀ a b : ℤ, a.natAbs ≤ 2 → b.natAbs ≤ 2 → (x, y) ≠ (a, b) := by
    intro a b ha hb heq
    have hx : x = a := congrArg Prod.fst heq
    have hy : y = b := congrArg Prod.snd heq
    omega
  simp only [hne 1 0 (by decide) (by decide), hne 0 1 (by decide) (by decide),
    hne (-1) 1 (by decide) (by decide), hne (-1) 0 (by decide) (by decide),
    hne 0 (-1) (by decide) (by decide), hne 1 (-1) (by decide) (by decide),
    hne 2 0 (by decide) (by decide), hne 0 2 (by decide) (by decide),
    hne (-2) 2 (by decide) (by decide), hne (-2) 0 (by decide) (by decide),
    hne 0 (-2) (by decide) (by decide), hne 2 (-2) (by decide) (by decide),
    hne 1 1 (by decide) (by decide), hne (-1) 2 (by decide) (by decide),
    hne (-2) 1 (by decide) (by decide), hne (-1) (-1) (by decide) (by decide),
    hne 1 (-2) (by decide) (by decide), hne 2 (-1) (by decide) (by decide), ↓reduceIte]

/-- The 5 hexagonal-vacancy rim weight profiles (4 zigzag variants + central triangle). -/
def hexProfileRim (idx : Fin 5) : Fin 6 → ℤ :=
  match idx.val with
  | 0 => fun i => match i.val with | 0 => 5 | 1 => 3 | 2 => 0 | 3 => 5 | 4 => 3 | _ => 0
  | 1 => fun i => match i.val with | 0 => 5 | 1 => 3 | 2 => 0 | 3 => 5 | 4 => 5 | _ => 0
  | 2 => fun i => match i.val with | 0 => 5 | 1 => 5 | 2 => 0 | 3 => 5 | 4 => 3 | _ => 0
  | 3 => fun i => match i.val with | 0 => 5 | 1 => 5 | 2 => 0 | 3 => 5 | 4 => 5 | _ => 0
  | _ => fun i => match i.val with | 0 => 4 | 1 => 0 | 2 => 4 | 3 => 0 | 4 => 4 | _ => 0

def hexProfileCentral (idx : Fin 5) : Bool := idx.val == 4

/-- Boolean check of face, interior-edge, and wall-drop bounds at a lattice point `p`
for profile `idx`. Every face `{p, p+D_d, p+D_{d+1}}`, interior edge `(p, p+D_d)` with
opposites `(p+D_{d-1}, p+D_{d+1})`, and 3-sector wall pair `(p+D_d, p+D_{d+3})` avoiding
`(0, 0)` is tested. -/
private def hexCheckAt (idx : Fin 5) (p : ℤ × ℤ) : Bool :=
  let W := hexExtWeight (hexProfileRim idx) (hexProfileCentral idx)
  if p == (0, 0) then true
  else
    let faceOk := (List.finRange 6).all fun d =>
      let q := latNbr p d
      let r := latNbr p (d + 1)
      if q == (0, 0) || r == (0, 0) then true
      else
        let wu := W p; let wq := W q; let wr := W r
        wu + wq + wr - 3 * min (min wu wq) wr ≤ 12
    let edgeOk := (List.finRange 6).all fun d =>
      let q := latNbr p d
      let a := latNbr p (d + 5)
      let b := latNbr p (d + 1)
      if q == (0, 0) || a == (0, 0) || b == (0, 0) then true
      else W p + W q - W a - W b ≤ 6
    let wallOk := (List.finRange 6).all fun d =>
      let n0 := latNbr p d
      let n1 := latNbr p (d + 1)
      let n2 := latNbr p (d + 2)
      let n3 := latNbr p (d + 3)
      if n0 == (0, 0) || n1 == (0, 0) || n2 == (0, 0) || n3 == (0, 0) then true
      else posDrop (W p) (W n0) + posDrop (W p) (W n3) ≤ 14
    faceOk && edgeOk && wallOk

private def hexCheckBox (idx : Fin 5) : Bool :=
  (List.finRange 9).all fun xi =>
    (List.finRange 9).all fun yi =>
      hexCheckAt idx ((xi.val : ℤ) - 4, (yi.val : ℤ) - 4)

private lemma hexCheckBox_all : ∀ idx : Fin 5, hexCheckBox idx = true := by
  decide +kernel

/-- Helper: every point in the box `latBox p ≤ 4` is covered by `hexCheckBox`. -/
private lemma hexCheckAt_of_box (idx : Fin 5) {p : ℤ × ℤ} (h : latBox p ≤ 4) :
    hexCheckAt idx p = true := by
  rcases p with ⟨x, y⟩
  unfold latBox at h
  have hx0 : 0 ≤ x + 4 := by omega
  have hx8 : (x + 4).toNat < 9 := by omega
  have hy0 : 0 ≤ y + 4 := by omega
  have hy8 : (y + 4).toNat < 9 := by omega
  have hall := hexCheckBox_all idx
  unfold hexCheckBox at hall
  rw [List.all_eq_true] at hall
  have h1 := hall ⟨(x + 4).toNat, hx8⟩ (List.mem_finRange _)
  rw [List.all_eq_true] at h1
  have h2 := h1 ⟨(y + 4).toNat, hy8⟩ (List.mem_finRange _)
  have hpx : (((x + 4).toNat : ℤ) - 4) = x := by omega
  have hpy : (((y + 4).toNat : ℤ) - 4) = y := by omega
  simpa only [hpx, hpy] using h2

/-- Universal validity of hexagonal-vacancy exterior weights across ALL of `ℤ × ℤ`:
for all 5 profiles (4 zigzag variants + central triangle), every exterior face satisfies
`≤ 12`, every interior exterior edge satisfies `≤ 6`, and every 3-sector exterior wall drop
satisfies `≤ 14` (at scale 6). -/
theorem hexExtWeight_valid (idx : Fin 5) (p : ℤ × ℤ) (hp0 : p ≠ (0, 0)) (d : Fin 6) :
    let W := hexExtWeight (hexProfileRim idx) (hexProfileCentral idx)
    (latNbr p d ≠ (0, 0) → latNbr p (d + 1) ≠ (0, 0) →
      W p + W (latNbr p d) + W (latNbr p (d + 1)) -
        3 * min (min (W p) (W (latNbr p d))) (W (latNbr p (d + 1))) ≤ 12) ∧
    (latNbr p d ≠ (0, 0) → latNbr p (d + 5) ≠ (0, 0) → latNbr p (d + 1) ≠ (0, 0) →
      W p + W (latNbr p d) - W (latNbr p (d + 5)) - W (latNbr p (d + 1)) ≤ 6) ∧
    (latNbr p d ≠ (0, 0) → latNbr p (d + 1) ≠ (0, 0) →
      latNbr p (d + 2) ≠ (0, 0) → latNbr p (d + 3) ≠ (0, 0) →
      posDrop (W p) (W (latNbr p d)) + posDrop (W p) (W (latNbr p (d + 3))) ≤ 14) := by
  dsimp only
  set W := hexExtWeight (hexProfileRim idx) (hexProfileCentral idx)
  by_cases hbox : latBox p ≤ 4
  · have hchk := hexCheckAt_of_box idx hbox
    unfold hexCheckAt at hchk
    have hpf : (p == (0, 0)) = false := beq_false_of_ne hp0
    simp only [hpf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    obtain ⟨⟨hface, hedge⟩, hwall⟩ := hchk
    rw [List.all_eq_true] at hface hedge hwall
    refine ⟨?_, ?_, ?_⟩
    · intro h1 h2
      have hf := hface d (List.mem_finRange d)
      simp only [beq_false_of_ne h1, beq_false_of_ne h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq] at hf
      exact hf
    · intro h1 h2 h3
      have he := hedge d (List.mem_finRange d)
      simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at he
      exact he
    · intro h1 h2 h3 h4
      have hw := hwall d (List.mem_finRange d)
      simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hw
      exact hw
  · push Not at hbox
    have hWp : W p = 3 := hexExtWeight_bg _ _ (by omega)
    have hWn : ∀ k : Fin 6, W (latNbr p k) = 3 := fun k =>
      hexExtWeight_bg _ _ (latNbr_box_ge (by omega))
    refine ⟨fun _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ _ => ?_⟩
    · rw [hWp, hWn, hWn]; omega
    · rw [hWp, hWn, hWn, hWn]; omega
    · rw [hWp, hWn, hWn]; unfold posDrop; omega

/-- Rim-edge exterior coefficient `q_out = W(u_i) + W(u_{i+1}) - 2 W(tip_i)` for all 5 hexagonal
profiles: `= 0` on `AB, DE` (indices `0, 3`) for zigzag, `= 0` on all 6 edges for central
triangle, and `≤ 6` on all rim edges. -/
theorem hexExtWeight_rim_q (idx : Fin 5) (i : Fin 6) :
    let W := hexExtWeight (hexProfileRim idx) (hexProfileCentral idx)
    let u := dirVec i
    let v := dirVec (i + 1)
    let tip := latAdd u v
    W u + W v - 2 * W tip ≤ 6 ∧
    (idx.val < 4 → (i.val = 0 ∨ i.val = 3) → W u + W v - 2 * W tip = 0) ∧
    (idx.val = 4 → W u + W v - 2 * W tip = 0) := by
  revert idx i
  decide +kernel

/-! ### Vacancy-exterior weight table for the Fan (Section 9.2, Appendix B) -/

/-- The 8-cycle rim of the fan exterior in axial coordinates (matching `verify.py` lines 104-110):
steps `(0, 1, 2, 3, 3, 4, 5, 0)` starting at `(0, 0)`, omitting `(0, 1)` and `(1, 1)`. -/
def fanOmit (p : ℤ × ℤ) : Bool := p == (0, 1) || p == (1, 1)

/-- Scaled weight `6 a_v` on the exterior of `{(0,1), (1,1)}` for any `bvals : Fin 4 → Bool`
(`false => 3`, `true => 5` at the four `B` vertices). -/
def fanExtWeight (bvals : Fin 4 → Bool) (p : ℤ × ℤ) : ℤ :=
  let b0 : ℤ := if bvals 0 then 5 else 3
  let b1 : ℤ := if bvals 1 then 5 else 3
  let b2 : ℤ := if bvals 2 then 5 else 3
  let b3 : ℤ := if bvals 3 then 5 else 3
  -- Rim vertices (cyclic order C, B0, A, B1, C, B2, A, B3):
  -- rim0=(0,0) C=0, rim1=(1,0) B0, rim2=(2,0) A=5, rim3=(2,1) B1,
  -- rim4=(1,2) C=0, rim5=(0,2) B2, rim6=(-1,2) A=5, rim7=(-1,1) B3
  -- Wait: check steps (0,1,2,3,3,4,5,0):
  -- rim0=(0,0) + (1,0) = (1,0) rim1
  -- rim1=(1,0) + (0,1) = (1,1)? NO! Let's match verify.py EXACTLY:
  -- D = ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
  -- rim0 = (0,0)  -- step 0: +(1,0)
  -- rim1 = (1,0)  -- step 1: +(0,1)
  -- rim2 = (1,1)  -- step 2: +(-1,1)
  -- rim3 = (0,2)  -- step 3: +(-1,0)
  -- rim4 = (-1,2) -- step 3: +(-1,0)
  -- rim5 = (-2,2) -- step 4: +(0,-1)
  -- rim6 = (-2,1) -- step 5: +(1,-1)
  -- rim7 = (-1,0) -- step 0: +(1,0) -> (0,0)!
  -- And omitted interior vertices: (0,1) and (-1,1)!
  if p = (0, 0) then 0
  else if p = (1, 0) then 2 * b0
  else if p = (1, 1) then 10
  else if p = (0, 2) then 2 * b1
  else if p = (-1, 2) then 0
  else if p = (-2, 2) then 2 * b2
  else if p = (-2, 1) then 10
  else if p = (-1, 0) then 2 * b3
  -- Exterior tips `rim_i + D[(steps_i - 1) mod 6]`:
  -- i=0: (0,0) + D[5]=(1,-1) = (1,-1)       edge (0, b0)
  -- i=1: (1,0) + D[0]=(1,0)  = (2,0)        edge (b0, 5)
  -- i=2: (1,1) + D[1]=(0,1)  = (1,2)        edge (5, b1)
  -- i=3: (0,2) + D[2]=(-1,1) = (-1,3)       edge (b1, 0)
  -- i=4: (-1,2)+ D[2]=(-1,1) = (-2,3)       edge (0, b2)
  -- i=5: (-2,2)+ D[3]=(-1,0) = (-3,2)       edge (b2, 5)
  -- i=6: (-2,1)+ D[4]=(0,-1) = (-2,0)       edge (5, b3)
  -- i=7: (-1,0)+ D[5]=(1,-1) = (0,-1)       edge (b3, 0)
  else if p = (1, -1) then 2 * tipWeight3 0 b0
  else if p = (2, 0) then 2 * tipWeight3 b0 5
  else if p = (1, 2) then 2 * tipWeight3 5 b1
  else if p = (-1, 3) then 2 * tipWeight3 b1 0
  else if p = (-2, 3) then 2 * tipWeight3 0 b2
  else if p = (-3, 2) then 2 * tipWeight3 b2 5
  else if p = (-2, 0) then 2 * tipWeight3 5 b3
  else if p = (0, -1) then 2 * tipWeight3 b3 0
  -- Radial vertices (weight 6) at the 6 non-C rim vertices:
  -- rim1=(1,0) -> (2,-1)
  -- rim2=(1,1) -> (2,1)
  -- rim3=(0,2) -> (0,3)
  -- rim5=(-2,2) -> (-3,3)
  -- rim6=(-2,1) -> (-3,1)
  -- rim7=(-1,0) -> (-1,-1)
  else if p = (2, -1) || p = (2, 1) || p = (0, 3) ||
          p = (-3, 3) || p = (-3, 1) || p = (-1, -1) then 6
  else 3

/-- The two omitted interior lattice vertices inside the fan 8-cycle. -/
def isFanOmit (p : ℤ × ℤ) : Bool := p == (0, 1) || p == (-1, 1)

lemma fanExtWeight_bg (bvals : Fin 4 → Bool) {p : ℤ × ℤ} (h : 4 ≤ latBox p) :
    fanExtWeight bvals p = 3 := by
  rcases p with ⟨x, y⟩
  unfold latBox at h
  unfold fanExtWeight
  have hne : ∀ a b : ℤ, a.natAbs ≤ 3 → b.natAbs ≤ 3 → (x, y) ≠ (a, b) := by
    intro a b ha hb heq
    have hx : x = a := congrArg Prod.fst heq
    have hy : y = b := congrArg Prod.snd heq
    omega
  simp only [hne 0 0 (by decide) (by decide), hne 1 0 (by decide) (by decide),
    hne 1 1 (by decide) (by decide), hne 0 2 (by decide) (by decide),
    hne (-1) 2 (by decide) (by decide), hne (-2) 2 (by decide) (by decide),
    hne (-2) 1 (by decide) (by decide), hne (-1) 0 (by decide) (by decide),
    hne 1 (-1) (by decide) (by decide), hne 2 0 (by decide) (by decide),
    hne 1 2 (by decide) (by decide), hne (-1) 3 (by decide) (by decide),
    hne (-2) 3 (by decide) (by decide), hne (-3) 2 (by decide) (by decide),
    hne (-2) 0 (by decide) (by decide), hne 0 (-1) (by decide) (by decide),
    hne 2 (-1) (by decide) (by decide), hne 2 1 (by decide) (by decide),
    hne 0 3 (by decide) (by decide), hne (-3) 3 (by decide) (by decide),
    hne (-3) 1 (by decide) (by decide), hne (-1) (-1) (by decide) (by decide),
    decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

private def fanCheckAt (bvals : Fin 4 → Bool) (p : ℤ × ℤ) : Bool :=
  let W := fanExtWeight bvals
  if isFanOmit p then true
  else
    let faceOk := (List.finRange 6).all fun d =>
      let q := latNbr p d
      let r := latNbr p (d + 1)
      if isFanOmit q || isFanOmit r then true
      else
        let wu := W p; let wq := W q; let wr := W r
        wu + wq + wr - 3 * min (min wu wq) wr ≤ 12
    let edgeOk := (List.finRange 6).all fun d =>
      let q := latNbr p d
      let a := latNbr p (d + 5)
      let b := latNbr p (d + 1)
      if isFanOmit q || isFanOmit a || isFanOmit b then true
      else W p + W q - W a - W b ≤ 6
    let wallOk := (List.finRange 6).all fun d =>
      let n0 := latNbr p d
      let n1 := latNbr p (d + 1)
      let n2 := latNbr p (d + 2)
      let n3 := latNbr p (d + 3)
      if isFanOmit n0 || isFanOmit n1 || isFanOmit n2 || isFanOmit n3 then true
      else posDrop (W p) (W n0) + posDrop (W p) (W n3) ≤ 14
    faceOk && edgeOk && wallOk

private def bvalsOfFin16 (k : Fin 16) (i : Fin 4) : Bool :=
  (k.val >>> i.val) &&& 1 == 1

private def fanCheckBox (k : Fin 16) : Bool :=
  (List.finRange 11).all fun xi =>
    (List.finRange 11).all fun yi =>
      fanCheckAt (bvalsOfFin16 k) ((xi.val : ℤ) - 5, (yi.val : ℤ) - 5)

private lemma fanCheckBox_all : ∀ k : Fin 16, fanCheckBox k = true := by
  decide +kernel

private lemma bvals_eq_ofFin16 (bvals : Fin 4 → Bool) :
    ∃ k : Fin 16, bvals = bvalsOfFin16 k := by
  let v : ℕ :=
    (if bvals 0 then 1 else 0) +
    (if bvals 1 then 2 else 0) +
    (if bvals 2 then 4 else 0) +
    (if bvals 3 then 8 else 0)
  have hv : v < 16 := by
    dsimp only [v]; split_ifs <;> omega
  refine ⟨⟨v, hv⟩, ?_⟩
  funext i
  cases h0 : bvals 0 <;> cases h1 : bvals 1 <;> cases h2 : bvals 2 <;> cases h3 : bvals 3 <;>
    fin_cases i <;> simp_all [bvalsOfFin16, v]

/-- Universal validity of fan-exterior weights across ALL of `ℤ × ℤ` and ALL 16 choices of `B` weights. -/
theorem fanExtWeight_valid (bvals : Fin 4 → Bool) (p : ℤ × ℤ) (hp0 : isFanOmit p = false) (d : Fin 6) :
    let W := fanExtWeight bvals
    (isFanOmit (latNbr p d) = false → isFanOmit (latNbr p (d + 1)) = false →
      W p + W (latNbr p d) + W (latNbr p (d + 1)) -
        3 * min (min (W p) (W (latNbr p d))) (W (latNbr p (d + 1))) ≤ 12) ∧
    (isFanOmit (latNbr p d) = false → isFanOmit (latNbr p (d + 5)) = false →
      isFanOmit (latNbr p (d + 1)) = false →
      W p + W (latNbr p d) - W (latNbr p (d + 5)) - W (latNbr p (d + 1)) ≤ 6) ∧
    (isFanOmit (latNbr p d) = false → isFanOmit (latNbr p (d + 1)) = false →
      isFanOmit (latNbr p (d + 2)) = false → isFanOmit (latNbr p (d + 3)) = false →
      posDrop (W p) (W (latNbr p d)) + posDrop (W p) (W (latNbr p (d + 3))) ≤ 14) := by
  dsimp only
  set W := fanExtWeight bvals
  by_cases hbox : latBox p ≤ 5
  · obtain ⟨k, rfl⟩ := bvals_eq_ofFin16 bvals
    rcases p with ⟨x, y⟩
    unfold latBox at hbox
    have hx : (x + 5).toNat < 11 := by omega
    have hy : (y + 5).toNat < 11 := by omega
    have hall := fanCheckBox_all k
    unfold fanCheckBox at hall
    rw [List.all_eq_true] at hall
    have h1 := hall ⟨(x + 5).toNat, hx⟩ (List.mem_finRange _)
    rw [List.all_eq_true] at h1
    have h2 := h1 ⟨(y + 5).toNat, hy⟩ (List.mem_finRange _)
    have hpx : (((x + 5).toNat : ℤ) - 5) = x := by omega
    have hpy : (((y + 5).toNat : ℤ) - 5) = y := by omega
    simp only [hpx, hpy] at h2
    unfold fanCheckAt at h2
    simp only [hp0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h2
    obtain ⟨⟨hface, hedge⟩, hwall⟩ := h2
    rw [List.all_eq_true] at hface hedge hwall
    refine ⟨?_, ?_, ?_⟩
    · intro h1 h2
      have hf := hface d (List.mem_finRange d)
      simp only [h1, h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hf
      exact hf
    · intro h1 h2 h3
      have he := hedge d (List.mem_finRange d)
      simp only [h1, h2, h3, Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at he
      exact he
    · intro h1 h2 h3 h4
      have hw := hwall d (List.mem_finRange d)
      simp only [h1, h2, h3, h4, Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hw
      exact hw
  · push Not at hbox
    have hWp : W p = 3 := fanExtWeight_bg _ (by omega)
    have hWn : ∀ j : Fin 6, W (latNbr p j) = 3 := fun j =>
      fanExtWeight_bg _ (latNbr_box_ge (by omega))
    refine ⟨fun _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ _ => ?_⟩
    · rw [hWp, hWn, hWn]; omega
    · rw [hWp, hWn, hWn, hWn]; omega
    · rw [hWp, hWn, hWn]; unfold posDrop; omega

/-- Rim-edge exterior coefficient `q_out` on all 8 fan rim edges: `= 0` on the 4 `AB` edges
and `≤ 6` on the 4 `BC` edges. -/
def fanRimVert (i : Fin 8) : ℤ × ℤ :=
  match i.val with
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (1, 1) | 3 => (0, 2)
  | 4 => (-1, 2) | 5 => (-2, 2) | 6 => (-2, 1) | _ => (-1, 0)

def fanRimTip (i : Fin 8) : ℤ × ℤ :=
  match i.val with
  | 0 => (1, -1) | 1 => (2, 0) | 2 => (1, 2) | 3 => (-1, 3)
  | 4 => (-2, 3) | 5 => (-3, 2) | 6 => (-2, 0) | _ => (0, -1)

theorem fanExtWeight_rim_q (bvals : Fin 4 → Bool) (i : Fin 8) :
    let W := fanExtWeight bvals
    let u := fanRimVert i
    let v := fanRimVert (i + 1)
    let tip := fanRimTip i
    W u + W v - 2 * W tip ≤ 6 ∧
    ((i.val = 1 ∨ i.val = 2 ∨ i.val = 5 ∨ i.val = 6) → W u + W v - 2 * W tip = 0) := by
  obtain ⟨k, rfl⟩ := bvals_eq_ofFin16 bvals
  revert k i
  decide +kernel

/-! ### Ring profiles `(eq:profiles)` and Lemma 6.6 / 8.2 / 8.4 cyclic list inequalities -/

/-- The two degree-7 ring profiles `w` and `w'` at scale 6 (center weight `8 = 6 * 4/3`). -/
def prof7W (i : Fin 7) : ℤ :=
  match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 4 | 5 => 3 | _ => 1

def prof7W' (i : Fin 7) : ℤ :=
  match i.val with | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 4 | 4 => 4 | 5 => 4 | _ => 2

theorem prof7_ineqs (usePrime : Bool) (i : Fin 7) :
    let v := if usePrime then prof7W' else prof7W
    v (i + 6) + v (i + 1) - v i ≥ 2 ∧
    8 + v i + v (i + 1) - 3 * min (v i) (v (i + 1)) ≤ 12 ∧
    v i + v (i + 3) ≥ 4 := by
  revert usePrime i
  decide +kernel

/-- Asymmetric 7-star profile at scale 6 (center `10 = 6 * 5/3`, bg `3 = 6 * 1/2`):
`(0, 2, 6, 8, 8, 6, 2)`. -/
def asym7W (i : Fin 7) : ℤ :=
  match i.val with | 0 => 0 | 1 => 2 | 2 => 6 | 3 => 8 | 4 => 8 | 5 => 6 | _ => 2

theorem asym7_ineqs (i : Fin 7) :
    10 + asym7W i - asym7W (i + 6) - asym7W (i + 1) ≤ 6 ∧
    10 + asym7W i + asym7W (i + 1) - 3 * min (asym7W i) (asym7W (i + 1)) ≤ 12 ∧
    asym7W i + 3 - asym7W (i + 6) - asym7W (i + 1) ≤ 6 ∧
    posDrop 10 (asym7W i) + posDrop 10 (asym7W (i + 3)) ≤ 12 := by
  revert i
  decide +kernel

/-! ### Lemma 7.1 (`posgraph`) & König property on `C_6` and `Θ(1,3,3)` -/

/-- Exact kernel verification of König's dichotomy on `C_6`: for any subset of edges of `C_6`,
either it contains a perfect matching (one of the two alternating 3-edge matchings `{0,2,4}` or
`{1,3,5}`), OR there is a vertex cover of size `≤ 2`! -/
def edgeOfC6 (e : Fin 6) : Fin 6 × Fin 6 := (e, e + 1)

theorem konig_C6 (mask : Fin 64) :
    let hasE (e : Fin 6) : Bool := (mask.val >>> e.val) &&& 1 == 1
    (hasE 0 && hasE 2 && hasE 4) = true ∨
    (hasE 1 && hasE 3 && hasE 5) = true ∨
    ∃ u v : Fin 6, ∀ e : Fin 6, hasE e = true →
      (edgeOfC6 e).1 = u ∨ (edgeOfC6 e).2 = u ∨ (edgeOfC6 e).1 = v ∨ (edgeOfC6 e).2 = v := by
  revert mask
  decide +kernel

/-- Exact kernel verification of König's dichotomy on `Θ(1,3,3)` (vertices `0..5`, outer 6-cycle
`0-1-2-3-4-5-0` plus central chord `0-3`): for any subset of the 7 edges, either it contains a
perfect matching of 3 disjoint edges, OR there is a vertex cover of size `≤ 2`! -/
def edgeOfTheta (e : Fin 7) : Fin 6 × Fin 6 :=
  match e.val with
  | 0 => (0, 1) | 1 => (1, 2) | 2 => (2, 3) | 3 => (3, 4)
  | 4 => (4, 5) | 5 => (5, 0) | _ => (0, 3)

theorem konig_Theta (mask : Fin 128) :
    let hasE (e : Fin 7) : Bool := (mask.val >>> e.val) &&& 1 == 1
    (hasE 0 && hasE 2 && hasE 4) = true ∨
    (hasE 1 && hasE 3 && hasE 5) = true ∨
    (hasE 1 && hasE 4 && hasE 6) = true ∨
    ∃ u v : Fin 6, ∀ e : Fin 7, hasE e = true →
      (edgeOfTheta e).1 = u ∨ (edgeOfTheta e).2 = u ∨
      (edgeOfTheta e).1 = v ∨ (edgeOfTheta e).2 = v := by
  revert mask
  decide +kernel

end Conjectures.ArxivProblems.TriangularMinusOneAux
