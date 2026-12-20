import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcUniformLinearForms

/-
We work with six by six arrays of rational differences.  They have eleven
independent coordinates.  At each place a spanning tree captures enough
of the local logarithmic loss to pay for the radical, with a uniform
positive margin.  Uniformity of the linear forms bound then controls the
height outside a fixed hypersurface.  A polynomial argument rules out the
exceptional and bounded-height cases simultaneously in a large grid.
-/
namespace SquareGrid

open Finset

abbrev I := Fin 6
abbrev Edge := I × I
abbrev Vertex := I ⊕ Fin 5
abbrev BasisData := Bool × I × (I → I)

def turn : Bool → Edge → Edge
  | false, e => e
  | true, e => e.swap

/-- One edge per row, together with the other five edges of the root row. -/
def pos (r : I) (f : I → I) : Vertex → Edge
  | .inl i => (i, f i)
  | .inr j => (r, (f r).succAbove j)

def idx (b : BasisData) (v : Vertex) : Edge :=
  turn b.1 (pos b.2.1 b.2.2 v)

def base : BasisData := (false, 0, fun _ => 0)

noncomputable section

def row (w : Edge → ℝ) (i : I) : ℝ := ∑ j : I, w (i,j)

def lead (w : Edge → ℝ) (f : I → I) : ℝ := ∑ i : I, w (i, f i)

lemma row_sums (w : Edge → ℝ) :
    ∑ i : I, row w i = ∑ e : Edge, w e := by
  rw [Fintype.sum_prod_type]
  rfl

lemma flip_sum (w : Edge → ℝ) :
    ∑ e : Edge, (w ∘ Prod.swap) e = ∑ e : Edge, w e := by
  simp only [Fintype.sum_prod_type, Function.comp_apply, Prod.swap_prod_mk]
  exact sum_comm

lemma select_lead (w : Edge → ℝ) :
    ∃ f : I → I, ∀ i j : I, w (i,j) ≤ w (i, f i) := by
  have h (i : I) : ∃ k : I, ∀ j : I, w (i,j) ≤ w (i,k) := by
    obtain ⟨k, _, hk⟩ := exists_max_image (univ : Finset I)
      (fun j => w (i,j)) univ_nonempty
    exact ⟨k, fun j => hk j (mem_univ _)⟩
  choose f hf using h
  exact ⟨f, hf⟩

/-- Average over the possible root rows after picking an edge in each row. -/
lemma best_star (w : Edge → ℝ) (f : I → I) :
    ∃ r : I, 5 * lead w f + (∑ e, w e) ≤ 6 * ∑ v, w (pos r f v) := by
  obtain ⟨r, _, hr⟩ := exists_max_image (univ : Finset I)
    (fun i => row w i - w (i,f i)) univ_nonempty
  refine ⟨r, ?_⟩
  have h : (∑ e, w e) - lead w f ≤ 6 * (row w r - w (r,f r)) := by
    have H := sum_le_sum (s := (univ : Finset I)) hr
    rw [sum_sub_distrib, row_sums, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at H
    simpa only [lead, Nat.cast_ofNat] using H
  have h' : row w r = w (r,f r) + ∑ j : Fin 5, w (r, (f r).succAbove j) :=
    Fin.sum_univ_succAbove (fun t => w (r,t)) (f r)
  rw [Fintype.sum_sum_type]
  change 5 * lead w f + (∑ e, w e) ≤ 6 * (lead w f + ∑ j : Fin 5, w (r,(f r).succAbove j))
  linarith only [h, h']

/-- Charge the row containing the maximum to the column maxima.  Each other
row has at most five entries above the threshold. -/
lemma small_rows (w : Edge → ℝ) (f g : I → I)
    (hf : ∀ i j : I, w (i,j) ≤ w (i, f i))
    (hg : ∀ j i : I, w (i,j) ≤ w (g j, j))
    (c : ℝ) (hs : ∀ i : I, ∃ j : I, w (i,j) ≤ c) (a : Edge) :
    5 * (w a - c) ≤ 5 * lead w f + lead (w ∘ Prod.swap) g - ∑ e, w e := by
  have hr (i : I) : row w i ≤ 5 * w (i,f i) + c := by
    obtain ⟨k, hk⟩ := hs i
    have H : (∑ j : Fin 5, w (i,k.succAbove j)) ≤ ∑ _j : Fin 5, w (i,f i) :=
      sum_le_sum (fun j _ => hf i _)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at H
    unfold row
    rw [Fin.sum_univ_succAbove _ k]
    linarith only [hk, H]
  obtain ⟨p,q⟩ := a
  have hp : row w p ≤ lead (w ∘ Prod.swap) g := sum_le_sum (fun j _ => hg j p)
  have haux : (∑ i : I, row w i) ≤ ∑ i : I, (5 * w (i,f i) + c +
      if i = p then lead (w ∘ Prod.swap) g - 5 * w (p,f p) - c else 0) := by
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i = p
    · subst i
      rw [ite_eq_left rfl]
      linarith only [hp]
    · simpa only [ite_eq_right hi, add_zero] using hr i
  rw [row_sums, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, sum_ite_eq', ite_eq_left (mem_univ _)] at haux
  change _ ≤ 5 * lead w f + 6 * c + _ at haux
  linarith only [haux, hf p q]

lemma total_cap (w : Edge → ℝ) (a : Edge) (ha : ∀ e, w e ≤ w a) :
    (∑ e, w e) ≤ 36 * w a := by
  have H : (∑ e, w e) ≤ ∑ _e : Edge, w a := sum_le_sum fun e _ => ha e
  simpa [Edge, I, Fintype.card_prod] using H

/-- One of the two orientations gives a spanning tree covering the indicated
fraction of the total loss as well as the local radical term. -/
lemma local_score (w : Edge → ℝ) (c d : ℝ) (hc : 0 ≤ c) (hd0 : 0 ≤ d)
    (hs : (∀ i : I, ∃ j : I, w (i,j) ≤ c) ∨ (∀ j : I, ∃ i : I, w (i,j) ≤ c))
    (ha : ∃ a, 2 * d ≤ w a) :
    ∃ b : BasisData,
      ((11 + 1 / 8 : ℝ) / 36) * (∑ e, w e) + d ≤ (∑ v, w (idx b v)) + c := by
  obtain ⟨a, _, hA⟩ := exists_max_image (univ : Finset Edge) w univ_nonempty
  have hmax (e : Edge) : w e ≤ w a := hA e (mem_univ e)
  obtain ⟨e, he⟩ := ha
  have hd := he.trans (hmax e)
  have hsum := total_cap w a hmax
  obtain ⟨f, hf⟩ := select_lead w
  obtain ⟨g, hg⟩ := select_lead (w ∘ Prod.swap)
  have hrow : 5 * (w a - c) ≤ 5 * lead w f + lead (w ∘ Prod.swap) g - (∑ e, w e) ∨
      5 * (w a - c) ≤ 5 * lead (w ∘ Prod.swap) g + lead w f - (∑ e, w e) := by
    rcases hs with hs | hs
    · exact .inl (small_rows w f g hf hg c hs a)
    · have H := small_rows (w ∘ Prod.swap) g f hg hf c hs a.swap
      rw [flip_sum] at H
      simpa [Function.comp_def] using Or.inr (a := 5 * (w a - c) ≤
        5 * lead w f + lead (w ∘ Prod.swap) g - (∑ e, w e)) H
  rcases le_total (lead (w ∘ Prod.swap) g) (lead w f) with hm | hm
  · obtain ⟨r, hr⟩ := best_star w f
    refine ⟨(false, r, f), ?_⟩
    change _ ≤ (∑ v, w (pos r f v)) + c
    rcases hrow with h | h <;> linarith only [h, hm, hr, hc, hd, hsum, hd0]
  · obtain ⟨r, hr⟩ := best_star (w ∘ Prod.swap) g
    rw [flip_sum] at hr
    refine ⟨(true, r, g), ?_⟩
    change _ ≤ (∑ v, (w ∘ Prod.swap) (pos r g v)) + c
    rcases hrow with h | h <;> linarith only [h, hm, hr, hc, hd, hsum, hd0]

end

def corner (r : I) (f : I → I) : I → Vertex :=
  Fin.insertNth (α := fun _ => Vertex) (f r) (.inl r) (fun j => .inr j)

lemma corner_pos (r : I) (f : I → I) (j : I) :
    pos r f (corner r f j) = (r,j) := by
  revert j
  rw [(f r).forall_iff_succAbove]
  simp [corner, pos]

lemma turn_twice (t : Bool) (e : Edge) : turn t (turn t e) = e := by
  cases t <;> rfl

def Rect {R : Type} [Add R] (a : Edge → R) : Prop :=
  ∀ i j k l : I, a (i,j) + a (k,l) = a (i,l) + a (k,j)

lemma rect_turn {R : Type} [AddCommSemigroup R] {a : Edge → R} (ha : Rect a) (t : Bool) :
    Rect (a ∘ turn t) := by
  cases t with
  | false => exact ha
  | true =>
    intro i j k l
    exact (ha j i l k).trans (add_comm _ _)

/-- Reconstruct all differences from the eleven coordinates of a tree. -/
def complete (r : I) (f : I → I) (z : Vertex → ℤ) (e : Edge) : ℤ :=
  z (.inl e.1) - z (corner r f (f e.1)) + z (corner r f e.2)

def extend (b : BasisData) (z : Vertex → ℤ) : Edge → ℤ :=
  complete b.2.1 b.2.2 z ∘ turn b.1

lemma rect_extend (b : BasisData) (z : Vertex → ℤ) :
    Rect (extend b z) := by
  apply rect_turn
  intro i j k l
  simp only [complete]
  abel

lemma extend_idx (b : BasisData) (z : Vertex → ℤ) :
    extend b z ∘ idx b = z := by
  rcases b with ⟨t,r,f⟩
  funext v
  simp only [Function.comp_apply, idx, extend, turn_twice]
  cases v <;> simp [complete, pos, corner]

lemma extend_grid (b : BasisData) {a : Edge → ℤ} (ha : Rect a) :
    extend b (a ∘ idx b) = a := by
  rcases b with ⟨t,r,f⟩
  have h (e : Edge) : complete r f (a ∘ idx (t,r,f)) e = a (turn t e) := by
    rcases e with ⟨i,j⟩
    simp only [complete, Function.comp_apply, idx, corner_pos]
    change a (turn t (i,f i)) - a (turn t (r,f i)) + a (turn t (r,j)) = _
    have h' := rect_turn ha t i j r (f i)
    simp only [Function.comp_apply] at h'
    linarith only [h']
  funext e
  exact (h (turn t e)).trans (congrArg a (turn_twice t e))

def move (b b' : BasisData) : (Vertex → ℤ) →ₗ[ℤ] (Vertex → ℤ) where
  toFun z := extend b z ∘ idx b'
  map_add' z w := by
    funext i
    simp only [Function.comp_apply, extend, complete, Pi.add_apply]
    abel
  map_smul' n z := by
    funext i
    simp only [Function.comp_apply, extend, complete, Pi.smul_apply, RingHom.id_apply,
      smul_add, smul_sub]

lemma move_inv (b b' : BasisData) (z : Vertex → ℤ) :
    move b' b (move b b' z) = z := by
  change extend b' (extend b z ∘ idx b') ∘ idx b = z
  rw [extend_grid _ (rect_extend b z), extend_idx]

noncomputable def mat (b b' : BasisData) : Matrix Vertex Vertex ℤ :=
  LinearMap.toMatrix' (move b b')

lemma mat_apply (b b' : BasisData) (z : Vertex → ℤ) :
    (mat b b').mulVec z = move b b' z := by
  rw [mat, LinearMap.toMatrix'_mulVec]

lemma mat_inv (b b' : BasisData) : mat b' b * mat b b' = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, mat_apply, mat_apply, move_inv, Matrix.one_mulVec]

/-- Both changes of coordinates are integral, so the matrix is unimodular. -/
noncomputable def transition (b : BasisData) : (Matrix Vertex Vertex ℤ)ˣ where
  val := mat b base
  inv := mat base b
  val_inv := mat_inv base b
  inv_val := mat_inv b base

lemma transition_ok (b : BasisData) {a : Edge → ℤ} (ha : Rect a) :
    ((transition b).val.map (Int.castRingHom ℚ)).mulVec
        ((Int.castRingHom ℚ ∘ a) ∘ idx b) =
      (Int.castRingHom ℚ ∘ a) ∘ idx base := by
  change ((mat b base).map (Int.castRingHom ℚ)).mulVec
     (Int.castRingHom ℚ ∘ (a ∘ idx b)) =
    Int.castRingHom ℚ ∘ (a ∘ idx base)
  funext i
  rw [← RingHom.map_mulVec, mat_apply]
  change Int.castRingHom ℚ ((extend b (a ∘ idx b) ∘ idx base) i) = _
  rw [extend_grid b ha]
  rfl

/-- A row and a column cannot both have only small absolute values.  The
rectangle identity would force the maximum itself to be too small. -/
lemma quiet_lines (a : Edge → ℚ) (ha : Rect a) (hn : ∀ e, a e ≠ 0)
    (v : AbsoluteValue ℚ ℝ) (M : ℝ) (hm : ∃ e, v (a e) = M)
    (c : ℝ) (hc : c = Real.log 3 ∨ (c = 0 ∧ IsNonarchimedean v)) :
    (∀ i : I, ∃ j : I, Real.log M - Real.log (v (a (i,j))) ≤ c) ∨
    (∀ j : I, ∃ i : I, Real.log M - Real.log (v (a (i,j))) ≤ c) := by
  obtain ⟨⟨r,s⟩, hmax⟩ := hm
  have hm' : 0 < M := (v.pos (hn (r,s))).trans_eq hmax
  have small (e : Edge) (h : c < Real.log M - Real.log (v (a e))) :
      Real.exp c * v (a e) < M := by
    rw [← Real.log_lt_log_iff (mul_pos (Real.exp_pos _) (v.pos (hn e))) hm',
      Real.log_mul (Real.exp_pos _).ne' (v.pos (hn e)).ne', Real.log_exp]
    linarith only [h]
  by_contra! h
  obtain ⟨⟨i, hi⟩, j, hj⟩ := h
  have hx := small (r,j) (hj r)
  have hy := small (i,s) (hi s)
  have hz := small (i,j) (hi j)
  have hxyz : v (a (r,j) + a (i,s) + -a (i,j)) = M := by
    rw [← ha r s i j, add_neg_cancel_right]
    exact hmax
  rcases hc with hc | ⟨hc, hu⟩
  · rw [hc, Real.exp_log (by norm_num : (0 : ℝ) < 3)] at hx hy hz
    have h1 := v.add_le (a (r,j) + a (i,s)) (-a (i,j))
    rw [hxyz, v.map_neg] at h1
    linarith only [hx, hy, hz, h1, v.add_le (a (r,j)) (a (i,s))]
  · rw [hc, Real.exp_zero, one_mul] at hx hy hz
    have h1 := hu (a (r,j) + a (i,s)) (-a (i,j))
    rw [hxyz, v.map_neg] at h1
    exact h1.not_gt (max_lt ((hu _ _).trans_lt (max_lt hx hy)) hz)

/-- At a finite place, two unequal square sizes differ by at least two steps. -/
lemma square_loss (a : Edge → ℚ) (hn : ∀ e, a e ≠ 0) (hsq : ∀ e, IsSquare (a e))
    (v : AbsoluteValue ℚ ℝ) (M s : ℝ) (hm : ∀ e, v (a e) ≤ M)
    (hs : 0 < s) (hstep : ∀ z, 1 < v z → s ≤ v z)
    {i j : Edge} (hij : v (a i) < v (a j)) :
    2 * Real.log s ≤ Real.log M - Real.log (v (a i)) := by
  obtain ⟨z, hz⟩ := (hsq j).div (hsq i)
  have hq : v (a j) / v (a i) = v z * v z := by rw [← map_div₀, hz, map_mul]
  have hgt : 1 < v z * v z := hq ▸ (one_lt_div (v.pos (hn i))).mpr hij
  have hgt' : 1 < v z := by
    by_contra! hz'
    exact hgt.not_ge ((mul_le_mul hz' hz' (v.nonneg z) zero_le_one).trans_eq (one_mul _))
  have hlog := Real.log_le_log hs (hstep z hgt')
  have heq := congrArg Real.log hq
  rw [Real.log_div (v.pos (hn j)).ne' (v.pos (hn i)).ne',
    Real.log_mul (zero_lt_one.trans hgt').ne' (zero_lt_one.trans hgt').ne'] at heq
  linarith only [hlog, heq, Real.log_le_log (v.pos (hn j)) (hm j)]

lemma rect_rat {a : Edge → ℤ} (ha : Rect a) :
    Rect (Int.castRingHom ℚ ∘ a) := by
  intro i j k l
  simp only [Function.comp_apply, ← map_add, ha i j k l]

lemma vertex_size : Fintype.card Vertex = 11 := by
  norm_num [Vertex, I, Fintype.card_sum]

lemma edge_size : Fintype.card Edge = 36 := by
  norm_num [Edge, I, Fintype.card_prod]

lemma heights_comparison (H R M C : ℝ)
    (hl : ((11 + 1 / 8 : ℝ) / 36) * ((Fintype.card Edge : ℝ) * H) + R ≤ M + Real.log 3)
    (hu : ((M : ℝ)) ≤ ((Fintype.card Vertex : ℝ) +
      100 * (Fintype.card Vertex : ℝ) ^ 2 * Fintype.card Edge / (10000000 : ℕ)) * H + R + C) :
    H ≤ (C + Real.log 3) / ((1/8 : ℝ) - 100 * 11^2 * 36 / 10000000) := by
  simp only [vertex_size, edge_size, Nat.cast_ofNat] at hl hu
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1/8 - 100 * 11^2 * 36 / 10000000)]
  linarith only [hl, hu]

open MvPolynomial

abbrev Poly := MvPolynomial Vertex ℚ

def ratGrid (a : Edge → ℤ) : Edge → ℚ := Int.castRingHom ℚ ∘ a

def Forbidden : Prop :=
  ∃ K : ℕ, 2 ≤ K ∧ ∀ X Y : Finset ℕ, X.card = K → Y.card = K →
    ¬ ∀ x ∈ X, ∀ y ∈ Y, y < x ∧ IsSquare (x-y)

def Bounded (P : Poly) (B : ℝ) : Prop :=
  ∀ a : Edge → ℤ, Rect a → (∀ e, ratGrid a e ≠ 0) → (∀ e, IsSquare (ratGrid a e)) →
    aeval (ratGrid a ∘ idx base) P ≠ 0 → Height.logHeight (ratGrid a) ≤ B

noncomputable section

/-- Holding the first column parameter fixed leaves eleven independent
variables.  The change to the base tree is an involution. -/
def chart (z : Vertex → ℚ) : Vertex → ℚ
  | .inl i => z (.inl i)
  | .inr j => z (.inl 0) - z (.inr j)

def chartPoly : Vertex → Poly
  | .inl i => X (.inl i)
  | .inr j => X (.inl 0) - X (.inr j)

lemma chart_inv (z : Vertex → ℚ) : chart (chart z) = z := by
  funext v
  cases v <;> simp [chart]

lemma eval_chart (z : Vertex → ℚ) (P : Poly) :
    eval z (bind₁ chartPoly P) = eval (chart z) P := by
  change aeval z (bind₁ chartPoly P) = aeval (chart z) P
  rw [aeval_bind₁]
  have h : (fun i => aeval z (chartPoly i)) = chart z := by
    funext i
    cases i <;> simp [chartPoly, chart]
  rw [h]

lemma chart_ne_zero {P : Poly} (hP : P ≠ 0) : bind₁ chartPoly P ≠ 0 := by
  intro h
  apply hP
  apply MvPolynomial.funext
  intro z
  have h' := eval_chart (chart z) P
  rw [chart_inv, h] at h'
  simpa only [map_zero] using h'.symm

/-- Vanishes when the first two coordinates have a ratio in a given set. -/
def avoid (s : Finset ℚ) : Poly :=
  ∏ q ∈ s, (X (.inl 1) - C q * X (.inl 0))

lemma avoid_ne_zero (s : Finset ℚ) : avoid s ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro q _ hq
  let z : Vertex → ℚ := fun v => if v = .inl 1 then 1 else 0
  have h := congrArg (eval z) hq
  norm_num [z] at h

lemma avoid_ratio {s : Finset ℚ} {z : Vertex → ℚ}
    (h : eval z (avoid s) ≠ 0) (hz : z (.inl 0) ≠ 0) :
    z (.inl 1) / z (.inl 0) ∉ s := by
  intro hq
  apply h
  rw [avoid, map_prod]
  exact prod_eq_zero hq (by simp [hz])

lemma height_pair_le (a : Edge → ℚ) (e f : Edge) :
    Height.logHeight₁ (a e / a f) ≤ Height.logHeight a := by
  rw [Height.logHeight₁_div_eq_logHeight]
  have h : ![a e, a f] = a ∘ ![e,f] := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  exact Height.logHeight_comp_le _ _

def columns (u : Vertex → ℕ) (y₀ : ℕ) : I → ℕ :=
  Fin.cases y₀ (fun j => u (.inr j))

def entries (u : Vertex → ℕ) (y₀ : ℕ) (e : Edge) : ℤ :=
  (u (.inl e.1) : ℤ) - columns u y₀ e.2

lemma rect_entries (u : Vertex → ℕ) (y₀ : ℕ) :
    Rect (entries u y₀) := by
  intro i j k l
  simp only [entries]
  abel

lemma entries_base (u : Vertex → ℕ) (y₀ : ℕ) :
    ratGrid (entries u y₀) ∘ idx base = chart (fun v => (u v : ℚ) - y₀) := by
  funext v
  cases v with
  | inl i => simp [ratGrid, entries, idx, base, turn, pos, chart, columns]
  | inr j =>
    simp [ratGrid, entries, idx, base, turn, pos, chart, columns]

def pools (s t : Finset ℕ) : Vertex → Finset ℕ
  | .inl _ => s
  | .inr _ => t

lemma good_entries (s t : Finset ℕ) (u : Vertex → ℕ) (y₀ : ℕ) (hy : y₀ ∈ t)
    (hu : ∀ v, u v ∈ pools s t v)
    (hg : ∀ x ∈ s, ∀ y ∈ t, y < x ∧ IsSquare (x-y)) (e : Edge) :
    ratGrid (entries u y₀) e ≠ 0 ∧ IsSquare (ratGrid (entries u y₀) e) := by
  have hcol (i : I) : columns u y₀ i ∈ t := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hy
    · exact hu (.inr j)
  obtain ⟨hlt, hsq⟩ := hg _ (hu (.inl e.1)) _ (hcol e.2)
  have he : ratGrid (entries u y₀) e =
      ((u (.inl e.1) - columns u y₀ e.2 : ℕ) : ℚ) := by
    simp [ratGrid, entries, Nat.cast_sub hlt.le]
  rw [he]
  constructor
  · exact_mod_cast Nat.ne_of_gt (Nat.sub_pos_of_lt hlt)
  · rcases hsq with ⟨r, hr⟩
    exact ⟨r, by exact_mod_cast hr⟩

/-- Northcott gives finitely many ratios of bounded height.  Exclude these
and the exceptional polynomial using the degree bound on each variable. -/
lemma forbidden_of_bound {P : Poly} (hP : P ≠ 0) {B : ℝ} (hb : Bounded P B) : Forbidden := by
  classical
  let good := NumberField.finite_setOfPred_logHeight₁_le ℚ B
  let Q := bind₁ chartPoly (P * avoid good.toFinset)
  have hQ : Q ≠ 0 := chart_ne_zero (mul_ne_zero hP (avoid_ne_zero _))
  refine ⟨Q.totalDegree + 2, by omega, ?_⟩
  intro s t hs ht hg
  have htpos : t.Nonempty := card_pos.mp (by omega)
  obtain ⟨y₀, hy⟩ := htpos
  let shift : ℕ → ℚ := fun n => (n : ℚ) - y₀
  have hinj : Function.Injective shift := by
    intro n m h
    change (n : ℚ) - y₀ = (m : ℚ) - y₀ at h
    have h' : (n : ℚ) = (m : ℚ) := by linarith
    exact_mod_cast h'
  let S : Vertex → Finset ℚ := fun i => (pools s t i).image shift
  have hdeg (i : Vertex) : Q.degreeOf i < (S i).card := by
    rw [show (S i).card = Q.totalDegree + 2 from
      (card_image_of_injective _ hinj).trans (by cases i <;> simp [pools, hs, ht])]
    exact (degreeOf_le_totalDegree Q i).trans_lt (by omega)
  apply hQ
  apply eq_zero_of_eval_zero_at_prod_finset Q S hdeg
  intro z hz
  have hchoose (v : Vertex) : ∃ n, n ∈ pools s t v ∧ shift n = z v := mem_image.mp (hz v)
  choose u hu hzu using hchoose
  have hid : ratGrid (entries u y₀) ∘ idx base = chart z := by
    rw [entries_base]
    exact congrArg chart (by funext v; exact hzu v)
  change eval z (bind₁ chartPoly (P * avoid good.toFinset)) = 0
  rw [eval_chart, ← hid, map_mul]
  by_contra h
  have hn := good_entries s t u y₀ hy hu hg
  have hgt := hb (entries u y₀) (rect_entries u y₀)
    (fun e => (hn e).1) (fun e => (hn e).2) (left_ne_zero_of_mul h)
  apply avoid_ratio (right_ne_zero_of_mul h) (hn _).1
  rw [Set.Finite.mem_toFinset]
  exact (height_pair_le _ _ _).trans hgt

end

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

lemma line_dichotomy {a : Edge → ℚ} (ha : Rect a) (hn : ∀ e, a e ≠ 0)
    (v : Place ℚ) :
    (∀ i : I, ∃ j : I, lam a v (i,j) ≤ arch v (Real.log 3)) ∨
    (∀ j : I, ∃ i : I, lam a v (i,j) ≤ arch v (Real.log 3)) := by
  apply quiet_lines a ha hn v.abv (v.abvMax a)
    (v.exists_eq_abvMax (Set.finite_range a))
  by_cases h : IsArch v
  · exact .inl (arch_eq h _)
  · exact .inr ⟨arch_eq_zero h _, v.isNonarchimedean h⟩

lemma pays_radical {a : Edge → ℚ} (hn : ∀ e, a e ≠ 0) (hs : ∀ e, IsSquare (a e))
    (v : Place ℚ) :
    ∃ e : Edge, 2 * localRad a v ≤ lam a v e := by
  by_cases heq : ∀ i j, v.abv (a i) = v.abv (a j)
  · rw [localRad_eq_zero heq, mul_zero]
    exact ⟨(0,0), lam_nonneg hn v _⟩
  cases v with
  | inf w =>
    rw [localRad_inf, mul_zero]
    exact ⟨(0,0), lam_nonneg hn _ _⟩
  | fin w =>
    rw [localRad_eq_step heq,
      OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step_eq_log]
    have hp : ∃ i j, w.abv (a i) < w.abv (a j) := by
      by_contra! h
      exact heq (fun i j => le_antisymm (h j i) (h i j))
    obtain ⟨i,j,hij⟩ := hp
    refine ⟨i, ?_⟩
    exact square_loss a hn hs w.abv ((Place.fin w).abvMax a) w.step
      ((Place.fin w).le_abvMax (Set.finite_range a)) (zero_lt_one.trans w.one_lt_step)
      (fun _ h => OAI.NumberTheory.ABC.step_le_abv w h) hij

/-- Sum the local selection inequalities via the product formula. -/
lemma mean_lower {a : Edge → ℚ} (ha : Rect a) (hn : ∀ e, a e ≠ 0)
    (hs : ∀ e, IsSquare (a e)) :
    ∃ sel : Place ℚ → BasisData,
      ((11 + 1/8 : ℝ) / 36) * ((Fintype.card Edge : ℝ) * projectiveHeight a) + radical a ≤
        mean (fun v => ∑ i, lam a v (idx (sel v) i)) + Real.log 3 := by
  have localB (v : Place ℚ) :=
    local_score (lam a v) (arch v (Real.log 3)) (localRad a v)
      (arch_nonneg v (Real.log_nonneg (by norm_num))) (localRad_nonneg a v)
      (line_dichotomy ha hn v) (pays_radical hn hs v)
  choose sel hsel using localB
  have hr : HasMean (localRad a) (radical a) :=
    ⟨localRad_fin hn, (radical_eq_mean a).symm⟩
  have h := (((hasMean_sum_lam a).const_mul ((11 + 1/8 : ℝ) / 36)).add hr).le
    ((light_sum_lam a (fun v => idx (sel v))).hasMean.add (hasMean_arch (Real.log 3))) hsel
  exact ⟨sel,h⟩

/-- Apply the verified uniform linear forms bound to the fixed tree family. -/
lemma bounded_exists : ∃ (P : Poly) (B : ℝ), P ≠ 0 ∧ Bounded P B := by
  classical
  obtain ⟨P,hP,_,h⟩ :=
    (Conjectures.EmberEdisonNumberTheory.OaiHigherAbcUniformLinearForms
      Vertex BasisData).2 Edge idx base transition 10000000 (by rw [vertex_size]; norm_num)
  obtain ⟨C,hC⟩ := h 1 zero_lt_one
  refine ⟨P, (C * OAI.NumberTheory.Vojta.Unbounded.cost 1 ℚ + Real.log 3) /
      ((1/8 : ℝ) - 100 * 11^2 * 36 / 10000000), hP, ?_⟩
  intro a ha hn hs hne
  obtain ⟨sel,hl⟩ := mean_lower (a := ratGrid a) (rect_rat ha) hn hs
  have hu := hC ℚ (ratGrid a) hne hn (fun b => transition_ok b ha) sel
  have hp : projectiveHeight (ratGrid a) = Height.logHeight (ratGrid a) := by
    rw [projectiveHeight_eq (Set.finite_range _)]
    simp
  rw [← hp]
  exact heights_comparison _ _ _ _ hl hu

theorem grid_bound : Forbidden := by
  obtain ⟨P,B,hP,hb⟩ := bounded_exists
  exact forbidden_of_bound hP hb

end SquareGrid

theorem no_large_square_grid :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ X Y : Finset ℕ, X.card = K → Y.card = K →
      ¬ ∀ x ∈ X, ∀ y ∈ Y, y < x ∧ IsSquare (x-y) :=
  SquareGrid.grid_bound

open Finset
open scoped Classical

namespace SquareGrowth

private theorem bernoulliNat (m d : ℕ) :
    (m + d) * m ^ d ≤ m * (m + 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      (m + (d + 1)) * m ^ (d + 1) ≤ (m + d) * m ^ d * (m + 1) := by
        rw [pow_succ]
        nlinarith [Nat.zero_le (d * m ^ d)]
      _ ≤ m * (m + 1) ^ d * (m + 1) := Nat.mul_le_mul_right _ ih
      _ = m * (m + 1) ^ (d + 1) := by rw [pow_succ, mul_assoc]

private theorem absorb (m n K C : ℕ) (hm : 0 < m) (hstrict : m + 1 ≤ n)
    (hg : m ^ (K + 1) ≤ C * n ^ K) :
    m ^ (C ^ 4 + 2 * K + 1) ≤ n ^ (C ^ 4 + 2 * K) := by
  let d := C ^ 4 + 2 * K
  by_cases h : m ≤ C ^ 2
  · have hmd : m * m ≤ d := by
      calc
        m * m ≤ C ^ 2 * C ^ 2 := Nat.mul_le_mul h h
        _ ≤ d := by unfold d; nlinarith
    apply Nat.le_of_mul_le_mul_left _ hm
    change m * m ^ (d + 1) ≤ m * n ^ d
    calc
      m * m ^ (d + 1) = m * m * m ^ d := by rw [pow_succ]; ring
      _ ≤ (m + d) * m ^ d := Nat.mul_le_mul_right _ (by omega)
      _ ≤ m * (m + 1) ^ d := bernoulliNat m d
      _ ≤ m * n ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hstrict _)
  · have hmain : m ^ (2 * K + 1) ≤ n ^ (2 * K) := by
      apply Nat.le_of_mul_le_mul_left _ hm
      calc
        m * m ^ (2 * K + 1) = m ^ (2 * (K + 1)) := by rw [← pow_succ']; congr 1
        _ = (m ^ (K + 1)) ^ 2 := by rw [mul_comm 2, pow_mul]
        _ ≤ (C * n ^ K) ^ 2 := Nat.pow_le_pow_left hg _
        _ = C ^ 2 * n ^ (2 * K) := by rw [mul_pow, ← pow_mul, mul_comm K]
        _ ≤ m * n ^ (2 * K) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_assoc, pow_add, pow_add n]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) hmain

private theorem realGrowth (d m n : ℕ) (hd : 0 < d) (h : m ^ (d + 1) ≤ n ^ d) :
    (m : ℝ) ^ (1 + (d : ℝ)⁻¹) ≤ (n : ℝ) := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hd.ne').mp
  rw [← Real.rpow_mul_natCast (by positivity)]
  rw [show (1 + (d : ℝ)⁻¹) * d = ((d + 1 : ℕ) : ℝ) by
    rw [add_mul, one_mul, inv_mul_cancel₀ hd', Nat.cast_add, Nat.cast_one]]
  rw [Real.rpow_natCast]
  exact_mod_cast h

private theorem interchange (S A : Finset ℕ) (R : ℕ → ℕ → Prop) :
    (∑ x ∈ S, (A.filter (R x)).card) =
      ∑ y ∈ A, (S.filter (fun x => R x y)).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]

private theorem heavy (S A : Finset ℕ) (R : ℕ → ℕ → Prop) (ha : 2 ≤ A.card)
    (hs : 0 < S.card)
    (he : ∀ y ∈ A, A.card ≤ (S.filter (fun x => R x y)).card + 1) :
    ∃ B ⊆ S, A.card ≤ 4 * B.card ∧
      ∀ x ∈ B, A.card * A.card ≤ 4 * S.card * (A.filter (R x)).card := by
  let m := A.card
  let n := S.card
  let d (x : ℕ) := (A.filter (R x)).card
  let P (x : ℕ) := m * m ≤ 4 * n * d x
  let B := S.filter P
  refine ⟨B, filter_subset _ _, ?_, fun x hx => (mem_filter.mp hx).2⟩
  have hn : 0 < n := hs
  have hm : 0 < m := by unfold m; omega
  have hlow : m * m ≤ 2 * ∑ x ∈ S, d x := by
    unfold d
    rw [interchange, Finset.mul_sum]
    calc
      m * m = ∑ _y ∈ A, m := by simp [m]
      _ ≤ _ := Finset.sum_le_sum fun y hy => by
        have := he y hy
        unfold m
        omega
  have hpoint (x : ℕ) : 4 * n * d x ≤ m*m + if P x then 4*n*m else 0 := by
    by_cases h : P x
    · rw [ite_eq_left h]
      have hd : d x ≤ m := card_le_card (filter_subset _ _)
      exact le_trans (Nat.mul_le_mul_left _ hd) (Nat.le_add_left _ _)
    · rw [ite_eq_right h, add_zero]
      exact le_of_not_ge h
  have hu : 4*n*(∑ x ∈ S, d x) ≤ n*(m*m) + B.card*(4*n*m) := by
    rw [Finset.mul_sum]
    apply (Finset.sum_le_sum (s := S) (fun x _ => hpoint x)).trans
    rw [Finset.sum_add_distrib, ← Finset.sum_filter]
    simp [B,n]
  have hl : 2*n*(m*m) ≤ 4*n*(∑ x ∈ S, d x) := by
    calc
      _ ≤ 2*n*(2*∑ x ∈ S, d x) := Nat.mul_le_mul_left _ hlow
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hn hm)
  change n*m*m ≤ n*m*(4*B.card)
  nlinarith only [hl.trans hu]

private theorem extend (R : ℕ → ℕ → Prop) (A B Y : Finset ℕ)
    (m n K : ℕ) (ha : A.card = m)
    (hi : Y.card < K) (hkm : K ≤ m)
    (hscale : 8*n*K ≤ m*m)
    (hdeg : ∀ x ∈ B, m*m ≤ 4*n*(A.filter (R x)).card) :
    ∃ y ∈ A \ Y, m * B.card ≤ 8*n*(B.filter (fun x => R x y)).card := by
  let T := A \ Y
  have ht : T.Nonempty := by
    apply Finset.card_pos.mp
    have h₁ := card_sdiff_add_card_inter A Y
    have h₂ : (A ∩ Y).card ≤ Y.card := card_le_card inter_subset_right
    unfold T
    omega
  have hl (x : ℕ) (hx : x ∈ B) : m*m ≤ 8*n*(T.filter (R x)).card := by
    have he : (A.filter (R x)) \ Y = T.filter (R x) := by
      ext z
      simp [T, and_assoc, and_comm]
    have hsub := card_sdiff_add_card_inter (A.filter (R x)) Y
    rw [he] at hsub
    have hy : (A.filter (R x) ∩ Y).card ≤ Y.card := card_le_card inter_subset_right
    have hp : (A.filter (R x)).card ≤ (T.filter (R x)).card + K := by omega
    have hmul := Nat.mul_le_mul_left (8 * n) hp
    rw [mul_add] at hmul
    have hh := hdeg x hx
    nlinarith only [hh, hscale, hmul]
  have hc : B.card * (m*m) ≤ 8*n*(∑ y ∈ T, (B.filter (fun x => R x y)).card) := by
    rw [← interchange B T R, Finset.mul_sum]
    calc
      _ = ∑ _x ∈ B, m*m := by simp
      _ ≤ _ := Finset.sum_le_sum hl
  have hts : T.card ≤ m := ha ▸ card_le_card (sdiff_subset : A \ Y ⊆ A)
  have hsum : (∑ _y ∈ T, m*B.card) ≤
      ∑ y ∈ T, 8*n*(B.filter (fun x => R x y)).card := by
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
    calc
      T.card * (m*B.card) ≤ m * (m*B.card) := Nat.mul_le_mul_right _ hts
      _ = B.card * (m*m) := by ring
      _ ≤ _ := hc
  exact Finset.exists_le_of_sum_le ht hsum

private theorem grow (R : ℕ → ℕ → Prop) (S A B : Finset ℕ) (K : ℕ)
    (hkm : K ≤ A.card)
    (hscale : 8*S.card*K ≤ A.card*A.card)
    (hdeg : ∀ x ∈ B, A.card*A.card ≤ 4*S.card*(A.filter (R x)).card)
    (i : ℕ) (hi : i ≤ K) :
    ∃ Y ⊆ A, Y.card = i ∧ ∃ U ⊆ B,
      A.card^i * B.card ≤ (8*S.card)^i * U.card ∧
      ∀ x ∈ U, ∀ y ∈ Y, R x y := by
  induction i with
  | zero => exact ⟨∅, empty_subset _, rfl, B, Subset.rfl, by simp, by simp⟩
  | succ i ih =>
    obtain ⟨Y,hY,hy,U,hU,hc,hr⟩ := ih (by omega)
    obtain ⟨y,hyt,hbetter⟩ := extend R A U Y _ S.card K rfl (by omega) hkm hscale
      (fun x hx => hdeg x (hU hx))
    obtain ⟨hya, hyn⟩ := mem_sdiff.mp hyt
    let V := U.filter fun x => R x y
    refine ⟨insert y Y, insert_subset hya hY, by rw [card_insert_of_notMem hyn, hy], V,
      (filter_subset _ _).trans hU, ?_, ?_⟩
    · calc
        A.card^(i+1) * B.card = A.card * (A.card^i * B.card) := by rw [pow_succ]; ring
        _ ≤ A.card * ((8*S.card)^i * U.card) := Nat.mul_le_mul_left _ hc
        _ = (8*S.card)^i * (A.card * U.card) := by ring
        _ ≤ (8*S.card)^i * (8*S.card * V.card) := Nat.mul_le_mul_left _ hbetter
        _ = (8*S.card)^(i+1) * V.card := by rw [pow_succ]; ring
    · intro x hx z hz
      obtain ⟨hxu,hxy⟩ := mem_filter.mp hx
      rcases mem_insert.mp hz with rfl | hz
      · exact hxy
      · exact hr x hxu z hz

private theorem count (R : ℕ → ℕ → Prop) (S A : Finset ℕ) (K : ℕ)
    (hK : 2 ≤ K)
    (h : ∀ X Y : Finset ℕ, X.card = K → Y.card = K → ¬ ∀ x ∈ X, ∀ y ∈ Y, R x y)
    (ha : 2 ≤ A.card) (has : A.card + 1 ≤ S.card)
    (he : ∀ y ∈ A, A.card ≤ (S.filter (fun x => R x y)).card + 1) :
    A.card ^ (K + 1) ≤ (32*K)^K * S.card^K := by
  have hm : 0 < A.card := by omega
  have hn : 0 < S.card := by omega
  have hk : 0 < K := by omega
  rw [← mul_pow]
  by_contra! hbig
  have hscale : 8*S.card*K ≤ A.card*A.card := by
    have hp : (8*S.card*K)^K ≤ (A.card*A.card)^K := by
      calc
        _ ≤ (32*K*S.card)^K := Nat.pow_le_pow_left (by nlinarith) _
        _ ≤ A.card^(K+1) := hbig.le
        _ ≤ A.card^(K+K) := Nat.pow_le_pow_right hm (by omega)
        _ = _ := by rw [pow_add,mul_pow]
    exact (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) hk.ne').mp hp
  have hkm : K ≤ A.card := by
    apply Nat.le_of_mul_le_mul_left _ hm
    exact (Nat.mul_le_mul_right _ (show A.card ≤ 8*S.card by omega)).trans hscale
  obtain ⟨B,_,hb,hd⟩ := heavy S A R ha hn he
  obtain ⟨Y, _, hy, U, _, hu, hr⟩ := grow R S A B K hkm hscale hd K le_rfl
  have hux : K ≤ U.card := by
    by_contra! hl
    apply hbig.not_ge
    calc
      A.card^(K+1) = A.card^K * A.card := pow_succ _ _
      _ ≤ A.card^K * (4*B.card) := Nat.mul_le_mul_left _ hb
      _ = 4 * (A.card^K * B.card) := by ring
      _ ≤ 4 * ((8*S.card)^K * U.card) := Nat.mul_le_mul_left _ hu
      _ ≤ 4 * ((8*S.card)^K * K) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl.le)
      _ = (8*S.card)^K * (4*K) := by ring
      _ ≤ (8*S.card)^K * (4*K)^K := Nat.mul_le_mul_left _ (Nat.le_self_pow hk.ne' _)
      _ = (32*K*S.card)^K := by rw [← mul_pow]; congr 1; ring
  obtain ⟨X,hX,hx⟩ := Finset.exists_subset_card_eq hux
  exact h X Y hx hy (fun x hxx => hr x (hX hxx))

private theorem sumsetStrict (A : Finset ℕ) (ha : 2 ≤ A.card) :
    A.card + 1 ≤ ((A ×ˢ A).image (fun t => t.1+t.2)).card := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  let a := A.min' hne
  let b := A.max' hne
  have h₁ : a ∈ A := A.min'_mem hne
  have h₂ : b ∈ A := A.max'_mem hne
  have hab : a < b := by
    by_contra! hba
    have hp : A.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      have hxmin : a ≤ x := A.min'_le x hx
      have hxmax : x ≤ b := A.le_max' x hx
      have hymin : a ≤ y := A.min'_le y hy
      have hymax : y ≤ b := A.le_max' y hy
      omega
    omega
  let T := A.image (fun x => a+x)
  have hm : T.card = A.card := card_image_of_injective _ (fun _ _ he => Nat.add_left_cancel he)
  have hout : b+b ∉ T := by
    intro hh
    obtain ⟨x,hx,he⟩ := mem_image.mp hh
    have hxb : x ≤ b := A.le_max' x hx
    change a+x = b+b at he
    omega
  have sub : insert (b+b) T ⊆ (A ×ˢ A).image (fun t => t.1+t.2) := by
    intro z hz
    rcases mem_insert.mp hz with h | h
    · exact mem_image.mpr ⟨(b,b), mem_product.mpr ⟨h₂,h₂⟩, h.symm⟩
    · obtain ⟨x,hx,he⟩ := mem_image.mp h
      exact mem_image.mpr ⟨(a,x), mem_product.mpr ⟨h₁,hx⟩, he⟩
  have hcard := card_le_card sub
  rwa [card_insert_of_notMem hout, hm] at hcard

private theorem column (R : ℕ → ℕ → Prop) (A S : Finset ℕ) (y : ℕ)
    (h : ∀ a ∈ A.erase 0, a+y ∈ S ∧ R (a+y) y) :
    A.card ≤ (S.filter (fun x => R x y)).card + 1 := by
  have hm : (A.erase 0).card ≤ (S.filter (fun x => R x y)).card := by
    apply Finset.card_le_card_of_injOn (fun a => a+y)
    · intro a ha
      exact mem_filter.mpr (h a ha)
    · intro a _ b _ he
      exact Nat.add_right_cancel he
  have herase : A.card ≤ (A.erase 0).card + 1 := by
    by_cases h₀ : 0 ∈ A
    · rw [card_erase_of_mem h₀]; omega
    · simp [erase_eq_of_notMem h₀]
  exact herase.trans (Nat.add_le_add_right hm 1)

end SquareGrowth

theorem squareGrowth_of_forbidden (K : ℕ) (hK : 2 ≤ K)
    (h : ∀ X Y : Finset ℕ, X.card = K → Y.card = K →
      ¬ ∀ x ∈ X, ∀ y ∈ Y, y < x ∧ IsSquare (x-y)) : (by
  classical
  exact
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℕ, (∀ x ∈ A, IsSquare x) → 2 ≤ A.card →
      (A.card : ℝ)^(1+c) ≤ (((A ×ˢ A).image (fun t => t.1+t.2)).card : ℝ)) := by
  let C := (32*K)^K
  let d := C^4 + 2*K
  have hd : 0 < d := by unfold d; omega
  refine ⟨(d : ℝ)⁻¹, by positivity, ?_⟩
  intro A hs ha
  let S := (A ×ˢ A).image (fun t => t.1+t.2)
  have hstrict : A.card + 1 ≤ S.card := SquareGrowth.sumsetStrict A ha
  apply SquareGrowth.realGrowth d _ _ hd
  apply SquareGrowth.absorb _ _ K C (by omega) hstrict
  refine SquareGrowth.count (fun x y => y < x ∧ IsSquare (x-y)) S A K hK h ha hstrict ?_
  intro y hy
  refine SquareGrowth.column (fun x y => y < x ∧ IsSquare (x-y)) A S y ?_
  intro a ha'
  obtain ⟨hpos,hmem⟩ := mem_erase.mp ha'
  refine ⟨mem_image.mpr ⟨(a,y), mem_product.mpr ⟨hmem,hy⟩, rfl⟩, by omega, ?_⟩
  rw [Nat.add_sub_cancel]
  exact hs a hmem

theorem Conjectures.BenGreen.SquareSumGrowth : (by
  classical
  exact
    ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℕ, (∀ x ∈ A, IsSquare x) → 2 ≤ A.card → (A.card : ℝ)^(1+c) ≤ (((A ×ˢ A).image (fun t => t.1+t.2)).card : ℝ)) := by
  obtain ⟨K, hK, h⟩ := no_large_square_grid
  exact squareGrowth_of_forbidden K hK h
