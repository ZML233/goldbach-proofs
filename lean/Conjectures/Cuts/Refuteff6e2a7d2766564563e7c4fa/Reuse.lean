/-!
Finite identities for the repeated labels in the GN06 construction.
Coordinates 0, ..., n-1 are used. Any finite integer matrix can be
extended by zero outside those coordinates. The number of bits is
independent of the dimension. All arithmetic is exact over Int.
-/

namespace GN06.Reuse

abbrev Vec := Nat → Int

def total (f : Vec) : Nat → Int
  | 0 => 0
  | n+1 => total f n + f n

def linear (n : Nat) (a z : Vec) : Int := total (fun i => a i * z i) n

def bump (z : Vec) (u : Nat) (k : Int) : Vec :=
  fun i => z i + if i = u then k else 0

theorem linear_succ (n : Nat) (a z : Vec) :
    linear (n+1) a z = linear n a z + a n * z n := rfl

theorem linear_bump_all (n : Nat) (a z : Vec) (u : Nat) (k : Int) :
    linear n a (bump z u k) =
      linear n a z + if u < n then a u * k else 0 := by
  induction n with
  | zero => simp [linear, total]
  | succ n ih =>
    rw [linear_succ, linear_succ, ih]
    by_cases h : n = u
    · subst n
      simp [bump, Int.mul_add, Int.add_assoc]
    · have hlt : u < n + 1 ↔ u < n := by omega
      simp [bump, h, hlt]
      grind only

theorem linear_bump {n u : Nat} (hu : u < n) (a z : Vec) (k : Int) :
    linear n a (bump z u k) = linear n a z + a u * k := by
  simp [linear_bump_all, hu]

structure Form where
  entry : Nat → Nat → Int
  symm : ∀ i j, entry i j = entry j i
  diag : ∀ i, entry i i = 0

namespace Form

variable (H : Form)

def eval (n : Nat) (z : Vec) : Vec := fun i => linear n (H.entry i) z

/-- The lower triangular sum, equal to one half of zᵀHz. -/
def quad (z : Vec) : Nat → Int
  | 0 => 0
  | n+1 => quad z n + H.eval n z n * z n

theorem eval_succ (n : Nat) (z : Vec) :
    H.eval (n+1) z = fun i => H.eval n z i + H.entry i n * z n := rfl

theorem eval_bump {n u : Nat} (hu : u < n) (z : Vec) (k : Int) :
    H.eval n (bump z u k) = fun i => H.eval n z i + H.entry i u * k := by
  funext i
  exact linear_bump hu (H.entry i) z k

theorem linear_col (n u : Nat) (a z : Vec) (k : Int) :
    linear n (fun i => a i + H.entry i u * k) z =
      linear n a z + k * H.eval n z u := by
  induction n with
  | zero => simp [eval, linear, total]
  | succ n ih =>
    rw [linear_succ, linear_succ, eval_succ, ih, H.symm n u]
    grind only

theorem twice_quad (n : Nat) (z : Vec) :
    2 * H.quad z n = linear n (H.eval n z) z := by
  induction n with
  | zero => simp [quad, linear, total]
  | succ n ih =>
    rw [quad, linear_succ, eval_succ, H.linear_col, ← ih]
    simp only [H.diag]
    grind only

theorem quad_bump {n u : Nat} (hu : u < n) (z : Vec) (k : Int) :
    H.quad (bump z u k) n = H.quad z n + k * H.eval n z u := by
  have h := H.twice_quad n (bump z u k)
  rw [linear_bump hu, H.eval_bump hu, H.linear_col, ← H.twice_quad] at h
  simp only [H.diag] at h
  grind only

end Form

/-- The source is the position at u plus h. Its children are the position
at v plus c, shifted by ±1. -/
structure Edge where
  u : Nat
  v : Nat
  h : Int
  c : Int
  deriving DecidableEq

def Edge.delta (e : Edge) : Int := e.c - e.h

def Edge.dir (e : Edge) (i : Nat) : Int :=
  (if i = e.v then 1 else 0) - (if i = e.u then 1 else 0)

structure Fits (H : Form) (n : Nat) (e : Edge) : Prop where
  src : e.u < n
  dst : e.v < n
  zero : H.entry e.u e.v = 0

def Form.cross (H : Form) (e f : Edge) : Int :=
  H.entry e.v f.v - H.entry e.v f.u - H.entry e.u f.v + H.entry e.u f.u

structure Cell where
  z : Vec
  extra : Int

def origin : Cell := ⟨fun _ => 0, 0⟩

def Cell.move (x : Cell) (e : Edge) (k : Int) : Cell :=
  ⟨bump (bump x.z e.u (-k)) e.v k, x.extra + k * e.delta⟩

def Form.position (H : Form) (n : Nat) (θ : Vec) (A : Int) (x : Cell) (i : Nat) : Int :=
  A + linear n θ (bump x.z i 1) + H.quad (bump x.z i 1) n + x.extra

def Form.label (H : Form) (n : Nat) (θ : Vec) (x : Cell) (e : Edge) : Int :=
  θ e.v - θ e.u + e.delta + H.eval n x.z e.v - H.eval n x.z e.u

variable {H : Form} {n : Nat} {e f : Edge} (θ : Vec) (A : Int) (x : Cell) (k : Int)

theorem position_expand {i : Nat} (hi : i < n) :
    H.position n θ A x i =
      A + linear n θ x.z + H.quad x.z n + x.extra + θ i + H.eval n x.z i := by
  unfold Form.position
  rw [linear_bump hi, H.quad_bump hi]
  grind only

theorem label_eq_gap (he : Fits H n e) :
    H.label n θ x e =
      (H.position n θ A x e.v + e.c) - (H.position n θ A x e.u + e.h) := by
  rw [position_expand θ A x he.src, position_expand θ A x he.dst]
  unfold Form.label Edge.delta
  grind only

theorem eval_move (hf : Fits H n f) (i : Nat) :
    H.eval n (x.move f k).z i =
      H.eval n x.z i + k * (H.entry i f.v - H.entry i f.u) := by
  simp only [Cell.move, H.eval_bump hf.dst, H.eval_bump hf.src]
  grind only

theorem label_move (hf : Fits H n f) (e : Edge) :
    H.label n θ (x.move f k) e = H.label n θ x e + k * H.cross e f := by
  unfold Form.label Form.cross
  rw [eval_move x k hf, eval_move x k hf]
  grind only

theorem self_cross (he : Fits H n e) : H.cross e e = 0 := by
  simp [Form.cross, H.symm e.v e.u, H.diag, he.zero]

theorem reuse_label (he : Fits H n e) :
    H.label n θ (x.move e k) e = H.label n θ x e := by
  simp [label_move θ x k he, self_cross he]

theorem linear_move (he : Fits H n e) :
    linear n θ (x.move e k).z = linear n θ x.z + k * (θ e.v - θ e.u) := by
  simp only [Cell.move, linear_bump he.dst, linear_bump he.src]
  grind only

theorem quad_move (he : Fits H n e) :
    H.quad (x.move e k).z n =
      H.quad x.z n + k * (H.eval n x.z e.v - H.eval n x.z e.u) := by
  simp only [Cell.move, H.quad_bump he.dst, H.quad_bump he.src,
    H.eval_bump he.src, H.symm e.v e.u, he.zero]
  grind only

theorem endpoint_move (he : Fits H n e) {i : Nat} (hi : i = e.u ∨ i = e.v) :
    H.position n θ A (x.move e k) i =
      H.position n θ A x i + k * H.label n θ x e := by
  have hil : i < n := hi.elim (fun h => h.symm ▸ he.src) (fun h => h.symm ▸ he.dst)
  have huv : H.entry i e.v - H.entry i e.u = 0 := by
    rcases hi with rfl | rfl <;> simp [H.diag, H.symm e.v e.u, he.zero]
  have hex : (x.move e k).extra = x.extra + k * e.delta := rfl
  rw [position_expand θ A _ hil, position_expand θ A x hil, eval_move x k he,
    linear_move θ x k he, quad_move x k he, hex, huv]
  unfold Form.label
  grind only

theorem endpoint_mod (he : Fits H n e) {i : Nat} (hi : i = e.u ∨ i = e.v)
    (shift : Int) :
    (H.position n θ A (x.move e k) i + shift) % H.label n θ x e =
      (H.position n θ A x i + shift) % H.label n θ x e := by
  rw [endpoint_move θ A x k he hi, Int.add_right_comm, Int.add_mul_emod_self_right]

theorem cell_eq {x y : Cell} (hz : ∀ i, x.z i = y.z i)
    (hex : x.extra = y.extra) : x = y := by
  cases x
  cases y
  simp only [Cell.mk.injEq]
  exact ⟨funext hz, hex⟩

theorem move_coord (e : Edge) (i : Nat) :
    (x.move e k).z i = x.z i + k * e.dir i := by
  by_cases hu : i = e.u <;> by_cases hv : i = e.v <;>
    simp only [Cell.move, bump, Edge.dir, hu, hv, ↓reduceIte] <;> grind only

theorem move_zero (e : Edge) : x.move e 0 = x := by
  apply cell_eq
  · intro i
    simp [move_coord]
  · simp [Cell.move]

theorem move_add (e : Edge) (l : Int) :
    (x.move e k).move e l = x.move e (k + l) := by
  apply cell_eq
  · intro i
    simp only [move_coord]
    grind only
  · simp only [Cell.move]
    grind only

theorem move_comm (e f : Edge) (l : Int) :
    (x.move e k).move f l = (x.move f l).move e k := by
  apply cell_eq
  · intro i
    simp only [move_coord]
    grind only
  · simp only [Cell.move]
    grind only

abbrev Bits := Nat → Bool

def pick (k : Int) (t : Bool) : Int := if t then k else 0

def weighted (w : Vec) (ω : Bits) (d : Nat) : Int :=
  total (fun i => pick (w i) (ω i)) d

def grid (F : Nat → Edge) (K : Vec) (ω : Bits) : Nat → Cell
  | 0 => origin
  | d+1 => (grid F K ω d).move (F d) (pick (K d) (ω d))

def Only (F : Nat → Edge) (e : Edge) (ω ω' : Bits) (d : Nat) : Prop :=
  ∀ i < d, F i ≠ e → ω i = ω' i

variable {F : Nat → Edge} {K : Vec} {ω ω' : Bits} {d : Nat}

theorem weighted_succ (w : Vec) (ω : Bits) (d : Nat) :
    weighted w ω (d+1) = weighted w ω d + pick (w d) (ω d) := rfl

theorem pick_mul (a b : Int) (t : Bool) : pick a t * b = pick (a * b) t := by
  cases t <;> simp [pick]

theorem grid_coord (F : Nat → Edge) (K : Vec) (ω : Bits) (d i : Nat) :
    (grid F K ω d).z i = weighted (fun j => K j * (F j).dir i) ω d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [grid, move_coord, ih, pick_mul, weighted_succ]

theorem grid_extra (F : Nat → Edge) (K : Vec) (ω : Bits) (d : Nat) :
    (grid F K ω d).extra = weighted (fun i => K i * (F i).delta) ω d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [grid, Cell.move, ih, pick_mul, weighted_succ]

theorem grid_label (K : Vec) (ω : Bits) (e : Edge) (hf : ∀ i < d, Fits H n (F i)) :
    H.label n θ (grid F K ω d) e = H.label n θ origin e +
      weighted (fun i => K i * H.cross e (F i)) ω d := by
  induction d with
  | zero => simp [grid, weighted, total]
  | succ d ih =>
    rw [grid, label_move _ _ _ (hf d (by omega)),
      ih (fun i h => hf i (by omega)), pick_mul, weighted_succ, Int.add_assoc]

theorem grid_move_of_only (K : Vec) (ho : Only F e ω ω' d) :
    grid F K ω' d = (grid F K ω d).move e (weighted K ω' d - weighted K ω d) := by
  induction d with
  | zero => simp [grid, weighted, total, move_zero]
  | succ d ih =>
    have hprev : Only F e ω ω' d := fun i h => ho i (by omega)
    rw [grid, grid, ih hprev, weighted_succ, weighted_succ]
    by_cases h : F d = e
    · rw [h, move_add, move_add]
      congr 1
      omega
    · rw [ho d (by omega) h, move_comm]
      congr 1
      omega

/-- One formula for all columns obtained by changing bits of the same edge. -/
theorem grid_reuse (K : Vec) (he : Fits H n e) (ho : Only F e ω ω' d) :
    let a := grid F K ω d
    let b := grid F K ω' d
    let p := H.label n θ a e
    let l := weighted K ω' d - weighted K ω d
    H.label n θ b e = p ∧
    (∀ i, i = e.u ∨ i = e.v → H.position n θ A b i = H.position n θ A a i + l*p) ∧
    (H.position n θ A b e.u + e.h) % p = (H.position n θ A a e.u + e.h) % p := by
  dsimp only
  rw [grid_move_of_only K ho]
  exact ⟨reuse_label θ _ _ he, fun _ hi => endpoint_move θ A _ _ he hi,
    endpoint_mod θ A _ _ he (Or.inl rfl) e.h⟩

def mass (K : Vec) : Nat → Nat
  | 0 => 0
  | d+1 => mass K d + (K d).natAbs

/-- Each new place value exceeds all earlier contributions, with a
margin of one for the coefficient of an individual vertex. -/
def Spacious (K : Vec) (C d : Nat) : Prop :=
  ∀ i < d, C * mass K i + 1 < (K i).natAbs

variable {C : Nat}

theorem spacious_of_growth (h0 : 1 < (K 0).natAbs)
    (hg : ∀ i, i+1 < d → (C+1) * (K i).natAbs ≤ (K (i+1)).natAbs) :
    Spacious K C d := by
  intro i hi
  induction i with
  | zero => simpa [mass] using h0
  | succ i ih =>
    have h := hg i hi
    have hprev := ih (by omega)
    rw [mass, Nat.mul_add]
    rw [Nat.add_mul, Nat.one_mul] at h
    omega

theorem pick_sub_le (a : Int) (s t : Bool) :
    (pick a s - pick a t).natAbs ≤ a.natAbs := by
  cases s <;> cases t <;> simp [pick]

theorem weighted_bound (K w : Vec) (ω ω' : Bits)
    (hw : ∀ i < d, (w i).natAbs ≤ C) :
    (weighted (fun i => K i * w i) ω d -
      weighted (fun i => K i * w i) ω' d).natAbs ≤ C * mass K d := by
  induction d with
  | zero => simp [weighted, total, mass]
  | succ d ih =>
    have hprev := ih (fun i h => hw i (by omega))
    have hlast := pick_sub_le (K d * w d) (ω d) (ω' d)
    rw [Int.natAbs_mul] at hlast
    have hprod := Nat.mul_le_mul_left (K d).natAbs (hw d (by omega))
    rw [Nat.mul_comm (K d).natAbs C] at hprod
    rw [weighted_succ, weighted_succ, mass, Nat.mul_add]
    omega

theorem bits_of_near (w : Vec) (hs : Spacious K C d)
    (hw : ∀ i < d, (w i).natAbs ≤ C)
    (hn : (weighted (fun i => K i * w i) ω d -
      weighted (fun i => K i * w i) ω' d).natAbs ≤ 1) :
    ∀ i < d, w i ≠ 0 → ω i = ω' i := by
  induction d with
  | zero => intro i hi; omega
  | succ d ih =>
    have hprev : ∀ i < d, (w i).natAbs ≤ C := fun i hi => hw i (by omega)
    have hbound := weighted_bound K w ω ω' hprev
    have hsp := hs d (by omega)
    rw [weighted_succ, weighted_succ] at hn
    have hlast : w d ≠ 0 → ω d = ω' d := by
      intro hd
      have hp : (K d).natAbs ≤ (K d * w d).natAbs := by
        rw [Int.natAbs_mul]
        exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hd)
      cases ht : ω d <;> cases ht' : ω' d <;>
        simp only [ht, ht', pick, Bool.false_eq_true, ↓reduceIte] at hn <;> first | rfl | omega
    have heq : pick (K d * w d) (ω d) = pick (K d * w d) (ω' d) := by
      by_cases h : w d = 0
      · simp [h, pick]
      · rw [hlast h]
    rw [heq, Int.add_sub_add_right] at hn
    intro i hi
    by_cases h : i = d
    · subst i
      exact hlast
    · exact ih (fun j hj => hs j (by omega)) hprev hn i (by omega)

theorem same_label_iff (he : Fits H n e) (hf : ∀ i < d, Fits H n (F i))
    (hs : Spacious K C d) (hb : ∀ i < d, (H.cross e (F i)).natAbs ≤ C)
    (hc : ∀ i < d, F i ≠ e → H.cross e (F i) ≠ 0) :
    H.label n θ (grid F K ω d) e = H.label n θ (grid F K ω' d) e ↔
      Only F e ω ω' d := by
  constructor
  · intro h
    rw [grid_label θ K ω e hf, grid_label θ K ω' e hf] at h
    have heq := Int.add_left_cancel h
    have hh := bits_of_near (ω := ω) (ω' := ω') (fun i => H.cross e (F i)) hs hb
    intro i hi hne
    exact hh (by simp [heq]) i hi (hc i hi hne)
  · intro h
    exact (grid_reuse θ 0 K he h).1.symm

/-- No second edge has the same two endpoints, in either orientation. -/
def Separate (e f : Edge) : Prop :=
  (e.u = f.u → e.v = f.v → False) ∧ (e.u = f.v → e.v = f.u → False)

def Layered (side : Nat → Bool) (n : Nat) (e : Edge) : Prop :=
  e.u < n ∧ e.v < n ∧ side e.u ≠ side e.v

/-- All distinct vertices on the same side have interaction one. -/
def bipartite (side : Nat → Bool) : Form where
  entry i j := if side i = side j then if i = j then 0 else 1 else 0
  symm i j := by grind only
  diag i := by simp

variable {side : Nat → Bool}

theorem layered_fits (he : Layered side n e) : Fits (bipartite side) n e := by
  exact ⟨he.1, he.2.1, by simp [bipartite, he.2.2]⟩

theorem bipartite_le (side : Nat → Bool) (e f : Edge) :
    ((bipartite side).cross e f).natAbs ≤ 2 := by
  have he (i j) : (bipartite side).entry i j = 0 ∨ (bipartite side).entry i j = 1 := by
    simp only [bipartite]
    grind only
  have a := he e.v f.v
  have b := he e.v f.u
  have c := he e.u f.v
  have d := he e.u f.u
  unfold Form.cross
  omega

private theorem bool_opposites {a b c d : Bool} (h₁ : a ≠ b) (h₂ : c ≠ d) :
    (a = c ∧ b = d ∧ a ≠ d ∧ b ≠ c) ∨ (a ≠ c ∧ b ≠ d ∧ a = d ∧ b = c) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem bipartite_nonzero (he : Layered side n e) (hf : Layered side n f)
    (hd : Separate e f) : (bipartite side).cross e f ≠ 0 := by
  have h₁ := he.2.2
  have h₂ := hf.2.2
  rcases hd with ⟨hd, hr⟩
  simp only [Form.cross, bipartite]
  rcases bool_opposites h₁ h₂ with ⟨h, hv, ha, hb⟩ | ⟨h, hv, ha, hb⟩ <;>
    grind only

theorem bipartite_label_iff (he : Layered side n e) (hf : ∀ i < d, Layered side n (F i))
    (hs : Spacious K 2 d) (hd : ∀ i < d, F i ≠ e → Separate e (F i)) :
    (bipartite side).label n θ (grid F K ω d) e =
      (bipartite side).label n θ (grid F K ω' d) e ↔ Only F e ω ω' d :=
  same_label_iff θ (layered_fits he) (fun i h => layered_fits (hf i h)) hs
    (fun _ _ => bipartite_le _ _ _)
    (fun i h hne => bipartite_nonzero he (hf i h) (hd i h hne))

/-! Exact classification of the affine equations for unintended collisions. -/

theorem dir_le (e : Edge) (i : Nat) : (e.dir i).natAbs ≤ 1 := by
  unfold Edge.dir
  split <;> split <;> decide

theorem outside_coord (hf : Layered side n f) (hd : Separate e f) :
    ∃ i < n, i ≠ e.u ∧ i ≠ e.v ∧ f.dir i ≠ 0 := by
  have hneq : f.u ≠ f.v := fun h => hf.2.2 (congrArg side h)
  rcases hd with ⟨hd, hr⟩
  by_cases h : f.u = e.u ∨ f.u = e.v
  · exact ⟨f.v, hf.2.1, by grind only, by grind only, by simp [Edge.dir, Ne.symm hneq]⟩
  · exact ⟨f.u, hf.1, by grind only, by grind only, by simp [Edge.dir, hneq]⟩

theorem linear_comm (n : Nat) (a z : Vec) : linear n a z = linear n z a := by
  unfold linear
  congr 1
  funext i
  exact Int.mul_comm _ _

def coeff (x : Cell) (v i : Nat) : Int := x.z i + if i = v then 1 else 0

theorem position_vary {i : Nat} (hi : i < n) (v : Nat) :
    H.position n (bump θ i k) A x v =
      H.position n θ A x v + coeff x v i * k := by
  unfold Form.position
  rw [linear_comm n (bump θ i k), linear_bump hi, linear_comm _ _ θ]
  unfold coeff bump
  grind only

theorem label_vary (e : Edge) (i : Nat) :
    H.label n (bump θ i k) x e = H.label n θ x e + e.dir i * k := by
  by_cases hu : i = e.u <;> by_cases hv : i = e.v <;>
    simp only [Form.label, Edge.dir, bump, hu, hv, ↓reduceIte] <;> grind only

/-- A zero set is empty or has at most one point on every line parallel
to some actual coordinate of the box. -/
def Thin (n : Nat) (g : Vec → Int) : Prop :=
  (∀ θ, g θ ≠ 0) ∨
    ∃ i < n, ∀ θ t, g θ = 0 → g (bump θ i t) = 0 → t = 0

theorem thin_of_slope {g : Vec → Int} {i : Nat} {a : Int} (hi : i < n)
    (ha : a ≠ 0) (h : ∀ θ t, g (bump θ i t) = g θ + a*t) : Thin n g := by
  right
  refine ⟨i, hi, ?_⟩
  intro θ t h₀ h₁
  rw [h, h₀, Int.zero_add] at h₁
  exact (Int.mul_eq_zero.mp h₁).resolve_left ha

theorem different_labels_thin (H : Form) (y : Cell)
    (hf : Layered side n f) (hd : Separate e f) :
    Thin n (fun θ => H.label n θ y f - H.label n θ x e) := by
  obtain ⟨i, hi, hu, hv, hf'⟩ := outside_coord hf hd
  refine thin_of_slope hi hf' ?_
  intro θ t
  have he : e.dir i = 0 := by simp [Edge.dir, hu, hv]
  rw [label_vary, label_vary, he]
  grind only

theorem same_row_thin {i j : Nat} (H : Form) (hi : i < n) (hd : i ≠ j)
    (r : Int) :
    Thin n (fun θ => H.position n θ A x i - H.position n θ A x j - r) := by
  refine thin_of_slope hi (by decide : (1 : Int) ≠ 0) ?_
  intro θ t
  rw [position_vary _ _ _ _ hi, position_vary _ _ _ _ hi]
  simp only [coeff, hd, ↓reduceIte]
  grind only

def err (H : Form) (n : Nat) (A : Int) (x y : Cell) (e : Edge)
    (j : Nat) (h r : Int) (θ : Vec) : Int :=
  H.position n θ A y j + h - (H.position n θ A x e.u + e.h) - r * H.label n θ x e

def slope (x y : Cell) (e : Edge) (j : Nat) (r : Int) (i : Nat) : Int :=
  coeff y j i - coeff x e.u i - r * e.dir i

theorem err_vary {i : Nat} (hi : i < n) (y : Cell) (e : Edge)
    (j : Nat) (h r : Int) :
    err H n A x y e j h r (bump θ i k) =
      err H n A x y e j h r θ + slope x y e j r i * k := by
  unfold err slope
  rw [position_vary _ _ _ _ hi, position_vary _ _ _ _ hi, label_vary]
  grind only

variable {j : Nat} {h r : Int}

theorem only_of_flat (hf : ∀ i < d, Layered side n (F i))
    (hs : Spacious K 2 d) (hd : ∀ i < d, F i ≠ e → Separate e (F i))
    (hc : ∀ i < n, slope (grid F K ω d) (grid F K ω' d) e j r i = 0) :
    Only F e ω ω' d := by
  intro t ht hne
  obtain ⟨i, hi, hu, hv, hn⟩ := outside_coord (hf t ht) (hd t ht hne)
  have hi' := hc i hi
  have hnear : ((grid F K ω d).z i - (grid F K ω' d).z i).natAbs ≤ 1 := by
    simp only [slope, coeff, Edge.dir, hu, hv, ↓reduceIte, Int.sub_self,
      Int.mul_zero] at hi'
    split at hi' <;> omega
  rw [grid_coord, grid_coord] at hnear
  have hb : ∀ t < d, ((F t).dir i).natAbs ≤ 2 := by
    intro t _
    have := dir_le (F t) i
    omega
  exact bits_of_near _ hs hb hnear t ht hn

/-- The only two coefficient identities are a repeated source and the
target center itself. Protected states at a target differ from that center. -/
def Pattern (F : Nat → Edge) (K : Vec) (ω ω' : Bits) (d : Nat) (e : Edge)
    (j : Nat) (h r : Int) : Prop :=
  let l := weighted K ω' d - weighted K ω d
  Only F e ω ω' d ∧
    ((j = e.u ∧ h = e.h ∧ r = l) ∨ (j = e.v ∧ h = e.c ∧ r = l+1))

theorem pattern_of_flat_zero (he : Fits H n e) (huv : e.u ≠ e.v)
    (hf : ∀ i < d, Layered side n (F i)) (hj : j < n)
    (hs : Spacious K 2 d) (hd : ∀ i < d, F i ≠ e → Separate e (F i))
    (hc : ∀ i < n, slope (grid F K ω d) (grid F K ω' d) e j r i = 0)
    (hz : err H n A (grid F K ω d) (grid F K ω' d) e j h r θ = 0) :
    Pattern F K ω ω' d e j h r := by
  have ho := only_of_flat hf hs hd hc
  have hcase : j = e.u ∨ j = e.v := by
    by_cases h₁ : j = e.u
    · exact Or.inl h₁
    by_cases h₂ : j = e.v
    · exact Or.inr h₂
    have hji := hc j hj
    simp [slope, coeff, grid_move_of_only K ho, move_coord, Edge.dir, h₁, h₂] at hji
    omega
  refine ⟨ho, ?_⟩
  have hcu := hc e.u he.src
  unfold err at hz
  rw [grid_move_of_only K ho] at hz
  rcases hcase with rfl | rfl
  · have hr : r = weighted K ω' d - weighted K ω d := by
      simp [slope, coeff, grid_move_of_only K ho, move_coord, Edge.dir, huv] at hcu
      omega
    rw [endpoint_move θ A _ _ he (Or.inl rfl), hr] at hz
    exact Or.inl ⟨rfl, by grind only, hr⟩
  · have hr : r = weighted K ω' d - weighted K ω d + 1 := by
      simp [slope, coeff, grid_move_of_only K ho, move_coord, Edge.dir, huv] at hcu
      omega
    rw [endpoint_move θ A _ _ he (Or.inr rfl), hr] at hz
    have hp := label_eq_gap θ A (grid F K ω d) he
    exact Or.inr ⟨rfl, by grind only, hr⟩

theorem err_everywhere_iff (he : Fits H n e) (huv : e.u ≠ e.v)
    (hf : ∀ i < d, Layered side n (F i)) (hj : j < n)
    (hs : Spacious K 2 d) (hd : ∀ i < d, F i ≠ e → Separate e (F i)) :
    (∀ θ, err H n A (grid F K ω d) (grid F K ω' d) e j h r θ = 0) ↔
      Pattern F K ω ω' d e j h r := by
  constructor
  · intro hz
    let a : Vec := fun _ => 0
    refine pattern_of_flat_zero a A he huv hf hj hs hd ?_ (hz a)
    intro i hi
    have h₁ := hz (bump a i 1)
    rw [err_vary _ _ _ _ hi, hz a] at h₁
    simpa using h₁
  · rintro ⟨ho, hc⟩ θ
    unfold err
    rw [grid_move_of_only K ho]
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [endpoint_move θ A _ _ he (Or.inl rfl)]
      grind only
    · rw [endpoint_move θ A _ _ he (Or.inr rfl)]
      have hp := label_eq_gap θ A (grid F K ω d) he
      grind only

theorem unintended_thin (he : Fits H n e) (huv : e.u ≠ e.v)
    (hf : ∀ i < d, Layered side n (F i)) (hj : j < n)
    (hs : Spacious K 2 d) (hd : ∀ i < d, F i ≠ e → Separate e (F i))
    (hn : ¬ Pattern F K ω ω' d e j h r) :
    Thin n (err H n A (grid F K ω d) (grid F K ω' d) e j h r) := by
  by_cases hc : ∀ i < n, slope (grid F K ω d) (grid F K ω' d) e j r i = 0
  · exact Or.inl (fun θ hz => hn (pattern_of_flat_zero θ A he huv hf hj hs hd hc hz))
  · obtain ⟨i, hi⟩ := Classical.not_forall.mp hc
    have hil : i < n := by
      by_cases hl : i < n
      · exact hl
      · exact False.elim (hi fun h => False.elim (hl h))
    have hne : slope (grid F K ω d) (grid F K ω' d) e j r i ≠ 0 :=
      fun h => hi fun _ => h
    exact thin_of_slope hil hne fun θ t => err_vary θ A _ t hil _ _ _ _ _

/-! Exact size of a class of equal labels. -/

def write (ω : Bits) (i : Nat) (b : Bool) : Bits :=
  fun j => if j = i then b else ω j

/-- Enumerate each binary word of length d once. Higher bits are zero. -/
def tally : Nat → (Bits → Bool) → Nat
  | 0, P => if P (fun _ => false) then 1 else 0
  | d+1, P => tally d (fun ω => P (write ω d false)) +
             tally d (fun ω => P (write ω d true))

def slots (F : Nat → Edge) (e : Edge) : Nat → Nat
  | 0 => 0
  | d+1 => slots F e d + if F d = e then 1 else 0

theorem only_write (F : Nat → Edge) (e : Edge) (ω ω' : Bits)
    (d : Nat) (b : Bool) :
    Only F e ω (write ω' d b) (d+1) ↔ Only F e ω ω' d ∧ (F d ≠ e → ω d = b) := by
  constructor
  · intro ho
    constructor
    · intro i hi hne
      simpa [write, Nat.ne_of_lt hi] using ho i (by omega) hne
    · intro hne
      simpa [write] using ho d (by omega) hne
  · rintro ⟨ho, h⟩ i hi hne
    by_cases heq : i = d
    · subst i
      simpa [write] using h hne
    · simpa [write, heq] using ho i (by omega) hne

theorem tally_zero (d : Nat) (P : Bits → Bool) (hz : ∀ ω, P ω ≠ true) :
    tally d P = 0 := by
  induction d generalizing P with
  | zero => simp [tally, hz]
  | succ d ih =>
    rw [tally, ih _ (fun _ => hz _), ih _ (fun _ => hz _)]

theorem tally_only (P : Bits → Bool)
    (hp : ∀ ω', P ω' = true ↔ Only F e ω ω' d) :
    tally d P = 2 ^ slots F e d := by
  induction d generalizing P with
  | zero => simp [tally, hp, Only, slots]
  | succ d ih =>
    have hcase (b : Bool) :
        tally d (fun a => P (write a d b)) =
          if F d = e ∨ ω d = b then 2 ^ slots F e d else 0 := by
      split
      · rename_i h
        apply ih
        intro a
        rw [hp, only_write]
        grind only
      · rename_i h
        apply tally_zero
        intro a ha
        rw [hp, only_write] at ha
        grind only
    rw [tally, hcase false, hcase true, slots]
    by_cases hd : F d = e
    · simp [hd, Nat.pow_succ, Nat.mul_two]
    · cases ω d <;> simp [hd]

theorem label_count (he : Fits H n e) (hf : ∀ i < d, Fits H n (F i))
    (hs : Spacious K C d) (hb : ∀ i < d, (H.cross e (F i)).natAbs ≤ C)
    (hc : ∀ i < d, F i ≠ e → H.cross e (F i) ≠ 0) (ω : Bits) :
    tally d (fun b => decide (H.label n θ (grid F K ω d) e =
      H.label n θ (grid F K b d) e)) = 2 ^ slots F e d := by
  apply tally_only (ω := ω)
  intro b
  simpa using (same_label_iff θ (ω := ω) (ω' := b) he hf hs hb hc)

theorem bipartite_count (he : Layered side n e) (hf : ∀ i < d, Layered side n (F i))
    (hs : Spacious K 2 d) (hd : ∀ i < d, F i ≠ e → Separate e (F i))
    (ω : Bits) :
    tally d (fun b => decide ((bipartite side).label n θ (grid F K ω d) e =
      (bipartite side).label n θ (grid F K b d) e)) = 2 ^ slots F e d := by
  apply tally_only (ω := ω)
  intro b
  simpa using (bipartite_label_iff θ (ω := ω) (ω' := b) he hf hs hd)

theorem sources_distinct (he : Fits H n e) (hs : Spacious K 2 d)
    (ho : Only F e ω ω' d) (hp : H.label n θ (grid F K ω d) e ≠ 0)
    (hx : H.position n θ A (grid F K ω d) e.u + e.h =
      H.position n θ A (grid F K ω' d) e.u + e.h) :
    ∀ i < d, ω i = ω' i := by
  have hm := (grid_reuse θ A K he ho).2.1 e.u (Or.inl rfl)
  rw [hm] at hx
  have hzero : (weighted K ω' d - weighted K ω d) * H.label n θ (grid F K ω d) e = 0 := by
    omega
  have hsum := Int.sub_eq_zero.mp ((Int.mul_eq_zero.mp hzero).resolve_right hp)
  have hbits := bits_of_near (ω := ω) (ω' := ω') (fun _ => 1) hs (fun _ _ => by decide)
  simp only [Int.mul_one] at hbits
  exact fun i hi => hbits (by simp [hsum]) i hi (by decide)

/-! Return from the quadratic expression to the linear anchors. -/

theorem linear_origin (n : Nat) (a : Vec) : linear n a origin.z = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [linear_succ, ih]; simp [origin]

theorem eval_origin (H : Form) (n i : Nat) : H.eval n origin.z i = 0 :=
  linear_origin n _

theorem quad_origin (H : Form) (n : Nat) : H.quad origin.z n = 0 := by
  have h := H.twice_quad n origin.z
  rw [linear_origin] at h
  omega

theorem label_anchor (H : Form) (n : Nat) (e : Edge) :
    H.label n θ x e =
      H.label n (fun i => θ i + H.eval n x.z i) origin e := by
  simp only [Form.label, eval_origin]
  grind only

theorem difference_anchor {u v : Nat} (hu : u < n) (hv : v < n) :
    H.position n θ A x u - H.position n θ A x v =
      (θ u + H.eval n x.z u) - (θ v + H.eval n x.z v) := by
  rw [position_expand θ A x hu, position_expand θ A x hv]
  grind only

theorem position_move (he : Fits H n e) {i : Nat} (hi : i < n) :
    H.position n θ A (x.move e k) i =
      H.position n θ A x i + k * (H.label n θ x e + H.entry i e.v - H.entry i e.u) := by
  have hex : (x.move e k).extra = x.extra + k * e.delta := rfl
  rw [position_expand θ A _ hi, position_expand θ A x hi, eval_move x k he,
    linear_move θ x k he, quad_move x k he, hex]
  unfold Form.label
  grind only

theorem position_origin (H : Form) {i : Nat} (hi : i < n) :
    H.position n θ A origin i = A + θ i := by
  rw [position_expand θ A origin hi, linear_origin, quad_origin, eval_origin]
  simp [origin]

variable {M : Int}

theorem grid_mod (ω : Bits) (hA : M ∣ A) (hk : ∀ i < d, M ∣ K i)
    (hf : ∀ i < d, Fits H n (F i)) (hj : j < n) :
    H.position n θ A (grid F K ω d) j % M = θ j % M := by
  induction d with
  | zero =>
    rw [grid, position_origin θ A H hj]
    obtain ⟨q, rfl⟩ := hA
    rw [Int.add_comm, Int.add_mul_emod_self_left]
  | succ d ih =>
    have hq : M ∣ pick (K d) (ω d) := by
      cases h : ω d <;> simp [pick, hk d (by omega)]
    obtain ⟨q, hq⟩ := hq
    rw [grid, position_move θ A _ _ (hf d (by omega)) hj, hq, Int.mul_assoc,
      Int.add_mul_emod_self_left]
    exact ih (fun i hi => hk i (by omega)) (fun i hi => hf i (by omega))

theorem label_mod (ω : Bits) (hk : ∀ i < d, M ∣ K i)
    (hf : ∀ i < d, Fits H n (F i)) (e : Edge) :
    H.label n θ (grid F K ω d) e % M = H.label n θ origin e % M := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hq : M ∣ pick (K d) (ω d) := by
      cases h : ω d <;> simp [pick, hk d (by omega)]
    obtain ⟨q, hq⟩ := hq
    rw [grid, label_move θ _ _ (hf d (by omega)), hq, Int.mul_assoc,
      Int.add_mul_emod_self_left]
    exact ih (fun i hi => hk i (by omega)) (fun i hi => hf i (by omega))

/-- Iterated intersections of an arbitrary set of column anchors with
its reverse translates by kᵢ H Dᵢ. -/
def anchors (H : Form) (F : Nat → Edge) (K : Vec) (P : Vec → Prop) :
    Nat → Vec → Prop
  | 0, a => P a
  | d+1, a => anchors H F K P d a ∧ anchors H F K P d
      (fun i => a i + K d * (H.entry i (F d).v - H.entry i (F d).u))

theorem anchors_grid (ω : Bits) {P : Vec → Prop} (hf : ∀ i < d, Fits H n (F i))
    (ha : anchors H F K P d θ) :
    P (fun i => θ i + H.eval n (grid F K ω d).z i) := by
  induction d generalizing θ with
  | zero => simpa [grid, eval_origin, anchors] using ha
  | succ d ih =>
    have hprev : ∀ i < d, Fits H n (F i) := fun i hi => hf i (by omega)
    rw [anchors] at ha
    rw [grid]
    cases hb : ω d
    · simp only [pick, Bool.false_eq_true, ↓reduceIte, move_zero]
      exact ih θ hprev ha.1
    · simp only [pick, ↓reduceIte, eval_move _ _ (hf d (by omega))]
      have heq : (fun i => θ i + (H.eval n (grid F K ω d).z i +
            K d * (H.entry i (F d).v - H.entry i (F d).u))) =
          (fun i => θ i + K d * (H.entry i (F d).v - H.entry i (F d).u) +
            H.eval n (grid F K ω d).z i) := by
        funext i
        grind only
      rw [heq]
      exact ih _ hprev ha.2

theorem anchors_transfer (ω : Bits) (hf : ∀ i < d, Fits H n (F i))
    {P : (Edge → Int) → Prop} {Q : Nat → Nat → Int → Prop}
    (ha : anchors H F K (fun a =>
      P (H.label n a origin) ∧ ∀ i < n, ∀ j < n, Q i j (a i - a j)) d θ) :
    P (H.label n θ (grid F K ω d)) ∧
    ∀ i < n, ∀ j < n, Q i j (H.position n θ A (grid F K ω d) i -
      H.position n θ A (grid F K ω d) j) := by
  have ht := anchors_grid θ ω hf ha
  constructor
  · have heq : H.label n θ (grid F K ω d) =
        H.label n (fun i => θ i + H.eval n (grid F K ω d).z i) origin :=
      funext (label_anchor θ (grid F K ω d) H n)
    rw [heq]
    exact ht.1
  · intro i hi j hj
    rw [difference_anchor _ _ _ hi hj]
    exact ht.2 i hi j hj

/-! Collisions with previously chosen grids. -/

theorem linear_congr {a z y : Vec} (h : ∀ i < n, z i = y i) :
    linear n a z = linear n a y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [linear_succ, linear_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sum_move (he : Fits H n e) :
    linear n (fun _ => 1) (x.move e k).z = linear n (fun _ => 1) x.z := by
  rw [linear_move _ _ _ he]
  simp

theorem sum_grid (ω : Bits) (hf : ∀ i < d, Fits H n (F i)) :
    linear n (fun _ => 1) (grid F K ω d).z = 0 := by
  induction d with
  | zero => exact linear_origin n _
  | succ d ih =>
    rw [grid, sum_move _ _ (hf d (by omega))]
    exact ih fun i hi => hf i (by omega)

theorem source_slope (ω : Bits) (K : Vec) (he : Fits H n e)
    (hf : ∀ i < d, Fits H n (F i)) (r : Int) :
    ∃ i < n, coeff (grid F K ω d) e.u i - r * e.dir i ≠ 0 := by
  apply Classical.byContradiction
  intro hn
  have heq : ∀ i < n, coeff (grid F K ω d) e.u i = (origin.move e r).z i := by
    intro i hi
    have hh : coeff (grid F K ω d) e.u i - r * e.dir i = 0 := by
      by_cases h : coeff (grid F K ω d) e.u i - r * e.dir i = 0
      · exact h
      · exact False.elim (hn ⟨i, hi, h⟩)
    rw [move_coord, Int.sub_eq_zero.mp hh]
    simp [origin]
  have hsum := linear_congr (a := fun _ => 1) heq
  change linear n (fun _ => 1) (bump (grid F K ω d).z e.u 1) = _ at hsum
  rw [linear_bump he.src, sum_grid ω hf, sum_move _ _ he, linear_origin] at hsum
  omega

theorem source_old_offset_thin (ω : Bits) (K : Vec) (he : Fits H n e)
    (hf : ∀ i < d, Fits H n (F i)) (r u : Int) :
    Thin n (fun a => H.position n a A (grid F K ω d) e.u + e.h -
      u - r * H.label n a (grid F K ω d) e) := by
  obtain ⟨i, hi, hc⟩ := source_slope ω K he hf r
  refine thin_of_slope hi hc ?_
  intro a t
  rw [position_vary _ _ _ _ hi, label_vary]
  grind only

theorem label_old_label_thin (he : Fits H n e) (hne : e.u ≠ e.v) (p : Int) :
    Thin n (fun a => H.label n a x e - p) := by
  have hdir : e.dir e.u ≠ 0 := by simp [Edge.dir, hne]
  refine thin_of_slope he.src hdir ?_
  intro a t
  rw [label_vary]
  grind only

theorem grid_mult (ω : Bits) (hk : ∀ i < d, M ∣ K i) (j : Nat) :
    M ∣ (grid F K ω d).z j := by
  induction d with
  | zero => simp [grid, origin]
  | succ d ih =>
    rw [grid, move_coord]
    have hq : M ∣ pick (K d) (ω d) := by
      cases ω d <;> simp [pick, hk d (by omega)]
    exact Int.dvd_add (ih fun i hi => hk i (by omega)) (Int.dvd_mul_of_dvd_left hq)

theorem coeff_diag_ne (F : Nat → Edge) (ω : Bits) (hM : 1 < M.natAbs)
    (hk : ∀ i < d, M ∣ K i) (j : Nat) :
    coeff (grid F K ω d) j j ≠ 0 := by
  intro heq
  have hdv := grid_mult (F := F) ω hk j
  simp [coeff] at heq
  have hlt : ((grid F K ω d).z j).natAbs < M.natAbs := by omega
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdv hlt
  omega

theorem coord_bound (F : Nat → Edge) (K : Vec) (ω : Bits) (d j : Nat) :
    ((grid F K ω d).z j).natAbs ≤ mass K d := by
  induction d with
  | zero => simp [grid, origin, mass]
  | succ d ih =>
    rw [grid, move_coord, mass]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    apply Nat.add_le_add ih
    rw [Int.natAbs_mul]
    have h := Nat.mul_le_mul_left (pick (K d) (ω d)).natAbs (dir_le (F d) j)
    rw [Nat.mul_one] at h
    exact Nat.le_trans h (by cases ω d <;> simp [pick])

theorem old_prime_single (F : Nat → Edge) (ω : Bits) (hM : 1 < M.natAbs)
    (hk : ∀ i < d, M ∣ K i) (hj : j < n)
    {p t : Int} (hp : ∀ a b : Int, p ∣ a * b → p ∣ a ∨ p ∣ b)
    (hwide : M.natAbs * (mass K d + 1) < p.natAbs) (ht : t.natAbs < p.natAbs)
    (hhit : (H.position n (bump θ j (M*t)) A (grid F K ω d) j + h) % p =
      (H.position n θ A (grid F K ω d) j + h) % p) :
    t = 0 := by
  have hsmall : (M * coeff (grid F K ω d) j j).natAbs < p.natAbs := by
    rw [Int.natAbs_mul]
    apply Nat.lt_of_le_of_lt _ hwide
    apply Nat.mul_le_mul_left
    simp only [coeff, ↓reduceIte]
    have hbound := coord_bound F K ω d j
    omega
  have hn : M * coeff (grid F K ω d) j j ≠ 0 :=
    Int.mul_ne_zero (by omega) (coeff_diag_ne F ω hM hk j)
  rw [position_vary _ _ _ _ hj, Int.emod_eq_emod_iff_emod_sub_eq_zero,
    ← Int.dvd_iff_emod_eq_zero] at hhit
  have hdv : p ∣ M * coeff (grid F K ω d) j j * t := by
    have heq : M * coeff (grid F K ω d) j j * t =
        H.position n θ A (grid F K ω d) j + coeff (grid F K ω d) j j * (M*t) + h -
          (H.position n θ A (grid F K ω d) j + h) := by grind only
    rw [heq]
    exact hhit
  rcases hp _ _ hdv with hc | hc
  · exact False.elim (hn (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hc hsmall))
  · exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hc ht


end GN06.Reuse
