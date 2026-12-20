import Conjectures.TriangleLogSaving.B05bV2.Block

/-! The signed spectrum. Each block is finite and the absolute heights of successive
blocks are disjoint. -/

noncomputable section
namespace TLSJoin
open Real Finset Filter

def initial : ℕ := (eventually_atTop.mp good_event).choose
theorem good {n : ℕ} (hn : initial ≤ n) : Good n :=
  (eventually_atTop.mp good_event).choose_spec n hn

theorem yg_mono (n : ℕ) : StrictMono (yg n) := grid_strict _ (mesh_pos (L_pos n))

theorem yg_gap (n : ℕ) {k l : ℕ} (hk : k < l) :
    yg n k + mesh (L n) ≤ yg n l := by
  rw [yg,← grid_succ]
  exact (yg_mono n).monotone hk

theorem yg_low (n k : ℕ) : A n ≤ yg n k := grid_lower _ (mesh_pos (L_pos n)) k

theorem yb_succ (n : ℕ) {k : ℕ} (hk : k < J n) :
    yb n k + mesh (L (n+1)) ≤ yb n (k+1) := by
  rw [yb,ramp_step]
  exact add_le_add le_rfl (step_range (mesh_mono (L_pos n) (L_mono.monotone
    (Nat.le_succ n))) hk).1

theorem yb_mono (n : ℕ) {k l : ℕ} (h : k ≤ l) (hl : l ≤ J n) : yb n k ≤ yb n l := by
  induction l, h using Nat.le_induction with
  | base => exact le_rfl
  | succ l h ih =>
    exact (ih (by omega)).trans ((le_add_of_nonneg_right (mesh_pos (L_pos (n+1))).le).trans
      (yb_succ n hl))

theorem yb_gap (n : ℕ) {k l : ℕ} (hk : k < l) (hl : l ≤ J n) :
    yb n k + mesh (L (n+1)) ≤ yb n l :=
  (yb_succ n (hk.trans_le hl)).trans (yb_mono n hk hl)

theorem yb_low (n : ℕ) {k : ℕ} (hk : k ≤ J n) : D n ≤ yb n k := by
  rw [← yb_start n]
  exact yb_mono n (Nat.zero_le k) hk

theorem yb_high (n : ℕ) {k : ℕ} (hk : k < J n) :
    yb n k + mesh (L (n+1)) ≤ A (n+1) := by
  rw [← yb_end]
  exact yb_gap n hk le_rfl

theorem D_lt_A (n : ℕ) : D n < A (n+1) := by
  simpa only [yb_start] using
    lt_of_lt_of_le (lt_add_of_pos_right _ (mesh_pos (L_pos (n+1)))) (yb_high n (J_pos n))

theorem Good.A_lt_D {n : ℕ} (h : Good n) : A n < D n := by
  rw [← h.yg_end]
  exact lt_of_le_of_lt (yg_low n 0) (yg_mono n h.M_pos)

theorem A_mono {m n : ℕ} (hm : initial ≤ m) (h : m ≤ n) : A m ≤ A n := by
  induction n,h using Nat.le_induction with
  | base => exact le_rfl
  | succ n h ih =>
    exact ih.trans ((good (hm.trans h)).A_lt_D.trans (D_lt_A n)).le

def straight (n : ℕ) := (range (M n)).image (yg n)
def bend (n : ℕ) := (range (J n)).image (yb n)
def positive (n : ℕ) : Finset ℝ := if initial ≤ n then straight n ∪ bend n else ∅
def block (n : ℕ) : Finset ℝ := positive n ∪ (positive n).image (fun y => -y)
def prefixSet (N : ℕ) := (range N).biUnion block
def present (y : ℝ) := ∃ n : ℕ, y ∈ block n

theorem mem_positive {y : ℝ} {n : ℕ} :
    y ∈ positive n ↔ initial ≤ n ∧ (y ∈ straight n ∨ y ∈ bend n) := by
  by_cases hn : initial ≤ n <;> simp [positive,hn]

theorem mem_block {y : ℝ} {n : ℕ} :
    y ∈ block n ↔ y ∈ positive n ∨ -y ∈ positive n := by
  rw [block, mem_union, mem_image]
  constructor
  · rintro (h|⟨x,h,rfl⟩)
    · exact Or.inl h
    · simpa using Or.inr (a := -x ∈ positive n) h
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr ⟨-y,h,neg_neg _⟩

theorem straight_data {y : ℝ} {n : ℕ} (h : Good n) (hy : y ∈ straight n) :
    A n ≤ y ∧ y + mesh (L n) ≤ D n := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
  exact ⟨yg_low _ _, by rw [← h.yg_end]; exact yg_gap n (mem_range.mp hk)⟩

theorem bend_data {y : ℝ} {n : ℕ} (hy : y ∈ bend n) :
    D n ≤ y ∧ y + mesh (L (n+1)) ≤ A (n+1) := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
  exact ⟨yb_low _ (mem_range.mp hk).le, yb_high n (mem_range.mp hk)⟩

theorem positive_data {y : ℝ} {n : ℕ} (hy : y ∈ positive n) :
    initial ≤ n ∧ A n ≤ y ∧ y < A (n+1) := by
  obtain ⟨hn,hy⟩ := mem_positive.mp hy
  refine ⟨hn,?_⟩
  rcases hy with hg|hb
  · have h := straight_data (good hn) hg
    exact ⟨h.1, lt_trans ((lt_add_of_pos_right _ (mesh_pos (L_pos n))).trans_le h.2)
      (D_lt_A n)⟩
  · have h := bend_data hb
    exact ⟨(good hn).A_lt_D.le.trans h.1, (lt_add_of_pos_right _
      (mesh_pos (L_pos (n+1)))).trans_le h.2⟩

theorem positive_pos {y : ℝ} {n : ℕ} (hy : y ∈ positive n) : 0 < y :=
  (A_pos n).trans_le (positive_data hy).2.1

theorem mem_block_abs {y : ℝ} {n : ℕ} : y ∈ block n ↔ |y| ∈ positive n := by
  rw [mem_block]
  constructor
  · rintro (h|h)
    · rwa [abs_of_pos (positive_pos h)]
    · rwa [abs_of_neg (neg_pos.mp (positive_pos h))]
  · rcases le_total 0 y with h|h
    · rw [abs_of_nonneg h]
      exact Or.inl
    · rw [abs_of_nonpos h]
      exact Or.inr

theorem block_data {y : ℝ} {n : ℕ} (hy : y ∈ block n) :
    initial ≤ n ∧ A n ≤ |y| ∧ |y| < A (n+1) :=
  positive_data (mem_block_abs.mp hy)

theorem block_height {y : ℝ} {n : ℕ} (hy : y ∈ block n) :
    exp (L n/5) ≤ |y| :=
  (good (block_data hy).1).A_lo.trans (block_data hy).2.1

theorem block_index {y : ℝ} {n : ℕ} (hy : y ∈ block n) : (n:ℝ) < 5*|y| := by
  linarith [L_ge_n n, Real.add_one_le_exp (L n/5), block_height hy]

theorem block_lt {x y : ℝ} {m n : ℕ} (hx : x ∈ block m) (hy : y ∈ block n)
    (h : m < n) : |x| < |y| := by
  obtain ⟨hm,_,hx'⟩ := block_data hx
  exact hx'.trans_le ((A_mono (hm.trans (Nat.le_succ _)) h).trans (block_data hy).2.1)

theorem block_disjoint {m n : ℕ} (h : m ≠ n) : Disjoint (block m) (block n) := by
  refine disjoint_left.mpr fun _ hx hy => ?_
  rcases lt_or_gt_of_ne h with h|h
  · exact (lt_irrefl _) (block_lt hx hy h)
  · exact (lt_irrefl _) (block_lt hy hx h)

theorem prefix_mem {N : ℕ} {y : ℝ} :
    y ∈ prefixSet N ↔ ∃ n < N, y ∈ block n := by
  simp only [prefixSet,mem_biUnion,mem_range]

theorem present_neg (y : ℝ) : present (-y) ↔ present y := by
  simp only [present,mem_block_abs,abs_neg]

theorem present_prefix {y : ℝ} (hy : present y) {N : ℕ} (hN : 5*|y| ≤ N) :
    y ∈ prefixSet N := by
  obtain ⟨n,hn⟩ := hy
  exact prefix_mem.mpr ⟨n,Nat.cast_lt.mp ((block_index hn).trans_le hN),hn⟩

theorem sum_prefix {F : Type*} [AddCommMonoid F] (f : ℝ → F) (N : ℕ) :
    ∑ y ∈ prefixSet N, f y = ∑ n ∈ range N, ∑ y ∈ block n, f y :=
  sum_biUnion (fun _ _ _ _ h => block_disjoint h)

theorem sum_positive {F : Type*} [AddCommMonoid F] (f : ℝ → F) {n : ℕ}
    (hn : initial ≤ n) :
    ∑ y ∈ positive n, f y =
      (∑ k ∈ range (M n), f (yg n k)) + ∑ k ∈ range (J n), f (yb n k) := by
  have hd : Disjoint (straight n) (bend n) := by
    apply disjoint_left.mpr
    intro y hg hb
    have h := (straight_data (good hn) hg).2
    linarith [(bend_data hb).1,mesh_pos (L_pos n)]
  have hi : Set.InjOn (yb n) (↑(range (J n))) := by
    intro i hi j hj hij
    rcases lt_trichotomy i j with h|h|h
    · linarith [yb_gap n h (mem_range.mp hj).le,mesh_pos (L_pos (n+1))]
    · exact h
    · linarith [yb_gap n h (mem_range.mp hi).le,mesh_pos (L_pos (n+1))]
  rw [positive, ite_eq_left hn, sum_union hd, straight, bend, sum_image (yg_mono n).injective.injOn,
    sum_image hi]

theorem sum_signed {F : Type*} [AddCommMonoid F] (f : ℝ → F) (n : ℕ) :
    ∑ y ∈ block n, f y =
      (∑ y ∈ positive n, f y) + ∑ y ∈ positive n, f (-y) := by
  have hd : Disjoint (positive n) ((positive n).image fun y => -y) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy'
    linarith [positive_pos hx, positive_pos hy]
  rw [block,sum_union hd,sum_image (fun _ _ _ _ h => neg_injective h)]

theorem positive_empty {n : ℕ} (hn : n < initial) : positive n = ∅ := by
  simp [positive, hn.not_ge]

theorem block_empty {n : ℕ} (hn : n < initial) : block n = ∅ := by
  simp [block,positive_empty hn]

theorem positive_card {n : ℕ} (hn : initial ≤ n) :
    (positive n).card = M n + J n := by
  simpa using sum_positive (fun _ => (1:ℕ)) hn

theorem block_card {n : ℕ} (hn : initial ≤ n) :
    (block n).card = 2*(M n + J n) := by
  simpa [positive_card hn,two_mul] using sum_signed (fun _ => (1:ℕ)) n

end TLSJoin
