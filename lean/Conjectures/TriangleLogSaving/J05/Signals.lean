import Conjectures.TriangleLogSaving.J05.Data

/- Recovery when two balanced rows are disjoint. Private rows in the
union of the two parent groups localize the difference to two points.
A three-point separation then handles the erasure. -/
namespace JFive
open Finset
open scoped Classical
noncomputable section

def mass (n : ℕ) (w : ℕ → ℝ) := ∑ x ∈ range n, w x
def read (n i : ℕ) (w : ℕ → ℝ) := mass n w - 2 * ∑ x ∈ row n i, w x
def balanced (n : ℕ) (m : ℕ → ℝ) (i : ℕ) := read n i m = 0
def ok (n e : ℕ) (m d : ℕ → ℝ) := ∀ i < n+4, i ≠ e →
  read n i d = 0 ∨ balanced n m i
def big (n : ℕ) (m : ℕ → ℝ) (x : ℕ) := mass n m = 2 * m x

structure Signals (n e : ℕ) (m d : ℕ → ℝ) : Prop where
  nn : ∀ x < n, 0 ≤ m x
  pos : ∀ x < n, d x ≠ 0 → 0 < m x
  three : 3 ≤ ((range n).filter fun i => 0 < m i).card
  eqs : ok n e m d

def bucket (n p q : ℕ) := row n p ∪ row n q

def alone (n p q x i : ℕ) : Prop :=
  i < n+4 ∧ x ∈ row n i ∧ ∀ y ∈ row n i, y ∈ bucket n p q → y = x

def sparseTest (n : ℕ) := ∀ p < 179, ∀ q < 179,
  (∀ e : ℕ, ∃ i < n+4, i ≠ e ∧ Disjoint (row n i) (bucket n p q)) ∧
  ((∀ x ∈ bucket n p q, ∃ i, alone n p q x i) ∨
    (∃ r : ℕ, ∀ x ∈ bucket n p q, x ≠ r → ∀ e : ℕ,
      ∃ i, i ≠ e ∧ alone n p q x i))

def sepTest (n : ℕ) :=
  ∀ x < n, ∀ y < n, ∀ z < n, x ≠ y → x ≠ z → y ≠ z → ∀ e : ℕ,
    ∃ i < n+4, i ≠ e ∧
      ((i ∈ col x ∧ i ∉ col y ∧ i ∉ col z) ∨
       (i ∉ col x ∧ i ∈ col y ∧ i ∈ col z))

variable {n e i j p q x y : ℕ} {m d : ℕ → ℝ}

lemma third (s : Signals n e m d) (ne : x ≠ y) :
    ∃ z < n, z ≠ x ∧ z ≠ y ∧ 0 < m z := by
  have ns : ¬ ((range n).filter fun i => 0 < m i) ⊆ ({x,y} : Finset ℕ) := by
    intro sub
    have hl := s.three.trans (card_le_card sub)
    simp [ne] at hl
  obtain ⟨z,hz,hzne⟩ := not_subset.mp ns
  simp only [mem_filter,mem_range] at hz
  simp only [mem_insert,mem_singleton,not_or] at hzne
  exact ⟨z,hz.1,hzne.1,hzne.2,hz.2⟩

lemma mass_pos (s : Signals n e m d) : 0 < mass n m := by
  obtain ⟨z,hz,_,_,hp⟩ := third s (by decide : (0:ℕ) ≠ 1)
  exact hp.trans_le (single_le_sum (f:=m) (fun a ha => s.nn a (mem_range.mp ha)) (mem_range.mpr hz))

lemma small_mass (s : Signals n e m d) (hx : x < n) (hy : y < n) (ne : x ≠ y) :
    m x + m y < mass n m := by
  obtain ⟨z,hz,nx,ny,hp⟩ := third s ne
  have sub : insert z ({x,y} : Finset ℕ) ⊆ range n :=
    insert_subset (mem_range.mpr hz) (insert_subset (mem_range.mpr hx)
      (singleton_subset_iff.mpr (mem_range.mpr hy)))
  have le := sum_le_sum_of_subset_of_nonneg (f:=m) sub fun a ha _ => s.nn a (mem_range.mp ha)
  rw [sum_insert (by simp [nx,ny]),sum_insert (by simpa using ne : x ∉ ({y} : Finset ℕ)),
      sum_singleton] at le
  exact (lt_add_of_pos_left _ hp).trans_le le

lemma big_unique (s : Signals n e m d) (hx : x < n) (hy : y < n)
    (a : big n m x) (b : big n m y) : x = y := by
  by_contra ne
  unfold big at a b
  linarith [small_mass s hx hy ne]

lemma blocked (s : Signals n e m d)
    (bi : balanced n m i) (bj : balanced n m j) (dis : Disjoint (row n i) (row n j))
    (hx : x < n) (hp : 0 < m x) : x ∈ bucket n i j := by
  by_contra h
  have sub := insert_subset (mem_range.mpr hx)
    (show bucket n i j ⊆ range n from union_subset (small n i) (small n j))
  have le := sum_le_sum_of_subset_of_nonneg (f := m) sub
    (fun a ha _ => s.nn a (mem_range.mp ha))
  rw [sum_insert h,bucket,sum_union dis] at le
  unfold balanced read mass at bi bj
  linarith

lemma private_detect (s : Signals n e m d)
    (conf : ∀ a < n, 0 < m a → a ∈ bucket n p q) (tot : mass n d = 0)
    (dx : d x ≠ 0) (light : ¬big n m x) (a : alone n p q x i) : i = e := by
  by_contra ne
  obtain ⟨hin,hi,single⟩ := a
  have z (y : ℕ) (hy : y ∈ row n i) (ny : y ≠ x) : ¬0 < m y :=
    fun h => ny (single y hy (conf y (hit.mp hy).1 h))
  rcases s.eqs i hin ne with h|h
  · have eq : ∑ y ∈ row n i, d y = d x := by
      apply sum_eq_single_of_mem x hi
      intro y hy ny
      by_contra bad
      exact z y hy ny (s.pos _ (hit.mp hy).1 bad)
    unfold read at h
    exact dx (by linarith)
  · have eq : ∑ y ∈ row n i, m y = m x := by
      apply sum_eq_single_of_mem x hi
      intro y hy ny
      exact le_antisymm (not_lt.mp (z y hy ny)) (s.nn _ (hit.mp hy).1)
    unfold balanced read at h
    exact light (by unfold big; linarith)

lemma two_remain (s : Signals n e m d) (sep : sepTest n) (tot : mass n d = 0)
    (hx : x < n) (hy : y < n) (ne : x ≠ y) (dx : d x ≠ 0) (hbig : big n m y)
    (rest : ∀ a < n, a ≠ x → a ≠ y → d a = 0) : False := by
  obtain ⟨z,hz,nx,ny,hp⟩ := third s ne
  obtain ⟨k,hk,ke,side⟩ := sep x hx y hy z hz ne nx.symm ny.symm e
  have contradiction_side (V : Finset ℕ) (sub : V ⊆ range n)
      (xin : x ∈ V) (yno : y ∉ V) (zno : z ∉ V)
      (h : (∑ a ∈ V, d a) = 0 ∨ mass n m = 2 * ∑ a ∈ V, m a) : False := by
    rcases h with h|h
    · have eq : ∑ a ∈ V, d a = d x := by
        apply sum_eq_single_of_mem x xin
        intro a ha an
        exact rest a (mem_range.mp (sub ha)) an (fun he => yno (he ▸ ha))
      exact dx (eq.symm.trans h)
    · have ss : insert z (insert y V) ⊆ range n :=
        insert_subset (mem_range.mpr hz) (insert_subset (mem_range.mpr hy) sub)
      have le := sum_le_sum_of_subset_of_nonneg (f:=m) ss (fun a ha _ => s.nn a (mem_range.mp ha))
      rw [sum_insert (by simp [ny,zno]),sum_insert yno] at le
      unfold big at hbig
      unfold mass at hbig h
      linarith
  have r := s.eqs k hk ke
  unfold balanced read at r
  rcases side with ⟨a,b,c⟩|⟨a,b,c⟩
  · apply contradiction_side _ (small n k) (hit.mpr ⟨hx,a⟩)
      (fun h => b (hit.mp h).2) (fun h => c (hit.mp h).2)
    rcases r with r|r
    · left; linarith
    · right; linarith
  · apply contradiction_side (range n \ row n k) sdiff_subset
      (mem_sdiff.mpr ⟨mem_range.mpr hx,fun h => a (hit.mp h).2⟩)
      (fun h => (mem_sdiff.mp h).2 (hit.mpr ⟨hy,b⟩))
      (fun h => (mem_sdiff.mp h).2 (hit.mpr ⟨hz,c⟩))
    unfold mass at *
    rcases r with r|r
    · left; linarith [sum_sdiff (f:=d) (small n k)]
    · right; linarith [sum_sdiff (f:=m) (small n k)]

theorem sparse_zero (s : Signals n e m d) (test : sparseTest n) (sep : sepTest n)
    (inside : ∀ i < n+4, row n i ⊆ row n (par i))
    (hi : i < n+4) (hj : j < n+4)
    (bi : balanced n m i) (bj : balanced n m j) (dis : Disjoint (row n i) (row n j)) :
    ∀ x < n, d x = 0 := by
  let p := par i
  let q := par j
  have conf (x : ℕ) (hx : x < n) (hp : 0 < m x) : x ∈ bucket n p q :=
    union_subset_union (inside _ hi) (inside _ hj) (blocked s bi bj dis hx hp)
  obtain ⟨blank,privateH⟩ := test p (par_lt _) q (par_lt _)
  obtain ⟨k,hk,ne,db⟩ := blank e
  have z (a : ℕ) (ha : a ∈ row n k) : m a = 0 := by
    have hn := (hit.mp ha).1
    exact le_antisymm (not_lt.mp fun pos => disjoint_left.mp db ha (conf a hn pos)) (s.nn a hn)
  have tot : mass n d = 0 := by
    rcases s.eqs k hk ne with h|h
    · have ed : ∑ a ∈ row n k, d a = 0 := by
        refine sum_eq_zero ?_
        intro a ha
        by_contra da
        exact (s.pos _ (hit.mp ha).1 da).ne' (z a ha)
      unfold read at h
      linarith
    · unfold balanced read at h
      linarith [sum_eq_zero z,mass_pos s]
  have uniq (x y : ℕ) (hx : x < n) (hy : y < n) (dx : d x ≠ 0) (dy : d y ≠ 0)
      (lx : ¬big n m x) (ly : ¬big n m y) : x = y := by
    have bx := conf x hx (s.pos _ hx dx)
    have by' := conf y hy (s.pos _ hy dy)
    rcases privateH with h|⟨r,h⟩
    · obtain ⟨u,hu⟩ := h x bx
      obtain ⟨v,hv⟩ := h y by'
      have ue := private_detect s conf tot dx lx hu
      have ve := private_detect s conf tot dy ly hv
      exact hv.2.2 x ((ue.trans ve.symm) ▸ hu.2.1) bx
    · have identify (z) (hz : z ∈ bucket n p q) (dz : d z ≠ 0) (lz : ¬big n m z) : z = r := by
        by_contra nz
        obtain ⟨u,nu,hu⟩ := h z hz nz e
        exact nu (private_detect s conf tot dz lz hu)
      exact (identify x bx dx lx).trans (identify y by' dy ly).symm
  intro x hx
  by_contra dx
  obtain ⟨y,hy,nxy,dy⟩ : ∃ y < n, x ≠ y ∧ d y ≠ 0 := by
    by_contra! bad
    have e1 : ∑ a ∈ range n, d a = d x :=
      sum_eq_single_of_mem x (mem_range.mpr hx) fun a ha na => bad a (mem_range.mp ha) na.symm
    exact dx (e1.symm.trans tot)
  have aux (u v) (hu : u < n) (hv : v < n) (ne : u ≠ v) (du : d u ≠ 0)
      (heavy : big n m v) : False := by
    apply two_remain s sep tot hu hv ne du heavy
    intro a ha nu nv
    by_contra da
    exact nu (uniq a u ha hu da du (fun h => nv (big_unique s ha hv h heavy))
      (fun h => ne (big_unique s hu hv h heavy)))
  exact nxy (uniq x y hx hy dx dy (aux y x hy hx nxy.symm dy) (aux x y hx hy nxy dx))

end
end JFive
