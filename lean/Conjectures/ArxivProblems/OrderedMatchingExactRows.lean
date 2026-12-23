import Mathlib
import Conjectures.ArxivProblems.OrderedMatchingExactRows.Foundations

/- Original proof for the non-nested Ramsey problem.
   Problem source: J. Barát, arXiv:2511.02892v1, Problem 1.1, following
   Barát, Gyárfás and Tóth, arXiv:2210.10135, Conjecture 2.5.
   Background and comparison: Flowers, PALOMAR-2026-12-18-000001 v1
   (sharp small rows and lifting). No community proof is imported.
   The proof minimizes a rank obstruction under a hereditary cap. After
   the end clique reductions we control the two moving cuts, then use
   compatible unused endpoints to exclude the last overlap patterns.
   The lower example is the classical clique and cover colouring. -/

namespace CarlNonNestedRows

open Finset

noncomputable section

variable {A B C D U X Y Z P Q E F H I J K L R : V} {c : Color} {b : Bool} {M N : Pairs}
  {x y z v w a p q : ℤ} {i j k l m n d t u s r : ℕ}

theorem b_one {x y : ℤ} : Before ({x} : V) {y} ↔ x < y := by simp [Before]

theorem b_start : Before ({x} : V) A ↔ ∀ a ∈ A, x < a := by simp [Before]

theorem b_last : Before A ({x} : V) ↔ ∀ a ∈ A, a < x := by simp [Before]

theorem with_head (hx : x ∈ A) (hy : y ∈ B) (lt : x < y) (e : c x y = b) :
    1 ≤ rect c b A B := by
  have one := pack_one (mem_union_left B hx) (mem_union_right A hy) lt e
  simpa using one.le_rect (show opn {(x,y)} ⊆ A by simpa [opn] using hx)
    (show cls {(x,y)} ⊆ B by simpa [cls] using hy)

theorem start_gain (ab : Before {x} A) (cd : Before {y} B) (lt : x < y)
    (d : y ∉ A) (f : c x y = b) :
    rect c b A B + 1 ≤ rect c b (insert x A) (insert y B) := by
  have t := rect_join c b ab cd (disjoint_singleton_left.mpr d)
  have eq₁ : ({x} : V) ∪ A = insert x A := by ext z;simp
  have eq₂ : ({y} : V) ∪ B = insert y B := by ext z;simp
  rw [eq₁,eq₂] at t
  have := with_head (mem_singleton_self x) (mem_singleton_self y) lt f
  omega

def cutCost (g : Bool → ℕ) (b i : Bool) := g i - if i = b then 1 else 0

theorem split_cost {g : Bool → ℕ} (h : 1 ≤ g b) :
    cutCost g b true + cutCost g b false + 1 = g true + g false := by
  cases b <;> simp [cutCost] at * <;> omega

theorem rect_charge {g : Bool → ℕ} (ab : Before {x} A) (cd : Before {y} B) (lt : x < y)
    (d : y ∉ A) (cap : ∀ i, rect c i (insert x A) (insert y B) ≤ g i) (i : Bool) :
    rect c i A B ≤ cutCost g (c x y) i := by
  unfold cutCost
  split
  · rename_i e
    have := start_gain ab cd lt d e.symm
    specialize cap i
    omega
  · simpa using (rect_mono c i (subset_insert x A) (subset_insert y B)).trans (cap i)

theorem same_charge {g : Bool → ℕ} {b₁ b₂ : Bool}
    (eq : g true + g false ≤ (Finset.card A) + 1) (ab : Before A B) (sz : (Finset.card A) = (Finset.card B))
    (r₁ : 1 ≤ g b₁) (r₂ : 1 ≤ g b₂)
    (h₁ : rect c b₁ A B ≤ cutCost g b₁ b₁)
    (h₂ : rect c b₂ A B ≤ cutCost g b₂ b₂) : b₁ = b₂ := by
  have lo := both_low c ab sz
  rw [both_at c _ _ true] at lo
  cases b₁ <;> cases b₂ <;> simp [cutCost] at * <;> omega

theorem start_budget {g : Bool → ℕ} (lt : x < y)
    (h : ∀ i, rect c i (insert x A) (insert y B) ≤ g i) : 1 ≤ g (c x y) :=
  (with_head (mem_insert_self x A) (mem_insert_self y B) lt rfl).trans (h _)

theorem ins_pre : Before (insert x A) B ↔ Before {x} B ∧ Before A B := by
  rw [← before_union_left,singleton_union]

theorem ins_post : Before A (insert x B) ↔ Before A {x} ∧ Before A B := by
  rw [← before_union_right,singleton_union]

theorem hinge_charge {g : Bool → ℕ} (e : (Finset.card A) = n) (eq : (Finset.card B) = n+1)
    (ax : Before {x} A) (av : Before (insert x A) {v})
    (aq : Before (insert x A) {q}) (qb : Before {q} B) (vb : Before {v} B)
    (bud : g true + g false ≤ n+1)
    (l : ∀ i, rect c i (insert x A) (insert q B) ≤ g i)
    (r : ∀ i, rect c i (insert v (insert x A)) B ≤ g i) :
    g (c x q) = n+1 := by
  induction n generalizing A B g x q with
  | zero =>
    have := start_budget (c := c) (b_one.mp (ins_pre.mp aq).1) l
    cases h : c x q <;> rw [h] at this <;> omega
  | succ n ih =>
    obtain ⟨y,Y,rfl,yn,yY⟩ := take_first (A := B) (card_pos.mp (by omega))
    rw [card_insert_of_notMem yn] at eq
    have xq := b_one.mp (ins_pre.mp aq).1
    have xy := lt_trans xq (b_one.mp (ins_post.mp qb).1)
    have aY := (ins_post.mp ((ins_pre.mp aq).2.trans qb (singleton_nonempty _))).2
    have qn := disjoint_singleton_right.mp (ins_pre.mp aq).2.disjoint
    have an := disjoint_singleton_right.mp
      (ins_post.mp ((ins_pre.mp aq).2.trans qb (singleton_nonempty _))).1.disjoint
    have first := start_budget xq l
    have core (i : Bool) : rect c i (insert x A) (insert y Y) ≤ g i :=
      (rect_mono c i Subset.rfl (subset_insert _ _)).trans (l i)
    have u := rect_charge ax qb xq qn l
    have same : c x q = c x y :=
      same_charge (A := A) (c := c) (by omega) aY (by omega) first (start_budget xy core)
        ((rect_mono c _ Subset.rfl (subset_insert _ _)).trans (u _))
        (rect_charge ax yY xy an core _)
    obtain ⟨z,Z,rfl,zn,zZ⟩ := take_first (A := A) (card_pos.mp (by omega))
    rw [card_insert_of_notMem zn] at e
    have vv := (ins_pre.mp av).2
    have br := (ins_pre.mp vv).2
    have vy := (ins_post.mp vb).1
    have zv := (ins_pre.mp vv).1
    have zy := b_one.mp (zv.trans vy (singleton_nonempty v))
    have lz : Before {z} (insert v Z) := ins_post.mpr ⟨zv,zZ⟩
    have rr (i : Bool) : rect c i (insert x (insert v (insert z Z))) (insert y Y) ≤ g i := by
      rw [insert_comm x v]; exact r _
    have tail (i : Bool) : rect c i (insert z (insert v Z)) (insert y Y) ≤ g i := by
      rw [insert_comm z v]
      exact (rect_mono c i (insert_subset_insert v (subset_insert x _)) Subset.rfl).trans (r _)
    have vZ := disjoint_singleton_right.mp br.disjoint
    have sz := card_insert_of_notMem vZ
    have post : Before (insert v Z) (insert y Y) :=
      ins_pre.mpr ⟨vb,br.trans vb (singleton_nonempty _)⟩
    have noty := disjoint_singleton_right.mp (ins_post.mp post).1.disjoint
    have hx : Before {x} (insert v (insert z Z)) := ins_post.mpr ⟨(ins_pre.mp av).1,ax⟩
    have hw : Before (insert v (insert z Z)) {y} :=
      ins_pre.mpr ⟨vy,vv.trans vy (singleton_nonempty _)⟩
    have rwc := rect_charge hx yY xy (disjoint_singleton_right.mp hw.disjoint) rr
    have step : c x y = c z y :=
      same_charge (A := insert v Z) (c := c) (by omega) (ins_post.mp post).2 (by omega)
        (start_budget xy core) (start_budget zy tail)
        ((rect_mono c _ (insert_subset_insert v (subset_insert z Z)) Subset.rfl).trans (rwc _))
        (rect_charge lz yY zy noty tail _)
    have cost := split_cost first
    have induction_bound := ih (g := cutCost g (c x q)) (q := y) (by omega) (by omega) zZ vv
      (vv.trans vy (singleton_nonempty _)) yY (ins_post.mp vb).2 (by omega) u
      (by intro i; rw [← same] at rwc; exact rwc i)
    rw [← step,← same] at induction_bound
    simp [cutCost] at induction_bound
    omega

theorem hinge_zero (c : Color) (b : Bool) (av : Before A {v}) (vb : Before {v} B)
    (eq : (Finset.card A) = (Finset.card B)) (ne : 0 < (Finset.card A))
    (h : rect c b (insert v A) (insert v B) + rect c (!b) (insert v A) (insert v B) ≤ (Finset.card A)) :
    rect c b (insert v A) (insert v B) = 0 ∨ rect c (!b) (insert v A) (insert v B) = 0 := by
  obtain ⟨x,X,rfl,xn,l⟩ := take_first (card_pos.mp ne)
  rw [card_insert_of_notMem xn] at eq h
  let g := fun i => rect c i (insert v (insert x X)) (insert v B)
  have bound : g true + g false ≤ (Finset.card X) + 1 := by
    cases b <;> simp [g,add_comm] at * <;> omega
  have top := hinge_charge (c := c) (g := g) rfl eq.symm l av av vb vb bound
    (fun i => rect_mono c i (subset_insert v _) Subset.rfl)
    (fun i => rect_mono c i Subset.rfl (subset_insert v _))
  unfold g at top
  cases b <;> cases e : (c x v) <;> rw [e] at top <;> simp at * <;> omega

theorem rect_to_rank (c : Color) (b : Bool) (ax : A ⊆ X) (bx : B ⊆ X) :
    rect c b A B ≤ rank c b X := rect_mono c b ax bx

theorem mono_board (h : Before A B) (same : ∀ i ∈ A, ∀ j ∈ B, c i j = b)
    (a : k ≤ (Finset.card A)) (d : k ≤ (Finset.card B)) : ∃ M ∈ boards c b A B, (Finset.card M) = k := by
  obtain ⟨X,xa,xe⟩ := exists_subset_card_eq a
  obtain ⟨Y,yb,ye⟩ := exists_subset_card_eq d
  obtain ⟨M,f,op,cl⟩ := pair_up (h.sub xa yb) (xe.trans ye.symm)
  have m : Pack c b (ends M) M :=
    ⟨f,Subset.rfl,fun e he => same _ (xa (op ▸ mem_opn he)) _ (yb (cl ▸ mem_cls he))⟩
  have sz := f.card_opn
  rw [op,xe] at sz
  have mo : opn M ⊆ A := op ▸ xa
  have mc : cls M ⊆ B := cl ▸ yb
  exact ⟨M,board_iff.mpr ⟨m.enlarge (union_subset_union mo mc),mo,mc⟩,sz.symm⟩

theorem uniform_rect (h : Before A B) (same : ∀ i ∈ A, ∀ j ∈ B, c i j = b)
    (a : k ≤ (Finset.card A)) (d : k ≤ (Finset.card B)) : k ≤ rect c b A B := by
  obtain ⟨M,g,len⟩ := mono_board h same a d
  obtain ⟨f,op,cl⟩ := board_iff.mp g
  exact len.symm.le.trans (f.le_rect op cl)

theorem rect_zero {x y : ℤ} (h : rect c b A B = 0)
    (hx : x ∈ A) (hy : y ∈ B) (lt : x < y) : c x y = !b := by
  apply opp_of_ne
  intro e
  have := with_head hx hy lt e
  omega

theorem cat_cap (c : Color) (b : Bool) (ac : Before A C) (bd : Before B D)
    (bc : Disjoint B C) (ao : A ⊆ X) (co : C ⊆ X) (bo : B ⊆ X) (do' : D ⊆ X) :
    rect c b A B + rect c b C D ≤ rank c b X :=
  (rect_join c b ac bd bc).trans (rect_to_rank _ _ (union_subset ao co) (union_subset bo do'))

theorem filled_board (h : Clique c b A) (ax : Before A X) (x : i ≤ (Finset.card X))
    (sz : i + rect c (!b) A X ≤ (Finset.card A)) : i ≤ rect c b A (A ∪ X) := by
  obtain ⟨F,fx,eq⟩ := exists_subset_card_eq x
  have le := rect_mono c (!b) (show A ⊆ A from Subset.rfl) fx
  obtain ⟨M,m,mo,szm⟩ := h.fill (ax.sub Subset.rfl fx) (by omega)
  have := m.le_rect mo (((ends_right _).trans m.vertices).trans (union_subset_union Subset.rfl fx))
  omega

theorem fill_before (h : Clique c b A) (ax : Before A X)
    (ap : Before A P) (aq : Before A Q) (xq : Before X Q)
    (asz : i + rect c (!b) A X ≤ (Finset.card A)) (free : i + (Finset.card M) ≤ (Finset.card X))
    (m : M ∈ boards c b P Q) :
    i + (Finset.card M) ≤ rect c b (A ∪ P) (A ∪ X ∪ Q) := by
  obtain ⟨g,mo,mc⟩ := board_iff.mp m
  let F := X \ opn M
  have lo : i ≤ (Finset.card F) := by
    have v := le_card_sdiff (opn M) X
    rw [g.card_opn] at v
    unfold F
    omega
  have fx : F ⊆ X := sdiff_subset
  have le := rect_mono c (!b) (show A ⊆ A from Subset.rfl) fx
  have first := filled_board h (ax.sub Subset.rfl fx) lo (by omega)
  have next := g.le_rect (show opn M ⊆ opn M from Subset.rfl) mc
  exact (Nat.add_le_add first next).trans
    ((rect_join _ _ (ap.sub Subset.rfl mo) (before_union_left.mpr ⟨aq,xq.sub fx Subset.rfl⟩)
      (disjoint_union_left.mpr ⟨ap.disjoint.mono_right mo,sdiff_disjoint⟩)).trans
      (rect_mono c b (union_subset_union Subset.rfl mo)
        (union_subset_union (union_subset_union Subset.rfl fx) Subset.rfl)))

theorem end_clique (h : Clique c b (P ∪ Q)) (pq : Before P Q)
    (lp : (Finset.card P) = t+1) (lq : (Finset.card Q) = t)
    (m : Pack c b A M) (atw : w ∉ ends M) (ow : Before (opn M) {w})
    (wp : Before {w} P) (ap : Before A P) (aq : Before A Q)
    (aw : w ∈ U) (a : A ⊆ U) (p : P ⊆ U) (q : Q ⊆ U)
    (z : x ∈ P) (edge : c w x = b) : (Finset.card M) + 1 + t ≤ rank c b U := by
  have ht := uniform_rect (c := c) (b := b) (A := P.erase x) (B := Q)
    (pq.sub (erase_subset _ _) Subset.rfl)
    (fun i hi j hj => h _ (mem_union_left _ (mem_of_mem_erase hi)) _ (mem_union_right _ hj)
      (pq _ (mem_of_mem_erase hi) _ hj))
    (show t ≤ (Finset.card (P.erase x)) by rw [card_erase_of_mem z];omega) lq.ge
  have wx := with_head (mem_singleton_self w) (mem_singleton_self x) (b_start.mp wp _ z) edge
  have xm : Before A {x} := ap.sub Subset.rfl (singleton_subset_iff.mpr z)
  have d : Disjoint (cls M) {w} :=
    disjoint_singleton_right.mpr fun hw => atw (ends_right _ hw)
  have hd : Disjoint (cls M) (P.erase x) :=
    ap.disjoint.mono ((ends_right _).trans m.vertices) (erase_subset _ _)
  have first := m.le_rect (show opn M ⊆ opn M from Subset.rfl) (show cls M ⊆ cls M from Subset.rfl)
  have last := rect_three c b ow (ap.sub ((ends_left _).trans m.vertices) (erase_subset x P))
    (wp.sub Subset.rfl (erase_subset x P)) (xm.sub ((ends_right _).trans m.vertices) Subset.rfl)
    (aq.sub ((ends_right _).trans m.vertices) Subset.rfl)
    (pq.sub (singleton_subset_iff.mpr z) Subset.rfl) d hd (disjoint_singleton_left.mpr (notMem_erase _ _))
    (((ends_left _).trans m.vertices).trans a) (singleton_subset_iff.mpr aw) ((erase_subset _ _).trans p)
    (((ends_right _).trans m.vertices).trans a) (singleton_subset_iff.mpr (p z)) q
  exact (Nat.add_le_add (Nat.add_le_add first wx) ht).trans last

structure Hinge (c : Color) (b : Bool) (A X : V) (v : ℤ) (Y B : V) (k s t d : ℕ) : Prop
    extends Blocks c b A (X ∪ {v} ∪ Y) B k where
  xv : Before X {v}
  vy : Before {v} Y
  xx : (Finset.card X) = s+d
  yy : (Finset.card Y) = t+d
  sum : k = s+t+d
  l : rect c (!b) A X = s
  r : rect c b Y B = t
  tot : (Finset.card A) + (Finset.card B) + d + 2 = 2*k
  pos : 1 ≤ d

theorem rev_insert (v : ℤ) (A : V) : revV (insert v A) = insert (-v) (revV A) := by
  ext x; simp [neg_eq_iff_eq_neg]

theorem Hinge.rev (h : Hinge c b A X v Y B k s t d) :
    Hinge (mirror c) (!b) (revV B) (revV Y) (-v) (revV X) (revV A) k t s d := by
  refine ⟨?_,by simpa using h.vy.rev,by simpa using h.xv.rev,by simpa using h.yy,
    by simpa using h.xx,by have := h.sum;omega,by simpa using h.r,by simpa using h.l,
    by rw [revV_card,revV_card];have := h.tot;omega,h.pos⟩
  have eq : revV (X ∪ {v} ∪ Y) = revV Y ∪ {-v} ∪ revV X := by
    rw [revV_union,revV_union,revV_singleton]
    ac_rfl
  exact eq ▸ h.toBlocks.rev

theorem Hinge.low (h : Hinge c b A X v Y B k s t d) :
    Before (insert v X) Y ∧ Before X (insert v Y) := by
  have xy := h.xv.trans h.vy (singleton_nonempty _)
  exact ⟨ins_pre.mpr ⟨h.vy,xy⟩,ins_post.mpr ⟨h.xv,xy⟩⟩

theorem Blocks.rank_bridge (h : Blocks c b A U B k)
    (x : X ⊆ U) (p' : P ⊆ U) (q' : Q ⊆ U) (r' : R ⊆ U)
    (xq : Before X Q) (xr : Before X R) (pr : Before P R)
    (d : Disjoint Q R) (sz : (Finset.card X) + t = k) (suf : t ≤ rect c b R B) :
    (Finset.card A) + rect c b P Q + t < k + rect c (!b) A X := by
  let W := A ∪ (U ∪ B)
  have a : A ⊆ W := subset_union_left
  have m : U ⊆ W := Subset.trans subset_union_left subset_union_right
  have b' : B ⊆ W := Subset.trans subset_union_right subset_union_right
  have ar := h.au.sub Subset.rfl r'
  have gain := cat_cap c b (before_union_left.mpr ⟨ar,pr⟩)
    (before_union_left.mpr ⟨before_union_left.mpr ⟨h.ab,h.ub.sub x Subset.rfl⟩,
      h.ub.sub q' Subset.rfl⟩)
    (disjoint_union_left.mpr ⟨(before_union_left.mpr ⟨ar,xr⟩).disjoint,d⟩)
    (union_subset a (p'.trans m)) (r'.trans m)
    (union_subset (union_subset a (x.trans m)) (q'.trans m)) b'
  have sm : rank c b W < k := h.small b
  have le := rect_mono c b (show P ⊆ A ∪ P from subset_union_right)
    (show Q ⊆ A ∪ X ∪ Q from subset_union_right)
  obtain ⟨M,g,mo,mc,em⟩ := rect_max c b P Q
  by_contra! bad
  have u := fill_before (i := (Finset.card X) - (Finset.card M)) h.left (h.au.sub Subset.rfl x)
    (h.au.sub Subset.rfl p') (h.au.sub Subset.rfl q') xq (by omega) (by omega)
    (board_iff.mpr ⟨g,mo,mc⟩)
  omega

theorem Hinge.constrain (h : Hinge c b A X v Y B k s t d)
    (m : M ∈ boards c b Y B) (len : (Finset.card M) = t) :
    (Finset.card A) + rect c b (insert v X) (insert v (Y \ opn M)) + t < k+s := by
  let U := X ∪ {v} ∪ Y
  have x : X ⊆ U := Subset.trans subset_union_left subset_union_left
  have y : Y ⊆ U := subset_union_right
  have p : v ∈ U := mem_union_left _ (mem_union_right _ (mem_singleton_self _))
  obtain ⟨g,mo,mc⟩ := board_iff.mp m
  have q : insert v (Y \ opn M) ⊆ insert v Y := insert_subset_insert v sdiff_subset
  have r := h.low.1.sub Subset.rfl mo
  have di : Disjoint (insert v (Y \ opn M)) (opn M) :=
    disjoint_insert_left.mpr ⟨(disjoint_singleton_left.mp h.vy.disjoint).imp (fun hv => mo hv),sdiff_disjoint⟩
  rw [← h.l]
  exact h.rank_bridge x (insert_subset p x) (q.trans (insert_subset p y)) (mo.trans y)
    (h.low.2.sub Subset.rfl q) (r.sub (subset_insert _ _) Subset.rfl) r di
    (by have := h.xx; have := h.sum; omega)
    (len.symm.le.trans (g.le_rect Subset.rfl mc))

theorem spare_columns (h : Clique c b B) (ab : Before A Y)
    (af : Before A F) (ay : Before A B) (fb : Before F B) (yb : Before Y B)
    (a : A ⊆ U) (f : F ⊆ U) (y : Y ⊆ U) (b' : B ⊆ U)
    (sz : (Finset.card B)+1 = 2*t) (m : Pack c b A M)
    (ea : E ⊆ A) (ed : Disjoint E (ends M)) (me : Before (opn M) E)
    (same : ∀ i ∈ E, ∀ j ∈ F, c i j = b)
    (ec : d ≤ (Finset.card E)) (fc : d < (Finset.card F))
    (cap : rank c b U < (Finset.card M)+d+t) :
    ∃ P ⊆ B, (Finset.card P) = t ∧ ∀ w ∈ Y, ∀ z ∈ P, c w z = !b := by
  obtain ⟨P,Q,eq,pq,pe,qe⟩ := split_card (A := B) (l := t) (r := t-1) (by omega)
  have pb : P ⊆ B := eq ▸ subset_union_left
  have qb : Q ⊆ B := eq ▸ subset_union_right
  refine ⟨P,pb,pe,?_⟩
  intro w wy z zp
  apply opp_of_ne
  intro edge
  have lw : d ≤ (Finset.card (F.erase w)) := by
    by_cases hw : w ∈ F
    · rw [card_erase_of_mem hw];omega
    · rw [erase_eq_of_notMem hw];omega
  obtain ⟨N,n,en⟩ := mono_board (d := lw) (af.sub ea (erase_subset _ _))
    (fun i hi j hj => same _ hi _ (mem_of_mem_erase hj)) ec
  obtain ⟨g,no,nc⟩ := board_iff.mp n
  have ee : ends N ⊆ A ∪ F := union_subset_union (no.trans ea) (nc.trans (erase_subset _ _))
  have dd : Disjoint (ends M) (ends N) :=
    disjoint_union_right.mpr ⟨ed.symm.mono_right no,
      af.disjoint.mono m.vertices (nc.trans (erase_subset _ _))⟩
  obtain ⟨mn,len⟩ := m.stack_eq g (me.sub Subset.rfl no)
    (af.sub ((ends_right _).trans m.vertices) (nc.trans (erase_subset _ _))) dd
    (show A ⊆ A ∪ F from subset_union_left) (union_subset_union ea (erase_subset _ _))
  have ow : Before A {w} := ab.sub Subset.rfl (singleton_subset_iff.mpr wy)
  have ww : w ∉ ends (M ∪ N) := by
    rw [ends_union]
    intro z
    rcases mem_union.mp z with h'|h'
    · exact disjoint_singleton_right.mp ow.disjoint (m.vertices h')
    rcases mem_union.mp h' with g'|g'
    · exact disjoint_singleton_right.mp ow.disjoint (ea (no g'))
    · exact (mem_erase.mp (nc g')).1 rfl
  have fo : opn (M ∪ N) ⊆ A := by rw [opn_union];exact union_subset ((ends_left _).trans m.vertices) (no.trans ea)
  have both := before_union_left.mpr (And.intro ay fb)
  have last := end_clique (t := t-1) (c := c) (b := b) (eq ▸ h) pq (by omega) qe
    mn ww (ow.sub fo Subset.rfl) (yb.sub (singleton_subset_iff.mpr wy) pb)
    (both.sub Subset.rfl pb) (both.sub Subset.rfl qb) (y wy) (union_subset a f)
    (pb.trans b') (qb.trans b') zp edge
  omega

theorem sub_holes (m : M ∈ boards c b A B) (am : (Finset.card A) = (Finset.card M)+d) :
    (Finset.card (A \ opn M)) = d := by
  obtain ⟨g,u,_⟩ := board_iff.mp m
  rw [card_sdiff_of_subset u,g.card_opn,am];omega

theorem sub_holes' (m : M ∈ boards c b A B) (am : (Finset.card B) = (Finset.card M)+d) :
    (Finset.card (B \ cls M)) = d := by
  obtain ⟨g,_,u⟩ := board_iff.mp m
  rw [card_sdiff_of_subset u,g.card_cls,am];omega

theorem Hinge.strict (h : Hinge c b A X v Y B k s t d) :
    (Finset.card A) + t + 1 < k+s := by
  obtain ⟨M,g,mo,mc,em⟩ := rect_max c b Y B
  have bm := board_iff.mpr (And.intro g (And.intro mo mc))
  rw [h.r] at em
  have bb := h.constrain bm em
  by_contra! wrong
  have sz := h.tot
  have k0 := h.sum
  have bl := h.yy
  have dp := h.pos
  have zero : ∀ N ∈ boards c b Y B, (Finset.card N) = t →
      rect c b (insert v X) (insert v (Y \ opn N)) = 0 := by
    intro N bn en
    have := h.constrain bn en
    omega
  have term : (Finset.card B) + 1 = 2*t := by omega
  obtain ⟨S,gs,so,sc,es⟩ := rect_max c (!b) A X
  rw [h.l] at es
  have bs := board_iff.mpr (And.intro gs (And.intro so sc))
  let E := X \ cls S
  let F := insert v (Y \ opn M)
  let U := X ∪ {v} ∪ Y
  let W := A ∪ (U ∪ B)
  have ub : insert v Y ⊆ U := insert_subset (mem_union_left _ (mem_union_right _ (mem_singleton_self v))) subset_union_right
  have xu : X ⊆ U := Subset.trans subset_union_left subset_union_left
  have ivx : insert v X ⊆ U := insert_subset (ub (mem_insert_self _ _)) xu
  have uy : Y ⊆ U := subset_union_right
  have fu : F ⊆ U := (insert_subset_insert _ sdiff_subset).trans ub
  have a : A ⊆ W := subset_union_left
  have m : U ⊆ W := Subset.trans subset_union_left subset_union_right
  have bw : B ⊆ W := Subset.trans subset_union_right subset_union_right
  have ex : E ⊆ X := sdiff_subset
  have count : (Finset.card E) = d := sub_holes' bs (by rw [es,h.xx])
  have vn := disjoint_singleton_left.mp h.vy.disjoint
  have fc : (Finset.card F) = d+1 := by
    rw [show F = insert v (Y \ opn M) from rfl,
      card_insert_of_notMem (fun h' => vn (mem_sdiff.mp h').1),sub_holes (d := d) bm (by omega)]
  have ax := h.au.sub Subset.rfl xu
  have ed : Disjoint E (ends S) :=
    disjoint_union_right.mpr ⟨ax.disjoint.symm.mono ex so,sdiff_disjoint⟩
  have along : Before (A ∪ X) (insert v Y) :=
    before_union_left.mpr ⟨h.au.sub Subset.rfl ub,h.low.2⟩
  have first := h.small (!b)
  change rank c (!b) W < k at first
  obtain ⟨P,pb,pt,paint⟩ := spare_columns (Y := Y) (F := F) h.right
    (along.sub Subset.rfl (subset_insert _ _))
    (along.sub Subset.rfl (insert_subset_insert _ sdiff_subset))
    (before_union_left.mpr ⟨h.ab,h.ub.sub xu Subset.rfl⟩)
    (h.ub.sub fu Subset.rfl) (h.ub.sub uy Subset.rfl)
    (union_subset a (xu.trans m)) (fu.trans m) (uy.trans m) bw term gs
    (ex.trans subset_union_right) ed (ax.sub so ex)
    (fun i hi j hj => rect_zero (zero M bm em) ((ex.trans (subset_insert v _)) hi) hj
      (h.low.2 _ (ex hi) _ (insert_subset_insert _ sdiff_subset hj)))
    count.ge (by omega) (by omega)
  simp only [Bool.not_not] at paint
  have same : ∀ i ∈ insert v X, ∀ j ∈ Y, c i j = !b := by
    intro i hi j hj
    obtain ⟨N,gN,len⟩ := mono_board
      (h.ub.sub ((erase_subset j Y).trans uy) pb)
      (fun l hl u hu => paint l (mem_of_mem_erase hl) u hu)
      (show t ≤ (Finset.card (Y.erase j)) by rw [card_erase_of_mem hj];omega) pt.ge
    obtain ⟨n',no,nc⟩ := board_iff.mp gN
    have bn := board_iff.mpr (And.intro (n'.enlarge (union_subset_union (erase_subset j Y) pb))
      (And.intro (no.trans (erase_subset j Y)) (nc.trans pb)))
    exact rect_zero (zero N bn len) hi
      (mem_insert_of_mem (mem_sdiff.mpr ⟨hj,fun h' => (mem_erase.mp (no h')).1 rfl⟩))
      (h.low.1 _ hi _ hj)
  have ve : insert v E ⊆ insert v X := insert_subset_insert v ex
  have eq : (Finset.card (insert v E)) = d+1 := by
    rw [card_insert_of_notMem (fun he => disjoint_singleton_right.mp h.xv.disjoint (ex he)),count]
  have more := uniform_rect (h.low.1.sub ve Subset.rfl)
    (fun i hi => same i (ve hi)) eq.ge (by omega)
  have dis : Disjoint (cls S) (insert v E) :=
    (disjoint_insert_left.mpr ⟨fun he => disjoint_singleton_right.mp h.xv.disjoint (sc he),
      sdiff_disjoint⟩).symm
  have total := cat_cap c (!b) (h.au.sub so (ve.trans ivx)) (h.low.1.sub (sc.trans (subset_insert _ _)) Subset.rfl)
    dis (so.trans (show A ⊆ A ∪ U from subset_union_left))
    ((ve.trans ivx).trans subset_union_right) ((sc.trans xu).trans subset_union_right)
    (uy.trans subset_union_right)
  have last := gs.le_rect (show opn S ⊆ opn S from Subset.rfl) (show cls S ⊆ cls S from Subset.rfl)
  have tail := h.right.lower (k := t-1) (by omega)
  have cat := rank_cat c (!b) (before_union_left.mpr ⟨h.ab,h.ub⟩)
  rw [union_assoc A U B] at cat
  change rank c (!b) (A ∪ U) + rank c (!b) B ≤ rank c (!b) W at cat
  omega

theorem Hinge.impossible (h : Hinge c b A X v Y B k s t d) : False := by
  obtain ⟨M,g,mo,mc,em⟩ := rect_max c b Y B
  obtain ⟨N,f,no,nc,en⟩ := rect_max c (!b) A X
  rw [h.r] at em
  rw [h.l] at en
  have bm := board_iff.mpr (And.intro g (And.intro mo mc))
  have bn := board_iff.mpr (And.intro f (And.intro no nc))
  have r := h.constrain bm em
  have l := h.rev.constrain (board_rev bn) ((revM_card N).trans en)
  rw [opn_rev,← rev_sdiff,← rev_insert,← rev_insert,rect_rev,revV_card] at l
  let E := X \ cls N
  let F := Y \ opn M
  have ex : E ⊆ X := sdiff_subset
  have fy : F ⊆ Y := sdiff_subset
  have ca : (Finset.card E) = d := sub_holes' bn (by rw [en,h.xx])
  have cb : (Finset.card F) = d := sub_holes bm (by rw [em,h.yy])
  have u := rect_mono c b (insert_subset_insert v ex) (show insert v F ⊆ insert v F from Subset.rfl)
  have z := rect_mono c (!b) (show insert v E ⊆ insert v E from Subset.rfl) (insert_subset_insert v fy)
  change (Finset.card A) + rect c b (insert v X) (insert v F) + t < k+s at r
  change (Finset.card B) + rect c (!b) (insert v E) (insert v Y) + s < k+t at l
  have ksum := h.tot
  have lb := h.strict
  have rb := h.rev.strict
  rw [revV_card] at rb
  have av := h.xv.sub ex Subset.rfl
  have vf := h.vy.sub Subset.rfl fy
  have lo := both_low c (av.trans vf (singleton_nonempty _)) (ca.trans cb.symm)
  rw [both_at c _ _ b] at lo
  have al := rect_mono c b (subset_insert v E) (subset_insert v F)
  have ar := rect_mono c (!b) (subset_insert v E) (subset_insert v F)
  rcases hinge_zero c b av vf (ca.trans cb.symm) (by have := h.pos;omega)
    (by omega) with h₁|h₁ <;> omega

theorem gap_prev (g : Gap (losses c b A U) d (j+1)) (lj : j+1 ≤ (Finset.card U)) :
    losses c b A U j + 1 = d := by
  have lo := g.2 j (by omega)
  have le := rect_mono c b (show A ⊆ A from Subset.rfl) (pre_mono U (show j ≤ j+1 by omega))
  have t := losses_add c b A U (j+1)
  have s := losses_add c b A U j
  rw [pre_len lj,g.1] at t
  rw [pre_len (by omega : j ≤ (Finset.card U))] at s
  omega

theorem Scheme.inside (h : Scheme n u c b A U B k) (z : (Finset.card U) = k+d)
    (len : (Finset.card A) + (Finset.card B) + d + 1 = 2*k) :
    ∃ X Y : V, U = X ∪ Y ∧ Before X Y ∧
      (Finset.card X) < rect c (!b) A X + d ∧ (Finset.card Y) < rect c b Y B + d := by
  obtain ⟨L,ll,g⟩ := losses_gap (c := c) (b := !b) (A := A) (U := U) (d := d)
    (by have := h.limit (!b);omega)
  obtain ⟨R,rr,r⟩ := losses_gap (c := mirror c) (b := b) (A := revV B) (U := revV U)
    (d := d) (by rw [revV_card];have := h.rev.limit b;omega)
  rw [revV_card] at rr
  by_cases sep : L+R ≤ (Finset.card U)
  · exact False.elim (h.separated z len g r sep)
  let j := (Finset.card U)-R
  have ji : j < L := by unfold j;omega
  have dd := h.middle z len
  by_cases eq : L = j+1
  · have rl : R = ((Finset.card U)-L)+1 := by unfold j at eq;omega
    have gl := g
    have gr := r
    rw [eq] at gl
    rw [rl] at gr
    have le := gap_prev gl (by omega)
    have re := gap_prev gr (by rw [revV_card];omega)
    obtain ⟨v,hv,xv,vy⟩ := pre_step (show j < (Finset.card U) by omega)
    rw [← eq] at hv vy
    have de : U = pre U j ∪ {v} ∪ suf U L := by rw [← hv,pre_union]
    let s := rect c (!b) A (pre U j)
    let t := rect c b (suf U L) B
    have sx := losses_add c (!b) A U j
    have ty := losses_rev_add c b B U L
    have cx := pre_len (by omega : j ≤ (Finset.card U))
    have cy := suf_len U L
    have new : Hinge c b A (pre U j) v (suf U L) B k s t (d-1) :=
      ⟨de ▸ h.toBlocks,xv,vy,by unfold s;omega,by unfold t;omega,
        by unfold s t;omega,rfl,rfl,by omega,by omega⟩
    exact new.impossible.elim
  have l := g.2 (j+1) (by omega)
  have ri := r.2 ((Finset.card U)-(j+1)) (by unfold j;omega)
  have one := losses_add c (!b) A U (j+1)
  have two := losses_rev_add c b B U (j+1)
  refine ⟨_,_,(pre_union U (j+1)).symm,pre_suf U (j+1),by omega,?_⟩
  rw [suf_len];omega

end

end CarlNonNestedRows

namespace CarlNonNestedRows

open Finset

noncomputable section

variable {A B C D U X Y Z P Q E F H I J K L R : V} {c : Color} {b : Bool} {M N : Pairs}
  {x y z v w a p q : ℤ} {i j k l m n d t u s r : ℕ}

def Free (M : Pairs) (x : ℤ) : Prop := x ∉ ends M ∧ Before (opn M) {x}

def Twin (c : Color) (b : Bool) (L : V) : Prop :=
  ∃ M, Pack c (!b) L M ∧ (Finset.card M) = rank c (!b) L ∧
    ∃ x y, x < y ∧ Free M x ∧ Free M y ∧ Out c b L x ∧ Out c b L y

theorem Free.port (h : Free M x) (m : Pack c b L M) (len : (Finset.card M) = rank c b L)
    (xl : x ∈ L) : Out c b L x := ⟨xl,M,m,len,h⟩

theorem free_board (m : M ∈ boards c b A B) (ax : Before A {x}) (hx : x ∉ cls M) :
    Free M x := by
  obtain ⟨_,mo,_⟩ := board_iff.mp m
  exact ⟨fun h => hx ((mem_union.mp h).resolve_left
    fun h' => disjoint_singleton_right.mp ax.disjoint (mo h')),ax.sub mo Subset.rfl⟩

theorem Free.add (h : Free M x) (m : Pack c b L M) (yl : y ∈ L) (xl : x ∈ L)
    (hy : y ∉ ends M) (cy : Before (cls M) {y}) (xy : x < y) (e : c x y = b) :
    Pack c b L (M ∪ {(x,y)}) ∧ (Finset.card (M ∪ {(x,y)})) = (Finset.card M)+1 := by
  have one := pack_one xl yl xy e
  have dd : Disjoint (ends M) (ends {(x,y)}) := by
    change Disjoint (ends M) (opn {(x,y)} ∪ cls {(x,y)})
    simp only [opn,cls,image_singleton,disjoint_union_right,disjoint_singleton_right]
    exact ⟨h.1,hy⟩
  simpa using m.stack_eq one (by simpa [opn] using h.2)
    (by simpa [cls] using cy) dd (C := L) Subset.rfl Subset.rfl

theorem Free.keep (h : Free M z) (xz : x < z) (yz : y ≠ z) :
    Free (M ∪ {(x,y)}) z := by
  refine ⟨?_,?_⟩
  · rw [ends_union]
    intro hz
    have hz' := (mem_union.mp hz).resolve_left h.1
    simp [ends,opn,cls,xz.ne',yz.symm] at hz'
  · rw [opn_union,before_union_left]
    exact ⟨h.2,by simpa [opn] using b_one.mpr xz⟩

theorem out_from_erase (xl : x ∈ L) (last : ∀ y ∈ L, ∀ z ∈ L, x < y → y < z → False)
    (stay : rank c b L ≤ rank c b (L.erase x)) : Out c b L x := by
  obtain ⟨M,m,eq⟩ := rank_max c b (L.erase x)
  refine ⟨xl,M,m.enlarge (erase_subset _ _),by have := rank_mono c b (erase_subset x L);omega,
    fun hx => (mem_erase.mp (m.vertices hx)).1 rfl,?_⟩
  apply b_last.mpr
  intro y hy
  obtain ⟨e,he,rfl⟩ := mem_image.mp hy
  have lo := mem_erase.mp (m.left he)
  exact lt_of_not_ge fun uy => last _ lo.2 _ (mem_of_mem_erase (m.right he))
    (lt_of_le_of_ne uy lo.1.symm) (m.orient _ he)

theorem Shape.level {e : ℤ × ℤ} (m : Shape M) (he : e ∈ M) :
    (Finset.card (low (opn M) e.1)) = (Finset.card (low (cls M) e.2)) := by
  let S := M.filter fun f => f.1 < e.1
  have h := m.sub (show S ⊆ M from filter_subset _ _)
  have o : opn S = low (opn M) e.1 := by
    ext x
    simp only [mem_low,opn,S,mem_image,mem_filter]
    grind
  have l : cls S = low (cls M) e.2 := by
    ext x
    constructor
    · intro hx
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
      obtain ⟨fm,lt⟩ := mem_filter.mp hf
      refine mem_low.mpr ⟨mem_cls fm,?_⟩
      rcases m.order f fm e he (by grind) with p|p <;> omega
    · intro hx
      obtain ⟨h',lt⟩ := mem_low.mp hx
      obtain ⟨f,hf,rfl⟩ := mem_image.mp h'
      apply mem_cls (M := S) (e := f)
      apply mem_filter.mpr
      refine ⟨hf,?_⟩
      rcases m.order f hf e he (by grind) with p|p <;> omega
  rw [← o,← l,h.card_opn,h.card_cls]

theorem low_unique (hx : x ∈ A) (hy : y ∈ A) (eq : (Finset.card (low A x)) = (Finset.card (low A y))) : x = y := by
  have same := (low_ini A x).eq (low_ini A y) eq
  have t : ¬ x < y := fun l => by
    have := mem_low.mp (show x ∈ low A x by rw [same];exact mem_low.mpr ⟨hx,l⟩)
    omega
  have t' : ¬ y < x := fun l => by
    have := mem_low.mp (show y ∈ low A y by rw [← same];exact mem_low.mpr ⟨hy,l⟩)
    omega
  omega

structure Stripe (c : Color) (b : Bool) (A B : V) (M N : Pairs) : Prop where
  red : M ∈ boards c b A B
  blue : N ∈ boards c (!b) A B
  form : Shape (M ∪ N)
  rows : opn (M ∪ N) = A
  cols : cls (M ∪ N) = B
  sep : Disjoint (cls M) (cls N)
  len : (Finset.card M) + (Finset.card N) = (Finset.card A)

theorem stripe (c : Color) (b : Bool) (ab : Before A B) (e : (Finset.card A) = (Finset.card B)) :
    ∃ M N, Stripe c b A B M N := by
  obtain ⟨P,g,o,l⟩ := pair_up ab e
  let f := fun p : ℤ × ℤ => c p.1 p.2 = b
  let M := P.filter f
  let N := P.filter fun p => ¬ f p
  have m : M ⊆ P := filter_subset _ _
  have n : N ⊆ P := filter_subset _ _
  have full : M ∪ N = P := filter_union_filter_not_eq f P
  have sep : Disjoint M N := disjoint_filter_filter_not P P f
  have gp : ends P = A ∪ B := by rw [ends,o,l]
  refine ⟨M,N,board_iff.mpr ⟨⟨g.sub m,(ends_sub m).trans_eq gp,
      fun p hp => (mem_filter.mp hp).2⟩,(opn_sub m).trans_eq o,(cls_sub m).trans_eq l⟩,
    board_iff.mpr ⟨⟨g.sub n,(ends_sub n).trans_eq gp,
      fun p hp => opp_of_ne (mem_filter.mp hp).2⟩,(opn_sub n).trans_eq o,(cls_sub n).trans_eq l⟩,
    full.symm ▸ g,by rw [full,o],by rw [full,l],
    (g.separate m n sep).mono (ends_right _) (ends_right _),?_⟩
  rw [← card_union_of_disjoint sep,full,← g.card_opn,o]

theorem Stripe.level (u : Stripe c b A B M N) {e : ℤ × ℤ} (he : e ∈ M) :
    (Finset.card (low A e.1)) = (Finset.card (low B e.2)) := by
  have := u.form.level (mem_union_left N he)
  rwa [u.rows,u.cols] at this

theorem Stripe.red_same {M' N' : Pairs} (u : Stripe c b A B M N)
    (u' : Stripe c b A C M' N') (yb : y ∈ cls M) (yc : y ∈ C)
    (loweq : low B y = low C y) : y ∈ cls M' := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp yb
  rw [← u'.cols] at yc
  obtain ⟨f,hf,eq⟩ := mem_image.mp yc
  rcases mem_union.mp hf with hf|hf
  · exact eq ▸ mem_cls hf
  have h := u'.form.level (mem_union_right M' hf)
  rw [u'.rows,u'.cols,eq,← loweq,← u.level he] at h
  have fst := low_unique (board_left u'.blue hf) (board_left u.red he) h
  have k := (board_iff.mp u'.blue).1.mono _ hf
  rw [fst,eq,(board_iff.mp u.red).1.mono _ he] at k
  cases b <;> contradiction

theorem Clique.pad (h : Clique c b A) (split : A = I ∪ J) (hd : Before I J)
    (ax : Before A X) (m : M ∈ boards c b J X) (ij : (Finset.card I) + (Finset.card M) = (Finset.card J)) :
    ∃ N ∈ boards c b A (A ∪ cls M), (Finset.card N) = (Finset.card J) := by
  have ia : I ⊆ A := split ▸ subset_union_left
  have ja : J ⊆ A := split ▸ subset_union_right
  obtain ⟨g,mo,mc⟩ := board_iff.mp m
  have r : (Finset.card I) = (Finset.card (J \ opn M)) := by rw [card_sdiff_of_subset mo,g.card_opn];omega
  obtain ⟨P,hp,lo,lc⟩ := pair_up (hd.sub Subset.rfl sdiff_subset) r
  have ta : J \ opn M ⊆ A := sdiff_subset.trans ja
  have pa : ends P ⊆ A := by rw [ends,lo,lc];exact union_subset ia ta
  have d : Disjoint (ends P) (ends M) := by
    rw [show ends M = opn M ∪ cls M from rfl,disjoint_union_right]
    refine ⟨?_,ax.disjoint.mono pa mc⟩
    rw [ends,lo,lc,disjoint_union_left]
    exact ⟨hd.disjoint.mono_right mo,sdiff_disjoint⟩
  have full := (h.pack hp pa).stack g (by rw [lo];exact hd.sub Subset.rfl mo)
    (by rw [lc];exact ax.sub ta mc) d
  have op : opn (P ∪ M) ⊆ A := by rw [opn_union,lo];exact union_subset ia (mo.trans ja)
  have cl : cls (P ∪ M) ⊆ A ∪ cls M := by rw [cls_union,lc];exact union_subset_union ta Subset.rfl
  refine ⟨_,board_iff.mpr ⟨full.restrict (union_subset_union op cl),op,cl⟩,?_⟩
  rw [card_union_of_disjoint (disjoint_edges d),← hp.card_opn,lo,ij]

theorem board_shrink (m : M ∈ boards c b A B) (l : k ≤ (Finset.card M)) :
    ∃ N ⊆ M, N ∈ boards c b A B ∧ (Finset.card N) = k := by
  obtain ⟨N,sub,len⟩ := exists_subset_card_eq l
  obtain ⟨g,mo,mc⟩ := board_iff.mp m
  exact ⟨N,sub,board_iff.mpr ⟨g.sub sub,(opn_sub sub).trans mo,(cls_sub sub).trans mc⟩,len⟩

theorem out_board (m : M ∈ boards c b A B) (sz : (Finset.card M) = rank c b L)
    (a : A ⊆ L) (d : B ⊆ L) (xl : x ∈ L) (ax : Before A {x}) (xb : x ∉ B) :
    Out c b L x := by
  obtain ⟨g,mo,mc⟩ := board_iff.mp m
  exact (free_board m ax (fun hx => xb (mc hx))).port (g.enlarge (union_subset a d)) sz xl

theorem Clique.pad_port (h : Clique c b A) (split : A = I ∪ J) (hd : Before I J)
    (ax : Before A X) (m : M ∈ boards c b J X) (ij : (Finset.card I) + i = (Finset.card J))
    (rg : rank c b (A ∪ X) = (Finset.card J))
    (count : i ≤ (Finset.card M)) (xx : x ∈ X) (xc : x ∉ cls M) : Out c b (A ∪ X) x := by
  obtain ⟨M',mm,m',size⟩ := board_shrink m count
  obtain ⟨N,n,len⟩ := h.pad split hd ax m' (by omega)
  have c' := (board_iff.mp m').2.2
  exact out_board n (len.trans rg.symm) subset_union_left (union_subset_union Subset.rfl c')
    (mem_union_right _ xx) (ax.sub Subset.rfl (singleton_subset_iff.mpr xx))
    (fun hx => (mem_union.mp hx).elim (fun ha => disjoint_left.mp ax.disjoint ha xx)
      (fun hc => xc (cls_sub mm hc)))

theorem before_pt (h : Before A X) (hx : x ∈ X) : Before A {x} :=
  h.sub Subset.rfl (singleton_subset_iff.mpr hx)

theorem free_in (m : M ∈ boards c b A X) (ax : Before A X)
    (xx : x ∈ X) (miss : x ∉ cls M) : Free M x :=
  free_board m (before_pt ax xx) miss

theorem three_ordered (le : 3 ≤ (Finset.card X)) :
    ∃ x ∈ X, ∃ y ∈ X, ∃ z ∈ X, x < y ∧ y < z := by
  obtain ⟨x,W,rfl,xw,hl⟩ := take_first (card_pos.mp (by omega : 0 < (Finset.card X)))
  rw [card_insert_of_notMem xw] at le
  obtain ⟨P,pw,e⟩ := exists_subset_card_eq (show 2 ≤ (Finset.card W) by omega)
  obtain ⟨y,yp,z,zp,yz⟩ := hole_pair e
  exact ⟨x,mem_insert_self _ _,y,mem_insert_of_mem (pw yp),z,mem_insert_of_mem (pw zp),
    b_start.mp hl _ (pw yp),yz⟩

structure Ramp (c : Color) (b : Bool) (A X : V) (s : ℕ) : Prop where
  ax : Before A X
  cl : Clique c b A
  red : rank c b (A ∪ X) = s+1
  blue : rank c (!b) (A ∪ X) = s
  full : rect c (!b) A X = s
  stay : ∀ z ∈ X, rank c b (A ∪ X) ≤ rank c b ((A ∪ X).erase z)
  fail : ¬ Twin c b (A ∪ X)

theorem Ramp.last (h : Ramp c b A X s) (xx : x ∈ X)
    (last : ∀ y ∈ X, ∀ z ∈ X, x < y → y < z → False) : Out c b (A ∪ X) x := by
  apply out_from_erase (mem_union_right _ xx) _ (h.stay _ xx)
  intro y hy z hz a d
  have yx := (mem_union.mp hy).resolve_left fun ya => lt_asymm a (h.ax _ ya _ xx)
  exact last _ yx _ ((mem_union.mp hz).resolve_left fun za => lt_asymm d (h.ax _ za _ yx)) a d

theorem Ramp.unique (h : Ramp c b A X s) (m : Pack c (!b) (A ∪ X) M)
    (ms : (Finset.card M) = s) (xy : x < y) (fx : Free M x) (fy : Free M y)
    (px : Out c b (A ∪ X) x) (py : Out c b (A ∪ X) y) : False :=
  h.fail ⟨M,m,ms.trans h.blue.symm,x,y,xy,fx,fy,px,py⟩

theorem Ramp.holes (h : Ramp c b A X s) (size : (Finset.card X) = s+4) :
    ∃ x ∈ X, ∃ y ∈ X, ∃ z ∈ X, x < y ∧ y < z ∧
      ¬ Out c b (A ∪ X) x ∧ ¬ Out c b (A ∪ X) y ∧ ¬ Out c b (A ∪ X) z := by
  classical
  obtain ⟨M,m,mo,mc,len⟩ := rect_max c (!b) A X
  rw [h.full] at len
  have br := board_iff.mpr (And.intro m (And.intro mo mc))
  let T := X \ cls M
  let P := T.filter fun x => Out c b (A ∪ X) x
  have ps : P ⊆ T := filter_subset _ _
  have pos : (Finset.card T) = 4 := sub_holes' br (by omega)
  have one : (Finset.card P) ≤ 1 := by
    by_contra! he
    obtain ⟨F,fp,fe⟩ := exists_subset_card_eq (show 2 ≤ (Finset.card P) by omega)
    obtain ⟨x,hx,y,hy,xy⟩ := hole_pair fe
    have ax := mem_sdiff.mp (ps (fp hx))
    have ay := mem_sdiff.mp (ps (fp hy))
    exact h.unique m len xy (free_in br h.ax ax.1 ax.2) (free_in br h.ax ay.1 ay.2)
      (mem_filter.mp (fp hx)).2 (mem_filter.mp (fp hy)).2
  have lo := card_sdiff_add_card_eq_card ps
  obtain ⟨x,xx,y,yy,z,zz,xy,yz⟩ := three_ordered (show 3 ≤ (Finset.card (T \ P)) by omega)
  have bad {a} (ha : a ∈ T \ P) : a ∈ X ∧ ¬ Out c b (A ∪ X) a :=
    ⟨(mem_sdiff.mp (mem_sdiff.mp ha).1).1,
      fun u => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,u⟩)⟩
  exact ⟨x,(bad xx).1,y,(bad yy).1,z,(bad zz).1,xy,yz,(bad xx).2,(bad yy).2,(bad zz).2⟩

theorem Ramp.after_one (h : Ramp c b A X s)
    (ij : A = I ∪ J) (ear : Before I J) (is' : (Finset.card I) + 1 = s) (js : (Finset.card J) = s)
    (ej : a ∈ J) (wx : w ∈ X) (e : c a w = b)
    (xx : x ∈ X) (zx : z ∈ X) (xz : x < z) (wz : w < z) (xw : x ≠ w)
    (red : c x z = b) (yx : y ∈ X) (xy : x < y) (yz : y ≠ z) (yw : y ≠ w) :
    Out c b (A ∪ X) y := by
  have w' := before_pt h.ax wx
  have one := pack_one (mem_union_left ({w} : V) ej)
    (mem_union_right J (mem_singleton_self w)) (h.ax a (ij ▸ mem_union_right _ ej) w wx) e
  have m := board_iff.mpr (And.intro one (And.intro
    (show opn {(a,w)} ⊆ J by simpa [opn] using ej)
    (show cls {(a,w)} ⊆ ({w} : V) by simp [cls])))
  obtain ⟨M,m,t⟩ := h.cl.pad ij ear w' m (by rw [card_singleton];omega)
  simp only [cls,image_singleton] at m
  obtain ⟨g,mo,mc⟩ := board_iff.mp m
  have sub : A ∪ {w} ⊆ A ∪ X := union_subset_union Subset.rfl (singleton_subset_iff.mpr wx)
  have gn := g.enlarge (union_subset subset_union_left sub)
  have free {i} (ix : i ∈ X) (iw : i ≠ w) : Free M i :=
    free_board m (before_pt h.ax ix) fun u => (mem_union.mp (mc u)).elim
      (fun ia => disjoint_left.mp h.ax.disjoint ia ix) (fun iw' => iw (mem_singleton.mp iw'))
  have fx := free xx xw
  obtain ⟨ok,sz⟩ := fx.add gn (mem_union_right _ zx) (mem_union_right _ xx)
    (free zx wz.ne').1
    ((before_union_left.mpr ⟨before_pt h.ax zx,b_one.mpr wz⟩).sub mc Subset.rfl) xz red
  exact ((free yx yw).keep xy yz.symm).port ok (by rw [h.red];omega) (mem_union_right _ yx)

theorem board_enlarge (m : M ∈ boards c b A B) (ax : A ⊆ X) (by' : B ⊆ Y) :
    M ∈ boards c b X Y := by
  obtain ⟨g,mo,mc⟩ := board_iff.mp m
  exact board_iff.mpr ⟨g.enlarge (union_subset_union ax by'),mo.trans ax,mc.trans by'⟩

theorem Ramp.smaller (h : Ramp c b A X s) (m : M ∈ boards c (!b) A X)
    (px : Out c b (A ∪ X) p) (vx : Out c b (A ∪ X) v)
    (pv : p < v) (p0 : p ∈ X) (v0 : v ∈ X) (pc : p ∉ cls M) (vc : v ∉ cls M) :
    (Finset.card M) < s := by
  have g := (board_iff.mp m).1
  have le := g.le
  rw [h.blue] at le
  exact lt_of_le_of_ne le fun e => h.unique g e pv (free_in m h.ax p0 pc) (free_in m h.ax v0 vc) px vx

structure Fan (c : Color) (b : Bool) (A X C D I J : V) (x p v a : ℤ) (s : ℕ) : Prop
    extends Ramp c b A X s where
  part : A = I ∪ insert a J
  size : (Finset.card I)+2 = s
  js : (Finset.card J) = s
  pre : Before I (insert a J)
  aj : Before {a} J
  base : (Finset.card C) = s+2
  cx : C ⊆ X
  cp : Before C {p}
  pv : p < v
  p0 : p ∈ X
  v0 : v ∈ X
  pp : Out c b (A ∪ X) p
  vv : Out c b (A ∪ X) v
  dx : D ⊆ C
  bad : ∀ z ∈ D, ¬Out c b (A ∪ X) z
  card : (Finset.card D) = 3
  first : x ∈ D
  low : ∀ z ∈ D, x ≤ z

namespace Fan

variable (h : Fan c b A X C D I J x p v a s)

include h

theorem big : insert a J ⊆ A := h.part ▸ subset_union_right

theorem side : (Finset.card (insert a J)) = s+1 := by
  rw [card_insert_of_notMem (disjoint_singleton_left.mp h.aj.disjoint),h.js]

theorem ta : A = (I ∪ {a}) ∪ J := by rw [union_assoc,singleton_union,h.part]

theorem early : Before (I ∪ {a}) J :=
  before_union_left.mpr ⟨(ins_post.mp h.pre).2,h.aj⟩

theorem size' : (Finset.card (I ∪ {a})) + 1 = s := by
  rw [card_union_of_disjoint (ins_post.mp h.pre).1.disjoint,card_singleton]
  have := h.size
  omega

theorem cv : Before C {v} := h.cp.trans (b_one.mpr h.pv) (singleton_nonempty _)

theorem cover (m : M ∈ boards c b (insert a J) X) (e : (Finset.card M) = 3) :
    cls M = D := by
  have sub : D ⊆ cls M := by
    intro z hz
    by_contra miss
    have port := h.cl.pad_port h.part h.pre h.ax m
      (show (Finset.card I) + 3 = (Finset.card (insert a J)) by rw [h.side];have := h.size;omega)
      (by rw [h.red,h.side]) e.ge (h.cx (h.dx hz)) miss
    exact h.bad _ hz port
  apply (eq_of_subset_of_card_le sub _).symm
  rw [(board_iff.mp m).1.card_cls,e,h.card]

theorem count (vtx : P ⊆ C) (st : Stripe c b (insert a J) P M N)
    (hit : x ∉ P ∨ ∃ z ∈ cls M, z ∉ D) : (Finset.card M) = 2 ∧ (Finset.card N) + 1 = s := by
  have pack := board_enlarge st.blue h.big (vtx.trans h.cx)
  have nc := (board_iff.mp st.blue).2.2.trans vtx
  have sm := h.smaller pack h.pp h.vv h.pv h.p0 h.v0
    (fun a => disjoint_singleton_right.mp h.cp.disjoint (nc a))
    (fun a => disjoint_singleton_right.mp h.cv.disjoint (nc a))
  have tot := st.len
  rw [h.side] at tot
  by_contra! bad
  have size : 3 ≤ (Finset.card M) := by omega
  have big := board_enlarge st.red (show insert a J ⊆ insert a J from Subset.rfl) (vtx.trans h.cx)
  rcases hit with hit|⟨w,wc,wd⟩
  · obtain ⟨T,tm,t,e⟩ := board_shrink big size
    exact hit ((board_iff.mp st.red).2.2 (cls_sub tm (by rw [h.cover t e];exact h.first)))
  · obtain ⟨f,fm,rfl⟩ := mem_image.mp wc
    obtain ⟨T,ft,tm,e⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr fm) (by simp) size
    obtain ⟨mr,mop,mcl⟩ := board_iff.mp big
    have t := board_iff.mpr (And.intro (mr.sub tm)
      (And.intro ((opn_sub tm).trans mop) ((cls_sub tm).trans mcl)))
    rw [← h.cover t e] at wd
    exact wd (mem_cls (singleton_subset_iff.mp ft))

theorem reds (st : Stripe c b (insert a J) P M N) (e : (Finset.card M) = 2) :
    ∃ y w, y < w ∧ cls M = {y,w} ∧ ∃ i ∈ J, c i w = b := by
  obtain ⟨m,mo,_⟩ := board_iff.mp st.red
  obtain ⟨y,ym,w,wm,yw⟩ := hole_pair (m.card_cls.trans e)
  have eq : cls M = {y,w} := by
    have sub : ({y,w} : V) ⊆ cls M := insert_subset ym (singleton_subset_iff.mpr wm)
    exact (eq_of_subset_of_card_le sub (by rw [m.card_cls,e];simp [yw.ne])).symm
  refine ⟨y,w,yw,eq,?_⟩
  obtain ⟨f,fm,rfl⟩ := mem_image.mp wm
  obtain ⟨l,lm,rfl⟩ := mem_image.mp ym
  have low : l.1 < f.1 := by rcases m.order l lm f fm (by grind) with g|g <;> omega
  refine ⟨f.1,(mem_insert.mp (mo (mem_opn fm))).resolve_left ?_,m.mono _ fm⟩
  intro hf
  rcases mem_insert.mp (mo (mem_opn lm)) with e|e
  · omega
  · have := b_start.mp h.aj _ e
    omega

theorem ban {u' : ℤ} (uw : u' ∈ C) (w0 : w ∈ C) (lt : u' < w) (ux : u' ≤ x)
    (zz : z ∈ X) (wz : w < z) (different : u' < x ∨ z ∉ D)
    (red : ∃ i ∈ J, c i w = b) : c u' z = !b := by
  apply opp_of_ne
  intro r
  obtain ⟨i,ij,e⟩ := red
  have sub : D ⊆ ({u',w,z} : V) := by
    intro y hy
    by_contra bad
    simp only [mem_insert,mem_singleton] at bad
    have := h.low _ hy
    exact h.bad _ hy (h.after_one h.ta h.early h.size' h.js ij (h.cx w0) e (h.cx uw)
      zz (lt.trans wz) wz lt.ne r (h.cx (h.dx hy)) (by omega) (by grind) (by grind))
  have eq := eq_of_subset_of_card_le sub (by
    rw [h.card,card_insert_of_notMem (by simp [lt.ne,(lt.trans wz).ne]),card_insert_of_notMem
      (by simp [wz.ne]),card_singleton])
  rcases different with before|after
  · have := h.low _ (show u' ∈ D by rw [eq];simp)
    omega
  · exact after (by rw [eq];simp)

theorem no_early (gap : C = insert q P) (pq : Before P {q})
    (st : Stripe c b (insert a J) P M N) :
    ∀ z ∈ cls M, x ≤ z := by
  intro z zm
  by_contra! zx
  have pc : P ⊆ C := gap ▸ subset_insert q P
  have qc : q ∈ C := gap ▸ mem_insert_self q P
  have zd : z ∉ D := fun l => zx.not_ge (h.low _ l)
  obtain ⟨two,len⟩ := h.count pc st (Or.inr ⟨z,zm,zd⟩)
  obtain ⟨j,w,lt,eq,red⟩ := h.reds st two
  have jm : j ∈ cls M := by rw [eq];simp
  have wm : w ∈ cls M := by rw [eq];simp
  have jx : j < x := by rw [eq] at zm;simp at zm;omega
  have jp := (board_iff.mp st.red).2.2 jm
  have wp := (board_iff.mp st.red).2.2 wm
  have jblue := h.ban (pc jp) (pc wp) lt jx.le (h.cx qc) (b_last.mp pq _ wp)
    (Or.inl jx) red
  have cn := (board_iff.mp st.blue).2.2
  have bn := board_enlarge st.blue h.big (pc.trans h.cx)
  have g := (board_iff.mp bn).1
  have jf := free_in bn h.ax (h.cx (pc jp)) (disjoint_left.mp st.sep jm)
  have qf := free_in bn h.ax (h.cx qc)
    (fun w => disjoint_singleton_right.mp pq.disjoint (cn w))
  have pf := free_in bn h.ax h.p0
    (fun w => disjoint_singleton_right.mp h.cp.disjoint (pc (cn w)))
  have vf := free_in bn h.ax h.v0
    (fun w => disjoint_singleton_right.mp h.cv.disjoint (pc (cn w)))
  obtain ⟨m,e⟩ := jf.add g (mem_union_right _ (h.cx qc)) (mem_union_right _ (h.cx (pc jp)))
    qf.1 (pq.sub cn Subset.rfl) (b_last.mp pq _ jp) jblue
  exact h.unique m (e.trans len) h.pv (pf.keep (b_last.mp h.cp _ (pc jp)) (b_last.mp h.cp _ qc).ne)
    (vf.keep (b_last.mp h.cv _ (pc jp)) (b_last.mp h.cv _ qc).ne) h.pp h.vv

theorem later {i' : ℤ} (zz : z ∈ X) (j0 : y ∈ C) (w0 : w ∈ C) (ly : y < w) (red : c y v = b)
    (np : ¬ Out c b (A ∪ X) w) (z0 : z ∈ C) (zy : z ≠ y) (zw : z ≠ w)
    (ij : i' ∈ J) : c i' z = !b := by
  apply opp_of_ne
  intro r
  exact np (h.after_one h.ta h.early h.size' h.js ij zz r (h.cx j0) h.v0
    (b_last.mp h.cv _ j0) (b_last.mp h.cv _ z0) zy.symm red (h.cx w0) ly
    (b_last.mp h.cv _ w0).ne zw.symm)

theorem impossible : False := by
  have base := h.base
  obtain ⟨q,P,eq,nq,pq⟩ := take_last (A := C) (card_pos.mp (by omega))
  have pc : P ⊆ C := eq ▸ subset_insert q P
  have qc : q ∈ C := eq ▸ mem_insert_self q P
  have ax := h.ax.sub h.big (h.cx)
  obtain ⟨M,N,trial⟩ := stripe c b (ax.sub Subset.rfl pc)
    (by rw [h.side];rw [eq,card_insert_of_notMem nq] at base;omega)
  have xc := h.dx h.first
  obtain ⟨M',N',st⟩ := stripe c b (ax.sub Subset.rfl (erase_subset x C))
    (by rw [h.side,card_erase_of_mem xc];omega)
  obtain ⟨two,len⟩ := h.count (erase_subset x C) st (Or.inl (notMem_erase _ _))
  obtain ⟨j,w,jw,red,pair⟩ := h.reds st two
  have jm : j ∈ cls M' := by rw [red];simp
  have wm : w ∈ cls M' := by rw [red];simp
  have je := mem_erase.mp ((board_iff.mp st.red).2.2 jm)
  have we := mem_erase.mp ((board_iff.mp st.red).2.2 wm)
  have xj : x < j := by
    by_contra! bad
    have jq : j < q := by
      have wp : w ∈ insert q P := eq ▸ we.2
      exact jw.trans_le ((mem_insert.mp wp).elim (fun t => t.le)
        fun u => (b_last.mp pq _ u).le)
    have jp : j ∈ P := (mem_insert.mp (eq ▸ je.2)).resolve_left jq.ne
    have same : CarlNonNestedRows.low (C.erase x) j = CarlNonNestedRows.low P j := by
      ext z
      rw [eq]
      simp only [mem_low,mem_erase,mem_insert]
      grind
    have := h.no_early eq pq trial j (st.red_same trial jm jp same)
    have := je.1
    omega
  have xp := h.ban xc we.2 (xj.trans jw) le_rfl h.p0 (b_last.mp h.cp _ we.2)
    (Or.inr (fun hd => h.bad _ hd h.pp)) pair
  have ec := (board_iff.mp st.blue).2.2
  have nc := ec.trans (erase_subset _ _)
  have bn := board_enlarge st.blue h.big ((erase_subset x C).trans h.cx)
  have gg := (board_iff.mp bn).1
  have xf := free_in bn h.ax (h.cx xc) (fun u => (mem_erase.mp (ec u)).1 rfl)
  have pf := free_in bn h.ax h.p0 (fun u => disjoint_singleton_right.mp h.cp.disjoint (nc u))
  have vf := free_in bn h.ax h.v0 (fun u => disjoint_singleton_right.mp h.cv.disjoint (nc u))
  have jf := free_in bn h.ax (h.cx je.2) (disjoint_left.mp st.sep jm)
  have wf := free_in bn h.ax (h.cx we.2) (disjoint_left.mp st.sep wm)
  obtain ⟨m,e⟩ := xf.add gg (mem_union_right _ h.p0) (mem_union_right _ (h.cx xc))
    pf.1 (h.cp.sub nc Subset.rfl) (b_last.mp h.cp _ xc) xp
  have js := jf.keep (y := p) xj (b_last.mp h.cp _ je.2).ne'
  have ws := wf.keep (y := p) (xj.trans jw) (b_last.mp h.cp _ we.2).ne'
  have vs := vf.keep (y := p) (b_last.mp h.cv _ xc) h.pv.ne
  have wn : ¬Out c b (A ∪ X) w :=
    fun u => h.unique m (e.trans len) (b_last.mp h.cv _ we.2) ws vs u h.vv
  have jv : c j v = b := by
    by_contra bad
    have lt : Before (cls (N' ∪ {(x,p)})) {v} := by
      rw [cls_union,before_union_left]
      exact ⟨h.cv.sub nc Subset.rfl,by simpa [cls] using b_one.mpr h.pv⟩
    obtain ⟨g',ed⟩ := js.add m (mem_union_right _ h.v0) (mem_union_right _ (h.cx je.2))
      vs.1 lt (b_last.mp h.cv _ je.2) (opp_of_ne bad)
    have ub := g'.le
    rw [h.blue] at ub
    omega
  let D' := (C.erase j).erase w
  have count : (Finset.card D') = s := by
    have we' := mem_erase.mpr (And.intro jw.ne' we.2)
    rw [show D' = (C.erase j).erase w from rfl,card_erase_of_mem we',card_erase_of_mem je.2]
    omega
  have sub : D' ⊆ C := (erase_subset _ _).trans (erase_subset _ _)
  have ja : J ⊆ A := (subset_insert a J).trans h.big
  have paint : ∀ i ∈ J, ∀ z ∈ D', c i z = !b := by
    intro i ij z zd
    exact h.later (h.cx (sub zd)) je.2 we.2 jw jv wn (sub zd)
      (mem_erase.mp (mem_erase.mp zd).2).1 (mem_erase.mp zd).1 ij
  obtain ⟨T,t,sz⟩ := mono_board (h.ax.sub ja (sub.trans h.cx)) paint h.js.ge count.ge
  have cn := (board_iff.mp t).2.2.trans sub
  exact (h.smaller (board_enlarge t ja (sub.trans h.cx)) h.pp h.vv h.pv h.p0 h.v0
    (fun u => disjoint_singleton_right.mp h.cp.disjoint (cn u))
    (fun u => disjoint_singleton_right.mp h.cv.disjoint (cn u))).ne sz

end Fan

theorem Ramp.four (h : Ramp c b A X s) (sa : (Finset.card A)+1 = 2*s)
    (sx : (Finset.card X) = s+4) (lo : 2 ≤ s) : False := by
  obtain ⟨x,xx,y,yx,z,zx,xy,yz,xn,yn,zn⟩ := h.holes sx
  obtain ⟨v,H,eq,vh,hv⟩ := take_last (A := X) (card_pos.mp (by omega))
  have ah : (Finset.card X) = (Finset.card H)+1 := by rw [eq,card_insert_of_notMem vh]
  obtain ⟨p,C,hc,pc,cp⟩ := take_last (A := H) (card_pos.mp (by omega))
  have vp : v ∈ X := eq ▸ mem_insert_self v H
  have hx : H ⊆ X := eq ▸ subset_insert v H
  have ph : p ∈ H := hc ▸ mem_insert_self p C
  have cx : C ⊆ X := (show C ⊆ H from hc ▸ subset_insert p C).trans hx
  have pv := b_last.mp hv _ ph
  have vc (l) (lx : l ∈ X) : l ≤ v := (mem_insert.mp (eq ▸ lx)).elim (fun h => h.le)
    fun w => (b_last.mp hv _ w).le
  have vo := h.last vp (fun l lx _ _ lt _ => lt.not_ge (vc l lx))
  have po := h.last (hx ph) (by
    intro l lx j jx pl lj
    have lv := lj.trans_le (vc j jx)
    have lh := (mem_insert.mp (eq ▸ lx)).resolve_left lv.ne
    exact (mem_insert.mp (hc ▸ lh)).elim pl.ne' (fun t => pl.not_ge (b_last.mp cp _ t).le))
  have sub {u} (ux : u ∈ X) (bad : ¬Out c b (A ∪ X) u) : u ∈ C := by
    have uh : u ∈ H := (mem_insert.mp (eq ▸ ux)).resolve_left fun (e : u = v) => bad (e.symm ▸ vo)
    exact (mem_insert.mp (hc ▸ uh)).resolve_left fun e => bad (e.symm ▸ po)
  obtain ⟨I,W,spl,iw,it,ws⟩ := split_card (A := A) (l := s-2) (r := s+1) (by omega)
  obtain ⟨a,J,rfl,aj,head⟩ := take_first (A := W) (card_pos.mp (by omega))
  rw [card_insert_of_notMem aj] at ws
  have size : (Finset.card C) = s+2 := by rw [hc,card_insert_of_notMem pc] at ah;omega
  have f : Fan c b A X C {x,y,z} I J x p v a s := by
    refine ⟨h,spl,by omega,by omega,iw,head,size,cx,cp,pv,hx ph,vp,po,vo,?_,?_,?_,by simp,?_⟩
    · exact insert_subset (sub xx xn) (insert_subset (sub yx yn) (singleton_subset_iff.mpr (sub zx zn)))
    · intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;> assumption
    · simp [xy.ne,yz.ne,(xy.trans yz).ne]
    · intro i hi
      simp only [mem_insert,mem_singleton] at hi
      omega
  exact f.impossible

theorem Ramp.three (h : Ramp c b A X s) (sa : (Finset.card A) = 2*s) (sx : (Finset.card X) = s+3) (lo : 1 ≤ s) :
    False := by
  obtain ⟨v,C,eq,vc,cv⟩ := take_last (A := X) (card_pos.mp (by omega))
  have v0 : v ∈ X := eq ▸ mem_insert_self _ _
  have cx : C ⊆ X := eq ▸ subset_insert v C
  have hi {j} (j0 : j ∈ X) (jv : j ≠ v) : j < v :=
    b_last.mp cv _ ((mem_insert.mp (eq ▸ j0)).resolve_left jv)
  have vo := h.last v0 (fun _ l _ _ lt _ => lt.not_ge (hi l lt.ne').le)
  obtain ⟨M,m,mo,mc,sz⟩ := rect_max c (!b) A X
  rw [h.full] at sz
  have bm := board_iff.mpr (And.intro m (And.intro mo mc))
  have count := sub_holes' (d := 3) bm (by omega)
  obtain ⟨x,xx,y,yy,_z,_zz,xy,_⟩ := three_ordered count.ge
  obtain ⟨w,wx,wn⟩ : ∃ w ∈ X, ¬Out c b (A ∪ X) w := by
    by_contra! bad
    obtain ⟨x0,xm⟩ := mem_sdiff.mp xx
    obtain ⟨y0,ym⟩ := mem_sdiff.mp yy
    exact h.unique m sz xy (free_in bm h.ax x0 xm) (free_in bm h.ax y0 ym) (bad _ x0) (bad _ y0)
  have wc : w ∈ C := (mem_insert.mp (eq ▸ wx)).resolve_left fun (e : w = v) => wn (e.symm ▸ vo)
  obtain ⟨I,J,ij,pre,si,sj⟩ := split_card (A := A) (l := s-1) (r := s+1) (by omega)
  have ja : J ⊆ A := ij ▸ subset_union_right
  have col : C.erase w ⊆ X := (erase_subset _ _).trans cx
  obtain ⟨R,S,u⟩ := stripe c b (h.ax.sub ja col)
    (by rw [eq,card_insert_of_notMem vc] at sx;rw [card_erase_of_mem wc];omega)
  have er : (Finset.card R) ≤ 1 := by
    by_contra! bad
    exact wn (h.cl.pad_port ij pre h.ax (board_enlarge u.red Subset.rfl col)
      (show (Finset.card I) + 2 = (Finset.card J) by omega) (by rw [h.red,sj]) bad wx
      (fun hc => (mem_erase.mp ((board_iff.mp u.red).2.2 hc)).1 rfl))
  have bs := board_enlarge u.blue ja col
  obtain ⟨g,so,sc⟩ := board_iff.mp bs
  have thin : cls S ⊆ C := (board_iff.mp u.blue).2.2.trans (erase_subset _ _)
  have len : (Finset.card S) = s := by have := g.le;rw [h.blue] at this;have := u.len;omega
  have holes : (Finset.card (C \ cls S)) = 2 := by
    rw [card_sdiff_of_subset thin,g.card_cls]
    rw [eq,card_insert_of_notMem vc] at sx;omega
  obtain ⟨l,l0,r,r0,lr⟩ := hole_pair holes
  obtain ⟨lc,ls⟩ := mem_sdiff.mp l0
  obtain ⟨rc,rs⟩ := mem_sdiff.mp r0
  have fl := free_in bs h.ax (cx lc) ls
  have fv := free_in bs h.ax v0 (fun hh => vc (thin hh))
  have red : c l v = b := by
    by_contra bad
    obtain ⟨g',e⟩ := fl.add g (mem_union_right _ v0) (mem_union_right _ (cx lc))
      fv.1 (cv.sub thin Subset.rfl) (b_last.mp cv _ lc) (opp_of_ne bad)
    have := g'.le
    rw [h.blue] at this
    omega
  obtain ⟨T,ht,te⟩ := rank_iff.mp (h.cl.lower (k := s) (by omega))
  have ft {j} (jx : j ∈ X) : Free T j :=
    ⟨fun u => disjoint_left.mp h.ax.disjoint (ht.vertices u) jx,
      (before_pt h.ax jx).sub ((ends_left _).trans ht.vertices) Subset.rfl⟩
  obtain ⟨tr,e⟩ := (ft (cx lc)).add (ht.enlarge subset_union_left)
    (mem_union_right _ v0) (mem_union_right _ (cx lc)) (ft v0).1
    ((before_pt h.ax v0).sub ((ends_right _).trans ht.vertices) Subset.rfl)
    (b_last.mp cv _ lc) red
  have rr := ((ft (cx rc)).keep lr (b_last.mp cv _ rc).ne').port tr
    (by rw [h.red,e,te]) (mem_union_right _ (cx rc))
  exact h.unique g len (b_last.mp cv _ rc) (free_in bs h.ax (cx rc) rs) fv rr vo

theorem stay_larger (sz : (Finset.card L) = 3*s+3) (red : rank c b L = s+1) (blue : rank c (!b) L = s)
    (bound : ∀ z ∈ L, Good c (L.erase z)) (z : ℤ) (zl : z ∈ L) :
    rank c b L ≤ rank c b (L.erase z) := by
  have g := bound z zl
  unfold Good at g
  rw [formula_side c _ b,formula,card_erase_of_mem zl] at g
  have := rank_mono c (!b) (erase_subset z L)
  omega

theorem twin_tight (h : Clique c b A) (ax : Before A X)
    (sz : (Finset.card (A ∪ X)) = 3*s+3) (red : rank c b (A ∪ X) = s+1) (blue : rank c (!b) (A ∪ X) = s)
    (bound : ∀ z ∈ A ∪ X, Good c ((A ∪ X).erase z))
    (r : rect c (!b) A X = s) (lo : 2 ≤ s)
    (side : (Finset.card A) = 2*s ∨ (Finset.card A)+1 = 2*s) : Twin c b (A ∪ X) := by
  by_contra bad
  have ramp : Ramp c b A X s := ⟨ax,h,red,blue,r,
    fun z zx => stay_larger sz red blue bound z (mem_union_right _ zx),bad⟩
  rw [card_union_of_disjoint ax.disjoint] at sz
  rcases side with e | e
  · exact ramp.three e (by omega) (by omega)
  · exact ramp.four e (by omega) lo

theorem Twin.group (h : Twin c b L) :
    ∃ M E, Pack c (!b) L M ∧ (Finset.card M) = rank c (!b) L ∧ E ⊆ L ∧ (Finset.card E) = 2 ∧
      Disjoint E (ends M) ∧ Before (opn M) E ∧ ∀ z ∈ E, Out c b L z := by
  obtain ⟨M,m,size,x,y,xy,fx,fy,px,py⟩ := h
  exact ⟨M,{x,y},m,size,insert_subset px.1 (singleton_subset_iff.mpr py.1),by simp [xy.ne],
    disjoint_insert_left.mpr ⟨fx.1,disjoint_singleton_left.mpr fy.1⟩,
    ins_post.mpr ⟨fx.2,fy.2⟩,by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl <;> assumption⟩

theorem Twin.reflect (h : Twin (mirror c) b (revV L)) :
    ∃ M E, Pack c (!b) L M ∧ (Finset.card M) = rank c (!b) L ∧ E ⊆ L ∧ (Finset.card E) = 2 ∧
      Disjoint E (ends M) ∧ Before E (cls M) ∧ ∀ z ∈ E, Inp c b L z := by
  obtain ⟨M,E,g,ms,es,en,ds,be,ports⟩ := h.group
  refine ⟨revM M,revV E,by simpa using g.rev,by simpa using ms,
    by simpa using revV_sub es,by simpa using en,?_,by simpa using be.rev,?_⟩
  · rw [ends_rev,disjoint_left]
    exact fun i hi hj => disjoint_left.mp ds (revV_mem.mp hi) (revV_mem.mp hj)
  · intro z hz
    simpa using (ports _ (revV_mem.mp hz)).rev

theorem force_cross (lr : Before L R) (sat : rank c b (L ∪ R) ≤ rank c b L + rank c b R)
    (port : Out c b L x) (entry : Inp c b R y) : c x y = !b := by
  obtain ⟨xl,M,m,em,xm,op⟩ := port
  obtain ⟨yr,N,g,en,yn,cl⟩ := entry
  apply opp_of_ne
  intro eq
  have := pair_stack m g lr xl yr xm yn op cl eq
  omega

end

end CarlNonNestedRows

namespace CarlNonNestedRows

open Finset

noncomputable section

variable {A B C D U X Y Z P Q E F H I J K L R : V} {c : Color} {b : Bool} {M N : Pairs}
  {x y z v w a p q : ℤ} {i j k l m n d t u s r : ℕ}

structure Divide (n u : ℕ) (c : Color) (b : Bool) (A X Y B : V) (k : ℕ) : Prop
    extends Scheme n u c b A (X ∪ Y) B k where
  xy : Before X Y

namespace Divide

variable (h : Divide n u c b A X Y B k)

include h

theorem ax : Before A X := (before_union_right.mp h.au).1

theorem ay : Before A Y := (before_union_right.mp h.au).2

theorem xb : Before X B := (before_union_left.mp h.ub).1

theorem yb : Before Y B := (before_union_left.mp h.ub).2

theorem lr : Before (A ∪ X) (Y ∪ B) :=
  before_union_left.mpr ⟨before_union_right.mpr ⟨h.ay,h.ab⟩,
    before_union_right.mpr ⟨h.xy,h.xb⟩⟩

theorem rev : Divide n u (mirror c) (!b) (revV B) (revV Y) (revV X) (revV A) k := by
  refine ⟨?_,h.xy.rev⟩
  simpa only [revV_union,union_comm (revV X) (revV Y)] using h.toScheme.rev

theorem face : Facing n u c (A ∪ X ∪ (Y ∪ B)) b := by
  rw [union_assoc A X,← union_assoc X Y B]
  exact h.faces

theorem lim (i : Bool) : rank c i (A ∪ X ∪ (Y ∪ B)) < k := by
  rw [union_assoc A X,← union_assoc X Y B]
  exact h.small i

theorem sum (i : Bool) : rank c i (A ∪ X) + rank c i (Y ∪ B) < k :=
  (rank_cat c i h.lr).trans_lt (h.lim _)

theorem al : 2 ≤ (Finset.card (A ∪ X)) := h.a.trans (card_le_card subset_union_left)

theorem br : 2 ≤ (Finset.card (Y ∪ B)) := h.bsize.trans (card_le_card subset_union_right)

theorem dom : rank c (!b) (A ∪ X) < rank c b (A ∪ X) ∧
    rank c b (Y ∪ B) < rank c (!b) (Y ∪ B) :=
  h.face.dominates _ _ rfl h.lr h.al h.br

theorem left_bound (sub : H ⊆ A ∪ X) : Good c H := by
  apply h.face.induced (sub.trans subset_union_left)
  have := h.br
  rw [card_union_of_disjoint h.lr.disjoint]
  have := card_le_card sub
  omega

theorem size_bound : (Finset.card A) + (Finset.card X) ≤ 2*rank c b (A ∪ X) + rank c (!b) (A ∪ X) + 1 := by
  have g := h.left_bound (show A ∪ X ⊆ A ∪ X from Subset.rfl)
  rw [Good,formula_side c _ b,formula,max_eq_left h.dom.1.le,
    card_union_of_disjoint h.ax.disjoint] at g
  omega

theorem small_end :
    (Finset.card Y) + (Finset.card B) ≤ 2*rank c (!b) (Y ∪ B) + rank c b (Y ∪ B) + 1 := by
  have z := h.rev.size_bound
  simp only [Bool.not_not,revV_card,← revV_union,rank_rev] at z
  rw [union_comm B Y] at z
  omega

omit h in

theorem dims :
    rect c (!b) A X ≤ rank c (!b) (A ∪ X) ∧ rect c b Y B ≤ rank c b (Y ∪ B) :=
  ⟨rect_to_rank _ _ subset_union_left subset_union_right,
    rect_to_rank _ _ subset_union_left subset_union_right⟩

theorem companion (xy : Before Y B) (wY : Y = insert w Z) (wz : Before {w} Z)
    (sr : rank c b (Y ∪ B) ≤ rank c b (Z ∪ B)) (diff : rank c (!b) (Y ∪ B) = rank c b (Y ∪ B) + 1) :
    ∀ i : Bool, Inp c i (Y ∪ B) w := by
  have wy : w ∈ Y := wY ▸ mem_insert_self _ _
  have wb : Before {w} B := xy.sub (singleton_subset_iff.mpr wy) Subset.rfl
  have rem := before_union_right.mpr ⟨wz,wb⟩
  have sz : 2 ≤ (Finset.card (Z ∪ B)) := h.bsize.trans (card_le_card subset_union_right)
  have order : Before (A ∪ X ∪ {w}) (Z ∪ B) :=
    before_union_left.mpr ⟨h.lr.sub Subset.rfl
      (union_subset_union (show Z ⊆ Y from wY ▸ subset_insert _ _) Subset.rfl),rem⟩
  have eq : A ∪ X ∪ (Y ∪ B) = A ∪ X ∪ {w} ∪ (Z ∪ B) := by
    rw [wY,← singleton_union];ac_rfl
  have d := (h.face.dominates _ _ eq order (h.al.trans (card_le_card subset_union_left)) sz).2
  intro i
  have high : rank c i (Y ∪ B) ≤ rank c i (Z ∪ B) := by
    by_cases e : i = b
    · rwa [e]
    rw [opp_of_ne e];omega
  obtain ⟨M,m,ms⟩ := rank_iff.mp high
  have zy : Z ⊆ Y := wY ▸ subset_insert _ _
  exact ⟨mem_union_left _ wy,M,m.enlarge (union_subset_union zy Subset.rfl),ms,
    fun u => disjoint_singleton_left.mp rem.disjoint (m.vertices u),
    rem.sub Subset.rfl ((ends_right _).trans m.vertices)⟩

theorem close (ls : rect c (!b) A X = s) (rt : rect c b Y B = t)
    (sumk : k = s+t+2) (ord : (Finset.card (A ∪ X)) = 3*s+3) (side : (Finset.card A) = 2*s ∨ (Finset.card A)+1 = 2*s)
    (yy : (Finset.card Y) = t+3) (bs : (Finset.card B)+1 = 2*t) (lo : 1 ≤ s) : False := by
  have dl := h.dom
  have sr := h.sum b
  have sb := h.sum (!b)
  have dims := dims (A := A) (X := X) (Y := Y) (B := B) (c := c) (b := b)
  have lrCap := h.lim b
  have red : rank c b (A ∪ X) = s+1 := by omega
  have blue : rank c (!b) (A ∪ X) = s := by omega
  have rr : rank c b (Y ∪ B) = t := by omega
  have rb : rank c (!b) (Y ∪ B) = t+1 := by omega
  have dbl : Twin c b (A ∪ X) := by
    have bound := fun z (_ : z ∈ A ∪ X) => h.left_bound (erase_subset z (A ∪ X))
    by_cases ge : 2 ≤ s
    · exact twin_tight h.left h.ax ord red blue bound ls ge side
    by_contra bad
    have ramp : Ramp c b A X s := ⟨h.ax,h.left,red,blue,ls,fun z zx =>
      stay_larger ord red blue bound z (mem_union_right _ zx),bad⟩
    have := h.a
    rw [card_union_of_disjoint h.ax.disjoint] at ord
    exact ramp.three (by omega) (by omega) lo
  obtain ⟨M,E,g,len,es,ec,free,op,ports⟩ := dbl.group
  obtain ⟨N,m,mo,mc,ne⟩ := rect_max c b Y B
  rw [rt] at ne
  let F := Y \ opn N
  have fy : F ⊆ Y := sdiff_subset
  have cf : (Finset.card F) = 3 := sub_holes (board_iff.mpr ⟨m,mo,mc⟩) (by omega)
  have paint : ∀ i ∈ E, ∀ j ∈ F, c i j = !b := by
    intro i ie j jf
    have jy := fy jf
    have port : Inp c b (Y ∪ B) j := by
      refine ⟨mem_union_left _ jy,N,m,ne.trans rr.symm,?_,
        h.yb.sub (singleton_subset_iff.mpr jy) mc⟩
      intro hit
      exact disjoint_left.mp h.yb.disjoint jy (mc ((mem_union.mp hit).resolve_left
        (mem_sdiff.mp jf).2))
    exact force_cross h.lr (by omega) (ports _ ie) port
  have sz := h.lim (!b)
  have sub : Y ⊆ A ∪ X ∪ (Y ∪ B) := Subset.trans subset_union_left subset_union_right
  have al := before_union_left.mpr (And.intro h.ay h.xy)
  obtain ⟨P,pb,pt,mono⟩ := spare_columns h.right al (al.sub Subset.rfl fy)
    (before_union_left.mpr ⟨h.ab,h.xb⟩) (h.yb.sub fy Subset.rfl) h.yb
    subset_union_left (fy.trans sub) sub (Subset.trans subset_union_right subset_union_right)
    bs g es free op paint ec.ge (by omega) (by omega)
  simp only [Bool.not_not] at mono
  obtain ⟨w,Z,ww,w0,wz⟩ := take_first (A := Y) (card_pos.mp (by omega))
  have zy : Z ⊆ Y := ww ▸ subset_insert _ _
  have stay := uniform_rect (h.yb.sub zy pb) (fun i iz => mono _ (zy iz))
    (show t ≤ (Finset.card Z) by rw [ww,card_insert_of_notMem w0] at yy;omega) pt.ge
  have all := h.companion h.yb ww wz
    (rr.le.trans (stay.trans (rect_to_rank _ _ subset_union_left (pb.trans subset_union_right))))
    (by omega)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Finset.card E) by omega)
  have po := ports x hx
  have po' := Free.port (M := M) (x := x)
    ⟨disjoint_left.mp free hx,before_pt op hx⟩ g len (es hx)
  have one := force_cross h.lr (by omega) po (all b)
  have two := force_cross h.lr (by omega) po' (all (!b))
  rw [one] at two
  simp at two

theorem saturated (ls : rect c (!b) A X = s) (rt : rect c b Y B = t)
    (sumk : k = s+t+2) (sx : (Finset.card X) = s+3) (ty : (Finset.card Y) = t+3)
    (ab : (Finset.card A) + (Finset.card B) + 1 = 2*(s+t)) : False := by
  have dl := h.dom
  have sr := h.sum b
  have sb := h.sum (!b)
  have di := dims (A := A) (X := X) (Y := Y) (B := B) (c := c) (b := b)
  have g := h.size_bound
  have r := h.small_end
  have := h.a
  have := h.bsize
  by_cases la : (Finset.card A) = 2*s
  · exact h.close ls rt sumk (by rw [card_union_of_disjoint h.ax.disjoint];omega)
      (Or.inl la) ty (by omega) (by omega)
  · apply h.rev.close (s := t) (t := s)
    · simpa using rt
    · simpa using ls
    · omega
    · rw [card_union_of_disjoint h.rev.ax.disjoint,revV_card,revV_card];omega
    · left;rw [revV_card];omega
    · rw [revV_card];omega
    · rw [revV_card];omega
    · omega

theorem odd_sat (ls : rect c (!b) A X = s) (rt : rect c b Y B = t)
    (sumk : k = s+t+2) (sx : (Finset.card X) = s+4) (ty : (Finset.card Y) = t+3) (sa : (Finset.card A) = 7) (bs : (Finset.card B) = 7)
    (sz : k = 10) : False := by
  have dl := h.dom
  have sr := h.sum b
  have sb := h.sum (!b)
  have di := dims (A := A) (X := X) (Y := Y) (B := B) (c := c) (b := b)
  have g := h.size_bound
  have r := h.small_end
  exact h.close ls rt sumk (by rw [card_union_of_disjoint h.ax.disjoint];omega)
    (Or.inr (by omega)) ty (by omega) (by omega)

end Divide

theorem Scheme.five (h : Scheme n u c b A U B k) (z : (Finset.card U) = k+d)
    (len : (Finset.card A) + (Finset.card B) + d + 1 = 2*k) : 5 ≤ d := by
  have min := h.middle z len
  by_contra! bad
  obtain ⟨X,Y,cut,xy,sm,tm⟩ := h.inside z len
  have add : (Finset.card U) = (Finset.card X) + (Finset.card Y) := by rw [cut,card_union_of_disjoint xy.disjoint]
  have lt := (h.control cut xy).1
  have g : Divide n u c b A X Y B k := ⟨cut ▸ h,xy⟩
  exact g.saturated rfl rfl (by omega) (by omega) (by omega) (by omega)

theorem Front.repair_range {e : ℤ × ℤ} (h : Front n u c b A v Y)
    (size : (Finset.card A)+1 ≤ 2*d+1) (deep : d ≤ (Finset.card A))
    (safe : ∀ x ∈ pre A d, c x v = b)
    {i : Bool} (hm : Pack (flood c b v) i (A ∪ ({v} ∪ Y)) M)
    (he : e ∈ M) (hc : c e.1 e.2 ≠ i) :
    (Finset.card M) ≤ rank c i (A ∪ ({v} ∪ Y)) := by
  have em := hm.mono _ he
  have ev : e.2 = v := by
    by_contra hn
    exact hc (by simpa [flood,hn] using em)
  have eb : b = i := by simpa [flood,ev] using em
  clear em
  subst i
  have ea : e.1 ∈ A := by
    have orient := hm.orient _ he
    rw [ev] at orient
    exact (mem_union.mp (h.to_v (hm.left he) orient.le)).resolve_right
      (fun y => orient.ne (mem_singleton.mp y))
  let P := pre A d
  have p := pre_ini A d
  have xp : e.1 ∉ P := by
    intro hx
    rw [ev] at hc
    exact hc (safe _ hx)
  let N := M.filter fun f => v < f.2
  let K := M \ N
  have nm : N ⊆ M := filter_subset _ _
  have km : K ⊆ M := sdiff_subset
  have dk : Disjoint (ends K) (ends N) := hm.separate km nm sdiff_disjoint
  have kn : (Finset.card K) + (Finset.card N) = (Finset.card M) := card_sdiff_add_card_eq_card nm
  have nk : ∀ f ∈ K, f.2 ≤ v := by
    intro f hf
    exact le_of_not_gt fun hg => (mem_sdiff.mp hf).2 (mem_filter.mpr ⟨km hf,hg⟩)
  have ku : ends K ⊆ A ∪ {v} := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
      exact h.to_v (hm.left (km hf)) ((hm.orient _ (km hf)).le.trans (nk _ hf))
    · obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
      exact h.to_v (hm.right (km hf)) (nk _ hf)
  have ka := card_le_card ku
  rw [(hm.sub km).card_ends,card_union_of_disjoint h.av.disjoint,card_singleton] at ka
  have kl : (Finset.card K) ≤ d := by omega
  have pk : pre A (Finset.card K) ⊆ P := pre_mono _ kl
  have cN : Before (A ∪ {v}) (cls N) := by
    have vN : Before {v} (cls N) := by
      intro t ht i hi
      rw [mem_singleton.mp ht]
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp hf).2
    exact before_union_left.mpr ⟨h.av.trans vN (singleton_nonempty _),vN⟩
  have oN : Before P (opn N) := by
    intro x hx y hy
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
    have l : v < f.2 := (mem_filter.mp hf).2
    have lt := p.2 x hx e.1 (mem_sdiff.mpr ⟨ea,xp⟩)
    rcases hm.order e he f (nm hf) (by rintro rfl;omega) with hd|hd <;> omega
  let W := (A ∪ {v}) \ ends N
  let I := pre A (Finset.card K)
  have il : (Finset.card I) = (Finset.card K) := pre_len (by omega : (Finset.card K) ≤ (Finset.card A))
  have iw : I ⊆ W := by
    intro x hx
    have xa := mem_union_left {v} (pre_sub A (Finset.card K) hx)
    exact mem_sdiff.mpr ⟨xa,disjoint_left.mp (disjoint_union_right.mpr
      ⟨oN.disjoint,cN.disjoint.mono_left ((pre_sub A d).trans subset_union_left)⟩) (pk hx)⟩
  have kw : ends K ⊆ W := fun x hx => mem_sdiff.mpr ⟨ku hx,disjoint_left.mp dk hx⟩
  have enough : (Finset.card K) ≤ (Finset.card (W \ I)) := by
    have le := card_le_card kw
    rw [(hm.sub km).card_ends] at le
    have := card_sdiff_add_card_eq_card iw
    omega
  obtain ⟨J,jw,jl⟩ := exists_subset_card_eq enough
  have jt : J ⊆ A ∪ {v} := jw.trans (sdiff_subset.trans sdiff_subset)
  have ij : Before I J := by
    intro x hx y hy
    rcases mem_union.mp (jt hy) with a|a
    · exact (pre_ini A (Finset.card K)).2 x hx y (mem_sdiff.mpr ⟨a,(mem_sdiff.mp (jw hy)).2⟩)
    · exact h.av _ (pre_sub _ _ hx) _ a
  obtain ⟨R,sh,ro,rc⟩ := pair_up ij (il.trans jl.symm)
  have rw' : ends R ⊆ W := by rw [ends,ro,rc];exact union_subset iw (jw.trans sdiff_subset)
  have gr : Pack c b (A ∪ {v}) R := by
    refine ⟨sh,rw'.trans sdiff_subset,?_⟩
    intro f hf
    have fo : f.1 ∈ P := pk (show f.1 ∈ I by rw [← ro];exact mem_opn hf)
    rcases mem_union.mp (jt (rc ▸ mem_cls hf)) with t|t
    · exact h.cl _ (p.1 fo) _ t (sh.orient _ hf)
    · rw [mem_singleton.mp t]
      exact safe _ fo
  have gn : Pack c b (A ∪ ({v} ∪ Y)) N := by
    refine ⟨(hm.sub nm).toShape,(hm.sub nm).vertices,?_⟩
    intro f hf
    have l : v < f.2 := (mem_filter.mp hf).2
    simpa [flood,l.ne'] using hm.mono f (nm hf)
  obtain ⟨g,eq⟩ := gr.stack_eq gn (by rw [ro];exact oN.sub pk Subset.rfl)
    (by rw [rc];exact cN.sub jt Subset.rfl) (sdiff_disjoint.mono_left rw')
    (union_subset_union Subset.rfl subset_union_left) Subset.rfl
  have er := sh.card_opn
  rw [ro,il] at er
  have := g.le
  omega

theorem Front.rank_range (h : Front n u c b A v Y)
    (size : (Finset.card A)+1 ≤ 2*d+1) (deep : d ≤ (Finset.card A))
    (safe : ∀ x ∈ pre A d, c x v = b)
    (i : Bool) : rank (flood c b v) i (A ∪ ({v} ∪ Y)) ≤ rank c i (A ∪ ({v} ∪ Y)) := by
  obtain ⟨M,hm,eq⟩ := rank_max (flood c b v) i (A ∪ ({v} ∪ Y))
  rw [← eq]
  by_cases e : ∀ f ∈ M, c f.1 f.2 = i
  · exact (show Pack c i (A ∪ ({v} ∪ Y)) M from ⟨hm.toShape,hm.vertices,e⟩).le
  push Not at e
  obtain ⟨f,hf,col⟩ := e
  exact h.repair_range size deep safe hm hf col

theorem Front.face_range (h : Front n u c b A v Y) (lo : 2 ≤ (Finset.card A))
    (size : (Finset.card A)+1 ≤ 2*d+1) (deep : d ≤ (Finset.card A))
    (safe : ∀ x ∈ pre A d, c x v = b) :
    Facing n u (flood c b v) (A ∪ ({v} ∪ Y)) b := by
  have sm := h.rank_range size deep safe
  have hh := h.face.bad
  have hcap := h.face.cap
  have le := sm true
  have lr := sm false
  have m : Minimal n u (flood c b v) (A ∪ ({v} ∪ Y)) :=
    ⟨h.face.small,h.face.size,(min_le_min le lr).trans hcap,
      by unfold Good formula at hh ⊢;omega⟩
  obtain ⟨a,f⟩ := m.facing
  by_cases he : a = b
  · exact he ▸ f
  rw [opp_of_ne he] at f
  have hl := before_union_right.mpr ⟨h.av,h.ay⟩
  have sz := m.large
  rw [card_union_of_disjoint hl.disjoint] at sz
  by_cases two : 2 ≤ (Finset.card ({v} ∪ Y))
  · have dom := (f.dominates _ _ rfl hl lo two).1
    have eq := (h.flood_clique.sub subset_union_left).no_other
    omega
  obtain ⟨L,l,e⟩ := initial_exists lo
  have cl := f.pair (l.trans (initial_union hl)) e.ge (by omega)
  have le' := (h.flood_clique.sub (l.1.trans subset_union_left)).lower (k := 1) (by omega)
  have eq := cl.no_other
  rw [Bool.not_not] at eq
  omega

theorem Scheme.boundary (h : Scheme n u c b A U B 10) (sa : (Finset.card A) = 7) (sb : (Finset.card B) = 7)
    (su : (Finset.card U) = 15) (eq : U = {x} ∪ Y) (xy : Before {x} Y) :
    (∀ i ∈ pre A 3, c i x = b) ∧ ∃ i ∈ A, c i x = !b := by
  subst U
  have av := (before_union_right.mp h.au).1
  have aw := (before_union_right.mp h.au).2
  have vb := (before_union_left.mp h.ub).1
  have wb := (before_union_left.mp h.ub).2
  have front : Front n u c b A x (Y ∪ B) :=
    ⟨av,before_union_right.mpr ⟨xy,vb⟩,h.left,by rw [← union_assoc {x} Y B];exact h.faces⟩
  constructor
  · exact fun i hi => front.early (pre_ini A 3) (by rw [pre_size,sa];decide)
      (by rw [pre_size,sa];decide) hi
  by_contra! all
  have safe : ∀ i ∈ pre A 4, c i x = b := by
    intro i hi
    have := opp_of_ne (all i (pre_sub A 4 hi))
    simpa using this
  have whole : A ∪ {x} ∪ (Y ∪ B) = A ∪ ({x} ∪ (Y ∪ B)) := union_assoc _ _ _
  have size : (Finset.card (A ∪ {x})) = 8 := by rw [card_union_of_disjoint av.disjoint,card_singleton,sa]
  have fr := front.face_range h.a (by omega) (by omega) safe
  rw [← whole] at fr
  rw [card_union_of_disjoint xy.disjoint,card_singleton] at su
  have new : Scheme n u (flood c b x) b (A ∪ {x}) Y B 10 := by
    refine ⟨⟨before_union_left.mpr ⟨aw,xy⟩,wb,before_union_left.mpr ⟨h.ab,vb⟩,
      front.flood_clique,?_,?_⟩,fr,by omega,h.bsize⟩
    · intro i hi j hj ij
      have lt := vb _ (mem_singleton_self _) j hj
      simpa [flood,lt.ne'] using h.right _ hi _ hj ij
    · intro i
      rw [whole]
      apply (front.rank_range (by omega) (by omega) safe i).trans_lt
      rw [← union_assoc {x} Y B]
      exact h.small i
  have := new.five (d := 4) (by omega) (by omega)
  omega

structure Ten (n u : ℕ) (c : Color) (b : Bool) (A X Y B : V) : Prop
    extends Divide n u c b A X Y B 10 where
  a7 : (Finset.card A) = 7
  b7 : (Finset.card B) = 7
  x7 : (Finset.card X) = 7
  y8 : (Finset.card Y) = 8
  left3 : rect c (!b) A X = 3
  right4 : rect c b Y B = 4

namespace Ten

variable (h : Ten n u c b A X Y B)

include h

theorem ranks : rank c b (A ∪ X) = 5 ∧ rank c b (Y ∪ B) = 4 ∧
    rank c (!b) (A ∪ X) ≤ 4 ∧ 5 ≤ rank c (!b) (Y ∪ B) := by
  have l := h.dom
  have u := h.sum b
  have v := h.sum (!b)
  have e := h.right4
  have r := (Divide.dims (b := b) (A := A) (B := B) (X := X) (Y := Y) (c := c)).2
  have g := h.size_bound
  rw [h.a7,h.x7] at g
  omega

theorem ends (vsplit : X = insert v C) (cv : Before C {v}) : Out c b (A ∪ X) v := by
  have vx : v ∈ X := vsplit ▸ mem_insert_self _ _
  have vc := disjoint_singleton_right.mp cv.disjoint
  have cx : C ⊆ X := vsplit ▸ subset_insert v C
  have sa : 2 ≤ (Finset.card (A ∪ C)) := h.a.trans (card_le_card subset_union_left)
  have sb : 2 ≤ (Finset.card ({v} ∪ (Y ∪ B))) := h.br.trans (card_le_card subset_union_right)
  have av := before_pt h.ax vx
  have all : A ∪ X ∪ (Y ∪ B) = A ∪ C ∪ ({v} ∪ (Y ∪ B)) := by
    rw [vsplit,← singleton_union];ac_rfl
  have sub : A ∪ C ⊆ A ∪ X := union_subset_union Subset.rfl cx
  have d := (h.face.dominates _ _ all (before_union_right.mpr
    ⟨before_union_left.mpr ⟨av,cv⟩,h.lr.sub sub Subset.rfl⟩) sa sb).1
  have g := h.left_bound sub
  rw [Good,formula_side c _ b,formula,max_eq_left d.le,
    card_union_of_disjoint (h.ax.sub Subset.rfl cx).disjoint,h.a7] at g
  have cs := h.x7
  rw [vsplit,card_insert_of_notMem vc] at cs
  have low : 5 ≤ rank c b (A ∪ C) := by omega
  obtain ⟨M,m,len⟩ := rank_iff.mp low
  have hi := before_union_left.mpr (And.intro av cv)
  exact ⟨mem_union_right _ vx,M,m.enlarge sub,len.trans h.ranks.1.symm,
    fun t => disjoint_singleton_right.mp hi.disjoint (m.vertices t),
    hi.sub ((ends_left _).trans m.vertices) Subset.rfl⟩

theorem fill_four (Y' : V) (sub : Y' ⊆ X) (lo : 4 ≤ (Finset.card Y')) :
    4 ≤ rect c b A (A ∪ Y') :=
  filled_board h.left (h.ax.sub Subset.rfl sub) lo
    (by have := (rect_mono c (!b) (show A ⊆ A from Subset.rfl) sub).trans_eq h.left3
        rw [h.a7];omega)

theorem bad_row :
    ∃ z ∈ X, ¬Out c b (A ∪ X) z := by
  by_contra! all
  obtain ⟨M,m,mo,mc,ms⟩ := rect_max c (!b) A X
  obtain ⟨N,g,no,nc,ns⟩ := rect_max c b Y B
  rw [h.left3] at ms
  rw [h.right4] at ns
  let E := X \ cls M
  let F := Y \ opn N
  have ex : E ⊆ X := sdiff_subset
  have fy : F ⊆ Y := sdiff_subset
  have es : (Finset.card E) = 4 := sub_holes' (board_iff.mpr ⟨m,mo,mc⟩) (by rw [ms,h.x7])
  have fs : (Finset.card F) = 4 := sub_holes (board_iff.mpr ⟨g,no,nc⟩) (by rw [ns,h.y8])
  have hi := h.ranks
  have lim := h.lim b
  have paint : ∀ i ∈ E, ∀ j ∈ F, c i j = !b := by
    intro i ie j jf
    have jy := fy jf
    have inp : Inp c b (Y ∪ B) j :=
      ⟨mem_union_left _ jy,N,g,ns.trans hi.2.1.symm,
       fun hit => disjoint_left.mp h.yb.disjoint jy (nc ((mem_union.mp hit).resolve_left
        (mem_sdiff.mp jf).2)),
       h.yb.sub (singleton_subset_iff.mpr jy) nc⟩
    exact force_cross h.lr (by omega) (all i (ex ie)) inp
  have r := uniform_rect (h.xy.sub ex fy) paint es.ge fs.ge
  have bb := h.right.lower (k := 3) (by rw [h.b7];decide)
  have d : Disjoint (cls M) E := sdiff_disjoint.symm
  have wt := rect_three (P := A ∪ X ∪ (Y ∪ B)) (Q := A ∪ X ∪ (Y ∪ B)) c (!b)
    (h.ax.sub mo ex) (h.ab.sub mo Subset.rfl) (h.xb.sub ex Subset.rfl)
    (h.xy.sub mc fy) (h.xb.sub mc Subset.rfl) (h.yb.sub fy Subset.rfl)
    d (h.xb.disjoint.mono_left mc) (h.yb.disjoint.mono_left fy)
    (mo.trans ((show A ⊆ A ∪ X from subset_union_left).trans subset_union_left))
    (ex.trans (Subset.trans subset_union_right subset_union_left))
    (Subset.trans subset_union_right subset_union_right)
    (mc.trans (Subset.trans subset_union_right subset_union_left))
    (fy.trans (Subset.trans subset_union_left subset_union_right))
    (Subset.trans subset_union_right subset_union_right)
  have sm := m.le_rect (show opn M ⊆ opn M from Subset.rfl) (show cls M ⊆ cls M from Subset.rfl)
  have z := h.lim (!b)
  unfold rank at bb z
  omega

theorem begin_col (xx : x ∈ X) (xe : ∀ z ∈ X, x ≤ z) :
    (∀ i ∈ pre A 3, c i x = b) ∧ ∃ i ∈ A, c i x = !b := by
  have de : X ∪ Y = {x} ∪ (X.erase x ∪ Y) := by
    rw [← union_assoc,singleton_union,insert_erase xx]
  have lt : Before {x} (X.erase x) := b_start.mpr fun i hi =>
    lt_of_le_of_ne (xe i (mem_of_mem_erase hi)) (mem_erase.mp hi).1.symm
  exact h.toScheme.boundary h.a7 h.b7
    (by rw [card_union_of_disjoint h.xy.disjoint,h.x7,h.y8])
    de (before_union_right.mpr ⟨lt,h.xy.sub (singleton_subset_iff.mpr xx) Subset.rfl⟩)

theorem reroute (xx : x ∈ X) (xe : ∀ z ∈ X, x ≤ z) (vsplit : X = insert v C)
    (cv : Before C {v}) :
    ∃ S ∈ boards c (!b) A X, (Finset.card S) = 3 ∧ x ∉ cls S ∧ v ∉ cls S := by
  obtain ⟨z,zx,zn⟩ := h.bad_row
  have zc : z ∈ C := (mem_insert.mp (vsplit ▸ zx)).resolve_left fun (q : z = v) =>
    zn (q.symm ▸ h.ends vsplit cv)
  have cx : C ⊆ X := vsplit ▸ subset_insert v _
  have vc := disjoint_singleton_right.mp cv.disjoint
  have cc := h.x7
  rw [vsplit,card_insert_of_notMem vc] at cc
  obtain ⟨I,J,ij,ear,si,sj⟩ := split_card (A := A) (l := 2) (r := 5) h.a7
  have ja : J ⊆ A := ij ▸ subset_union_right
  have sub := (erase_subset z C).trans cx
  obtain ⟨R,S,st⟩ := stripe c b (h.ax.sub ja sub) (by rw [sj,card_erase_of_mem zc];omega)
  have r : (Finset.card R) ≤ 2 := by
    by_contra! bad
    exact zn (h.left.pad_port ij ear h.ax (board_enlarge st.red Subset.rfl sub)
      (show (Finset.card I)+3 = (Finset.card J) by omega) (h.ranks.1.trans sj.symm) bad zx
      (fun g => (mem_erase.mp ((board_iff.mp st.red).2.2 g)).1 rfl))
  have bs := board_enlarge st.blue ja sub
  obtain ⟨g,o,l⟩ := board_iff.mp bs
  have len := g.le_rect o l
  rw [h.left3] at len
  have sl := st.len
  refine ⟨S,bs,by omega,?_,fun u => vc (mem_of_mem_erase ((board_iff.mp st.blue).2.2 u))⟩
  intro miss
  obtain ⟨e,es,ex⟩ := mem_image.mp miss
  have ej := board_left st.blue es
  have lev := st.form.level (mem_union_right R es)
  rw [st.rows,st.cols,ex] at lev
  have none : low (C.erase z) x = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨u,t⟩ := mem_low.mp ha
    exact t.not_ge (xe a (sub u))
  rw [none,card_empty] at lev
  have ep : e.1 ∈ pre A 3 := by
    by_contra bad
    have sub' : pre A 3 ⊆ I := by
      intro y yp
      have ya := pre_sub _ _ yp
      have lt := (pre_ini A 3).2 _ yp _ (mem_sdiff.mpr ⟨ja ej,bad⟩)
      exact (mem_union.mp (ij ▸ ya)).resolve_right (fun yj =>
        (show y ∉ low J e.1 by rw [card_eq_zero.mp lev];simp) (mem_low.mpr ⟨yj,lt⟩))
    have := card_le_card sub'
    rw [pre_size,h.a7,si] at this
    omega
  have col := (h.begin_col xx xe).1 _ ep
  have wrong := g.mono _ es
  rw [ex,col] at wrong
  cases b <;> contradiction

theorem mid (xx : x ∈ X) (xe : ∀ z ∈ X, x ≤ z) (vsplit : X = insert v C) (cv : Before C {v}) :
    ∃ S ∈ boards c (!b) A X, (Finset.card S) = 3 ∧ x ∉ cls S ∧ v ∉ cls S ∧
      ∃ y ∈ X, ∃ z ∈ X, x < y ∧ y < z ∧ z < v ∧ y ∉ cls S ∧ z ∉ cls S := by
  obtain ⟨S,bs,len,u,w⟩ := h.reroute xx xe vsplit cv
  have sx := sub_holes' (d := 4) bs (by rw [h.x7,len])
  have lo : 2 ≤ (Finset.card (((X \ cls S).erase x).erase v)) := by
    have l := le_card_sdiff ({v} : V) ((X \ cls S).erase x)
    rw [sdiff_singleton_eq_erase,card_singleton,card_erase_of_mem (mem_sdiff.mpr ⟨xx,u⟩),sx] at l
    omega
  obtain ⟨E,f,e⟩ := exists_subset_card_eq lo
  obtain ⟨y,ye,z,ze,yz⟩ := hole_pair e
  have aux {i} (ie : i ∈ E) : i ∈ X ∧ x < i ∧ i < v ∧ i ∉ cls S := by
    obtain ⟨ive,hh⟩ := mem_erase.mp (f ie)
    obtain ⟨ixe,hh⟩ := mem_erase.mp hh
    obtain ⟨ix,ii⟩ := mem_sdiff.mp hh
    have ic := (mem_insert.mp (vsplit ▸ ix)).resolve_left ive
    exact ⟨ix,lt_of_le_of_ne (xe i ix) ixe.symm,b_last.mp cv _ ic,ii⟩
  exact ⟨S,bs,len,u,w,y,(aux ye).1,z,(aux ze).1,(aux ye).2.1,yz,(aux ze).2.2.1,
    (aux ye).2.2.2,(aux ze).2.2.2⟩

theorem forbidden4 (g : Pack c (!b) (A ∪ X) M) (m : (Finset.card M) = 4)
    (yx : y ∈ X) (zx : z ∈ X) (yz : y < z) (fy : Free M y) (fz : Free M z) : False := by
  have dims := h.ranks
  have ry := h.sum (!b)
  have lim := h.lim (!b)
  have whole := g.le
  have dl := h.rev
  have sz : (Finset.card (revV B ∪ revV Y)) = 3*4+3 := by
    rw [card_union_of_disjoint dl.ax.disjoint,revV_card,revV_card,h.y8,h.b7]
  have rr : rank (mirror c) (!b) (revV B ∪ revV Y) = 4+1 := by
    rw [← revV_union,rank_rev,union_comm B Y];omega
  have rb : rank (mirror c) (!(!b)) (revV B ∪ revV Y) = 4 := by
    rw [← revV_union,rank_rev,union_comm B Y,Bool.not_not];omega
  have twin := twin_tight dl.left dl.ax sz rr rb
    (fun z _ => dl.left_bound (erase_subset _ _)) (by simpa using h.right4)
    (by decide) (Or.inr (by rw [revV_card,h.b7]))
  rw [← revV_union,union_comm B Y] at twin
  obtain ⟨T,E,t,et,er,ec,de,be,pen⟩ := twin.reflect
  simp only [Bool.not_not] at t et
  let P : V := {y,z}
  have px : P ⊆ X := insert_subset yx (singleton_subset_iff.mpr zx)
  have pc : (Finset.card P) = 2 := by simp [P,yz.ne]
  have f : ∀ j ∈ P, Free M j := by
    intro j hj
    simp only [P,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl <;> assumption
  have paint : ∀ j ∈ P, ∀ i ∈ E, c j i = b := by
    intro j jp i ie
    have out := (f j jp).port g (by omega) (mem_union_right _ (px jp))
    simpa using force_cross h.lr (by omega) out (pen _ ie)
  have pl : P ⊆ A ∪ X := px.trans subset_union_right
  have cross := uniform_rect (h.lr.sub pl er) paint pc.ge ec.ge
  let F := X \ P
  have fx : F ⊆ X := sdiff_subset
  have four := h.fill_four F fx (by
    have e := card_sdiff_add_card_eq_card px
    rw [pc,h.x7] at e
    unfold F;omega)
  have ac := union_subset_union (show A ⊆ A from Subset.rfl) fx
  have dm : Disjoint (A ∪ F) P :=
    disjoint_union_left.mpr ⟨h.ax.disjoint.mono_right px,sdiff_disjoint⟩
  have to' := (ends_left T).trans t.vertices
  have tc := (ends_right T).trans t.vertices
  have ll : A ∪ X ⊆ A ∪ X ∪ (Y ∪ B) := subset_union_left
  have ss : Y ∪ B ⊆ A ∪ X ∪ (Y ∪ B) := subset_union_right
  have op := h.lr.sub pl to'
  have gain := rect_three c b (h.ax.sub Subset.rfl px) (h.lr.sub subset_union_left to') op
    (h.lr.sub ac er) (h.lr.sub ac tc) be dm (h.lr.disjoint.mono ac to')
    (de.mono_right (ends_left _)) (Subset.trans subset_union_left ll) (pl.trans ll) (to'.trans ss)
    (ac.trans ll) (er.trans ss) (tc.trans ss)
  have te := t.le_rect (show opn T ⊆ opn T from Subset.rfl) (show cls T ⊆ cls T from Subset.rfl)
  have hi := h.lim b
  change _ ≤ rank c b (A ∪ X ∪ (Y ∪ B)) at gain
  omega

theorem reach (vsplit : X = insert v C) (cv : Before C {v})
    (xx : x ∈ X) (xv : x < v) (col : c x v = b) (zx : z ∈ X) (xz : x < z) :
    Out c b (A ∪ X) z := by
  by_cases zv : z = v
  · exact zv.symm ▸ h.ends vsplit cv
  let F : V := X \ {x,z,v}
  have fx : F ⊆ X := sdiff_subset
  have lo : 4 ≤ (Finset.card F) := by
    have e := le_card_sdiff ({x,z,v} : V) X
    have sz : (Finset.card ({x,z,v} : V)) = 3 := by simp [xz.ne,xv.ne,zv]
    rw [sz,h.x7] at e
    unfold F;omega
  have f := h.fill_four F fx lo
  obtain ⟨M,m,mo,mc,me⟩ := rect_max c b A (A ∪ F)
  obtain ⟨T,tm,tb,te⟩ := board_shrink (board_iff.mpr ⟨m,mo,mc⟩) (f.trans_eq me.symm)
  obtain ⟨t,to',tc⟩ := board_iff.mp tb
  have sub : A ∪ F ⊆ A ∪ X := union_subset_union Subset.rfl fx
  have tt := t.enlarge (union_subset subset_union_left sub)
  have free {i} (ix : i ∈ X) (mem : i ∈ ({x,z,v} : V)) : Free T i := by
    apply free_board tb (before_pt h.ax ix)
    intro ic
    rcases mem_union.mp (tc ic) with ia|if'
    · exact disjoint_left.mp h.ax.disjoint ia ix
    · exact (mem_sdiff.mp if').2 mem
  have vx : v ∈ X := vsplit ▸ mem_insert_self _ _
  have fc : F ⊆ C := by
    intro i hi
    exact (mem_insert.mp (vsplit ▸ fx hi)).resolve_left
      fun e => (mem_sdiff.mp hi).2 (by simp [e])
  have cl := before_union_left.mpr (And.intro (before_pt h.ax vx) (cv.sub fc Subset.rfl))
  obtain ⟨r,re⟩ := (free xx (by simp)).add tt (mem_union_right _ vx) (mem_union_right _ xx)
    (free vx (by simp)).1 (cl.sub tc Subset.rfl) xv col
  exact ((free zx (by simp)).keep xz (Ne.symm zv)).port r
    (by rw [re,te,h.ranks.1]) (mem_union_right _ zx)

theorem finish (xx : x ∈ X) (xe : ∀ z ∈ X, x ≤ z)
    (good : ∀ y ∈ X, x < y → Out c b (A ∪ X) y)
    (m : M ∈ boards c (!b) A X) (ml : (Finset.card M) = 3) (xmiss : x ∉ cls M) : False := by
  have r := h.ranks
  have top := h.lim b
  have cap := h.lim (!b)
  obtain ⟨g,mo,mc⟩ := board_iff.mp m
  let E := (X \ cls M).erase x
  have ex : E ⊆ X := (erase_subset _ _).trans sdiff_subset
  have e' : (Finset.card E) = 3 := by
    unfold E
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨xx,xmiss⟩),card_sdiff_of_subset mc,g.card_cls,h.x7,ml]
  have ed : Disjoint E (CarlNonNestedRows.ends M) :=
    disjoint_union_right.mpr ⟨h.ax.disjoint.symm.mono ex mo,
      sdiff_disjoint.mono_left (erase_subset _ _)⟩
  have paint : ∀ i ∈ X, x < i → ∀ j ∈ Y, Inp c b (Y ∪ B) j → c i j = !b :=
    fun i ix xi j _ inp => force_cross h.lr (by omega) (good _ ix xi) inp
  obtain ⟨N,t,no,nc,len⟩ := rect_max c b Y B
  rw [h.right4] at len
  let F := Y \ opn N
  have fy : F ⊆ Y := sdiff_subset
  have cnt : (Finset.card F) = 4 := sub_holes (board_iff.mpr ⟨t,no,nc⟩) (by rw [h.y8,len])
  have mono : ∀ i ∈ E, ∀ j ∈ F, c i j = !b := by
    intro i ie j jf
    have jy := fy jf
    apply paint _ (ex ie) (lt_of_le_of_ne (xe _ (ex ie)) (mem_erase.mp ie).1.symm) _ jy
    exact ⟨mem_union_left _ jy,N,t,len.trans r.2.1.symm,
      fun hit => disjoint_left.mp h.yb.disjoint jy (nc ((mem_union.mp hit).resolve_left
        (mem_sdiff.mp jf).2)),h.yb.sub (singleton_subset_iff.mpr jy) nc⟩
  have sub : Y ⊆ A ∪ X ∪ (Y ∪ B) := Subset.trans subset_union_left subset_union_right
  have al := before_union_left.mpr (And.intro h.ay h.xy)
  obtain ⟨P,pb,pt,each⟩ := spare_columns (t := 4) h.right al (al.sub Subset.rfl fy)
    (before_union_left.mpr ⟨h.ab,h.xb⟩) (h.yb.sub fy Subset.rfl) h.yb
    subset_union_left (fy.trans sub) sub (Subset.trans subset_union_right subset_union_right)
    (by rw [h.b7]) g (ex.trans subset_union_right) ed (h.ax.sub mo ex) mono e'.ge (by omega) (by omega)
  simp only [Bool.not_not] at each
  have solid : ∀ i ∈ X.erase x, ∀ j ∈ Y, c i j = !b := by
    intro i ie j jy
    have ix := mem_of_mem_erase ie
    apply paint _ ix (lt_of_le_of_ne (xe i ix) (mem_erase.mp ie).1.symm) _ jy
    obtain ⟨Q,mq,qt⟩ := mono_board (h.yb.sub (erase_subset j Y) pb)
      (fun l le w wp => each _ (mem_of_mem_erase le) _ wp)
      (show 4 ≤ (Finset.card (Y.erase j)) by rw [card_erase_of_mem jy,h.y8];decide) pt.ge
    obtain ⟨gq,qo,qc⟩ := board_iff.mp mq
    have below := h.yb.sub (singleton_subset_iff.mpr jy) pb
    refine ⟨mem_union_left _ jy,Q,gq.enlarge (union_subset_union (erase_subset j Y) pb),
      qt.trans r.2.1.symm,?_,below.sub Subset.rfl qc⟩
    intro hit
    rcases mem_union.mp hit with l|l
    · exact (mem_erase.mp (qo l)).1 rfl
    · exact disjoint_singleton_left.mp below.disjoint (qc l)
  obtain ⟨i,ia,edge⟩ := (h.begin_col xx xe).2
  have head := with_head (mem_singleton_self i) (mem_singleton_self x) (h.ax _ ia _ xx) edge
  have six := uniform_rect (h.xy.sub (erase_subset x X) Subset.rfl) solid
    (show 6 ≤ (Finset.card (X.erase x)) by rw [card_erase_of_mem xx,h.x7]) (by rw [h.y8];decide)
  have tail := h.right.lower (k := 3) (by rw [h.b7];decide)
  have ii := singleton_subset_iff.mpr ia
  have xc := singleton_subset_iff.mpr xx
  have ll : A ∪ X ⊆ A ∪ X ∪ (Y ∪ B) := subset_union_left
  have bb : B ⊆ A ∪ X ∪ (Y ∪ B) := Subset.trans subset_union_right subset_union_right
  have gain := rect_three c (!b)
    (h.ax.sub ii (erase_subset x X)) (h.ab.sub ii Subset.rfl) (h.xb.sub (erase_subset x X) Subset.rfl)
    (h.xy.sub xc Subset.rfl) (h.xb.sub xc Subset.rfl) h.yb
    (disjoint_singleton_left.mpr (notMem_erase x X)) (h.xb.disjoint.mono_left xc) h.yb.disjoint
    (ii.trans (Subset.trans subset_union_left ll))
    ((erase_subset x X).trans (Subset.trans subset_union_right ll)) bb
    (xc.trans (Subset.trans subset_union_right ll)) sub bb
  unfold rank at cap tail
  omega

theorem impossible : False := by
  have sz := h.x7
  have ne : X.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,xx,xe⟩ := exists_min_image X id ne
  change ∀ z ∈ X, x ≤ z at xe
  obtain ⟨v,C,eq,v0,cv⟩ := take_last ne
  have vx : v ∈ X := eq ▸ mem_insert_self _ _
  obtain ⟨S,bs,len,xs,vs,y,yx,z,zx,xy,yz,zv,ys,zs⟩ := h.mid xx xe eq cv
  have xv := xy.trans (yz.trans zv)
  have red : c x v = b := by
    by_contra bad
    obtain ⟨m,mo,mc⟩ := board_iff.mp bs
    have before : Before (cls S) {v} :=
      cv.sub (fun i hi => (mem_insert.mp (eq ▸ mc hi)).resolve_left fun (e : i = v) => vs (e ▸ hi)) Subset.rfl
    obtain ⟨t,sz'⟩ := (free_in bs h.ax xx xs).add m (mem_union_right _ vx) (mem_union_right _ xx)
      (free_in bs h.ax vx vs).1 before xv (opp_of_ne bad)
    exact h.forbidden4 t (by omega) yx zx yz
      ((free_in bs h.ax yx ys).keep xy (yz.trans zv).ne')
      ((free_in bs h.ax zx zs).keep (xy.trans yz) zv.ne')
  exact h.finish xx xe (fun _ ix xi => h.reach eq cv xx xv red ix xi) bs len xs

end Ten

theorem Scheme.ten_bad (h : Scheme n u c b A U B 10)
    (sa : (Finset.card A) = 7) (sb : (Finset.card B) = 7) (size : (Finset.card U) = 15) : False := by
  obtain ⟨X,Y,cut,xy,sm,tm⟩ := h.inside (d := 5) size (by omega)
  have g : Divide n u c b A X Y B 10 := ⟨cut ▸ h,xy⟩
  have total := (g.control rfl xy).1
  have len : (Finset.card U) = (Finset.card X)+(Finset.card Y) := by rw [cut,card_union_of_disjoint xy.disjoint]
  let s := rect c (!b) A X
  let t := rect c b Y B
  have se : rect c (!b) A X = s := rfl
  have te : rect c b Y B = t := rfl
  have sr : rect (mirror c) (!(!b)) (revV B) (revV Y) = t := by simp [te]
  have tr : rect (mirror c) (!b) (revV X) (revV A) = s := by simp [se]
  by_cases ex : (Finset.card X) = s+4
  · by_cases ey : (Finset.card Y) = t+4
    · have di := Divide.dims (A := A) (X := X) (Y := Y) (B := B) (c := c) (b := b)
      have dl := g.dom
      have lr := g.sum b
      have rl := g.sum (!b)
      have la := g.size_bound
      have lb := g.small_end
      by_cases eq : s = 3
      · exact (show Ten n u c b A X Y B from
          ⟨g,sa,sb,by omega,by omega,by omega,by omega⟩).impossible
      · exact (show Ten n u (mirror c) (!b) (revV B) (revV Y) (revV X) (revV A) from
          ⟨g.rev,by simpa using sb,by simpa using sa,
            by rw [revV_card];omega,by rw [revV_card];omega,by omega,by omega⟩).impossible
    exact g.odd_sat se te (by omega) ex (by omega) sa sb rfl
  · exact g.rev.odd_sat sr tr (by omega) (by rw [revV_card];omega)
      (by rw [revV_card];omega) (by simpa using sb) (by simpa using sa) rfl

theorem Scheme.eleven (h : Scheme n u c b A U B k) (e : n+1 = 3*k) (big : k ≤ (Finset.card U)) :
    11 ≤ k := by
  obtain ⟨c',A',U',g,la,bi⟩ := h.seven e big (t := 7) (by omega)
  obtain ⟨d,B',W,g',lb,w⟩ := g.rev.seven e (by simpa using bi) (t := 7) (by omega)
  have size := g'.length
  rw [revV_card] at size
  have sp := g'.five (d := (Finset.card W)-k) (by omega) (by rw [revV_card];omega)
  by_contra! bad
  have eq : k = 10 := by omega
  subst k
  exact g'.ten_bad (by omega) (by rw [revV_card];omega) (by omega)

theorem Facing.eleven (h : Facing n u c A b) : 10 ≤ rank c b A := by
  let k := rank c b A + 1
  have dia : (Finset.card A) + 1 = 3*k := by have := h.diag;unfold k;omega
  have e : n+1 = 3*k := by rw [← h.size];exact dia
  have kp : 10 ≤ k := Nat.succ_le_succ h.ten
  have sm (i : Bool) : rank c i A < k := by
    by_cases eq : i = b
    · rw [eq];exact Nat.lt_succ_self _
    rw [opp_of_ne eq,← h.equal];exact Nat.lt_succ_self _
  obtain ⟨L,C,ac,lc,sl⟩ := cut (A := A) (m := 2) (by omega)
  have len := congrArg card ac
  rw [card_union_of_disjoint lc.disjoint] at len
  obtain ⟨U,B,cb,ub,su,sb⟩ := split_card (A := C) (l := (Finset.card C)-2) (r := 2) (by omega)
  rw [cb] at ac lc
  have au := (before_union_right.mp lc).1
  have ab := (before_union_right.mp lc).2
  have left := h.pair (show Initial L A by rw [ac];exact initial_union lc) sl.ge (by omega)
  have right : Clique c (!b) B := by
    have hi : Initial (revV B) (revV A) := by
      rw [ac,revV_union,revV_union,union_comm,union_comm (revV U),union_assoc]
      exact initial_union (before_union_right.mpr ⟨ub.rev,ab.rev⟩)
    have sz : (Finset.card (revV B)) = 2 := by rw [revV_card,sb]
    simpa using (h.rev.pair hi sz.ge (by omega)).rev
  have g : Scheme n u c b L U B k :=
    ⟨⟨au,ub,ab,left,right,fun i => by rw [← ac];exact sm i⟩,by rw [← ac];exact h,sl.ge,sb.ge⟩
  have := g.eleven e (by omega)
  unfold k at this
  omega

theorem good_through_ten (c : Color) (A : V) (hc : Cap c A 9) : Good c A := by
  by_contra hu
  classical
  have ex : ∃ n : ℕ, ∃ d X, (Finset.card X) = n ∧ Cap d X 9 ∧ ¬Good d X := ⟨(Finset.card A),c,A,rfl,hc,hu⟩
  obtain ⟨d,X,sz,hx,hbad⟩ := Nat.find_spec ex
  have sm : Smaller (Nat.find ex) 9 := by
    intro i Z hz hcap
    by_contra hz'
    exact Nat.find_min ex hz ⟨i,Z,rfl,hcap,hz'⟩
  obtain ⟨b,hb⟩ := (show Minimal (Nat.find ex) 9 d X from ⟨sm,sz,hx,hbad⟩).facing
  have t := hb.eleven
  have e := hb.equal
  unfold Cap at hx
  cases b <;> simp only [Bool.not_true,Bool.not_false] at e <;> omega

theorem forces_ten (ht : 1 ≤ t) (le : t ≤ u) (small : t ≤ 10) :
    Forces (2*u+t-1) u t := by
  apply force_of_rank (by omega)
  intro c
  by_contra! hh
  have good := good_through_ten c (nodes (2*u+t-1)) (by unfold Cap;omega)
  rw [Good,formula,nodes_count] at good
  omega

theorem through_ten (u t : ℕ) (ht : 1 ≤ t) (le : t ≤ u) (small : t ≤ 10) :
    IsLeast {m | Forces m u t} (2*u+t-1) :=
  ⟨forces_ten ht le small,fun _ hm => forces_lower ht le hm⟩

end

end CarlNonNestedRows

theorem Conjectures.ArxivProblems.OrderedMatchingExactRows : (by
  classical
  exact
    ∀ u t : ℕ, 1 ≤ t → t ≤ u → t ≤ 10 →
      IsLeast {m : ℕ | ∀ g : Fin m × Fin m → Bool,
        ∃ (b : Bool) (M : Finset (Fin m × Fin m)),
          M.card = (if b then u else t) ∧ (∀ e ∈ M, e.1 < e.2) ∧
          (∀ e ∈ M, ∀ f ∈ M, e ≠ f →
            e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) ∧
          (∀ e ∈ M, ∀ f ∈ M, e.1 < f.1 → e.2 ≤ f.2) ∧
          (∀ e ∈ M, g e = b)} (2*u+t-1)) := by
  exact CarlNonNestedRows.through_ten
