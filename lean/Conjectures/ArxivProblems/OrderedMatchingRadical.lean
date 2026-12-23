import Mathlib

/- An upper bound for non-nested Ramsey matchings.
   Original problem of Barát, Gyárfás and Tóth, arXiv:2210.10135,
   Conjecture 2.5, also Barát, arXiv:2511.02892v1, Problem 1.1.

   Prior work for comparison includes Flowers, PALOMAR-2026-12-18-000001
   v1 on the first five rows and lifting, and our Goldbach results
   L-arxiv-problems-ordered-matching-exact-rows and
   L-arxiv-problems-ordered-matching-linear-bound. We use some of our
   elementary matching lemmas again. No previous bound is assumed.

   The new argument counts endpoints covered on one side of a cut.
   A pair of opposite comparisons cancels both optimized scores. Moving
   the middle interval then gives a smaller interval of controlled rank.
   A superadditive estimate closes the descent for the radical slope. -/

namespace CarlNonNestedRadical

open Finset

noncomputable section

abbrev V := Finset ℤ

abbrev Pairs := Finset (ℤ × ℤ)

abbrev Color := ℤ → ℤ → Bool

def opn (M : Pairs) : V := M.image Prod.fst

def cls (M : Pairs) : V := M.image Prod.snd

def ends (M : Pairs) : V := opn M ∪ cls M

def Before (A B : V) : Prop := ∀ x ∈ A, ∀ y ∈ B, x < y

structure Shape (M : Pairs) : Prop where
  orient : ∀ e ∈ M, e.1 < e.2
  cross : Disjoint (opn M) (cls M)
  order : ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
    e.1 < f.1 ∧ e.2 < f.2 ∨ f.1 < e.1 ∧ f.2 < e.2

structure Pack (c : Color) (b : Bool) (A : V) (M : Pairs) : Prop extends Shape M where
  vertices : ends M ⊆ A
  mono : ∀ e ∈ M, c e.1 e.2 = b

variable {A B C D : V} {c : Color} {b : Bool} {M N : Pairs} {x y : ℤ} {e f : ℤ × ℤ}

theorem mem_opn (h : e ∈ M) : e.1 ∈ opn M := mem_image_of_mem _ h

theorem mem_cls (h : e ∈ M) : e.2 ∈ cls M := mem_image_of_mem _ h

theorem ends_left (M : Pairs) : opn M ⊆ ends M := subset_union_left

theorem ends_right (M : Pairs) : cls M ⊆ ends M := subset_union_right

theorem Pack.left (h : Pack c b A M) (u : e ∈ M) : e.1 ∈ A :=
  h.vertices (ends_left _ (mem_opn u))

theorem Pack.right (h : Pack c b A M) (u : e ∈ M) : e.2 ∈ A :=
  h.vertices (ends_right _ (mem_cls u))

theorem Before.disjoint (h : Before A B) : Disjoint A B :=
  disjoint_left.mpr fun x hx hy => (lt_irrefl x) (h x hx x hy)

theorem Before.sub (h : Before A B) (ha : C ⊆ A) (hb : D ⊆ B) : Before C D :=
  fun x hx y hy => h x (ha hx) y (hb hy)

theorem Shape.card_opn (h : Shape M) : (Finset.card (opn M)) = (Finset.card M) := by
  apply card_image_of_injOn
  intro e he f hf eq
  by_contra neq
  rcases h.order e he f hf neq with t | t <;> change e.1 = f.1 at eq <;> omega

theorem Shape.card_cls (h : Shape M) : (Finset.card (cls M)) = (Finset.card M) := by
  apply card_image_of_injOn
  intro e he f hf eq
  by_contra neq
  rcases h.order e he f hf neq with t | t <;> change e.2 = f.2 at eq <;> omega

theorem Shape.card_ends (h : Shape M) : (Finset.card (ends M)) = 2 * (Finset.card M) := by
  rw [ends,card_union_of_disjoint h.cross,h.card_opn,h.card_cls,two_mul]

theorem Pack.size (h : Pack c b A M) : 2 * (Finset.card M) ≤ (Finset.card A) :=
  h.card_ends.symm.le.trans (card_le_card h.vertices)

theorem opn_sub (h : M ⊆ N) : opn M ⊆ opn N := image_mono Prod.fst h

theorem cls_sub (h : M ⊆ N) : cls M ⊆ cls N := image_mono Prod.snd h

theorem ends_sub (h : M ⊆ N) : ends M ⊆ ends N :=
  union_subset_union (opn_sub h) (cls_sub h)

theorem ends_inside (h : ∀ e ∈ M, e.1 ∈ A ∧ e.2 ∈ A) : ends M ⊆ A := by
  intro x hx
  rcases mem_union.mp hx with hl|hr
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hl
    exact (h e he).1
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hr
    exact (h e he).2

theorem Shape.sub (h : Shape M) (sub : N ⊆ M) : Shape N :=
  ⟨fun e he => h.orient e (sub he), h.cross.mono (opn_sub sub) (cls_sub sub),
    fun e he f hf => h.order e (sub he) f (sub hf)⟩

theorem Pack.sub (h : Pack c b A M) (sub : N ⊆ M) : Pack c b A N :=
  ⟨h.toShape.sub sub,(ends_sub sub).trans h.vertices,fun e he => h.mono e (sub he)⟩

theorem Pack.enlarge (h : Pack c b A M) (sub : A ⊆ B) : Pack c b B M :=
  ⟨h.toShape,h.vertices.trans sub,h.mono⟩

theorem Pack.restrict (h : Pack c b A M) (sub : ends M ⊆ B) : Pack c b B M :=
  ⟨h.toShape,sub,h.mono⟩

theorem pack_empty (c : Color) (b : Bool) (A : V) : Pack c b A ∅ := by
  constructor
  · constructor <;> simp [opn,cls]
  · simp [ends,opn,cls]
  · simp

theorem pack_one (hx : x ∈ A) (hy : y ∈ A) (hlt : x < y) (hc : c x y = b) :
    Pack c b A {(x,y)} := by
  constructor
  · constructor <;> simp [opn,cls,hlt,hlt.ne]
  · apply ends_inside
    simpa using And.intro hx hy
  · simp [hc]

@[simp] theorem opn_union (M N : Pairs) : opn (M ∪ N) = opn M ∪ opn N := image_union _ _

@[simp] theorem cls_union (M N : Pairs) : cls (M ∪ N) = cls M ∪ cls N := image_union _ _

@[simp] theorem ends_union (M N : Pairs) : ends (M ∪ N) = ends M ∪ ends N := by
  simp only [ends,opn_union,cls_union]
  ac_rfl

theorem disjoint_edges (h : Disjoint (ends M) (ends N)) : Disjoint M N :=
  disjoint_left.mpr fun _ he fe =>
    disjoint_left.mp h (ends_left _ (mem_opn he)) (ends_left _ (mem_opn fe))

theorem Pack.stack (hm : Pack c b A M) (hn : Pack c b B N)
    (ho : Before (opn M) (opn N)) (hc : Before (cls M) (cls N))
    (hd : Disjoint (ends M) (ends N)) :
    Pack c b (A ∪ B) (M ∪ N) := by
  constructor
  · constructor
    · intro e he
      exact (mem_union.mp he).elim (hm.orient e) (hn.orient e)
    · rw [opn_union, cls_union, disjoint_union_left,disjoint_union_right,disjoint_union_right]
      exact ⟨⟨hm.cross,hd.mono (ends_left _) (ends_right _)⟩,
        ⟨hd.symm.mono (ends_left _) (ends_right _),hn.cross⟩⟩
    · intro e he f hf ne
      rcases mem_union.mp he with he|he <;> rcases mem_union.mp hf with hf|hf
      · exact hm.order _ he _ hf ne
      · exact Or.inl ⟨ho _ (mem_opn he) _ (mem_opn hf),hc _ (mem_cls he) _ (mem_cls hf)⟩
      · exact Or.inr ⟨ho _ (mem_opn hf) _ (mem_opn he),hc _ (mem_cls hf) _ (mem_cls he)⟩
      · exact hn.order _ he _ hf ne
  · rw [ends_union]
    exact union_subset_union hm.vertices hn.vertices
  · intro e he
    exact (mem_union.mp he).elim (hm.mono e) (hn.mono e)

theorem Pack.cat (hm : Pack c b A M) (hn : Pack c b B N) (hl : Before A B) :
    Pack c b (A ∪ B) (M ∪ N) :=
  hm.stack hn (hl.sub ((ends_left _).trans hm.vertices) ((ends_left _).trans hn.vertices))
    (hl.sub ((ends_right _).trans hm.vertices) ((ends_right _).trans hn.vertices))
    (hl.disjoint.mono hm.vertices hn.vertices)

open Classical in

def boards (c : Color) (b : Bool) (A B : V) : Finset Pairs :=
  ((A ×ˢ B).powerset).filter (Pack c b (A ∪ B))

def rect (c : Color) (b : Bool) (A B : V) : ℕ := (boards c b A B).sup card

def rank (c : Color) (b : Bool) (A : V) : ℕ := rect c b A A

theorem board_iff : M ∈ boards c b A B ↔
    Pack c b (A ∪ B) M ∧ opn M ⊆ A ∧ cls M ⊆ B := by
  classical
  rw [boards,mem_filter,mem_powerset]
  constructor
  · rintro ⟨h,hp⟩
    refine ⟨hp,?_,?_⟩
    · intro x hx
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      exact (mem_product.mp (h he)).1
    · intro y hy
      obtain ⟨e,he,rfl⟩ := mem_image.mp hy
      exact (mem_product.mp (h he)).2
  · rintro ⟨h,h1,h2⟩
    exact ⟨fun _ he => mem_product.mpr ⟨h1 (mem_opn he),h2 (mem_cls he)⟩,h⟩

theorem Pack.le_rect (h : Pack c b C M) (hl : opn M ⊆ A) (hr : cls M ⊆ B) :
    (Finset.card M) ≤ rect c b A B := by
  have hu : ends M ⊆ A ∪ B := union_subset_union hl hr
  exact le_sup (f := card) (board_iff.mpr ⟨h.restrict hu,hl,hr⟩)

theorem Pack.le (h : Pack c b A M) : (Finset.card M) ≤ rank c b A :=
  h.le_rect ((ends_left _).trans h.vertices) ((ends_right _).trans h.vertices)

theorem rect_max (c : Color) (b : Bool) (A B : V) :
    ∃ M, Pack c b (A ∪ B) M ∧ opn M ⊆ A ∧ cls M ⊆ B ∧ (Finset.card M) = rect c b A B := by
  have he : ∅ ∈ boards c b A B := by
    rw [board_iff]
    exact ⟨pack_empty _ _ _, by simp [opn], by simp [cls]⟩
  obtain ⟨M,hm,e⟩ := exists_mem_eq_sup _ ⟨_,he⟩ card
  obtain ⟨h,hl,hr⟩ := board_iff.mp hm
  exact ⟨M,h,hl,hr,e.symm⟩

theorem rank_max (c : Color) (b : Bool) (A : V) :
    ∃ M, Pack c b A M ∧ (Finset.card M) = rank c b A := by
  obtain ⟨M,h,_,_,e⟩ := rect_max c b A A
  rw [union_idempotent] at h
  exact ⟨M,h,e⟩

theorem rank_iff {n : ℕ} : n ≤ rank c b A ↔ ∃ M, Pack c b A M ∧ (Finset.card M) = n := by
  constructor
  · intro h
    obtain ⟨M,hm,e⟩ := rank_max c b A
    obtain ⟨N,hn,u⟩ := exists_subset_card_eq (h.trans e.ge)
    exact ⟨N,hm.sub hn,u⟩
  · rintro ⟨M,h,rfl⟩
    exact h.le

theorem rect_mono (c : Color) (b : Bool) (h : A ⊆ C) (h' : B ⊆ D) :
    rect c b A B ≤ rect c b C D := by
  obtain ⟨_,hm,hl,hr,e⟩ := rect_max c b A B
  exact e.ge.trans (hm.le_rect (hl.trans h) (hr.trans h'))

theorem rank_mono (c : Color) (b : Bool) (h : A ⊆ B) :
    rank c b A ≤ rank c b B := rect_mono _ _ h h

theorem rank_size (c : Color) (b : Bool) (A : V) : 2 * rank c b A ≤ (Finset.card A) := by
  obtain ⟨_,hm,e⟩ := rank_max c b A
  rw [← e]
  exact hm.size

theorem rank_cat (c : Color) (b : Bool) (h : Before A B) :
    rank c b A + rank c b B ≤ rank c b (A ∪ B) := by
  obtain ⟨M,hm,em⟩ := rank_max c b A
  obtain ⟨N,hn,en⟩ := rank_max c b B
  have u := (hm.cat hn h).le
  rw [card_union_of_disjoint (disjoint_edges (h.disjoint.mono hm.vertices hn.vertices)),em,en] at u
  exact u

theorem rank_pair {x y : ℤ} (hx : x ∈ A) (hy : y ∈ A) (hl : x < y)
    (hc : c x y = b) : 1 ≤ rank c b A := by
  simpa using (pack_one hx hy hl hc).le

theorem Shape.unique (h : Shape M) (he : e ∈ M) (hf : f ∈ M)
    (share : e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) : e = f := by
  have h1 : e.1 ≠ f.2 := fun eq =>
    disjoint_left.mp h.cross (mem_opn he) (eq.symm ▸ mem_cls hf)
  have h2 : f.1 ≠ e.2 := fun eq =>
    disjoint_left.mp h.cross (mem_opn hf) (eq.symm ▸ mem_cls he)
  by_contra hne
  rcases h.order e he f hf hne with H|H <;> omega

theorem Shape.erase (h : Shape M) (he : e ∈ M) :
    e.1 ∉ ends (M.erase e) ∧ e.2 ∉ ends (M.erase e) := by
  have aux (x : ℤ) (hx : x = e.1 ∨ x = e.2) : x ∉ ends (M.erase e) := by
    intro hx'
    rcases mem_union.mp hx' with hl|hr
    · obtain ⟨f,hf,heq⟩ := mem_image.mp hl
      obtain ⟨ne,hf⟩ := mem_erase.mp hf
      exact ne (h.unique hf he (by omega))
    · obtain ⟨f,hf,heq⟩ := mem_image.mp hr
      obtain ⟨ne,hf⟩ := mem_erase.mp hf
      exact ne (h.unique hf he (by omega))
  exact ⟨aux _ (Or.inl rfl),aux _ (Or.inr rfl)⟩

theorem Pack.drop (h : Pack c b A M) (x : ℤ) :
    ∃ N ⊆ M, Pack c b (A.erase x) N ∧ (Finset.card M) ≤ (Finset.card N)+1 := by
  by_cases hx : x ∈ ends M
  · obtain ⟨e,he,hx'⟩ : ∃ e ∈ M, e.1 = x ∨ e.2 = x := by
      rcases mem_union.mp hx with hl|hr
      · obtain ⟨e,he,hx'⟩ := mem_image.mp hl
        exact ⟨e,he,Or.inl hx'⟩
      · obtain ⟨e,he,hx'⟩ := mem_image.mp hr
        exact ⟨e,he,Or.inr hx'⟩
    refine ⟨M.erase e,erase_subset _ _,(h.sub (erase_subset _ _)).restrict ?_,?_⟩
    · have hn : x ∉ ends (M.erase e) := by
        rcases hx' with rfl|rfl
        · exact (h.erase he).1
        · exact (h.erase he).2
      intro y hy
      exact mem_erase.mpr ⟨ne_of_mem_of_not_mem hy hn,h.vertices (ends_sub (erase_subset _ _) hy)⟩
    · rw [card_erase_of_mem he]
      omega
  · exact ⟨M,Subset.rfl,h.restrict (fun _ hy => mem_erase.mpr
      ⟨ne_of_mem_of_not_mem hy hx,h.vertices hy⟩),by omega⟩

theorem rank_drop (c : Color) (b : Bool) (A : V) (x : ℤ) :
    rank c b A ≤ rank c b (A.erase x) + 1 := by
  obtain ⟨M,hm,em⟩ := rank_max c b A
  obtain ⟨N,_,hn,le⟩ := hm.drop x
  have := hn.le
  omega

theorem rank_insert (c : Color) (b : Bool) (A : V) (x : ℤ) :
    rank c b (insert x A) ≤ rank c b A + 1 := by
  have := rank_drop c b (insert x A) x
  have hu := rank_mono c b (show (insert x A).erase x ⊆ A by
    intro y hy
    simpa using (mem_insert.mp (mem_erase.mp hy).2).resolve_left (mem_erase.mp hy).1)
  omega

theorem before_union_left : Before (A ∪ B) C ↔ Before A C ∧ Before B C := by
  constructor
  · intro h
    exact ⟨h.sub subset_union_left Subset.rfl,h.sub subset_union_right Subset.rfl⟩
  · rintro ⟨h,g⟩ x hx
    exact (mem_union.mp hx).elim (h x) (g x)

theorem before_union_right : Before A (B ∪ C) ↔ Before A B ∧ Before A C := by
  constructor
  · intro h
    exact ⟨h.sub Subset.rfl subset_union_left,h.sub Subset.rfl subset_union_right⟩
  · rintro ⟨h,g⟩ x hx y hy
    exact (mem_union.mp hy).elim (h x hx y) (g x hx y)

theorem take_first (h : A.Nonempty) :
    ∃ x : ℤ, ∃ B : V, A = insert x B ∧ x ∉ B ∧ Before {x} B := by
  let x := A.min' h
  refine ⟨x,A.erase x,(insert_erase (A.min'_mem h)).symm, notMem_erase _ _,?_⟩
  intro z hz y hy
  obtain rfl := mem_singleton.mp hz
  have u : x ≤ y := A.min'_le _ (mem_erase.mp hy).2
  exact lt_of_le_of_ne u (mem_erase.mp hy).1.symm

theorem cut {m : ℕ} (h : m ≤ (Finset.card A)) :
    ∃ B C : V, A = B ∪ C ∧ Before B C ∧ (Finset.card B) = m := by
  induction m generalizing A with
  | zero => exact ⟨∅,A,by simp,by simp [Before],by simp⟩
  | succ m ih =>
    obtain ⟨x,R,rfl,hx,hl⟩ := take_first (A := A) (card_pos.mp (by omega))
    rw [card_insert_of_notMem hx] at h
    obtain ⟨B,C,rfl,hbc,hb⟩ := ih (A := R) (by omega)
    rw [mem_union,not_or] at hx
    refine ⟨insert x B,C, by simp, ?_, by rw [card_insert_of_notMem hx.1,hb]⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact (before_union_right.mp hl).2 _ (mem_singleton_self _)
    · exact hbc y hy

theorem split_card {l r : ℕ} (h : (Finset.card A) = l+r) :
    ∃ B C : V, A = B ∪ C ∧ Before B C ∧ (Finset.card B) = l ∧ (Finset.card C) = r := by
  obtain ⟨B,C,rfl,hb,he⟩ := cut (A := A) (show l ≤ (Finset.card A) by omega)
  rw [card_union_of_disjoint hb.disjoint] at h
  exact ⟨B,C,rfl,hb,he,by omega⟩

theorem pair_up (h : Before A B) (e : (Finset.card A) = (Finset.card B)) :
    ∃ M : Pairs, Shape M ∧ opn M = A ∧ cls M = B := by
  let f := A.orderEmbOfFin e
  let g := B.orderEmbOfFin rfl
  let M := univ.image fun i : Fin (Finset.card B) => (f i,g i)
  have lo : opn M = A := by
    ext x
    simp only [opn,M,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact orderEmbOfFin_mem A e i
    · intro hx
      obtain ⟨i,rfl⟩ : ∃ i, f i = x := by
        change x ∈ Set.range f
        rw [show Set.range f = ↑A from A.range_orderEmbOfFin e]
        exact hx
      exact ⟨_,⟨i,rfl⟩,rfl⟩
  have hi : cls M = B := by
    ext x
    simp only [cls,M,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact orderEmbOfFin_mem B rfl i
    · intro hx
      obtain ⟨i,rfl⟩ : ∃ i, g i = x := by
        change x ∈ Set.range g
        rw [show Set.range g = ↑B from B.range_orderEmbOfFin rfl]
        exact hx
      exact ⟨_,⟨i,rfl⟩,rfl⟩
  refine ⟨M,?_,lo,hi⟩
  constructor
  · intro w hw
    exact h _ (lo ▸ mem_opn hw) _ (hi ▸ mem_cls hw)
  · rw [lo,hi]
    exact h.disjoint
  · intro u hu v hv hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    rcases lt_trichotomy i j with hij|hij|hij
    · exact Or.inl ⟨f.strictMono hij,g.strictMono hij⟩
    · subst j; contradiction
    · exact Or.inr ⟨f.strictMono hij,g.strictMono hij⟩

def Clique (c : Color) (b : Bool) (A : V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x < y → c x y = b

theorem Clique.pack (h : Clique c b A) (m : Shape M) (he : ends M ⊆ A) :
    Pack c b A M :=
  ⟨m,he,fun _ hm => h _ (he (ends_left _ (mem_opn hm)))
    _ (he (ends_right _ (mem_cls hm))) (m.orient _ hm)⟩

theorem Clique.lower (h : Clique c b A) {k : ℕ} (le : 2*k ≤ (Finset.card A)) : k ≤ rank c b A := by
  obtain ⟨U,hU,hu⟩ := exists_subset_card_eq le
  rw [two_mul] at hu
  obtain ⟨B,C,rfl,hbc,hb,hc⟩ := split_card hu
  obtain ⟨M,hm,hl,hr⟩ := pair_up hbc (hb.trans hc.symm)
  have he : ends M = B ∪ C := by rw [ends,hl,hr]
  rw [← hb,← hl,hm.card_opn]
  exact (h.pack hm (he ▸ hU)).le

theorem clique_of_zero (h : rank c (!b) A = 0) : Clique c b A := by
  intro x hx y hy hl
  by_contra ne
  have hu : c x y = !b := by cases b <;> cases hxy : c x y <;> simp_all
  have := rank_pair hx hy hl hu
  omega

def mirror (c : Color) : Color := fun x y => c (-y) (-x)

def revV (A : V) : V := A.image Neg.neg

def revM (M : Pairs) : Pairs := M.image (fun e => (-e.2,-e.1))

@[simp] theorem mirror_twice (c : Color) : mirror (mirror c) = c := by
  funext x y; simp [mirror]

@[simp] theorem revV_mem : x ∈ revV A ↔ -x ∈ A := by
  simp [revV,neg_eq_iff_eq_neg]

@[simp] theorem revV_twice (A : V) : revV (revV A) = A := by ext; simp

@[simp] theorem revV_union (A B : V) : revV (A ∪ B) = revV A ∪ revV B :=
  image_union _ _

@[simp] theorem revV_singleton (x : ℤ) : revV {x} = {-x} := by simp [revV]

@[simp] theorem revV_card (A : V) : (Finset.card (revV A)) = (Finset.card A) := by
  exact card_image_of_injective _ neg_injective

theorem Before.rev (h : Before A B) : Before (revV B) (revV A) := by
  intro x hx y hy
  simpa using h _ (revV_mem.mp hy) _ (revV_mem.mp hx)

@[simp] theorem opn_rev (M : Pairs) : opn (revM M) = revV (cls M) := by
  simp [revM,revV,opn,cls,image_image,Function.comp_def]

@[simp] theorem cls_rev (M : Pairs) : cls (revM M) = revV (opn M) := by
  simp [revM,revV,opn,cls,image_image,Function.comp_def]

@[simp] theorem ends_rev (M : Pairs) : ends (revM M) = revV (ends M) := by
  simp [ends,union_comm]

theorem Pack.rev (h : Pack c b A M) : Pack (mirror c) b (revV A) (revM M) := by
  constructor
  · constructor
    · intro e he
      obtain ⟨e,he',rfl⟩ := mem_image.mp he
      exact neg_lt_neg (h.orient e he')
    · rw [opn_rev,cls_rev]
      exact disjoint_left.mpr fun x hx hy =>
        disjoint_left.mp h.cross (revV_mem.mp hy) (revV_mem.mp hx)
    · intro e he f hf hne
      obtain ⟨e,he',rfl⟩ := mem_image.mp he
      obtain ⟨f,hf',rfl⟩ := mem_image.mp hf
      rcases h.order e he' f hf' (by rintro rfl; contradiction) with t|t
      · exact Or.inr ⟨neg_lt_neg t.2,neg_lt_neg t.1⟩
      · exact Or.inl ⟨neg_lt_neg t.2,neg_lt_neg t.1⟩
  · rw [ends_rev]
    exact image_mono _ h.vertices
  · intro e he
    obtain ⟨e,he',rfl⟩ := mem_image.mp he
    simpa [mirror] using h.mono e he'

@[simp] theorem revM_card (M : Pairs) : (Finset.card (revM M)) = (Finset.card M) := by
  apply card_image_of_injective
  intro x y h
  simp at h
  exact Prod.ext h.2 h.1

theorem rect_rev_le (c : Color) (b : Bool) (A B : V) :
    rect c b A B ≤ rect (mirror c) b (revV B) (revV A) := by
  obtain ⟨M,h,hl,hr,e⟩ := rect_max c b A B
  rw [← e,← revM_card]
  apply h.rev.le_rect
  · rw [opn_rev]
    exact image_mono _ hr
  · rw [cls_rev]
    exact image_mono _ hl

@[simp] theorem rect_rev (c : Color) (b : Bool) (A B : V) :
    rect (mirror c) b (revV B) (revV A) = rect c b A B := by
  refine le_antisymm ?_ (rect_rev_le c b A B)
  simpa using rect_rev_le (mirror c) b (revV B) (revV A)

@[simp] theorem rank_rev (c : Color) (b : Bool) (A : V) :
    rank (mirror c) b (revV A) = rank c b A := rect_rev c b A A

variable {n u : ℕ}

def Out (c : Color) (b : Bool) (A : V) (x : ℤ) : Prop :=
  x ∈ A ∧ ∃ M, Pack c b A M ∧ (Finset.card M) = rank c b A ∧ x ∉ ends M ∧ Before (opn M) {x}

def Inp (c : Color) (b : Bool) (A : V) (x : ℤ) : Prop :=
  x ∈ A ∧ ∃ M, Pack c b A M ∧ (Finset.card M) = rank c b A ∧ x ∉ ends M ∧ Before {x} (cls M)

theorem Out.rev (h : Out c b A x) : Inp (mirror c) b (revV A) (-x) := by
  obtain ⟨hx,M,hm,hu,hn,ho⟩ := h
  exact ⟨by simpa using hx,revM M,hm.rev,by simpa using hu,
    by simpa using hn,by simpa using ho.rev⟩

theorem Pack.change {d : Color} (h : Pack c b A M)
    (he : ∀ i ∈ A, ∀ j ∈ A, i < j → d i j = c i j) : Pack d b A M :=
  ⟨h.toShape,h.vertices,fun e u =>
    (he _ (h.left u) _ (h.right u) (h.orient e u)).trans (h.mono e u)⟩

theorem Pack.last_change {v : ℤ} {d : Color} (h : Pack d b (insert v A) M)
    (hv : Before A {v}) (he : ∀ i ∈ A, ∀ j ∈ A, i < j → c i j = d i j)
    (hh : rank c b A < (Finset.card M)) : ∃ x, Out c b A x ∧ d x v = b := by
  have left (w : ℤ × ℤ) (hw : w ∈ M) : w.1 ∈ A := by
    rcases mem_insert.mp (h.left hw) with hq|hq
    · have ht := h.orient w hw
      rcases mem_insert.mp (h.right hw) with h'|h'
      · omega
      · have := hv _ h' _ (mem_singleton_self _)
        omega
    exact hq
  have hc : v ∈ cls M := by
    by_contra hnc
    have hs : ends M ⊆ A := ends_inside fun w hw =>
      ⟨left w hw,(mem_insert.mp (h.right hw)).resolve_left fun t => hnc (t ▸ mem_cls hw)⟩
    exact (not_le.mpr hh) ((h.restrict hs).change he).le
  obtain ⟨e,heM,rfl⟩ := mem_image.mp hc
  let N := M.erase e
  have hn := h.erase heM
  have hs : ends N ⊆ A := by
    intro x hx
    exact (mem_insert.mp (h.vertices (ends_sub (erase_subset _ _) hx))).resolve_left
      (ne_of_mem_of_not_mem hx hn.2)
  have hm : Pack c b A N := ((h.sub (erase_subset _ _)).restrict hs).change he
  have eq : (Finset.card N) = rank c b A := by
    have h1 := hm.le
    have h2 : (Finset.card N) = (Finset.card M) - 1 := card_erase_of_mem heM
    omega
  refine ⟨e.1,⟨left _ heM,N,hm,eq,hn.1,?_⟩,h.mono _ heM⟩
  intro x hx y hy
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
  have heq := mem_singleton.mp hy
  have hlt := hv _ (hm.right hf) _ (mem_singleton_self _)
  rcases h.order _ (mem_erase.mp hf).2 _ heM (mem_erase.mp hf).1 with t|t <;> omega

theorem pair_stack (hm : Pack c b A M) (hn : Pack c b B N)
    (h : Before A B) (hx : x ∈ A) (hy : y ∈ B) (hu : x ∉ ends M) (hv : y ∉ ends N)
    (hl : Before (opn M) {x}) (hr : Before {y} (cls N))
    (he : c x y = b) :
    (Finset.card M) + 1 + (Finset.card N) ≤ rank c b (A ∪ B) := by
  have xy := h x hx y hy
  have u := h.disjoint.mono (show ends M ⊆ A from hm.vertices) (show ends N ⊆ B from hn.vertices)
  have xB : x ∉ B := disjoint_left.mp h.disjoint hx
  have yA : y ∉ A := disjoint_left.mp h.disjoint.symm hy
  have e := pack_one (A := A ∪ B) (mem_union_left _ hx) (mem_union_right _ hy) xy he
  have du : Disjoint (ends M) (ends {(x,y)}) := by
    have : y ∉ ends M := fun hy => yA (hm.vertices hy)
    simp [ends,opn,cls] at hu this ⊢
    grind
  have dv : Disjoint (ends {(x,y)}) (ends N) := by
    have : x ∉ ends N := fun hx => xB (hn.vertices hx)
    simp [ends,opn,cls] at hv this ⊢
    grind
  have f := hm.stack e (by simpa [opn] using hl) (by
    simp only [cls,image_singleton]
    exact h.sub ((ends_right _).trans hm.vertices) (singleton_subset_iff.mpr hy)) du
  have dg : Disjoint (ends (M ∪ {(x,y)})) (ends N) := by
    rw [ends_union,disjoint_union_left];exact ⟨u,dv⟩
  have g := f.stack hn (by
    rw [opn_union,before_union_left]
    exact ⟨h.sub ((ends_left _).trans hm.vertices) ((ends_left _).trans hn.vertices),
      h.sub (by simp [opn,hx]) ((ends_left _).trans hn.vertices)⟩)
    (by rw [cls_union,before_union_left]; exact ⟨h.sub ((ends_right _).trans hm.vertices)
       ((ends_right _).trans hn.vertices),by simpa [cls] using hr⟩) dg
  have le := g.le
  rw [card_union_of_disjoint (disjoint_edges dg),card_union_of_disjoint (disjoint_edges du),
    card_singleton] at le
  simpa [union_assoc] using le

def Initial (P A : V) := P ⊆ A ∧ Before P (A \ P)

theorem initial_union (h : Before A B) : Initial A (A ∪ B) :=
  ⟨subset_union_left, h.sub Subset.rfl (by
    intro x hx
    exact (mem_union.mp (mem_sdiff.mp hx).1).resolve_left (mem_sdiff.mp hx).2)⟩

theorem Initial.restrict (h : Initial A C) (hab : A ⊆ B) (hbc : B ⊆ C) :
    Initial A B := ⟨hab,h.2.sub Subset.rfl (sdiff_subset_sdiff hbc Subset.rfl)⟩

theorem Initial.subset (h : Initial A C) (g : Initial B C) (sz : (Finset.card A) ≤ (Finset.card B)) :
    A ⊆ B := by
  intro x hx
  by_contra hn
  have hb : B ⊆ A.erase x := by
    intro y hy
    refine mem_erase.mpr ⟨ne_of_mem_of_not_mem hy hn,?_⟩
    by_contra hn'
    exact (not_lt_of_ge (h.2 x hx y (mem_sdiff.mpr ⟨g.1 hy,hn'⟩)).le)
      (g.2 y hy x (mem_sdiff.mpr ⟨h.1 hx,hn⟩))
  have := card_le_card hb
  rw [card_erase_of_mem hx] at this
  have := card_pos.mpr (show A.Nonempty from ⟨x,hx⟩)
  omega

theorem Initial.eq (h : Initial A C) (g : Initial B C) (sz : (Finset.card A) = (Finset.card B)) :
    A = B := Subset.antisymm (h.subset g sz.le) (g.subset h sz.ge)

theorem initial_exists {j : ℕ} (h : j ≤ (Finset.card A)) : ∃ P, Initial P A ∧ (Finset.card P) = j := by
  obtain ⟨P,Q,rfl,hp,hq⟩ := cut h
  exact ⟨P,initial_union hp,hq⟩

theorem Initial.sum (h : Initial A C) : A ∪ (C \ A) = C :=
  union_sdiff_of_subset h.1

theorem Initial.len (h : Initial A C) : (Finset.card (C \ A)) + (Finset.card A) = (Finset.card C) :=
  card_sdiff_add_card_eq_card h.1

theorem revV_sub {X Y : V} (h : X ⊆ Y) : revV X ⊆ revV Y := image_mono _ h

variable {i j l p q z d k : ℕ} {U X Y Z : V}

def pre (U : V) (j : ℕ) : V :=
  Classical.choose (initial_exists (min_le_right j (Finset.card U)))

def suf (U : V) (j : ℕ) : V := U \ pre U j

theorem pre_ini (U : V) (i : ℕ) : Initial (pre U i) U :=
  (Classical.choose_spec (initial_exists (min_le_right i (Finset.card U)))).1

theorem pre_size (U : V) (i : ℕ) : (Finset.card (pre U i)) = min i (Finset.card U) :=
  (Classical.choose_spec (initial_exists (min_le_right i (Finset.card U)))).2

theorem pre_len (h : i ≤ (Finset.card U)) : (Finset.card (pre U i)) = i := (pre_size _ _).trans (min_eq_left h)

theorem suf_len (U : V) (i : ℕ) : (Finset.card (suf U i)) = (Finset.card U)-i := by
  have h := (pre_ini U i).len
  rw [pre_size] at h
  unfold suf
  omega

theorem pre_sub (U : V) (i : ℕ) : pre U i ⊆ U := (pre_ini U i).1

theorem pre_suf (U : V) (i : ℕ) : Before (pre U i) (suf U i) := (pre_ini U i).2

theorem pre_union (U : V) (i : ℕ) : pre U i ∪ suf U i = U := (pre_ini U i).sum

theorem pre_cut (U : V) (h : i ≤ j) : Initial (pre U i) (pre U j) :=
  (pre_ini U i).restrict ((pre_ini U i).subset (pre_ini U j)
    (by rw [pre_size,pre_size];omega)) (pre_sub _ _)

theorem Shape.paint (h : Shape M) (c : Color) (b : Bool) :
    ∃ R S : Pairs, R ⊆ M ∧ S ⊆ M ∧ Pack c b (ends M) R ∧
      Pack c (!b) (ends M) S ∧ Disjoint (opn R) (opn S) ∧ (Finset.card R) + (Finset.card S) = (Finset.card M) := by
  let pred := fun e : ℤ × ℤ => c e.1 e.2 = b
  let R := M.filter pred
  let S := M.filter fun e => ¬ pred e
  have hr : R ⊆ M := filter_subset _ _
  have hs : S ⊆ M := filter_subset _ _
  refine ⟨R,S,hr,hs,⟨h.sub hr,ends_sub hr,fun _ he => (mem_filter.mp he).2⟩,
    ⟨h.sub hs,ends_sub hs,?_⟩,?_,card_filter_add_card_filter_not pred⟩
  · intro e he
    have hn : c e.1 e.2 ≠ b := (mem_filter.mp he).2
    cases b <;> cases hh : c e.1 e.2 <;> simp_all only [Bool.not_true,Bool.not_false]
  · rw [disjoint_left]
    intro x hx hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨f,hf,hfe⟩ := mem_image.mp hy
    by_cases eq : e = f
    · subst f
      exact (mem_filter.mp hf).2 (mem_filter.mp he).2
    change f.1 = e.1 at hfe
    rcases h.order e (hr he) f (hs hf) eq with he|he <;> omega

theorem Pack.stack_eq (hm : Pack c b A M) (hn : Pack c b B N)
    (ho : Before (opn M) (opn N)) (hc : Before (cls M) (cls N))
    (hd : Disjoint (ends M) (ends N)) (hl : A ⊆ C) (hr : B ⊆ C) :
    Pack c b C (M ∪ N) ∧ (Finset.card (M ∪ N)) = (Finset.card M) + (Finset.card N) :=
  ⟨(hm.stack hn ho hc hd).enlarge (union_subset hl hr),card_union_of_disjoint (disjoint_edges hd)⟩

theorem opp_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

variable {v w : ℤ} {P : V}

variable {m t : ℕ}

def nodes (m : ℕ) : V := Ico 0 m

@[simp] theorem nodes_count (m : ℕ) : (Finset.card (nodes m)) = m := by
  simp [nodes,Int.card_Ico]

def idx (h : 0 < m) (x : ℤ) : Fin m :=
  if e : x.toNat < m then ⟨x.toNat,e⟩ else ⟨0,h⟩

theorem idx_of_node (h : 0 < m) (hx : x ∈ nodes m) : ((idx h x).val : ℤ) = x := by
  obtain ⟨a,b⟩ := mem_Ico.mp hx
  have u : x.toNat < m := by omega
  simp [idx,u,Int.toNat_of_nonneg a]

theorem idx_lt (h : 0 < m) (hx : x ∈ nodes m) (hy : y ∈ nodes m) :
    idx h x < idx h y ↔ x < y := by
  have := idx_of_node h hx
  have := idx_of_node h hy
  omega

def Forces (m u t : ℕ) : Prop :=
  ∀ g : Fin m × Fin m → Bool, ∃ (b : Bool) (M : Finset (Fin m × Fin m)),
    M.card = (if b then u else t) ∧ (∀ e ∈ M, e.1 < e.2) ∧
    (∀ e ∈ M, ∀ f ∈ M, e ≠ f →
      e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) ∧
    (∀ e ∈ M, ∀ f ∈ M, e.1 < f.1 → e.2 ≤ f.2) ∧
    (∀ e ∈ M, g e = b)

theorem force_of_rank (h : 0 < m)
    (bound : ∀ c : Color, u ≤ rank c true (nodes m) ∨ t ≤ rank c false (nodes m)) :
    Forces m u t := by
  intro g
  let d := fun e : ℤ × ℤ => (idx h e.1,idx h e.2)
  let c : Color := fun i j => g (idx h i,idx h j)
  obtain ⟨b,M,hm,em⟩ : ∃ (b : Bool) (M : Pairs), Pack c b (nodes m) M ∧ (Finset.card M) = (if b then u else t) := by
    rcases bound c with l|l
    · exact ⟨true,rank_iff.mp l⟩
    · exact ⟨false,rank_iff.mp l⟩
  have inj {x y} (hx : x ∈ nodes m) (hy : y ∈ nodes m)
      (eq : idx h x = idx h y) : x = y := by
    rw [← idx_of_node h hx,← idx_of_node h hy,eq]
  refine ⟨b,M.image d,?_,?_,?_,?_,?_⟩
  · refine (card_image_of_injOn ?_).trans em
    intro e he f hf eq
    exact Prod.ext (inj (hm.left he) (hm.left hf) (congrArg Prod.fst eq))
      (inj (hm.right he) (hm.right hf) (congrArg Prod.snd eq))
  · intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact (idx_lt h (hm.left he) (hm.right he)).mpr (hm.orient e he)
  · intro a ha z hz ne
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
    have ui := hm.unique he hf
    exact ⟨fun eq => ne (congrArg d (ui (Or.inl (inj (hm.left he) (hm.left hf) eq)))),
      fun eq => ne (congrArg d (ui (Or.inr (Or.inl (inj (hm.left he) (hm.right hf) eq))))),
      fun eq => ne (congrArg d (ui (Or.inr (Or.inr (Or.inl (inj (hm.right he) (hm.left hf) eq)))))),
      fun eq => ne (congrArg d (ui (Or.inr (Or.inr (Or.inr (inj (hm.right he) (hm.right hf) eq))))))⟩
  · intro a ha z hz lt
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
    have ll := (idx_lt h (hm.left he) (hm.left hf)).mp lt
    apply le_of_lt
    apply (idx_lt h (hm.right he) (hm.right hf)).mpr
    rcases hm.order e he f hf (by rintro rfl;omega) with t|t <;> omega
  · intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact hm.mono e he

end

end CarlNonNestedRadical

namespace CarlNonNestedRadical

open Finset

noncomputable section

variable {A H L Z : V} {M N : Pairs} {c : Color} {b : Bool}

theorem extend_cover (ha : A = H ∪ L) (hl : Before H L) (az : Before A Z)
    (n : Pack c b (A ∪ Z) N) (nl : opn N ⊆ L) (nz : cls N ⊆ Z)
    (m : Pack c b (H ∪ opn N) M) (mh : opn M ⊆ H) :
    ∃ K, Pack c b (A ∪ Z) K ∧ opn K ⊆ A ∧
        (ends M ∩ H).card + N.card ≤ (ends K ∩ A).card := by
  have hA : H ⊆ A := ha.symm ▸ subset_union_left
  have lA : L ⊆ A := ha.symm ▸ subset_union_right
  have ma : ends M ⊆ A := m.vertices.trans (union_subset hA (nl.trans lA))
  let E := N.filter (fun x => x.1 ∉ ends M)
  have sub : E ⊆ N := filter_subset _ _
  have el : opn E ⊆ L := (opn_sub sub).trans nl
  have ez : cls E ⊆ Z := (cls_sub sub).trans nz
  have dis : Disjoint (ends M) (ends E) := by
    refine disjoint_union_right.mpr ⟨?_,az.disjoint.mono ma ez⟩
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp he).2 hx
  have joint := m.stack_eq (C := A ∪ Z) (n.sub sub) (hl.sub mh el)
    (az.sub ((ends_right _).trans ma) ez) dis
    ((union_subset hA (nl.trans lA)).trans subset_union_left) Subset.rfl
  have all : opn N ⊆ ends (M ∪ E) := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    by_cases mem : e.1 ∈ ends M
    · exact ends_sub subset_union_left mem
    · exact ends_left _ (mem_opn (mem_union_right _ (mem_filter.mpr ⟨he,mem⟩)))
  refine ⟨M ∪ E,joint.1,?_,?_⟩
  · rw [opn,image_union]
    exact union_subset (mh.trans hA) (el.trans lA)
  have fit : (ends M ∩ H) ∪ opn N ⊆ ends (M ∪ E) ∩ A :=
    union_subset (subset_inter (inter_subset_left.trans (ends_sub subset_union_left))
      (inter_subset_right.trans hA)) (subset_inter all (nl.trans lA))
  have cnt := card_le_card fit
  rw [card_union_of_disjoint (hl.disjoint.mono inter_subset_right nl),n.card_opn] at cnt
  exact cnt

theorem cover_or_match {A Z : V} (c : Color) (b : Bool) (az : Before A Z) :
    (∃ M, Pack c b (A ∪ Z) M ∧ opn M ⊆ A ∧ M.card = Z.card) ∨
    (∃ N, Pack c (!b) (A ∪ Z) N ∧ opn N ⊆ A ∧
      A.card < (ends N ∩ A).card + Z.card) := by
  by_cases small : Z.card ≤ A.card
  · by_cases empty : Z.card = 0
    · exact Or.inl ⟨∅,pack_empty _ _ _,by simp [opn],by simp [empty]⟩
    obtain ⟨H,L,ha,hl,hs⟩ := cut (A := A)
      (show A.card-Z.card ≤ A.card by omega)
    have len : A.card = H.card + L.card := by
      rw [ha,card_union_of_disjoint hl.disjoint]
    have hA : H ⊆ A := ha.symm ▸ subset_union_left
    have lA : L ⊆ A := ha.symm ▸ subset_union_right
    obtain ⟨P,sh,op,cl⟩ := pair_up (az.sub lA Subset.rfl) (by omega)
    have pp : ends P ⊆ A ∪ Z := by
      rw [ends,op,cl]
      exact union_subset_union lA Subset.rfl
    obtain ⟨R,N,rp,np,red,blue,d,tot⟩ := sh.paint c b
    have rl : opn R ⊆ L := op ▸ opn_sub rp
    have rz : cls R ⊆ Z := cl ▸ cls_sub rp
    have nl : opn N ⊆ L := op ▸ opn_sub np
    have nz : cls N ⊆ Z := cl ▸ cls_sub np
    have fit : H ∪ opn N ⊆ A := union_subset hA (nl.trans lA)
    rw [← sh.card_cls,cl] at tot
    have recurs := cover_or_match c b (hl.sub Subset.rfl nl)
    rcases recurs with ⟨M,m,mh,ms⟩ | ⟨M,m,mh,ms⟩
    · left
      have ma : ends M ⊆ A := m.vertices.trans fit
      have sep : Disjoint (ends M) (ends R) := by
        refine disjoint_union_right.mpr ⟨?_,az.disjoint.mono ma rz⟩
        exact (disjoint_union_left.mpr ⟨hl.disjoint.mono_right rl,d.symm⟩).mono_left m.vertices
      obtain ⟨joint,num⟩ := m.stack_eq (C := A ∪ Z) red (hl.sub mh rl)
        (az.sub ((ends_right _).trans ma) rz) sep (fit.trans subset_union_left) pp
      refine ⟨M ∪ R,joint,?_,?_⟩
      · rw [opn,image_union]
        exact union_subset (mh.trans hA) (rl.trans lA)
      rw [blue.card_opn] at ms
      omega
    · right
      obtain ⟨K,kp,ko,sz⟩ := extend_cover ha hl az (blue.enlarge pp) nl nz m mh
      refine ⟨K,kp,ko,?_⟩
      rw [blue.card_opn] at ms
      omega
  · exact Or.inr ⟨∅,pack_empty _ _ _,by simp [opn],by omega⟩
termination_by A.card
decreasing_by omega

variable {r n u : ℕ}

def Wins (c : Color) (b : Bool) (A Z : V) (r : ℕ) : Prop :=
    (∃ M, Pack c b (A ∪ Z) M ∧ opn M ⊆ A ∧ r ≤ M.card) ∨
    (∃ N, Pack c (!b) (A ∪ Z) N ∧ opn N ⊆ A ∧
      A.card < (ends N ∩ A).card + r)

theorem wins_wide (c : Color) (b : Bool) (az : Before A Z) (wide : r ≤ Z.card) :
    Wins c b A Z r := by
  obtain ⟨E,F,z,_,es⟩ := cut wide
  have ez : E ⊆ Z := z.symm ▸ subset_union_left
  have incl : A ∪ E ⊆ A ∪ Z := union_subset_union Subset.rfl ez
  rcases cover_or_match c b (az.sub Subset.rfl ez) with
    ⟨M,m,om,ms⟩ | ⟨N,n,on',ns⟩
  · exact Or.inl ⟨M,m.enlarge incl,om,by omega⟩
  · exact Or.inr ⟨N,n.enlarge incl,on',by omega⟩

def coverage (c : Color) (b : Bool) (A Z : V) : ℕ :=
  (boards c b A (A ∪ Z)).sup (fun M => (ends M ∩ A).card)

theorem Pack.le_coverage (m : Pack c b (A ∪ Z) M) (op : opn M ⊆ A) :
    (ends M ∩ A).card ≤ coverage c b A Z := by
  exact le_sup (f := fun K => (ends K ∩ A).card)
    (board_iff.mpr ⟨m.enlarge subset_union_right,op,(ends_right _).trans m.vertices⟩)

theorem coverage_max (c : Color) (b : Bool) (A Z : V) :
    ∃ M, Pack c b (A ∪ Z) M ∧ opn M ⊆ A ∧
       (ends M ∩ A).card = coverage c b A Z := by
  have he : ∅ ∈ boards c b A (A ∪ Z) := by
    rw [board_iff]
    exact ⟨pack_empty _ _ _,by simp [opn],by simp [cls]⟩
  obtain ⟨M,hm,e⟩ := exists_mem_eq_sup _ ⟨_,he⟩ (fun K => (ends K ∩ A).card)
  obtain ⟨m,o,_⟩ := board_iff.mp hm
  exact ⟨M,m.restrict (m.vertices.trans (union_subset subset_union_left Subset.rfl)),
    o,e.symm⟩

theorem starts_max (c : Color) (b : Bool) (A Z : V) :
    ∃ M, Pack c b (A ∪ Z) M ∧ opn M ⊆ A ∧
       M.card = rect c b A (A ∪ Z) := by
  obtain ⟨M,m,o,_,e⟩ := rect_max c b A (A ∪ Z)
  exact ⟨M,m.restrict (m.vertices.trans (union_subset subset_union_left Subset.rfl)),
    o,e⟩

theorem wins_iff : Wins c b A Z r ↔
    r ≤ rect c b A (A ∪ Z) ∨ A.card < coverage c (!b) A Z + r := by
  constructor
  · rintro (⟨_,m,op,h⟩|⟨_,m,op,h⟩)
    · exact Or.inl (h.trans (m.le_rect op ((ends_right _).trans m.vertices)))
    · exact Or.inr (by have := m.le_coverage op; omega)
  · rintro (h|h)
    · obtain ⟨M,m,o,e⟩ := starts_max c b A Z
      exact Or.inl ⟨M,m,o,by omega⟩
    · obtain ⟨M,m,o,e⟩ := coverage_max c (!b) A Z
      exact Or.inr ⟨M,m,o,by omega⟩

theorem Shape.cover_count (h : Shape M) (V' : V)
    (cover : ∀ e ∈ M, e.1 ∈ V' ∨ e.2 ∈ V') :
    M.card ≤ (ends M ∩ V').card := by
  let p : ℤ × ℤ → ℤ := fun e => if e.1 ∈ V' then e.1 else e.2
  have sub : M.image p ⊆ ends M ∩ V' := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    unfold p
    split_ifs with hx
    · exact mem_inter.mpr ⟨ends_left M (mem_opn he),hx⟩
    · exact mem_inter.mpr ⟨ends_right M (mem_cls he),(cover e he).resolve_left hx⟩
  have inj : Set.InjOn p M := by
    intro e he f hf eq
    apply h.unique he hf
    unfold p at eq
    split_ifs at eq <;> tauto
  rw [← card_image_of_injOn inj]
  exact card_le_card sub

theorem skip_rows (az : Before A Z) (no : rect c b A (A ∪ Z) < r) :
    A.card+Z.card+1 ≤ 2*r+coverage c (!b) A Z ∨
    A.card < coverage c (!b) A Z+r := by
  by_cases enough : r ≤ Z.card
  · have h := (wins_iff.mp (wins_wide c b az enough)).resolve_left no.not_ge
    exact Or.inr h
  by_cases fit : r ≤ A.card + Z.card
  · obtain ⟨H,L,h,hl,len⟩ := cut (A := A)
      (show A.card+Z.card-r ≤ A.card by omega)
    have size : A.card = H.card + L.card := by rw [h,card_union_of_disjoint hl.disjoint]
    have hs : H ⊆ A := h.symm ▸ subset_union_left
    have ls : L ⊆ A := h.symm ▸ subset_union_right
    have f : Before H (L ∪ Z) := before_union_right.mpr ⟨hl,az.sub hs Subset.rfl⟩
    have e : (L ∪ Z).card = r := by
      rw [card_union_of_disjoint (az.disjoint.mono_left ls)]
      omega
    have all : H ∪ (L ∪ Z) = A ∪ Z := by rw [h,union_assoc]
    have z := wins_wide c b f e.ge
    rcases z with ⟨M,m,o,g⟩ | ⟨M,m,o,g⟩
    · have h1 := m.le_rect (o.trans hs) ((ends_right _).trans m.vertices)
      rw [all] at h1
      omega
    · rw [all] at m
      have w := (card_le_card (inter_subset_inter (Subset.rfl : ends M ⊆ ends M) hs)).trans
        (m.le_coverage (o.trans hs))
      omega
  · omega

variable {U X Y : V} {k : ℕ}

end

end CarlNonNestedRadical

namespace CarlNonNestedRadical

open Finset

noncomputable section

variable {X U Y Z A : V} {c : Color} {b : Bool} {M N : Pairs} {k n u r t d : ℕ}

theorem transfer_start (xu : Before X U) (uy : Before U Y) (xy : Before X Y)
    (m : Pack c b (U ∪ Y) M) (my : cls M ⊆ Y) :
    rect c b X (X ∪ (U \ ends M)) + M.card ≤ rank c b (X ∪ (U ∪ Y)) := by
  obtain ⟨N,f,o,l⟩ := starts_max c b X (U \ ends M)
  have d : Disjoint (X ∪ (U \ ends M)) (ends M) :=
    disjoint_union_left.mpr
      ⟨(before_union_right.mpr ⟨xu,xy⟩).disjoint.mono Subset.rfl m.vertices,
        sdiff_disjoint⟩
  obtain ⟨j,e⟩ := f.stack_eq m
    ((before_union_right.mpr ⟨xu,xy⟩).sub o ((ends_left _).trans m.vertices))
    ((before_union_left.mpr ⟨xy,uy.sub sdiff_subset Subset.rfl⟩).sub
      ((ends_right _).trans f.vertices) my)
    (d.mono f.vertices Subset.rfl)
    (union_subset_union Subset.rfl (sdiff_subset.trans subset_union_left)) subset_union_right
  rw [← l,← e]
  exact j.le

theorem Pack.hole_sum (m : Pack c b (U ∪ Y) M) (uy : Before U Y) :
    (U \ ends M).card + (Y \ ends M).card + 2*M.card = U.card + Y.card := by
  have l := card_sdiff_add_card_eq_card m.vertices
  rw [m.card_ends,card_union_of_disjoint uy.disjoint,union_sdiff_distrib,
    card_union_of_disjoint (uy.disjoint.mono sdiff_subset sdiff_subset)] at l
  exact l

theorem coverage_widen (c : Color) (b : Bool) (X : V) (s : Z ⊆ U) :
    coverage c b X Z ≤ coverage c b X U := by
  obtain ⟨M,m,o,t⟩ := coverage_max c b X Z
  rw [← t]
  exact (m.enlarge (union_subset_union Subset.rfl s)).le_coverage o

theorem Pack.internal_charge (m : Pack c b A M) (Y : V) :
    (Y ∩ ends M).card ≤ M.card + rank c b Y := by
  let L := M.filter (fun q => q.1 ∈ Y ∧ q.2 ∈ Y)
  have lm : L ⊆ M := filter_subset _ _
  have ln : L.card ≤ rank c b Y :=
    ((m.sub lm).restrict (ends_inside (fun _ h => (mem_filter.mp h).2))).le
  have count := (m.sub (sdiff_subset : M \ L ⊆ M)).toShape.cover_count
    (ends M \ Y) (by
      intro e he
      obtain ⟨h,hn⟩ := mem_sdiff.mp he
      by_cases hy : e.1 ∈ Y
      · exact Or.inr (mem_sdiff.mpr ⟨ends_right M (mem_cls h),
          fun j => hn (mem_filter.mpr ⟨h,hy,j⟩)⟩)
      · exact Or.inl (mem_sdiff.mpr ⟨ends_left M (mem_opn h),hy⟩))
  have a := count.trans (card_le_card inter_subset_right)
  have p := card_sdiff_add_card_eq_card lm
  have w := card_sdiff_add_card_inter (ends M) Y
  rw [m.card_ends,inter_comm] at w
  omega

theorem tail_max (c : Color) (b : Bool) (U Y : V) :
    ∃ M, Pack c b (U ∪ Y) M ∧ cls M ⊆ Y ∧
      (Y ∩ ends M).card = coverage (mirror c) b (revV Y) (revV U) := by
  obtain ⟨N,h,s,g⟩ := coverage_max (mirror c) b (revV Y) (revV U)
  refine ⟨revM N,by simpa [union_comm] using h.rev,by simpa using revV_sub s,?_⟩
  have eq : Y ∩ ends (revM N) = revV (ends N ∩ revV Y) := by
    ext z
    simp [and_comm]
  rw [eq,revV_card,g]

theorem sliding_side (xu : Before X U) (uy : Before U Y) (xy : Before X Y)
    (no : rank c b (X ∪ (U ∪ Y)) < k) :
    X.card + U.card + coverage (mirror c) b (revV Y) (revV U) + 1 ≤
      k + max k (rank c b Y + U.card) + coverage c (!b) X U := by
  obtain ⟨M,m,my,w⟩ := tail_max c b U Y
  have ord := transfer_start xu uy xy m my
  have wo := m.internal_charge Y
  have holes := m.hole_sum uy
  have d := card_sdiff_add_card_inter Y (ends M)
  have l := coverage_widen c (!b) X (show U \ ends M ⊆ U from sdiff_subset)
  have flag := skip_rows (c := c) (b := b) (r := k-M.card)
    (Z := U \ ends M) (xu.sub Subset.rfl sdiff_subset) (by omega)
  omega

theorem sliding (xu : Before X U) (uy : Before U Y) (xy : Before X Y)
    (no : rank c b (X ∪ (U ∪ Y)) < k)
    (no' : rank c (!b) (X ∪ (U ∪ Y)) < t) :
    X.card + 2*U.card + Y.card + 2 ≤
      k + max k (rank c b Y + U.card) + t + max t (rank c (!b) X + U.card) := by
  have due := sliding_side xu uy xy no
  have rev := (rank_rev c (!b) (X ∪ (U ∪ Y))).trans_lt no'
  rw [revV_union,revV_union,union_comm (revV U),union_comm (revV X),union_assoc] at rev
  have back := sliding_side uy.rev xu.rev xy.rev rev
  rw [revV_card,revV_card,rank_rev,mirror_twice,revV_twice,revV_twice,Bool.not_not] at back
  omega

theorem sliding_cross (xu : Before X U) (uy : Before U Y) (xy : Before X Y)
    (no : rank c b (X ∪ (U ∪ Y)) < k)
    (no' : rank c (!b) (X ∪ (U ∪ Y)) < t)
    (big : 2*(k+t) < X.card + 2*U.card + Y.card + 2) :
    t < rank c (!b) X + U.card ∨ k < rank c b Y + U.card := by
  have := sliding xu uy xy no no'
  omega

theorem three_intervals {i j : ℕ} (fit : i+j ≤ A.card) :
    ∃ U, A = pre A i ∪ (U ∪ suf A (i+j)) ∧ U.card = j ∧
      Before (pre A i) U ∧ Before U (suf A (i+j)) ∧ Before (pre A i) (suf A (i+j)) := by
  have g := pre_cut A (show i ≤ i+j by omega)
  refine ⟨pre A (i+j) \ pre A i,?_,?_,g.2,
    (pre_suf A (i+j)).sub sdiff_subset Subset.rfl,
    (pre_suf A (i+j)).sub g.1 Subset.rfl⟩
  · rw [← union_assoc,g.sum,pre_union]
  · have z := g.len
    rw [pre_len fit,pre_len (by omega : i ≤ A.card)] at z
    omega

theorem slide_index {i j : ℕ} (no : rank c b A < k) (no' : rank c (!b) A < t)
    (big : 2*(k+t) < A.card + j + 2) (fit : i+j ≤ A.card) :
    t < rank c (!b) (pre A i) + j ∨ k < rank c b (suf A (i+j)) + j := by
  obtain ⟨V,eq,l,xv,vy,xy⟩ := three_intervals fit
  have h := pre_len (by omega : i ≤ A.card)
  have h' := suf_len A (i+j)
  have w := sliding_cross xv vy xy (eq ▸ no : rank c b (pre A i ∪ (V ∪ suf A (i+j))) < k)
    (by rw [← eq];exact no') (by omega)
  rwa [l] at w

theorem slide_gap {j : ℕ} (no : rank c b A < k) (no' : rank c (!b) A < t)
    (big : 2*(k+t) < A.card + j + 2)
    (fit : j ≤ A.card) (pos : 0 < j) (lo : j ≤ k) (hi : j ≤ t) :
    ∃ X U Y, A = X ∪ (U ∪ Y) ∧ Before X U ∧ Before U Y ∧ Before X Y ∧
      U.card + 1 = j ∧ t < rank c (!b) X + j ∧ k < rank c b Y + j := by
  classical
  have fin := slide_index no no' big (show A.card-j+j ≤ A.card by omega)
  have zero := rank_size c b (suf A (A.card-j+j))
  rw [suf_len] at zero
  have ex : ∃ i : ℕ, t < rank c (!b) (pre A i) + j := ⟨A.card-j,by omega⟩
  let p := Nat.find ex
  have val : t < rank c (!b) (pre A p) + j := Nat.find_spec ex
  have size := rank_size c (!b) (pre A p)
  rw [pre_size] at size
  have mx : p ≤ A.card-j := Nat.find_min' ex (show t < rank c (!b) (pre A (A.card-j)) + j by omega)
  have prev := Nat.find_min ex (show p-1 < p by omega)
  have prior := slide_index no no' big (show p-1+j ≤ A.card by omega)
  obtain ⟨V,eq,len,xv,vy,xy⟩ := three_intervals (show p+(j-1) ≤ A.card by omega)
  rw [show p-1+j=p+(j-1) by omega] at prior
  exact ⟨_,V,_,eq,xv,vy,xy,by omega,val,prior.resolve_left prev⟩

def Opposite (c : Color) (A : V) (b : Bool) : Prop :=
  ∀ L R : V, A = L ∪ R → Before L R → 2 ≤ L.card → 2 ≤ R.card →
    rank c (!b) L < rank c b L ∧ rank c b R < rank c (!b) R

theorem rank_three (c : Color) (b : Bool) (xu : Before X U) (uy : Before U Y)
    (xy : Before X Y) :
    rank c b X + rank c b U + rank c b Y ≤ rank c b (X ∪ (U ∪ Y)) := by
  have f := rank_cat c b (before_union_right.mpr ⟨xu,xy⟩)
  have g := rank_cat c b uy
  omega

theorem Opposite.inner (h : Opposite c A b) (lo : 3*r+2 ≤ A.card)
    (red : rank c b A ≤ r) (blue : rank c (!b) A ≤ r) :
    ∃ U, U.card < A.card ∧ U.card + A.card = 4*r+2 ∧
      ∀ i, rank c i U + 2*A.card ≤ 7*r+1 := by
  let j := max 1 (4*r+3-A.card)
  have jb : 2*((r+1)+(r+1)) < A.card + j + 2 := by unfold j;omega
  have pos : 0 < j := by unfold j;omega
  have fit : j ≤ r+1 := by unfold j;omega
  obtain ⟨X,U,Y,eq,xu,uy,xy,len,rx,ry⟩ := slide_gap
    (Nat.lt_succ_of_le red) (Nat.lt_succ_of_le blue) jb (by omega) pos fit fit
  have xl := rank_size c (!b) X
  have yl := rank_size c b Y
  have xuy := before_union_right.mpr ⟨xu,xy⟩
  have uxy := before_union_left.mpr ⟨xy,uy⟩
  have sc := card_union_of_disjoint xu.disjoint
  have tc := card_union_of_disjoint uy.disjoint
  have left := (h _ _ eq xuy (by omega) (by omega)).1
  have right := (h _ _ (eq.trans (union_assoc _ _ _).symm) uxy (by omega) (by omega)).2
  have l := rank_three c b xu uy xy
  have t := rank_three c (!b) xu uy xy
  rw [← eq] at l t
  have lim : 1 < j := by omega
  have je : j+A.card=4*r+3 := by unfold j at *;omega
  refine ⟨U,by omega,by omega,?_⟩
  intro i
  by_cases same : i=b
  · rw [same];omega
  · rw [opp_of_ne same];omega

end

end CarlNonNestedRadical

namespace CarlNonNestedRadical

open Finset

noncomputable section

namespace Growth

variable {A B C : V} {c : Color} {b : Bool} {n r t : ℕ} {g : ℕ → ℕ}

def Cost (g : ℕ → ℕ) (r t : ℕ) := r + t + max r t + g (min r t)

def Price (g : ℕ → ℕ) (c : Color) (A : V) := Cost g (rank c true A) (rank c false A)

def Prior (g : ℕ → ℕ) (n : ℕ) :=
  ∀ d : Color, ∀ X : V, X.card < n → X.card ≤ Price g d X + 1

structure Rules (g : ℕ → ℕ) : Prop where
  add : ∀ r t, g r + g t ≤ g (r+t)
  descent : ∀ r u, u + 2*g r + 3 ≤ r → 2*r + g u < 5*g r + 8

theorem Rules.mono (h : Rules g) : Monotone g := by
  intro r t le
  have w := h.add r (t-r)
  rw [Nat.add_sub_of_le le] at w
  omega

theorem price_side (g : ℕ → ℕ) (c : Color) (A : V) (b : Bool) :
    Price g c A = Cost g (rank c b A) (rank c (!b) A) := by
  unfold Price Cost
  cases b <;> simp only [Bool.not_false,Bool.not_true,min_comm,max_comm,add_comm]

theorem Rules.cost_mono (h : Rules g) {i j : ℕ} (l : r ≤ i) (m : t ≤ j) :
    Cost g r t + (i-r) + (j-t) ≤ Cost g i j := by
  have e := h.mono (min_le_min l m)
  unfold Cost
  omega

theorem Rules.price_mono (h : Rules g) {d : Color}
    (f : ∀ i, rank d i B ≤ rank c i A) :
    Price g d B ≤ Price g c A := by
  unfold Price
  exact le_trans (by omega) (h.cost_mono (f true) (f false))

theorem port (hg : Rules g) (ht : Price g c A < A.card) (small : Prior g n)
    (sz : A.card+1 < n) : ∃ x, ∀ b : Bool, Out c b A x := by
  classical
  by_contra hn
  obtain ⟨v,hv⟩ : ∃ v : ℤ, Before A {v} := by
    by_cases hh : A.Nonempty
    · refine ⟨A.max' hh + 1,fun x hx y hy => ?_⟩
      have := mem_singleton.mp hy
      have := A.le_max' _ hx
      omega
    · rw [not_nonempty_iff_eq_empty.mp hh]
      exact ⟨0,by simp [Before]⟩
  have nv : v ∉ A := fun h => disjoint_left.mp hv.disjoint h (mem_singleton_self _)
  let d : Color := fun i j =>
    if j = v then (if Out c true A i then false else true) else c i j
  have he (i : ℤ) (_ : i ∈ A) (j : ℤ) (hj : j ∈ A) (_ : i < j) : c i j = d i j := by
    simp [d,ne_of_mem_of_not_mem hj nv]
  have bound (b : Bool) : rank d b (insert v A) ≤ rank c b A := by
    obtain ⟨_,hm,hm'⟩ := rank_max d b (insert v A)
    by_contra! h
    obtain ⟨x,hx,hd⟩ := hm.last_change hv he (h.trans_eq hm'.symm)
    by_cases t : Out c true A x
    · have hb : false = b := by simpa [d,t] using hd
      rw [← hb] at hx
      exact hn ⟨x,fun i => by cases i; exact hx; exact t⟩
    · have hb : true = b := by simpa [d,t] using hd
      rw [← hb] at hx
      exact t hx
  have good := small d (insert v A) (by rwa [card_insert_of_notMem nv])
  rw [card_insert_of_notMem nv] at good
  have := hg.price_mono bound
  omega

theorem in_port (hg : Rules g) (ht : Price g c A < A.card) (small : Prior g n)
    (sz : A.card+1 < n) : ∃ x, ∀ b : Bool, Inp c b A x := by
  obtain ⟨x,hx⟩ := port (c := mirror c) (A := revV A) hg
    (by simpa [Price] using ht) small (by simpa using sz)
  exact ⟨-x,fun i => by simpa using (hx i).rev⟩

structure Failure (g : ℕ → ℕ) (n : ℕ) (c : Color) (A : V) : Prop where
  rules : Rules g
  small : Prior g n
  size : A.card = n
  bad : Price g c A + 1 < A.card

theorem Failure.positive (h : Failure g n c A) (b : Bool) : 0 < rank c b A := by
  by_contra! h0
  have z : rank c (!(!b)) A = 0 := by rw [Bool.not_not];omega
  have f := h.bad
  rw [price_side g c A b] at f
  unfold Cost at f
  have hl := (clique_of_zero z).lower (k := rank c (!b) A+1) (by omega)
  omega

theorem Failure.large (h : Failure g n c A) : 5 ≤ A.card := by
  have e := h.bad
  unfold Price Cost at e
  have := h.positive true
  have := h.positive false
  omega

theorem Failure.rev (h : Failure g n c A) : Failure g n (mirror c) (revV A) :=
  ⟨h.rules,h.small,by simpa using h.size,by simpa [Price] using h.bad⟩

theorem Failure.no_same (h : Failure g n c (A ∪ B)) (ab : Before A B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) (b : Bool)
    (hl : rank c (!b) A ≤ rank c b A) (hr : rank c (!b) B ≤ rank c b B) :
    False := by
  have sz := card_union_of_disjoint ab.disjoint
  have hu := h.size
  have l := h.small c A (by omega)
  have r := h.small c B (by omega)
  have f := h.bad
  have h1 := rank_cat c b ab
  have h2 := rank_cat c (!b) ab
  have step := h.rules.cost_mono h1 h2
  have join : Price g c A + Price g c B ≤
      Cost g (rank c b A + rank c b B) (rank c (!b) A + rank c (!b) B) := by
    rw [price_side g c A b,price_side g c B b]
    unfold Cost
    rw [min_eq_right hl,min_eq_right hr,min_eq_right (Nat.add_le_add hl hr)]
    have := h.rules.add (rank c (!b) A) (rank c (!b) B)
    omega
  rw [← price_side g c (A ∪ B) b] at step
  obtain ⟨x,hx⟩ := port (c := c) (A := A) h.rules (by omega) h.small (by omega)
  obtain ⟨y,hy⟩ := in_port (c := c) (A := B) h.rules (by omega) h.small (by omega)
  obtain ⟨hxa,M,hm,em,ux,lx⟩ := hx (c x y)
  obtain ⟨hyb,N,hn,en,uy,ly⟩ := hy (c x y)
  have gain := pair_stack hm hn ab hxa hyb ux uy lx ly rfl
  by_cases e : c x y = b
  · rw [em,en,e] at gain; omega
  · rw [em,en,opp_of_ne e] at gain; omega

theorem Failure.unequal (h : Failure g n c C) (p : Initial A C)
    (lo : 2 ≤ A.card) (hi : A.card+2 ≤ C.card) (b : Bool) :
    rank c b A ≠ rank c (!b) A := by
  intro eq
  have hz := p.len
  have h' : Failure g n c (A ∪ (C \ A)) := by rw [p.sum];exact h
  rcases le_total (rank c (!b) (C \ A)) (rank c b (C \ A)) with v|v
  · exact h'.no_same p.2 lo (by omega) b eq.ge v
  · apply h'.no_same p.2 lo (by omega) (!b)
    · rw [Bool.not_not];exact eq.le
    · rw [Bool.not_not];exact v

theorem Failure.propagate (h : Failure g n c C) (a : Initial A C) (ha : A.card = 2)
    (b : Bool) (la : rank c (!b) A < rank c b A)
    (p : Initial B C) (lo : 2 ≤ B.card) (hi : B.card+2 ≤ C.card) :
    rank c (!b) B < rank c b B := by
  induction len : B.card using Nat.strong_induction_on generalizing B with
  | ind m ih =>
    by_cases eq : m = 2
    · rw [p.eq a (by omega)]
      exact la
    obtain ⟨D,g,hd⟩ := initial_exists (A := C) (show m-1 ≤ C.card by omega)
    have hD := g.subset p (by omega)
    have one : (B \ D).card = 1 := by
      have := card_sdiff_add_card_eq_card hD
      omega
    obtain ⟨x,hx⟩ := card_eq_one.mp one
    have ins : insert x D = B := by
      rw [← singleton_union,← hx,union_comm,union_sdiff_of_subset hD]
    have h1 := ih (m-1) (by omega) g (by omega) (by omega) hd
    have h2 := rank_mono c b hD
    have h3 := rank_insert c (!b) D x
    rw [ins] at h3
    have ne := h.unequal p lo hi b
    omega

theorem Failure.facing (h : Failure g n c A) : ∃ b, Opposite c A b := by
  have hsz := h.large
  obtain ⟨P,hp,sz⟩ := initial_exists (A := A) (show 2 ≤ A.card by omega)
  have ne := h.unequal hp sz.ge (by omega) true
  obtain ⟨b,hb⟩ : ∃ b, rank c (!b) P < rank c b P := by
    rcases ne.lt_or_gt with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  refine ⟨b,?_⟩
  rintro L R rfl hLR hl hr
  have eq := card_union_of_disjoint hLR.disjoint
  have ht := h.propagate hp sz b hb (initial_union hLR) hl (by omega)
  exact ⟨ht,lt_of_not_ge fun hn => h.no_same hLR hl hr b ht.le hn⟩

theorem opposite_rev (h : Opposite c A b) : Opposite (mirror c) (revV A) (!b) := by
  intro L R he hl ha hb
  have e : A = revV R ∪ revV L := by
    have := congrArg revV he
    simpa [union_comm] using this
  have H := h (revV R) (revV L) e hl.rev (by simpa using hb) (by simpa using ha)
  have eq (X : V) (b : Bool) : rank (mirror c) b X = rank c b (revV X) := by
    simpa using rank_rev c b (revV X)
  simp only [Bool.not_not,eq]
  exact H.symm

theorem Failure.le_opposite (h : Failure g n c A) (opp : Opposite c A b) :
    rank c b A ≤ rank c (!b) A := by
  have hs := h.large
  obtain ⟨L,R,rfl,hb,hl⟩ := cut (A := A) (show 2 ≤ A.card by omega)
  have hc := card_union_of_disjoint hb.disjoint
  obtain ⟨_,hr⟩ := opp L R rfl hb hl.ge (by omega)
  have sm := h.small c R (by have := h.size;omega)
  have hd := h.bad
  have hm := rank_mono c (!b) (show R ⊆ L ∪ R from subset_union_right)
  rw [price_side g c R b] at sm
  rw [price_side g c (L ∪ R) b] at hd
  unfold Cost at sm hd
  by_contra! lt
  have fg := h.rules.mono (min_le_min (hr.le.trans (hm.trans lt.le)) hm)
  omega

theorem Failure.impossible (h : Failure g n c A) : False := by
  obtain ⟨b,opp⟩ := h.facing
  have l := h.le_opposite opp
  have r := h.rev.le_opposite (opposite_rev opp)
  simp only [rank_rev,Bool.not_not] at r
  have eq := l.antisymm r
  have bad := h.bad
  rw [price_side g c A b,← eq] at bad
  unfold Cost at bad
  rw [min_self,max_self] at bad
  obtain ⟨U,lt,len,small⟩ := opp.inner (r := rank c b A) (by omega) le_rfl r
  let z := max (rank c true U) (rank c false U)
  have zle : z + 2*A.card ≤ 7*rank c b A + 1 := by
    unfold z
    have := small true
    have := small false
    omega
  have valid := h.small c U (lt.trans_eq h.size)
  have price := h.rules.cost_mono (show rank c true U ≤ z from le_max_left _ _)
    (show rank c false U ≤ z from le_max_right _ _)
  unfold Price at valid
  have bound : U.card ≤ Cost g z z + 1 := by omega
  unfold Cost at bound
  rw [min_self,max_self] at bound
  have dec := h.rules.descent (rank c b A) z (by omega)
  omega

theorem universal (hg : Rules g) (c : Color) (A : V) :
    A.card ≤ Price g c A + 1 := by
  induction len : A.card using Nat.strong_induction_on generalizing A c with
  | ind n ih =>
    have prior : Prior g n := fun d X e => by simpa using ih X.card e d X rfl
    rw [← len]
    exact le_of_not_gt fun h => Failure.impossible ⟨hg,prior,len,h⟩

def slope : ℝ := Real.sqrt 2 - 1

def slack (r : ℕ) : ℕ := ⌊1 + slope * ((r : ℝ) - 4)⌋₊

theorem slope_eq : slope*slope + 2*slope = 1 := by
  unfold slope
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem slope_lb : 2/5 < slope := by
  unfold slope
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2:ℝ)]

theorem slack_lower (r : ℕ) : slope * ((r:ℝ)-4) < slack r := by
  have := Nat.lt_floor_add_one (1 + slope * ((r:ℝ)-4))
  unfold slack
  linarith

theorem slack_upper {r : ℕ} (h : 0 < slack r) :
    (slack r : ℝ) ≤ 1 + slope * ((r:ℝ)-4) := by
  unfold slack at h ⊢
  exact Nat.floor_le (by
    by_contra! q
    have := Nat.floor_of_nonpos q.le
    omega)

theorem slack_step (r t : ℕ) : slack r + slack t ≤ slack (r+t) := by
  have s := slope_lb
  have le (a : ℕ) : (slack a : ℝ) ≤ slope * a := by
    by_cases pos : 0 < slack a
    · linarith [slack_upper pos]
    · rw [show slack a = 0 by omega,Nat.cast_zero]
      exact mul_nonneg (by linarith) (by positivity)
  by_cases pos : 0 < slack r + slack t
  · conv_rhs => unfold slack
    apply Nat.le_floor
    push_cast
    rcases Nat.add_pos_iff_pos_or_pos.mp pos with h|h
    · linarith [slack_upper h,le t]
    · linarith [slack_upper h,le r]
  · omega

theorem slack_descent (r u : ℕ) (fit : u+2*slack r+3 ≤ r) :
    2*r+slack u < 5*slack r+8 := by
  have low := slack_lower r
  have s := slope_lb
  by_cases pos : 0 < slack u
  · have w := slack_upper pos
    have l : (u:ℝ)+2*(slack r:ℝ)+3 ≤ r := by exact_mod_cast fit
    have e : (5+2*slope)*slope = 2+slope := by linarith [slope_eq]
    have p := mul_le_mul_of_nonneg_left l (show 0 ≤ slope by linarith)
    have q := mul_lt_mul_of_pos_left low (show 0 < 5+2*slope by linarith)
    rw [← mul_assoc,e] at q
    have result : 2*(r:ℝ)+slack u < 5*slack r+8 := by linarith
    exact_mod_cast result
  rw [show slack u = 0 by omega]
  by_cases small : r < 4
  · omega
  have q := mul_le_mul_of_nonneg_right s.le (show 0 ≤ (r:ℝ)-4 by
    have : (4:ℝ) ≤ r := by exact_mod_cast le_of_not_gt small
    linarith)
  have result : 2*(r:ℝ)+0 < 5*slack r+8 := by linarith
  exact_mod_cast result

theorem slack_rules : Rules slack := ⟨slack_step,slack_descent⟩

theorem global_rank (c : Color) (b : Bool) (A : V) :
    A.card ≤ rank c b A + rank c (!b) A + max (rank c b A) (rank c (!b) A) +
      slack (min (rank c b A) (rank c (!b) A)) + 1 := by
  have z := universal slack_rules c A
  rw [price_side _ _ _ b] at z
  exact z

end Growth

theorem radical_forces {u m t : ℕ} (ht : 1 ≤ t) (le : t ≤ u)
    (large : 2*u+t-1+⌊1+(Real.sqrt 2-1)*((t : ℝ)-5)⌋₊ ≤ m) :
    Forces m u t := by
  have same : Growth.slack (t-1) = ⌊1+(Real.sqrt 2-1)*((t : ℝ)-5)⌋₊ := by
    unfold Growth.slack Growth.slope
    rw [Nat.cast_sub ht,Nat.cast_one,show (t:ℝ)-1-4 = t-5 by ring]
  rw [← same] at large
  apply force_of_rank (by omega)
  intro c
  by_contra! h
  have z := Growth.global_rank c true (nodes m)
  rw [nodes_count,Bool.not_true] at z
  have b := Growth.slack_rules.mono (show min (rank c true (nodes m))
    (rank c false (nodes m)) ≤ t-1 by omega)
  omega

end

end CarlNonNestedRadical

theorem Conjectures.ArxivProblems.OrderedMatchingRadical : (by
  classical
  exact
    ∀ u t : ℕ, 1 ≤ t → t ≤ u → ∀ m : ℕ,
      2*u+t-1+⌊1+(Real.sqrt 2-1)*((t : ℝ)-5)⌋₊ ≤ m →
      ∀ g : Fin m × Fin m → Bool,
        ∃ (b : Bool) (M : Finset (Fin m × Fin m)),
          M.card = (if b then u else t) ∧ (∀ e ∈ M, e.1 < e.2) ∧
          (∀ e ∈ M, ∀ f ∈ M, e ≠ f →
            e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) ∧
          (∀ e ∈ M, ∀ f ∈ M, e.1 < f.1 → e.2 ≤ f.2) ∧
          (∀ e ∈ M, g e = b)) := by
  intro u t ht le m
  exact CarlNonNestedRadical.radical_forces ht le
