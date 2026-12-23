import Mathlib

/- Original proof for the non-nested Ramsey problem.
   Problem source: J. Barát, arXiv:2511.02892v1, Problem 1.1, following
   Barát, Gyárfás and Tóth, arXiv:2210.10135, Conjecture 2.5.
   Background and comparison: Flowers, PALOMAR-2026-12-18-000001 v1
   (sharp small rows and lifting). No community proof is imported.
   Compare also Atalay at github.com/serhattunaatalay1/non-nested-matching-ramsey,
   revision 7405ecc8a9062e793d4465faa0050a1f7b03a311.
   The two estimates here use matchings with restricted openings.
   Left and right extensions have separate witnesses. In the second
   estimate even the two colours on each outer interval are optimized
   independently. Only the rank inequalities are combined. -/

namespace CarlNonNestedBounds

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

theorem opn_sub (h : M ⊆ N) : opn M ⊆ opn N := image_mono Prod.fst h

theorem cls_sub (h : M ⊆ N) : cls M ⊆ cls N := image_mono Prod.snd h

theorem ends_sub (h : M ⊆ N) : ends M ⊆ ends N :=
  union_subset_union (opn_sub h) (cls_sub h)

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

theorem rank_cat (c : Color) (b : Bool) (h : Before A B) :
    rank c b A + rank c b B ≤ rank c b (A ∪ B) := by
  obtain ⟨M,hm,em⟩ := rank_max c b A
  obtain ⟨N,hn,en⟩ := rank_max c b B
  have u := (hm.cat hn h).le
  rw [card_union_of_disjoint (disjoint_edges (h.disjoint.mono hm.vertices hn.vertices)),em,en] at u
  exact u

theorem Shape.unique (h : Shape M) (he : e ∈ M) (hf : f ∈ M)
    (share : e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) : e = f := by
  have h1 : e.1 ≠ f.2 := fun eq =>
    disjoint_left.mp h.cross (mem_opn he) (eq.symm ▸ mem_cls hf)
  have h2 : f.1 ≠ e.2 := fun eq =>
    disjoint_left.mp h.cross (mem_opn hf) (eq.symm ▸ mem_cls he)
  by_contra hne
  rcases h.order e he f hf hne with H|H <;> omega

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

def Initial (P A : V) := P ⊆ A ∧ Before P (A \ P)

theorem initial_union (h : Before A B) : Initial A (A ∪ B) :=
  ⟨subset_union_left, h.sub Subset.rfl (by
    intro x hx
    exact (mem_union.mp (mem_sdiff.mp hx).1).resolve_left (mem_sdiff.mp hx).2)⟩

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

theorem revV_sub {X Y : V} (h : X ⊆ Y) : revV X ⊆ revV Y := image_mono _ h

variable {i j l p q z d k : ℕ} {U X Y Z : V}

theorem rect_cols (c : Color) (b : Bool) (A B : V) : rect c b A B ≤ (Finset.card B) := by
  obtain ⟨M,h,_,r,e⟩ := rect_max c b A B
  rw [← e,← h.card_cls]
  exact card_le_card r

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

end CarlNonNestedBounds

namespace CarlNonNestedBounds

open Finset

noncomputable section

variable {A B C D U X Y Z P Q : V} {c : Color} {b : Bool} {M N : Pairs}
  {x y a : ℤ} {i j k l m n d w t u E L : ℕ}

def mass (c : Color) (A : V) := rank c true A + rank c false A

theorem mass_cat (c : Color) (h : Before A B) :
    mass c A + mass c B ≤ mass c (A ∪ B) := by
  have := rank_cat c true h
  have := rank_cat c false h
  unfold mass;omega

theorem mass_low (c : Color) (A : V) : (Finset.card A) / 2 ≤ mass c A := by
  obtain ⟨X,Y,e,h,hx,hy⟩ := split_card (A := A) (l := (Finset.card A)/2) (r := (Finset.card A)-(Finset.card A)/2) (by omega)
  obtain ⟨Z,zy,zl⟩ := exists_subset_card_eq (show (Finset.card X) ≤ (Finset.card Y) by omega)
  obtain ⟨M,sh,o,u⟩ := pair_up (h.sub Subset.rfl zy) zl.symm
  obtain ⟨R,S,_,_,hr,hs,_,eq⟩ := sh.paint c true
  have sub : ends M ⊆ A := by rw [ends,o,u,e];exact union_subset_union Subset.rfl zy
  have le := (hr.enlarge sub).le
  have le' : (Finset.card S) ≤ rank c false A := (hs.enlarge sub).le
  have el := sh.card_opn
  rw [o] at el
  unfold mass;omega

theorem rect_join (c : Color) (b : Bool) (ac : Before A C) (bd : Before B D)
    (bc : Disjoint B C) : rect c b A B + rect c b C D ≤ rect c b (A ∪ C) (B ∪ D) := by
  obtain ⟨M,h,ma,mb,em⟩ := rect_max c b A B
  obtain ⟨N,g,nc,nd,en⟩ := rect_max c b C D
  have dd : Disjoint (opn M) (cls N) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact lt_asymm (h.orient _ he) (bd _ (mb (mem_cls he)) _ (nd hy))
  have de : Disjoint (ends M) (ends N) := by
    rw [ends,ends,disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨ac.disjoint.mono ma nc,dd⟩,bc.mono mb nc,bd.disjoint.mono mb nd⟩
  have u := h.stack g (ac.sub ma nc) (bd.sub mb nd) de
  have e := u.le_rect (A := A ∪ C) (B := B ∪ D)
    (by rw [opn_union];exact union_subset_union ma nc)
    (by rw [cls_union];exact union_subset_union mb nd)
  rwa [card_union_of_disjoint (disjoint_edges de),em,en] at e

theorem rect_three (c : Color) (b : Bool)
    (ac : Before A C) (ax : Before A X) (cx : Before C X)
    (bd : Before B D) (by' : Before B Y) (dy : Before D Y)
    (bc : Disjoint B C) (bx : Disjoint B X) (dx : Disjoint D X)
    (ao : A ⊆ P) (co : C ⊆ P) (xo : X ⊆ P) (be : B ⊆ Q) (de : D ⊆ Q) (ye : Y ⊆ Q) :
    rect c b A B + rect c b C D + rect c b X Y ≤ rect c b P Q :=
  (Nat.add_le_add_right (rect_join c b ac bd bc) _).trans
    ((rect_join c b (before_union_left.mpr ⟨ax,cx⟩) (before_union_left.mpr ⟨by',dy⟩)
      (disjoint_union_left.mpr ⟨bx,dx⟩)).trans
      (rect_mono c b (union_subset (union_subset ao co) xo) (union_subset (union_subset be de) ye)))

def both (c : Color) (X Y : V) := rect c true X Y + rect c false X Y

theorem both_at (c : Color) (X Y : V) (b : Bool) :
    both c X Y = rect c b X Y + rect c (!b) X Y := by
  cases b <;> simp [both,add_comm]

theorem both_low (c : Color) (ab : Before A B) (eq : (Finset.card A) = (Finset.card B)) : (Finset.card A) ≤ both c A B := by
  obtain ⟨M,sh,o,d⟩ := pair_up ab eq
  obtain ⟨R,S,r,s,hr,hs,_,e⟩ := sh.paint c true
  have l := hr.le_rect (opn_sub r) (cls_sub r)
  have u := hs.le_rect (opn_sub s) (cls_sub s)
  rw [o,d] at l u
  have eq' := sh.card_opn
  rw [o] at eq'
  exact eq'.le.trans (e.ge.trans (Nat.add_le_add l u))

end

end CarlNonNestedBounds

namespace CarlNonNestedBounds

open Finset

noncomputable section

variable {A B C D H P Q T X Y U V' : V} {c : Color} {b : Bool} {k n : ℕ}

theorem rect_two (c : Color) (ab : Before A B) :
    min (Finset.card A) (Finset.card B) ≤ rect c true A B + rect c false A B := by
  obtain ⟨X,xs,xe⟩ := exists_subset_card_eq (min_le_left (Finset.card A) (Finset.card B))
  obtain ⟨Y,ys,ye⟩ := exists_subset_card_eq (min_le_right (Finset.card A) (Finset.card B))
  have h := both_low c (ab.sub xs ys) (xe.trans ye.symm)
  rw [xe,both] at h
  exact h.trans (Nat.add_le_add (rect_mono _ _ xs ys) (rect_mono _ _ xs ys))

structure Starts (c : Color) (Q D X Y : V) : Prop where
  left : X ⊆ Q
  right : Y ⊆ Q
  dis : Disjoint X Y
  size : (Finset.card X) + (Finset.card Y) = (Finset.card Q)
  red : (Finset.card X) ≤ rect c true X D
  blue : (Finset.card Y) ≤ rect c false Y D

theorem choose_starts (c : Color) (qd : Before Q D) (le : (Finset.card Q) ≤ (Finset.card D)) :
    ∃ X Y, Starts c Q D X Y := by
  obtain ⟨Z,zd,ez⟩ := exists_subset_card_eq le
  obtain ⟨M,sh,op,cl⟩ := pair_up (qd.sub Subset.rfl zd) ez.symm
  obtain ⟨R,S,r,s,hr,hs,dis,e⟩ := sh.paint c true
  have m := sh.card_opn
  rw [op] at m
  have left := opn_sub r
  have right := opn_sub s
  rw [op] at left right
  refine ⟨opn R,opn S,left,right,dis,?_,?_,?_⟩
  · rw [hr.card_opn,hs.card_opn,e,m]
  · rw [hr.card_opn]
    exact hr.le_rect Subset.rfl ((cls_sub r).trans (by rw [cl];exact zd))
  · rw [hs.card_opn]
    exact hs.le_rect Subset.rfl ((cls_sub s).trans (by rw [cl];exact zd))

theorem rect_starts (c : Color) (b : Bool) (P Y : V) :
    ∃ F ⊆ P, (Finset.card F) = rect c b P Y ∧ rect c b P Y ≤ rect c b F Y := by
  obtain ⟨M,h,l,r,e⟩ := rect_max c b P Y
  exact ⟨opn M,l,h.card_opn.trans e,e.ge.trans (h.le_rect Subset.rfl r)⟩

theorem splice_three (hp : Before H P) (hq : Before H Q) (pq : Before P Q)
    (pd : Before P D) (qd : Before Q D) (xy : Disjoint X Y) (xq : X ⊆ Q) (yq : Y ⊆ Q)
    (rp : A ⊆ P) (fp : B ⊆ P) (rf : Disjoint A B) (c : Color) (b : Bool) :
    rect c b H A + rect c b B Y + rect c b X D ≤ rank c b ((H ∪ P) ∪ (Q ∪ D)) := by
  have sh : H ⊆ (H ∪ P) ∪ (Q ∪ D) := subset_union_left.trans subset_union_left
  have sp : P ⊆ (H ∪ P) ∪ (Q ∪ D) := subset_union_right.trans subset_union_left
  have sq : Q ⊆ (H ∪ P) ∪ (Q ∪ D) := subset_union_left.trans subset_union_right
  have sd : D ⊆ (H ∪ P) ∪ (Q ∪ D) := subset_union_right.trans subset_union_right
  exact rect_three c b (hp.sub Subset.rfl fp) (hq.sub Subset.rfl xq) (pq.sub fp xq)
    (pq.sub rp yq) (pd.sub rp Subset.rfl) (qd.sub yq Subset.rfl) rf
    (pq.disjoint.mono rp xq) xy.symm sh (fp.trans sp) (xq.trans sq) (rp.trans sp) (yq.trans sq) sd

theorem Starts.one_side (s : Starts c Q D X Y)
    (hp : Before H P) (pq : Before (H ∪ P) (Q ∪ D)) (qd : Before Q D) (le : (Finset.card P) ≤ (Finset.card H)) :
    (Finset.card H) + (Finset.card P) + 2*(Finset.card Q) + (rect c true P Y + rect c false P X) ≤
      2 * mass c ((H ∪ P) ∪ (Q ∪ D)) + 1 := by
  obtain ⟨R,rp,re,r⟩ := rect_starts c true P Y
  obtain ⟨B,bp,be,b⟩ := rect_starts c false P X
  let F := R ∪ B
  let A := P \ F
  have fp : F ⊆ P := union_subset rp bp
  have ap : A ⊆ P := sdiff_subset
  have af : Disjoint A F := sdiff_disjoint
  have ac : (Finset.card A) + (Finset.card F) = (Finset.card P) := card_sdiff_add_card_eq_card fp
  have fc : (Finset.card F) ≤ (Finset.card R) + (Finset.card B) := card_union_le _ _
  obtain ⟨K,L,eq,kl,ks,ls⟩ := split_card (A := H) (l := (Finset.card H)-(Finset.card A)) (r := (Finset.card A)) (by omega)
  rw [eq] at hp pq ⊢
  have ⟨kp,lp⟩ := before_union_left.mp hp
  have ⟨kq,lq⟩ := before_union_left.mp (before_union_left.mp pq).1
  have ⟨pw,pd⟩ := before_union_right.mp (before_union_left.mp pq).2
  have lw := (before_union_right.mp lq).1
  have red := splice_three lp lw pw pd qd s.dis s.left s.right ap rp
    (af.mono_right subset_union_left) c true
  have blue := splice_three lp lw pw pd qd s.dis.symm s.right s.left ap bp
    (af.mono_right subset_union_right) c false
  have pack := both_low c (lp.sub Subset.rfl ap) ls
  have left := mass_low c K
  have first : Before K ((L ∪ P) ∪ (Q ∪ D)) :=
    before_union_right.mpr ⟨before_union_right.mpr ⟨kl,kp⟩,kq⟩
  have sum := mass_cat c first
  rw [union_assoc K L P,union_assoc K (L ∪ P),card_union_of_disjoint kl.disjoint]
  have := s.size
  have := s.red
  have := s.blue
  unfold mass at *
  unfold both at pack
  omega

structure Finishes (c : Color) (H P U V' : V) : Prop where
  left : U ⊆ P
  right : V' ⊆ P
  dis : Disjoint U V'
  size : (Finset.card U) + (Finset.card V') = (Finset.card P)
  red : (Finset.card U) ≤ rect c true H U
  blue : (Finset.card V') ≤ rect c false H V'

theorem reverse_disjoint (h : Disjoint A B) : Disjoint (revV A) (revV B) :=
  disjoint_left.mpr fun _ hx hy => disjoint_left.mp h (revV_mem.mp hx) (revV_mem.mp hy)

theorem choose_finishes (c : Color) (hp : Before H P) (le : (Finset.card P) ≤ (Finset.card H)) :
    ∃ U V', Finishes c H P U V' := by
  obtain ⟨U,V',s⟩ := choose_starts (mirror c) hp.rev (by simpa using le)
  refine ⟨revV U,revV V',?_,?_,reverse_disjoint s.dis,?_,?_,?_⟩
  · simpa using revV_sub s.left
  · simpa using revV_sub s.right
  · simpa using s.size
  · simpa using s.red.trans (rect_rev_le (mirror c) true U (revV H))
  · simpa using s.blue.trans (rect_rev_le (mirror c) false V' (revV H))

theorem Finishes.other_side (s : Finishes c H P U V')
    (hp : Before H P) (pq : Before (H ∪ P) (Q ∪ D)) (qd : Before Q D) (le : (Finset.card Q) ≤ (Finset.card D)) :
    (Finset.card D) + (Finset.card Q) + 2*(Finset.card P) + (rect c true V' Q + rect c false U Q) ≤
      2 * mass c ((H ∪ P) ∪ (Q ∪ D)) + 1 := by
  have f : Starts (mirror c) (revV P) (revV H) (revV U) (revV V') :=
    ⟨revV_sub s.left,revV_sub s.right,reverse_disjoint s.dis,by simpa using s.size,
      by simpa using s.red,by simpa using s.blue⟩
  have sep : Before (revV D ∪ revV Q) (revV P ∪ revV H) := by
    simpa only [revV_union,union_comm] using pq.rev
  have h := f.one_side qd.rev sep hp.rev (by simpa using le)
  rw [union_comm (revV D) (revV Q),union_comm (revV P) (revV H),
    union_comm (revV Q ∪ revV D),← revV_union,← revV_union,← revV_union] at h
  simpa only [mass, revV_card, rank_rev, rect_rev] using h

theorem crossing_count (s : Finishes c H P U V') (t : Starts c Q D X Y)
    (pq : Before (H ∪ P) (Q ∪ D)) (mp : (Finset.card P) ≤ k) (mq : (Finset.card Q) ≤ k)
    (r : rank c true ((H ∪ P) ∪ (Q ∪ D)) ≤ k)
    (b : rank c false ((H ∪ P) ∪ (Q ∪ D)) ≤ k) :
    (Finset.card P) + (Finset.card Q) ≤ k + (rect c true P Y + rect c false P X) +
      (rect c true V' Q + rect c false U Q) := by
  have pw := (before_union_right.mp (before_union_left.mp pq).2).1
  have low₁ := rect_two c (pw.sub s.left t.right)
  have low₂ := rect_two c (pw.sub s.right t.left)
  have red : (Finset.card U) + (Finset.card X) ≤ k := by
    have g := rank_cat c true pq
    have l : (Finset.card U) ≤ rect c true (H ∪ P) (H ∪ P) := s.red.trans (rect_mono c true subset_union_left (s.left.trans subset_union_right))
    have d : (Finset.card X) ≤ rect c true (Q ∪ D) (Q ∪ D) := t.red.trans (rect_mono c true (t.left.trans subset_union_left) subset_union_right)
    unfold rank at g r;omega
  have blue : (Finset.card V') + (Finset.card Y) ≤ k := by
    have g := rank_cat c false pq
    have l : (Finset.card V') ≤ rect c false (H ∪ P) (H ∪ P) := s.blue.trans (rect_mono c false subset_union_left (s.right.trans subset_union_right))
    have d : (Finset.card Y) ≤ rect c false (Q ∪ D) (Q ∪ D) := t.blue.trans (rect_mono c false (t.right.trans subset_union_left) subset_union_right)
    unfold rank at g b;omega
  have ll := rect_mono c true s.left (Subset.rfl : Y ⊆ Y)
  have lr := rect_mono c false (Subset.rfl : U ⊆ U) t.right
  have rl := rect_mono c true (Subset.rfl : V' ⊆ V') t.left
  have rr := rect_mono c false s.right (Subset.rfl : X ⊆ X)
  have := s.size
  have := t.size
  omega

end

end CarlNonNestedBounds

namespace CarlNonNestedBounds

open Finset

noncomputable section

variable {A B C D H K L P Q T W Z X Y U V' : V} {c : Color} {b : Bool}
  {k n m p q t u w e i j r s : ℕ}

theorem choose_rows (c : Color) (b : Bool) (le : k ≤ rect c b P Y) :
    ∃ F ⊆ P, (Finset.card F) = k ∧ k ≤ rect c b F Y := by
  obtain ⟨M,h,l,r,a⟩ := rect_max c b P Y
  obtain ⟨N,sub,sz⟩ := exists_subset_card_eq (le.trans a.ge)
  exact ⟨opn N,(opn_sub sub).trans l,(h.sub sub).card_opn.trans sz,
    sz.ge.trans ((h.sub sub).le_rect Subset.rfl ((cls_sub sub).trans r))⟩

theorem Starts.reserve (g : Starts c Q D X Y)
    (hp : Before H P) (pq : Before (H ∪ P) (Q ∪ D)) (qd : Before Q D)
    (ah : A ⊆ H) (op : (H ∪ P) ∪ Q ⊆ W) (cl : (A ∪ P) ∪ (Q ∪ D) ⊆ Z)
    (sz : k ≤ (Finset.card P)) (cap : k ≤ rect c true P Y + rect c false P X) :
    ∃ K ⊆ P, (Finset.card K) + k = (Finset.card P) ∧
      (∀ d, rect c d H (A ∪ K) + k +
        min ((Finset.card X) - rect c false P X) ((Finset.card Y) - rect c true P Y) ≤ rect c d W Z) ∧
      both c H (A ∪ K) + k + (Finset.card Q) ≤ both c W Z := by
  let i := min k (rect c true P Y)
  let j := k - i
  obtain ⟨R,rp,re,r⟩ := choose_rows c true (min_le_right k (rect c true P Y))
  have ij : i+j = k := by unfold j i;omega
  obtain ⟨B,bp,be,f⟩ := choose_rows c false (show j ≤ rect c false P X by unfold j i;omega)
  change (Finset.card R) = i at re
  change i ≤ rect c true R Y at r
  have rb : (Finset.card (R ∪ B)) ≤ k := (card_union_le _ _).trans (by omega)
  have pe := card_sdiff_add_card_eq_card (union_subset rp bp)
  obtain ⟨K,ks,ke⟩ := exists_subset_card_eq (show (Finset.card P)-k ≤ (Finset.card (P \ (R ∪ B))) by omega)
  have kp : K ⊆ P := ks.trans sdiff_subset
  have kd : Disjoint K (R ∪ B) := sdiff_disjoint.mono_left ks
  have wh : H ⊆ W := (subset_union_left.trans subset_union_left).trans op
  have wp : P ⊆ W := (subset_union_right.trans subset_union_left).trans op
  have wq : Q ⊆ W := subset_union_right.trans op
  have za : A ∪ K ⊆ Z := ((union_subset_union Subset.rfl kp).trans subset_union_left).trans cl
  have zq : Q ⊆ Z := (subset_union_left.trans subset_union_right).trans cl
  have zd : D ⊆ Z := (subset_union_right.trans subset_union_right).trans cl
  have hq := (before_union_right.mp (before_union_left.mp pq).1).1
  have pq' := (before_union_right.mp (before_union_left.mp pq).2).1
  have tail := pq.sub (union_subset_union ah kp) Subset.rfl
  have aq := (before_union_right.mp tail).1
  have ad := (before_union_right.mp tail).2
  have dis : Disjoint (A ∪ K) (R ∪ B) :=
    disjoint_union_left.mpr ⟨hp.disjoint.mono ah (union_subset rp bp),kd⟩
  have red := rect_three c true (hp.sub Subset.rfl rp) (hq.sub Subset.rfl g.left)
    (pq'.sub rp g.left) (aq.sub Subset.rfl g.right) ad (qd.sub g.right Subset.rfl)
    (dis.mono_right subset_union_left) (aq.disjoint.mono_right g.left) g.dis.symm
    wh (rp.trans wp) (g.left.trans wq) za (g.right.trans zq) zd
  have blue := rect_three c false (hp.sub Subset.rfl bp) (hq.sub Subset.rfl g.right)
    (pq'.sub bp g.right) (aq.sub Subset.rfl g.left) ad (qd.sub g.left Subset.rfl)
    (dis.mono_right subset_union_right) (aq.disjoint.mono_right g.right) g.dis
    wh (bp.trans wp) (g.right.trans wq) za (g.left.trans zq) zd
  have Rb := r.trans (rect_cols c true R Y)
  have Bb := f.trans (rect_cols c false B X)
  have rx := rect_cols c false P X
  have ry := rect_cols c true P Y
  have gr := g.red
  have gb := g.blue
  have ge := g.size
  refine ⟨K,kp,by omega,?_,?_⟩
  · intro d
    cases d <;> omega
  · unfold both;omega

theorem Starts.room (g : Starts c Q D X Y)
    (hp : Before H P) (pq : Before (H ∪ P) (Q ∪ D)) (qd : Before Q D)
    (split : H = L ∪ A) (la : Before L A) (eq : (Finset.card H) = (Finset.card P)) (aw : (Finset.card A) = e+1)
    (op : (H ∪ P) ∪ Q ⊆ W) (cl : (A ∪ P) ∪ (Q ∪ D) ⊆ Z)
    (sz : 2*(e+1) ≤ (Finset.card P)) (cap : both c W Z ≤ (Finset.card P)+(Finset.card Q)+e) :
    rect c true P Y + rect c false P X ≤ 2*e+1 := by
  by_contra! gt
  have ah : A ⊆ H := split ▸ subset_union_right
  have lh : L ⊆ H := split ▸ subset_union_left
  obtain ⟨K,kp,count,_,sum⟩ := g.reserve hp pq qd ah op cl sz (by omega)
  have lk := hp.sub lh kp
  have len : (Finset.card L)+(Finset.card A) = (Finset.card P) := by rw [← card_union_of_disjoint la.disjoint,← split,eq]
  have cols : (Finset.card (A ∪ K)) = (Finset.card L) := by rw [card_union_of_disjoint (hp.disjoint.mono ah kp)];omega
  have mk := both_low c (before_union_right.mpr ⟨la,lk⟩) cols.symm
  have hr := rect_mono c true lh (Subset.rfl : A ∪ K ⊆ A ∪ K)
  have hb := rect_mono c false lh (Subset.rfl : A ∪ K ⊆ A ∪ K)
  unfold both at *
  omega

theorem window_count (s : Finishes c H P U V') (t : Starts c Q D X Y)
    (pq : Before (H ∪ P) (Q ∪ D)) (mp : (Finset.card P) ≤ k) (mq : (Finset.card Q) ≤ k)
    (op : (H ∪ P) ∪ Q ⊆ W)
    (cap : ∀ d, rect c d W ((H ∪ P) ∪ (Q ∪ D)) ≤ k) :
    (Finset.card P) + (Finset.card Q) ≤ k + (rect c true P Y + rect c false P X) +
      (rect c true V' Q + rect c false U Q) := by
  have pw := (before_union_right.mp (before_union_left.mp pq).2).1
  have low₁ := rect_two c (pw.sub s.left t.right)
  have low₂ := rect_two c (pw.sub s.right t.left)
  have aux (d) : rect c d H P + rect c d Q D ≤ k := by
    have hq := (before_union_right.mp (before_union_left.mp pq).1).1
    have pd := (before_union_right.mp (before_union_left.mp pq).2).2
    exact (rect_join c d hq pd pw.disjoint).trans ((rect_mono c d
      ((union_subset_union subset_union_left Subset.rfl).trans op)
      (union_subset_union subset_union_right subset_union_right)).trans (cap d))
  have red := (Nat.add_le_add (s.red.trans (rect_mono c true Subset.rfl s.left))
    (t.red.trans (rect_mono c true t.left Subset.rfl))).trans (aux true)
  have blue := (Nat.add_le_add (s.blue.trans (rect_mono c false Subset.rfl s.right))
    (t.blue.trans (rect_mono c false t.right Subset.rfl))).trans (aux false)
  have ll := rect_mono c true s.left (Subset.rfl : Y ⊆ Y)
  have lr := rect_mono c false (Subset.rfl : U ⊆ U) t.right
  have rl := rect_mono c true (Subset.rfl : V' ⊆ V') t.left
  have rr := rect_mono c false s.right (Subset.rfl : X ⊆ X)
  have := s.size
  have := t.size
  omega

theorem Finishes.room (g : Finishes c H P U V')
    (hp : Before H P) (pq : Before (H ∪ P) (Q ∪ D)) (qd : Before Q D)
    (split : D = A ∪ L) (al : Before A L) (eq : (Finset.card D) = (Finset.card Q)) (aw : (Finset.card A) = e+1)
    (op : (H ∪ P) ∪ (Q ∪ A) ⊆ W)
    (sz : 2*(e+1) ≤ (Finset.card Q)) (cap : both c W ((H ∪ P) ∪ (Q ∪ D)) ≤ (Finset.card P)+(Finset.card Q)+e) :
    rect c true V' Q + rect c false U Q ≤ 2*e+1 := by
  have f : Starts (mirror c) (revV P) (revV H) (revV U) (revV V') :=
    ⟨revV_sub g.left,revV_sub g.right,reverse_disjoint g.dis,by simpa using g.size,
      by simpa using g.red,
      by simpa using g.blue⟩
  have sep : Before (revV D ∪ revV Q) (revV P ∪ revV H) := by
    simpa only [revV_union,union_comm] using pq.rev
  let T := (H ∪ P) ∪ (Q ∪ D)
  have ro : (revV D ∪ revV Q) ∪ revV P ⊆ revV T := by
    have sub : P ∪ (Q ∪ D) ⊆ T := union_subset_union subset_union_right Subset.rfl
    simpa only [revV_union,union_comm,union_assoc,union_left_comm] using revV_sub sub
  have rc : (revV A ∪ revV Q) ∪ (revV P ∪ revV H) ⊆ revV W := by
    simpa only [revV_union,union_comm,union_assoc,union_left_comm] using revV_sub op
  have h := f.room qd.rev sep hp.rev (by rw [split,revV_union,union_comm]) al.rev
    (by simpa using eq) (by simpa using aw) ro rc (by simpa using sz) (by
      simp only [both,rect_rev,revV_card]
      unfold both at cap
      rw [add_comm (Finset.card Q) (Finset.card P)]
      exact cap)
  simpa using h

theorem prefix_mass (c : Color) (sz : (Finset.card T) = 2*t)
    (init : Initial W T) (wide : t ≤ (Finset.card W)) : t ≤ both c W T := by
  obtain ⟨A,B,ab,ear,aa,bb⟩ := split_card (A := T) (l := t) (r := t) (by omega)
  have aw := (show Initial A T by rw [ab];exact initial_union ear).subset init (by omega)
  have bt : B ⊆ T := ab ▸ subset_union_right
  have le := both_low c ear (aa.trans bb.symm)
  have r := rect_mono c true aw bt
  have b := rect_mono c false aw bt
  unfold both at *
  omega

theorem limited_comparison (sz : (Finset.card T) = 2*t) (init : Initial W T)
    (sum : both c W T ≤ t+e) (cap : ∀ d, rect c d W T ≤ m) :
    (Finset.card W) ≤ t+5*e+3 ∨ t ≤ m+4*e+2 := by
  by_contra! bad
  obtain ⟨big,small⟩ := bad
  have mass := prefix_mass c sz init (by omega)
  have le : t ≤ 2*m := by
    have := cap true
    have := cap false
    unfold both at mass
    omega
  let p := 4*e+3
  let q := t-p
  have pq : p ≤ q := by unfold p q;omega
  have qm : m ≤ q := by unfold q p;omega
  have tm : p+q = t := by unfold q p;omega
  obtain ⟨B,C,eq,bc,l,r⟩ := split_card (A := T) (l := p+p) (r := q+q) (by omega)
  obtain ⟨H,P,lh,hp,h,j⟩ := split_card l
  obtain ⟨Q,D,rd,qd,z,d⟩ := split_card r
  rw [lh,rd] at eq bc
  rw [eq] at init sum cap
  have low : 2*(e+1) ≤ p := by unfold p;omega
  obtain ⟨A,L,da,al,aa,_⟩ := split_card (A := D) (l := e+1) (r := q-(e+1)) (by omega)
  have ad : A ⊆ D := da ▸ subset_union_left
  have op : (H ∪ P) ∪ (Q ∪ A) ⊆ W := by
    have ini : Initial ((H ∪ P) ∪ (Q ∪ A)) ((H ∪ P) ∪ (Q ∪ D)) := by
      rw [da,← union_assoc Q A L,← union_assoc (H ∪ P) (Q ∪ A) L]
      have ld : L ⊆ D := da ▸ subset_union_right
      exact initial_union (before_union_left.mpr
        ⟨bc.sub Subset.rfl (ld.trans subset_union_right),
          before_union_left.mpr ⟨qd.sub Subset.rfl ld,al⟩⟩)
    apply ini.subset init
    rw [card_union_of_disjoint (bc.disjoint.mono_right (union_subset_union Subset.rfl ad)),
      card_union_of_disjoint hp.disjoint,card_union_of_disjoint (qd.disjoint.mono_right ad)]
    unfold p at *
    omega
  have op' : (H ∪ P) ∪ Q ⊆ W := (union_subset_union Subset.rfl subset_union_left).trans op
  obtain ⟨X,Y,g⟩ := choose_starts c qd (by omega)
  obtain ⟨U,V',f⟩ := choose_finishes c hp (by omega)
  have cr := window_count f g bc (by omega : (Finset.card P) ≤ q) (by omega) op' (fun b => (cap b).trans qm)
  have sm : both c W ((H ∪ P) ∪ (Q ∪ D)) ≤ (Finset.card P)+(Finset.card Q)+e := by omega
  have yr := f.room hp bc qd da al (by omega) aa op (by omega) sm
  obtain ⟨I,J,eq',ij,_,jj⟩ := split_card (A := H) (l := p-(e+1)) (r := e+1) (by omega)
  have jh : J ⊆ H := eq' ▸ subset_union_right
  have xr := g.room hp bc qd eq' ij (by omega) jj op'
    (union_subset_union (union_subset_union jh Subset.rfl) Subset.rfl) (by omega) sm
  unfold p at *
  omega

theorem Starts.reuse (g : Starts c Q D X Y)
    (hp : Before H P) (pq : Before (H ∪ P) (Q ∪ D)) (qd : Before Q D)
    (eq : (Finset.card H) = (Finset.card P)) (fit : (Finset.card Q) ≤ (Finset.card P))
    (sum : mass c ((H ∪ P) ∪ (Q ∪ D)) ≤ (Finset.card P)+(Finset.card Q)+e)
    (cap : ∀ d, rank c d ((H ∪ P) ∪ (Q ∪ D)) ≤ m) :
    let i := rect c true P Y + rect c false P X
    let j := min ((Finset.card X) - rect c false P X) ((Finset.card Y) - rect c true P Y)
    3*i ≤ 5*e+6 ∨ 5*i+2*(Finset.card P)+2*j ≤ 8*e+2*m+9 := by
  intro i j
  let w := i/2
  have le : 2*w ≤ i := by unfold w;omega
  have small : 2*w ≤ (Finset.card P) := le.trans <| (Nat.add_le_add (rect_cols c true P Y)
    (rect_cols c false P X)).trans (by have := g.size;omega)
  have op : (H ∪ P) ∪ Q ⊆ (H ∪ P) ∪ (Q ∪ D) := union_subset_union Subset.rfl subset_union_left
  obtain ⟨K,kp,len,r,s⟩ := g.reserve hp pq qd Subset.rfl op Subset.rfl small le
  have hk := hp.sub Subset.rfl kp
  have size : (Finset.card (H ∪ K)) = 2*((Finset.card P)-w) := by rw [card_union_of_disjoint hk.disjoint];omega
  have ini := initial_union hk
  have low := prefix_mass c size ini (by omega)
  change both c H (H ∪ K) + 2*w + (Finset.card Q) ≤ mass c ((H ∪ P) ∪ (Q ∪ D)) at s
  have smaller : both c H (H ∪ K) ≤ (Finset.card P)-w+(e-w) := by omega
  have lim (b : Bool) : rect c b H (H ∪ K) + 2*w + j ≤ m :=
    (r b).trans (cap b)
  have mz := lim true
  rcases limited_comparison size ini smaller
    (m := m-(2*w+j)) (fun b => by have := lim b;omega) with l | h
  · left; unfold w at *;omega
  · right; unfold w at *;omega

theorem window_rank (c : Color) (T : V) :
    7*(Finset.card T) ≤ 11*mass c T + 3*max (rank c true T) (rank c false T) + 9 + 4*((Finset.card T) % 2) := by
  let m := max (rank c true T) (rank c false T)
  have cap (b) : rank c b T ≤ m := by
    cases b
    · exact le_max_right _ _
    · exact le_max_left _ _
  have low := mass_low c T
  have up : mass c T ≤ 2*m := by
    have := cap true
    have := cap false
    unfold mass;omega
  have hi : 2*m ≤ (Finset.card T) := by
    have h (b) : 2*rank c b T ≤ (Finset.card T) := by
      obtain ⟨N,n,_,_,s⟩ := rect_max c b T T
      rw [union_idempotent] at n
      have le := card_le_card n.vertices
      rw [n.card_ends] at le
      unfold rank
      omega
    have := h true
    have := h false
    unfold m;omega
  let q := (Finset.card T)/2-m
  let e := mass c T-(Finset.card T)/2
  have size : (Finset.card T) = (m+m)+(q+(q+(Finset.card T) % 2)) := by unfold q;omega
  obtain ⟨B,C,t,bc,l,r⟩ := split_card size
  obtain ⟨H,P,lh,hp,h,j⟩ := split_card l
  obtain ⟨Q,D,rd,qd,z,d⟩ := split_card r
  rw [lh,rd] at t bc
  rw [t] at cap
  have pc : (Finset.card P) ≤ m := j.le
  have qc : (Finset.card Q) ≤ m := by unfold q at *;omega
  have sum : mass c ((H ∪ P) ∪ (Q ∪ D)) ≤ (Finset.card P)+(Finset.card Q)+e := by
    rw [← t]
    unfold q e at *;omega
  obtain ⟨X,Y,g⟩ := choose_starts c qd (by omega)
  obtain ⟨U,V',f⟩ := choose_finishes c hp (by omega)
  have cr := crossing_count f g bc pc qc (cap true) (cap false)
  have xr := g.reuse hp bc qd (by omega) (by omega) sum cap
  have yr := f.other_side hp bc qd (by omega)
  rw [← t] at yr
  have x : 3*(rect c true P Y + rect c false P X) ≤ 5*e+6 := by
    dsimp only at xr
    omega
  change 7*(Finset.card T) ≤ 11*mass c T + 3*m + 9 + 4*((Finset.card T) % 2)
  unfold e at x
  omega

theorem window_forces {u t : ℕ} (ht : 1 ≤ t) (hu : t ≤ u)
    (h : (14*u+11*t-5)/7 ≤ n) : Forces n u t := by
  apply force_of_rank (by omega)
  intro c
  have z := window_rank c (nodes n)
  rw [nodes_count,mass] at z
  omega

end

end CarlNonNestedBounds

namespace CarlNonNestedBounds

open Finset

noncomputable section

variable {A B C D H K L P Q T W Z X Y U V' : V} {c : Color} {b : Bool}
  {k n m p q t u w e i j r s z a d f h l v x y g : ℕ}

structure Bank (c : Color) (b : Bool) (Q D X : V) (r : ℕ) : Prop where
  sub : X ⊆ Q
  size : (Finset.card X) + r = (Finset.card Q)
  use : r ≤ rect c b ((Q ∪ D) \ X) D

theorem bank_exists (c : Color) (b : Bool) (Q D : V) (eq : (Finset.card Q) = (Finset.card D)) :
    ∃ X, Bank c b Q D X (rect c b (Q ∪ D) D) := by
  obtain ⟨M,pk,so,sc,len⟩ := rect_max c b (Q ∪ D) D
  have le := rect_cols c b (Q ∪ D) D
  have lo := card_sdiff_add_card_inter Q (opn M)
  have hi := card_le_card (inter_subset_right (s₁ := Q) (s₂ := opn M))
  rw [pk.card_opn] at hi
  obtain ⟨X,sub,sz⟩ := exists_subset_card_eq
    (show (Finset.card Q) - rect c b (Q ∪ D) D ≤ (Finset.card (Q \ opn M)) by omega)
  refine ⟨X,sub.trans sdiff_subset,by omega,len.ge.trans (pk.le_rect ?_ sc)⟩
  intro t ht
  exact mem_sdiff.mpr ⟨so ht,fun hx => (mem_sdiff.mp (sub hx)).2 ht⟩

theorem Bank.add (g : Bank c b Q D X r) (hp : Before H P) (pq : Before (H ∪ P) (Q ∪ D))
    (qd : Before Q D) (kp : K ⊆ P) (up : U ⊆ P) (ku : Disjoint K U) :
    rect c b H (H ∪ K) + rect c b U X + r ≤ rank c b ((H ∪ P) ∪ (Q ∪ D)) := by
  have xl : X ⊆ Q ∪ D := g.sub.trans subset_union_left
  have uv : (Q ∪ D) \ X ⊆ Q ∪ D := sdiff_subset
  have front := pq.sub (union_subset_union Subset.rfl kp) Subset.rfl
  have eu := (before_union_left.mp pq).1
  have pu := (before_union_left.mp pq).2
  have du : Disjoint (H ∪ K) U :=
    disjoint_union_left.mpr ⟨hp.disjoint.mono_right up,ku⟩
  have eq : Before X D → rect c b H (H ∪ K) + rect c b U X +
      rect c b ((Q ∪ D) \ X) D ≤ rank c b ((H ∪ P) ∪ (Q ∪ D)) := by
    intro xd
    exact rect_three c b (hp.sub Subset.rfl up) (eu.sub Subset.rfl uv)
      (pu.sub up uv) (front.sub Subset.rfl xl) (front.sub Subset.rfl subset_union_right)
      xd du (front.disjoint.mono_right uv) sdiff_disjoint.symm
      (subset_union_left.trans subset_union_left)
      ((up.trans subset_union_right).trans subset_union_left)
      (uv.trans subset_union_right)
      ((union_subset_union Subset.rfl kp).trans subset_union_left)
      (xl.trans subset_union_right) (subset_union_right.trans subset_union_right)
  exact (Nat.add_le_add_left g.use _).trans (eq (qd.sub g.sub Subset.rfl))

theorem Bank.single (g : Bank c b Q D X r)
    (hp : Before H P) (pq : Before (H ∪ P) (Q ∪ D)) (qd : Before Q D)
    (left : (Finset.card H) = p) (right : (Finset.card P) = p)
    (cap : rank c b ((H ∪ P) ∪ (Q ∪ D)) ≤ p+z) :
    rect c b P X + 2*r ≤ 2*z + 2*rect c (!b) H (H ∪ P) + 1 := by
  obtain ⟨U,up,sz,mx⟩ := rect_starts c b P X
  let K := P \ U
  have kp : K ⊆ P := sdiff_subset
  have len : (Finset.card K) + (Finset.card U) = (Finset.card P) := card_sdiff_add_card_eq_card up
  have hk := hp.sub Subset.rfl kp
  have ex := g.add hp pq qd kp up sdiff_disjoint
  have hsize : (Finset.card (H ∪ K)) = 2*p-(Finset.card U) := by
    rw [card_union_of_disjoint hk.disjoint];omega
  obtain ⟨A,B,ab,ear,la,lb⟩ :=
    split_card (A := H ∪ K) (l := (Finset.card (H ∪ K))/2) (r := (Finset.card (H ∪ K))-(Finset.card (H ∪ K))/2) (by omega)
  have ini : Initial A (H ∪ K) := by rw [ab];exact initial_union ear
  have ah := ini.subset (initial_union hk) (by omega)
  have bc : B ⊆ H ∪ K := ab ▸ subset_union_right
  have make := rect_two c ear
  rw [← both] at make
  rw [both_at c A B b] at make
  have mb := rect_mono c b ah bc
  have mf := rect_mono c (!b) ah (bc.trans (union_subset_union Subset.rfl kp))
  omega

theorem rect_disjoint (c : Color) (b : Bool) (pq : Before (H ∪ P) (Q ∪ D)) :
    rect c b H (H ∪ P) + rect c b (Q ∪ D) D ≤ rank c b ((H ∪ P) ∪ (Q ∪ D)) :=
  (rect_join c b (before_union_left.mp pq).1 (before_union_right.mp pq).2
    pq.disjoint).trans (rect_mono _ _
      (union_subset_union subset_union_left Subset.rfl)
      (union_subset_union Subset.rfl subset_union_right))

structure SideBound (p z a d k l r s : ℕ) : Prop where
  red : r + k ≤ p
  blue : s + l ≤ p
  shortR : r + 2*k ≤ 2*z + 2*d + 1
  shortB : s + 2*l ≤ 2*z + 2*a + 1
  reuse : 3*(r+s) + 5*(k+l) ≤ 10*z + 5*p + 6 ∨
    5*(r+s) + 8*(k+l) + 2*k ≤ 18*z + 8*p + 2*s + 9 ∨
    5*(r+s) + 8*(k+l) + 2*l ≤ 18*z + 8*p + 2*r + 9

theorem side_bound (u : Bank c true Q D X k) (v : Bank c false Q D Y l)
    (hp : Before H P) (pq : Before (H ∪ P) (Q ∪ D)) (qd : Before Q D)
    (h : (Finset.card H) = p) (j : (Finset.card P) = p) (t : (Finset.card Q) = p) (kl : p ≤ k+l)
    (cap : ∀ d, rank c d ((H ∪ P) ∪ (Q ∪ D)) ≤ p+z) :
    SideBound p z (rect c true H (H ∪ P)) (rect c false H (H ∪ P))
      k l (rect c true P X) (rect c false P Y) := by
  let r := rect c true P X
  let s := rect c false P Y
  have rl : r+k ≤ p := by
    have a := u.size;have b := rect_cols c true P X;unfold r;omega
  have sl : s+l ≤ p := by
    have a := v.size;have b := rect_cols c false P Y;unfold s;omega
  refine ⟨rl,sl,u.single hp pq qd h j (cap true),v.single hp pq qd h j (cap false),?_⟩
  let w := (r+s)/2
  let i := min r (2*w)
  let o := 2*w-i
  have part : i+o = 2*w := by unfold o i;omega
  have rc : i ≤ r := min_le_left _ _
  have sc : o ≤ s := by unfold o i w;omega
  obtain ⟨R,rp,re,rm⟩ := choose_rows c true rc
  obtain ⟨B,bp,be,bm⟩ := choose_rows c false sc
  have le : 2*w ≤ p := by omega
  have rb : (Finset.card (R ∪ B)) ≤ 2*w := (card_union_le _ _).trans (by omega)
  have pe := card_sdiff_add_card_eq_card (union_subset rp bp)
  obtain ⟨K,ks,ke⟩ := exists_subset_card_eq (show (Finset.card P)-2*w ≤ (Finset.card (P \ (R ∪ B))) by omega)
  have kp : K ⊆ P := ks.trans sdiff_subset
  have kd : Disjoint K (R ∪ B) := sdiff_disjoint.mono_left ks
  have er := (u.add hp pq qd kp rp (kd.mono_right subset_union_left)).trans (cap true)
  have eb := (v.add hp pq qd kp bp (kd.mono_right subset_union_right)).trans (cap false)
  have hk := hp.sub Subset.rfl kp
  have len : (Finset.card (H ∪ K)) = 2*(p-w) := by rw [card_union_of_disjoint hk.disjoint];omega
  have low := prefix_mass c len (initial_union hk) (by omega)
  let g := min (k-s) (l-r)
  let e := 2*z+p-(k+l+w)
  have z0 : k+l+w ≤ 2*z+p := by unfold both at low;omega
  have total : both c H (H ∪ K) ≤ p-w+e := by unfold both e;omega
  have rem (d) : rect c d H (H ∪ K) ≤ p+z-(2*w+g) := by
    unfold g
    cases d <;> omega
  have good : 2*w+g ≤ p+z := by unfold g;omega
  rcases limited_comparison len (initial_union hk) total rem with small | small
  · left
    change 3*(r+s) + 5*(k+l) ≤ _
    unfold e w at *
    omega
  · right
    change 5*(r+s) + 8*(k+l) + 2*k ≤ 18*z + 8*p + 2*s + 9 ∨
      5*(r+s) + 8*(k+l) + 2*l ≤ 18*z + 8*p + 2*r + 9
    unfold g e w at *
    omega

theorem SideBound.swap (g : SideBound p z a d k l r s) : SideBound p z d a l k s r := by
  refine ⟨g.blue,g.red,g.shortB,g.shortR,?_⟩
  rw [add_comm s r,add_comm l k]
  exact g.reuse.imp_right Or.symm

theorem SideBound.bound (g : SideBound p z a d k l r s) (kl : p ≤ k+l) :
    5*(r+s) + 8*(k+l) ≤ 18*z + 8*p + 10 := by
  have := g.red
  have := g.blue
  rcases g.reuse with small|high|high <;> omega

theorem SideBound.branch (g : SideBound p z a d k l r s) (h : SideBound p z k l a d t u)
    (ad : p ≤ a+d) (kl : p ≤ k+l)
    (ru : p ≤ r+u+max d k) (st : p ≤ s+t+max a l)
    (big : 10*z + 5*p + 6 < 3*(r+s) + 5*(k+l))
    (tight : 5*(r+s) + 8*(k+l) + 2*k ≤ 18*z + 8*p + 2*s + 9) :
    3*p ≤ 23*z + 12 := by
  have x := g.bound kl
  have y := h.bound ad
  by_cases dk : d ≤ k
  · rw [max_eq_right dk] at ru
    linarith only [tight,big,ru,y,kl,ad,Nat.zero_le z,Nat.zero_le t]
  rw [max_eq_left (le_of_not_ge dk)] at ru
  by_cases la : l ≤ a
  · rw [max_eq_left la] at st
    linarith only [ru,st,x,y,ad,kl,Nat.zero_le z]
  rw [max_eq_right (le_of_not_ge la)] at st
  linarith only [g.shortB,h.shortB,h.red,ru,st,x,y,tight,ad,kl,Nat.zero_le z]

theorem SideBound.control (g : SideBound p z a d k l r s) (h : SideBound p z k l a d t u)
    (ad : p ≤ a+d) (kl : p ≤ k+l)
    (ru : p ≤ r+u+max d k) (st : p ≤ s+t+max a l)
    (bad : 23*z+12 < 3*p) : 3*(r+s) + 5*(k+l) ≤ 10*z + 5*p + 6 := by
  by_contra! big
  rcases g.reuse with le|f|f
  · exact big.not_ge le
  · exact bad.not_ge (g.branch h ad kl ru st big f)
  · exact bad.not_ge (g.swap.branch h.swap (by rwa [add_comm]) (by rwa [add_comm]) st ru
      (by rw [add_comm l k,add_comm s r]; exact big)
      (by rw [add_comm l k,add_comm s r]; exact f))

theorem SideBound.combine (g : SideBound p z a d k l r s) (h : SideBound p z k l a d t u)
    (ad : p ≤ a+d) (kl : p ≤ k+l) (ak : a+k ≤ p+z) (dl : d+l ≤ p+z)
    (ru : p ≤ r+u+max d k) (st : p ≤ s+t+max a l) :
    3*p ≤ 23*z+12 := by
  by_contra! bad
  have x := g.control h ad kl ru st bad
  have y := h.control g kl ad (by rwa [add_comm t s,max_comm]) (by rwa [add_comm u r,max_comm]) bad
  rcases le_total d k with dk|kd <;> rcases le_total a l with al|la
  · rw [max_eq_right dk] at ru
    rw [max_eq_right al] at st
    linarith only [bad,ru,st,x,y,ad,kl,Nat.zero_le z]
  · rw [max_eq_right dk] at ru
    rw [max_eq_left la] at st
    linarith only [bad,ru,st,x,y,ad,kl,ak]
  · rw [max_eq_left kd] at ru
    rw [max_eq_right al] at st
    linarith only [bad,ru,st,x,y,ad,kl,dl]
  · rw [max_eq_left kd] at ru
    rw [max_eq_left la] at st
    linarith only [bad,ru,st,x,y,ad,kl,Nat.zero_le z]

theorem end_floor (c : Color) (hp : Before H P) (h : (Finset.card H) = p) (eq : (Finset.card P) = p) :
    p ≤ rect c true H (H ∪ P) + rect c false H (H ∪ P) := by
  have i := both_low c hp (h.trans eq.symm)
  unfold both at i
  rw [← h]
  exact i.trans (Nat.add_le_add (rect_mono _ _ Subset.rfl subset_union_right)
    (rect_mono _ _ Subset.rfl subset_union_right))

theorem inner_min (c : Color) (b : Bool) (pq : Before P Q)
    (up : U ⊆ P) (xq : X ⊆ Q) (hu : (Finset.card U)+d=p) (hx : (Finset.card X)+k=p) :
    p ≤ rect c b P X + rect c (!b) U Q + max d k := by
  have i := rect_two c (pq.sub up xq)
  rw [← both,both_at c U X b] at i
  have r := rect_mono c b up (Subset.rfl : X ⊆ X)
  have f := rect_mono c (!b) (Subset.rfl : U ⊆ U) xq
  omega

theorem balance_blocks (hp : Before H P) (pq : Before (H ∪ P) (Q ∪ D)) (qd : Before Q D)
    (h : (Finset.card H) = p) (i : (Finset.card P) = p) (j : (Finset.card Q) = p) (o : (Finset.card D) = p)
    (cap : ∀ b, rank c b ((H ∪ P) ∪ (Q ∪ D)) ≤ p+z) :
    3*p ≤ 23*z+12 := by
  let a := rect c true H (H ∪ P)
  let d := rect c false H (H ∪ P)
  let k := rect c true (Q ∪ D) D
  let l := rect c false (Q ∪ D) D
  have ad : p ≤ a+d := end_floor c hp h i
  have kl : p ≤ k+l := by
    have le := both_low c qd (j.trans o.symm)
    unfold both at le
    rw [← j]
    exact le.trans (Nat.add_le_add (rect_mono _ _ subset_union_left Subset.rfl)
      (rect_mono _ _ subset_union_left Subset.rfl))
  have ak : a+k ≤ p+z := (rect_disjoint c true pq).trans (cap true)
  have dl : d+l ≤ p+z := (rect_disjoint c false pq).trans (cap false)
  obtain ⟨X,x⟩ := bank_exists c true Q D (j.trans o.symm)
  obtain ⟨Y,y⟩ := bank_exists c false Q D (j.trans o.symm)
  have g := side_bound x y hp pq qd h i j kl cap
  have e : (Finset.card (revV P)) = (Finset.card (revV H)) := by rw [revV_card,revV_card,i,h]
  obtain ⟨U,r⟩ := bank_exists (mirror c) true (revV P) (revV H) e
  obtain ⟨V',b⟩ := bank_exists (mirror c) false (revV P) (revV H) e
  have ed (v) : rect (mirror c) v (revV P ∪ revV H) (revV H) = rect c v H (H ∪ P) := by
    rw [union_comm,← revV_union,rect_rev]
  rw [ed] at r b
  have sep : Before (revV D ∪ revV Q) (revV P ∪ revV H) := by
    simpa only [revV_union,union_comm] using pq.rev
  have back (v) : rank (mirror c) v ((revV D ∪ revV Q) ∪ (revV P ∪ revV H)) ≤ p+z := by
    rw [union_comm (revV D),union_comm (revV P),union_comm _ (revV H ∪ revV P),
      ← revV_union,← revV_union,← revV_union,rank_rev]
    exact cap v
  have g' := side_bound r b qd.rev sep hp.rev (by simpa using o)
    (by simpa using j) (by simpa using i) ad back
  have ec (v) : rect (mirror c) v (revV D) (revV D ∪ revV Q) = rect c v (Q ∪ D) D := by
    rw [union_comm,← revV_union,rect_rev]
  have rv (v) (F : V) : rect (mirror c) v (revV Q) F = rect c v (revV F) Q := by
    simpa using rect_rev c v (revV F) Q
  rw [ec,ec,rv,rv] at g'
  have pc := (before_union_right.mp (before_union_left.mp pq).2).1
  have u : revV U ⊆ P := by simpa using revV_sub r.sub
  have v : revV V' ⊆ P := by simpa using revV_sub b.sub
  apply g.combine g' ad kl ak dl
  · exact inner_min c true pc v x.sub (by simpa only [revV_card,i] using b.size) (x.size.trans j)
  · exact inner_min c false pc u y.sub (by simpa only [revV_card,i] using r.size) (y.size.trans j)

theorem balance_rank (c : Color) (T : V) :
    13*(Finset.card T) ≤ 46*max (rank c true T) (rank c false T) + 24 + 13*((Finset.card T) % 4) := by
  let m := max (rank c true T) (rank c false T)
  let p := (Finset.card T) / 4
  have small : p ≤ m := by
    have le := mass_low c T
    unfold mass at le
    unfold p m;omega
  obtain ⟨J,jt,len⟩ := exists_subset_card_eq (show (p+p)+(p+p) ≤ (Finset.card T) by unfold p;omega)
  obtain ⟨B,C,eq,bc,l,r⟩ := split_card len
  obtain ⟨H,P,lh,hp,h,j⟩ := split_card l
  obtain ⟨Q,D,rd,qd,k,d⟩ := split_card r
  rw [lh,rd] at eq bc
  have lim (b) : rank c b J ≤ p+(m-p) := by
    have rb := rank_mono c b jt
    cases b <;> unfold m at * <;> omega
  rw [eq] at lim
  have bound := balance_blocks hp bc qd h j k d lim
  change 13*(Finset.card T) ≤ 46*m + 24 + 13*((Finset.card T) % 4)
  unfold p at *
  omega

end

end CarlNonNestedBounds

theorem Conjectures.ArxivProblems.OrderedMatchingLinearBound : (by
  classical
  exact
    ∀ u t : ℕ, 1 ≤ t → t ≤ u →
      ∀ m : ℕ, min ((14*u+11*t-5)/7) (4*((23*u+15)/26)) ≤ m → ∀ g : Fin m × Fin m → Bool,
        ∃ (b : Bool) (M : Finset (Fin m × Fin m)),
          M.card = (if b then u else t) ∧ (∀ e ∈ M, e.1 < e.2) ∧
          (∀ e ∈ M, ∀ f ∈ M, e ≠ f →
            e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) ∧
          (∀ e ∈ M, ∀ f ∈ M, e.1 < f.1 → e.2 ≤ f.2) ∧
          (∀ e ∈ M, g e = b)) := by
  intro u t ht hu m h
  rcases le_or_gt ((14*u+11*t-5)/7) m with he|he
  · exact CarlNonNestedBounds.window_forces ht hu he
  apply CarlNonNestedBounds.force_of_rank (by omega)
  intro c
  have z := CarlNonNestedBounds.balance_rank c (CarlNonNestedBounds.nodes m)
  rw [CarlNonNestedBounds.nodes_count] at z
  omega
