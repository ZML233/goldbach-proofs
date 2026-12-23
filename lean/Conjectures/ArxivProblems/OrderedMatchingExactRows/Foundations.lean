import Mathlib

/- Foundations for the exact rows. Orders, reflection, rank and the two cuts. -/

namespace CarlNonNestedRows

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

theorem Before.trans (h : Before A B) (g : Before B C) (hb : B.Nonempty) :
    Before A C := by
  obtain ⟨y,hy⟩ := hb
  exact fun x hx z hz => lt_trans (h x hx y hy) (g y hy z hz)

theorem take_first (h : A.Nonempty) :
    ∃ x : ℤ, ∃ B : V, A = insert x B ∧ x ∉ B ∧ Before {x} B := by
  let x := A.min' h
  refine ⟨x,A.erase x,(insert_erase (A.min'_mem h)).symm, notMem_erase _ _,?_⟩
  intro z hz y hy
  obtain rfl := mem_singleton.mp hz
  have u : x ≤ y := A.min'_le _ (mem_erase.mp hy).2
  exact lt_of_le_of_ne u (mem_erase.mp hy).1.symm

theorem take_last (h : A.Nonempty) :
    ∃ x : ℤ, ∃ B : V, A = insert x B ∧ x ∉ B ∧ Before B {x} := by
  let x := A.max' h
  refine ⟨x,A.erase x,(insert_erase (A.max'_mem h)).symm, notMem_erase _ _,?_⟩
  intro y hy z hz
  obtain rfl := mem_singleton.mp hz
  have u : y ≤ x := A.le_max' _ (mem_erase.mp hy).2
  exact lt_of_le_of_ne u (mem_erase.mp hy).1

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

theorem Clique.sub (h : Clique c b A) (g : B ⊆ A) : Clique c b B :=
  fun x hx y hy => h x (g hx) y (g hy)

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

theorem Clique.no_other (h : Clique c b A) : rank c (!b) A = 0 := by
  obtain ⟨M,hm,he⟩ := rank_max c (!b) A
  by_contra hn
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (Finset.card M) by omega)
  have ht := h _ (hm.left he) _ (hm.right he) (hm.orient _ he)
  rw [hm.mono _ he] at ht
  cases b <;> contradiction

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

theorem Clique.rev (h : Clique c b A) : Clique (mirror c) b (revV A) :=
  fun _ hx _ hy hl => h _ (revV_mem.mp hy) _ (revV_mem.mp hx) (neg_lt_neg hl)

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

def formula (r t : ℕ) := r + t + max r t + 1

def Good (c : Color) (A : V) : Prop := (Finset.card A) ≤ formula (rank c true A) (rank c false A)

def Tight (c : Color) (A : V) : Prop := (Finset.card A) = formula (rank c true A) (rank c false A)

def Cap (c : Color) (A : V) (u : ℕ) : Prop := min (rank c true A) (rank c false A) ≤ u

def Smaller (n u : ℕ) : Prop := ∀ (d : Color) (X : V), (Finset.card X) < n → Cap d X u → Good d X

variable {n u : ℕ}

theorem Cap.sub (h : Cap c A u) (i : B ⊆ A) : Cap c B u :=
  (min_le_min (rank_mono _ _ i) (rank_mono _ _ i)).trans h

theorem Cap.rev (h : Cap c A u) : Cap (mirror c) (revV A) u := by
  simpa only [Cap,rank_rev] using h

theorem Tight.rev (h : Tight c A) : Tight (mirror c) (revV A) := by
  simpa only [Tight,rank_rev,revV_card] using h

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

theorem Tight.port (ht : Tight c A) (hu : Cap c A u) (small : Smaller n u)
    (sz : (Finset.card A)+1 < n) : ∃ x, ∀ b : Bool, Out c b A x := by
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
  have hv' : Cap d (insert v A) u := (min_le_min (bound true) (bound false)).trans hu
  have g := small d (insert v A) (by rwa [card_insert_of_notMem nv]) hv'
  unfold Good formula at g
  rw [card_insert_of_notMem nv] at g
  unfold Tight formula at ht
  have h1 := bound true
  have h2 := bound false
  omega

theorem Tight.in_port (ht : Tight c A) (hu : Cap c A u) (small : Smaller n u)
    (sz : (Finset.card A)+1 < n) : ∃ x, ∀ b : Bool, Inp c b A x := by
  obtain ⟨x,hx⟩ := ht.rev.port hu.rev small (by simpa using sz)
  exact ⟨-x,fun i => by simpa using (hx i).rev⟩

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

structure Minimal (n u : ℕ) (c : Color) (A : V) : Prop where
  small : Smaller n u
  size : (Finset.card A) = n
  cap : Cap c A u
  bad : ¬ Good c A

theorem Minimal.rev (h : Minimal n u c A) : Minimal n u (mirror c) (revV A) :=
  ⟨h.small,by simpa using h.size,h.cap.rev,by simpa [Good] using h.bad⟩

theorem Minimal.induced (h : Minimal n u c A) (sub : B ⊆ A) (size : (Finset.card B) < (Finset.card A)) :
    Good c B := h.small _ _ (size.trans_eq h.size) (h.cap.sub sub)

theorem Minimal.exact_size (h : Minimal n u c A) :
    (Finset.card A) = formula (rank c true A) (rank c false A) + 1 := by
  have hb := h.bad
  unfold Good formula at hb
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Finset.card A) by omega)
  have he := card_erase_of_mem hx
  have ht := h.induced (erase_subset x A) (by omega)
  have h1 := rank_mono c true (erase_subset x A)
  have h2 := rank_mono c false (erase_subset x A)
  unfold Good formula at ht
  unfold formula
  omega

theorem formula_side (c : Color) (A : V) (b : Bool) :
    formula (rank c true A) (rank c false A) =
      formula (rank c b A) (rank c (!b) A) := by
  cases b <;> simp only [Bool.not_true,Bool.not_false,formula]
  omega

theorem Minimal.positive (h : Minimal n u c A) (b : Bool) : 0 < rank c b A := by
  by_contra! h0
  have z : rank c (!(!b)) A = 0 := by rw [Bool.not_not];omega
  have f := h.exact_size
  rw [formula_side c A b] at f
  unfold formula at f
  have hl := (clique_of_zero z).lower (k := rank c (!b) A+1) (by omega)
  omega

theorem Minimal.large (h : Minimal n u c A) : 5 ≤ (Finset.card A) := by
  have e := h.exact_size
  unfold formula at e
  have := h.positive true
  have := h.positive false
  omega

theorem Minimal.no_same (h : Minimal n u c (A ∪ B)) (ab : Before A B)
    (ha : 2 ≤ (Finset.card A)) (hb : 2 ≤ (Finset.card B)) (b : Bool)
    (hl : rank c (!b) A ≤ rank c b A) (hr : rank c (!b) B ≤ rank c b B) :
    False := by
  have sz := card_union_of_disjoint ab.disjoint
  have l := h.induced subset_union_left (by omega)
  have r := h.induced subset_union_right (by omega)
  have f := h.exact_size
  have h1 := rank_cat c b ab
  have h2 := rank_cat c (!b) ab
  have parts : Tight c A ∧ Tight c B ∧
      rank c b A + rank c b B = rank c b (A ∪ B) ∧
      rank c (!b) A + rank c (!b) B = rank c (!b) (A ∪ B) := by
    unfold Good at l r
    unfold Tight
    rw [formula_side c A b] at l ⊢
    rw [formula_side c B b] at r ⊢
    rw [formula_side c (A ∪ B) b] at f
    unfold formula at l r f ⊢
    omega
  have hu := h.size
  obtain ⟨x,hx⟩ := parts.1.port (h.cap.sub subset_union_left) h.small (by omega)
  obtain ⟨y,hy⟩ := parts.2.1.in_port (h.cap.sub subset_union_right) h.small (by omega)
  have eq : rank c (c x y) A + rank c (c x y) B = rank c (c x y) (A ∪ B) := by
    rcases show c x y = b ∨ c x y = !b by cases b <;> cases c x y <;> simp with t|t
    · rw [t]
      exact parts.2.2.1
    · rw [t]
      exact parts.2.2.2
  obtain ⟨hxa,M,hm,em,ux,lx⟩ := hx (c x y)
  obtain ⟨hyb,N,hn,en,uy,ly⟩ := hy (c x y)
  have gain := pair_stack hm hn ab hxa hyb ux uy lx ly rfl
  omega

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

theorem Minimal.unequal (h : Minimal n u c C) (p : Initial A C)
    (lo : 2 ≤ (Finset.card A)) (hi : (Finset.card A)+2 ≤ (Finset.card C)) (b : Bool) :
    rank c b A ≠ rank c (!b) A := by
  intro eq
  have hz := p.len
  have h' : Minimal n u c (A ∪ (C \ A)) := by rw [p.sum];exact h
  rcases le_total (rank c (!b) (C \ A)) (rank c b (C \ A)) with v|v
  · exact h'.no_same p.2 lo (by omega) b eq.ge v
  · apply h'.no_same p.2 lo (by omega) (!b)
    · rw [Bool.not_not];exact eq.le
    · rw [Bool.not_not];exact v

theorem Minimal.propagate (h : Minimal n u c C) (a : Initial A C) (ha : (Finset.card A) = 2)
    (b : Bool) (la : rank c (!b) A < rank c b A)
    (p : Initial B C) (lo : 2 ≤ (Finset.card B)) (hi : (Finset.card B)+2 ≤ (Finset.card C)) :
    rank c (!b) B < rank c b B := by
  induction len : (Finset.card B) using Nat.strong_induction_on generalizing B with
  | ind m ih =>
    by_cases eq : m = 2
    · rw [p.eq a (by omega)]
      exact la
    obtain ⟨D,g,hd⟩ := initial_exists (A := C) (show m-1 ≤ (Finset.card C) by omega)
    have hD := g.subset p (by omega)
    have one : (Finset.card (B \ D)) = 1 := by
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

structure Facing (n u : ℕ) (c : Color) (A : V) (b : Bool) : Prop
    extends Minimal n u c A where
  dominates : ∀ L R : V, A = L ∪ R → Before L R → 2 ≤ (Finset.card L) → 2 ≤ (Finset.card R) →
    rank c (!b) L < rank c b L ∧ rank c b R < rank c (!b) R

theorem Minimal.facing (h : Minimal n u c A) : ∃ b, Facing n u c A b := by
  have hsz := h.large
  obtain ⟨P,hp,sz⟩ := initial_exists (A := A) (show 2 ≤ (Finset.card A) by omega)
  have ne := h.unequal hp sz.ge (by omega) true
  obtain ⟨b,hb⟩ : ∃ b, rank c (!b) P < rank c b P := by
    rcases ne.lt_or_gt with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  refine ⟨b,h,?_⟩
  rintro L R rfl hLR hl hr
  have eq := card_union_of_disjoint hLR.disjoint
  have ht := h.propagate hp sz b hb (initial_union hLR) hl (by omega)
  exact ⟨ht,lt_of_not_ge fun hn => h.no_same hLR hl hr b ht.le hn⟩

theorem revV_sub {X Y : V} (h : X ⊆ Y) : revV X ⊆ revV Y := image_mono _ h

theorem Facing.rev (h : Facing n u c A b) : Facing n u (mirror c) (revV A) (!b) := by
  refine ⟨h.toMinimal.rev,?_⟩
  intro L R he hl ha hb
  have e : A = revV R ∪ revV L := by
    have := congrArg revV he
    simpa [union_comm] using this
  have H := h.dominates (revV R) (revV L) e hl.rev (by simpa using hb) (by simpa using ha)
  have eq (X : V) (b : Bool) : rank (mirror c) b X = rank c b (revV X) := by
    simpa using rank_rev c b (revV X)
  simp only [Bool.not_not,eq]
  exact H.symm

theorem Facing.le_opposite (h : Facing n u c A b) :
    rank c b A ≤ rank c (!b) A := by
  have hs := h.large
  obtain ⟨L,R,rfl,hb,hl⟩ := cut (A := A) (show 2 ≤ (Finset.card A) by omega)
  have hc := card_union_of_disjoint hb.disjoint
  obtain ⟨_,hr⟩ := h.dominates L R rfl hb hl.ge (by omega)
  have sm := h.induced subset_union_right (by omega)
  have hd := h.exact_size
  have hm := rank_mono c (!b) (show R ⊆ L ∪ R from subset_union_right)
  unfold Good at sm
  rw [formula_side c R b] at sm
  rw [formula_side c (L ∪ R) b] at hd
  unfold formula at sm hd
  omega

theorem Facing.equal (h : Facing n u c A b) : rank c b A = rank c (!b) A := by
  exact le_antisymm h.le_opposite (by simpa using h.rev.le_opposite)

theorem Facing.diag (h : Facing n u c A b) : (Finset.card A) = 3 * rank c b A + 2 := by
  have hd := h.exact_size
  rw [formula_side c A b,← h.equal] at hd
  unfold formula at hd
  omega

theorem Facing.pair (h : Facing n u c A b) (p : Initial B A)
    (lo : 2 ≤ (Finset.card B)) (hi : (Finset.card B) ≤ 3) : Clique c b B := by
  have hs := h.large
  have he := p.len
  have d := (h.dominates _ _ p.sum.symm p.2 lo (by omega)).1
  have l := rank_size c b B
  exact clique_of_zero (by omega)

def low (B : V) (y : ℤ) : V := B.filter (fun j => j < y)

@[simp] theorem mem_low : x ∈ low B y ↔ x ∈ B ∧ x < y := mem_filter

theorem low_sub (B : V) (y : ℤ) : low B y ⊆ B := filter_subset _ _

theorem low_ini (B : V) (y : ℤ) : Initial (low B y) B := by
  refine ⟨low_sub _ _,?_⟩
  intro i hi j hj
  simp only [mem_sdiff,mem_low] at hi hj
  grind

theorem Initial.trans (h : Initial A B) (g : Initial B C) : Initial A C := by
  refine ⟨h.1.trans g.1,?_⟩
  intro i hi j hj
  by_cases t : j ∈ B
  · exact h.2 _ hi _ (mem_sdiff.mpr ⟨t,(mem_sdiff.mp hj).2⟩)
  · exact g.2 _ (h.1 hi) _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,t⟩)

theorem Initial.lower (h : Initial A B) (hy : y ∈ A) (hx : x ∈ B) (hlt : x ≤ y) :
    x ∈ A := by
  by_contra hn
  exact (not_lt_of_ge hlt) (h.2 y hy x (mem_sdiff.mpr ⟨hx,hn⟩))

theorem Initial.low_sub (h : Initial A B) (hy : y ∈ B) (hn : y ∉ A) : A ⊆ low B y :=
  fun x hx => mem_low.mpr ⟨h.1 hx,h.2 x hx y (mem_sdiff.mpr ⟨hy,hn⟩)⟩

def Top (M : Pairs) (e : ℤ × ℤ) : Prop := e ∈ M ∧ ∀ f ∈ M, f.2 ≤ e.2

theorem has_top (h : 0 < (Finset.card M)) : ∃ e, Top M e := exists_max_image M Prod.snd (card_pos.mp h)

theorem Top.le (t : Top M e) (h : Shape M) (hf : f ∈ M) :
    f.1 ≤ e.1 ∧ f.2 ≤ e.2 := by
  by_cases eq : f = e
  · subst f; exact ⟨le_rfl,le_rfl⟩
  have := t.2 f hf
  rcases h.order f hf e t.1 eq with h|h <;> omega

theorem Top.before (t : Top M e) (h : Shape M) :
    Before (opn (M.erase e)) {e.1} ∧ Before (cls (M.erase e)) {e.2} := by
  constructor
  · intro x hx y hy
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
    obtain ⟨h1,h2⟩ := mem_erase.mp hf
    have := t.2 f h2
    have := mem_singleton.mp hy
    rcases h.order f h2 e t.1 h1 with w|w <;> omega
  · intro x hx y hy
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
    obtain ⟨h1,h2⟩ := mem_erase.mp hf
    have := t.2 f h2
    have := mem_singleton.mp hy
    rcases h.order f h2 e t.1 h1 with w|w <;> omega

theorem Top.drop (t : Top M e) (h : M ∈ boards c b A B) :
    M.erase e ∈ boards c b A (low B e.2) := by
  obtain ⟨hm,hl,hr⟩ := board_iff.mp h
  have el := (opn_sub (erase_subset e M)).trans hl
  have er : cls (M.erase e) ⊆ low B e.2 := fun _ hx =>
    mem_low.mpr ⟨hr (cls_sub (erase_subset _ _) hx),
      (t.before hm.toShape).2 _ hx _ (mem_singleton_self _)⟩
  exact board_iff.mpr ⟨(hm.sub (erase_subset _ _)).restrict (union_subset_union el er),el,er⟩

theorem board_right (h : M ∈ boards c b A B) (he : e ∈ M) : e.2 ∈ B :=
  (board_iff.mp h).2.2 (mem_cls he)

theorem board_left (h : M ∈ boards c b A B) (he : e ∈ M) : e.1 ∈ A :=
  (board_iff.mp h).2.1 (mem_opn he)

theorem board_add (ab : Before A B) (h : M ∈ boards c b A (low B e.2))
    (a : e.1 ∈ A) (d : e.2 ∈ B) (he : c e.1 e.2 = b)
    (hl : Before (opn M) {e.1}) :
    insert e M ∈ boards c b A B ∧ e ∉ M := by
  obtain ⟨hm,h1,h2⟩ := board_iff.mp h
  have ne : e ∉ M := fun hx => lt_irrefl _ (mem_low.mp (h2 (mem_cls hx))).2
  have ht : Before (cls M) {e.2} := by
    intro x hx y hy
    rw [mem_singleton.mp hy]
    exact (mem_low.mp (h2 hx)).2
  have u : Pack c b (A ∪ B) {e} :=
    pack_one (mem_union_left _ a) (mem_union_right _ d) (ab _ a _ d) he
  have dm : Disjoint (ends M) (ends {e}) := by
    have hn1 : e.1 ∉ ends M := by
      intro v
      rcases mem_union.mp v with v|v
      · exact lt_irrefl _ (hl _ v _ (mem_singleton_self _))
      · exact disjoint_left.mp ab.disjoint a (mem_low.mp (h2 v)).1
    have hn2 : e.2 ∉ ends M := by
      intro v
      rcases mem_union.mp v with v|v
      · exact disjoint_left.mp ab.disjoint (h1 v) d
      · exact lt_irrefl _ (mem_low.mp (h2 v)).2
    rw [show ends {e} = {e.1,e.2} by simp [ends,opn,cls]]
    simp [hn1,hn2]
  have g := hm.stack u (by simpa [opn] using hl) (by simpa [cls] using ht) dm
  rw [union_comm M, singleton_union] at g
  have h3 : opn (insert e M) ⊆ A := by
    rw [opn,image_insert,insert_subset_iff]; exact ⟨a,h1⟩
  have h4 : cls (insert e M) ⊆ B := by
    rw [cls,image_insert,insert_subset_iff]; exact ⟨d,h2.trans (low_sub _ _)⟩
  exact ⟨board_iff.mpr ⟨g.restrict (union_subset_union h3 h4),h3,h4⟩,ne⟩

def Best (c : Color) (b : Bool) (A B : V) (m : ℕ) (e : ℤ × ℤ) : Prop :=
  ∀ N ∈ boards c b A B, (Finset.card N) = m → ∀ f, Top N f →
    e.1 ≤ f.1 ∧ (e.1 = f.1 → f.2 ≤ e.2)

theorem best_exists {m : ℕ} (hm : m+1 ≤ rect c b A B) :
    ∃ M ∈ boards c b A B, (Finset.card M) = m+1 ∧ ∃ e,
      Top M e ∧ Best c b A B (m+1) e := by
  classical
  let E := (A ×ˢ B).filter fun e => ∃ M ∈ boards c b A B, (Finset.card M) = m+1 ∧ Top M e
  have mem (M : Pairs) (h : M ∈ boards c b A B) (eq : (Finset.card M) = m+1) (f : ℤ × ℤ)
      (v : Top M f) : f ∈ E :=
    mem_filter.mpr ⟨mem_product.mpr ⟨board_left h v.1,board_right h v.1⟩, M,h,eq,v⟩
  have hE : E.Nonempty := by
    obtain ⟨M,h,hl,hr,e⟩ := rect_max c b A B
    obtain ⟨N,hN,eq⟩ := exists_subset_card_eq (hm.trans e.ge)
    obtain ⟨f,hf⟩ := has_top (show 0 < (Finset.card N) by omega)
    exact ⟨f,mem N (board_iff.mpr ⟨h.sub hN,(opn_sub hN).trans hl,(cls_sub hN).trans hr⟩) eq f hf⟩
  obtain ⟨f,hf,hmin⟩ := exists_min_image E Prod.fst hE
  let D := E.filter fun e => e.1 = f.1
  obtain ⟨e,he,hmax⟩ := exists_max_image D Prod.snd ⟨f,mem_filter.mpr ⟨hf,rfl⟩⟩
  obtain ⟨hE',hef⟩ := mem_filter.mp he
  obtain ⟨M,hM,eq,ht⟩ := (mem_filter.mp hE').2
  refine ⟨M,hM,eq,e,ht,?_⟩
  intro N hN hq v hv
  have hx := mem N hN hq v hv
  exact ⟨hef.trans_le (hmin _ hx),fun eh => hmax _ (mem_filter.mpr ⟨hx,eh.symm.trans hef⟩)⟩

def Canon (c : Color) (b : Bool) (A B : V) : ℕ → Pairs → Prop
  | 0, M => M = ∅
  | m+1, M => ∃ e, Top M e ∧ Best c b A B (m+1) e ∧
      Canon c b A (low B e.2) m (M.erase e)

theorem canon_exists (ab : Before A B) {m : ℕ} (le : m ≤ rect c b A B) :
    ∃ M ∈ boards c b A B, (Finset.card M) = m ∧ Canon c b A B m M := by
  induction m generalizing B with
  | zero =>
    exact ⟨∅,board_iff.mpr ⟨pack_empty _ _ _,by simp [opn],by simp [cls]⟩,rfl,rfl⟩
  | succ m ih =>
    obtain ⟨M,hM,eq,e,t,v⟩ := best_exists le
    have cd : (Finset.card (M.erase e)) = m := by rw [card_erase_of_mem t.1,eq];omega
    have he := t.drop hM
    obtain ⟨N,hN,hn,cn⟩ := ih (ab.sub Subset.rfl (low_sub _ _))
      (cd.ge.trans (le_sup (f := card) he))
    have ho : Before (opn N) {e.1} := by
      intro x hx y hy
      rw [mem_singleton.mp hy]
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
      have hp := card_pos.mpr (show N.Nonempty from ⟨_,hf⟩)
      obtain ⟨w,hw⟩ := has_top (show 0 < (Finset.card (M.erase e)) by omega)
      have hlt := (t.before (board_iff.mp hM).1.toShape).1 _ (mem_opn hw.1) _ (mem_singleton_self _)
      cases m with
      | zero => simp [Canon] at cn; simp [cn] at hf
      | succ m =>
        obtain ⟨g',hg',hgmin,_⟩ := cn
        have uh := (hg'.le (board_iff.mp hN).1.toShape hf).1
        exact lt_of_le_of_lt (uh.trans (hgmin _ he cd w hw).1) hlt
    obtain ⟨h',ne⟩ := board_add ab hN (board_left hM t.1) (board_right hM t.1)
      ((board_iff.mp hM).1.mono _ t.1) ho
    refine ⟨insert e N,h',by rw [card_insert_of_notMem ne,hn],e,⟨mem_insert_self _ _,?_⟩,v,
      by simpa [ne] using cn⟩
    intro f hf
    rcases mem_insert.mp hf with rfl|hf
    · exact le_rfl
    · exact (mem_low.mp (board_right hN hf)).2.le

theorem Top.cls_le (t : Top M e) (x : ℤ) (hx : x ∈ cls M) : x ≤ e.2 := by
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
  exact t.2 f hf

theorem cls_drop_inter (he : e.2 ∉ A) : A ∩ cls (M.erase e) = A ∩ cls M := by
  apply Subset.antisymm (inter_subset_inter Subset.rfl (cls_sub (erase_subset _ _)))
  intro x hx
  obtain ⟨h1,h2⟩ := mem_inter.mp hx
  obtain ⟨f,hf,rfl⟩ := mem_image.mp h2
  exact mem_inter.mpr ⟨h1,mem_cls (mem_erase.mpr ⟨by rintro rfl; contradiction,hf⟩)⟩

theorem canon_column {X Y : V} {l : ℕ} (xy : Initial X Y)
    (hm : M ∈ boards c b A X) (hn : N ∈ boards c b A Y)
    (em : (Finset.card M) = l) (en : (Finset.card N) = l) (tm : Top M e) (tn : Top N f)
    (bm : Best c b A X l e) (bn : Best c b A Y l f) : e.2 ≤ f.2 := by
  have aux : M ∈ boards c b A Y := by
    obtain ⟨h,hl,hr⟩ := board_iff.mp hm
    exact board_iff.mpr ⟨h.enlarge (union_subset_union Subset.rfl xy.1),hl,hr.trans xy.1⟩
  have a := bn _ aux em e tm
  by_cases hf : f.2 ∈ X
  · have hh : N ∈ boards c b A X := by
      obtain ⟨h,hl,hr⟩ := board_iff.mp hn
      have h' : cls N ⊆ X := fun x hx => xy.lower hf (hr hx) (tn.cls_le x hx)
      exact board_iff.mpr ⟨h.restrict (union_subset_union hl h'),hl,h'⟩
    exact a.2 (le_antisymm a.1 (bm _ hh en f tn).1)
  exact (xy.2 _ (board_right hm tm.1) _ (mem_sdiff.mpr ⟨board_right hn tn.1,hf⟩)).le

theorem canon_count {X Y Z : V} {m l : ℕ} (xy : Initial X Y) (zx : Initial Z X)
    (hm : M ∈ boards c b A X) (hn : N ∈ boards c b A Y)
    (em : (Finset.card M) = m) (en : (Finset.card N) = l) (cm : Canon c b A X m M) (cn : Canon c b A Y l N)
    (ml : m ≤ l) (top : m = l ∨ rect c b A X = m) :
    (Finset.card (Z ∩ cls N)) ≤ (Finset.card (Z ∩ cls M)) := by
  induction l generalizing X Y m M N with
  | zero =>
    simp [Canon] at cn
    simp [cn,cls]
  | succ l ih =>
    obtain ⟨f,tf,bf,cf⟩ := cn
    have en' : (Finset.card (N.erase f)) = l := by rw [card_erase_of_mem tf.1,en]; omega
    by_cases hml : m = l+1
    · rw [hml] at cm em
      obtain ⟨e,te,be,ce⟩ := cm
      have he := board_right hm te.1
      have hef := canon_column xy hm hn em en te tf be bf
      by_cases hz : e.2 ∈ Z
      · have hz' : cls M ⊆ Z := fun x hx =>
          zx.lower hz ((board_iff.mp hm).2.2 hx) (te.cls_le x hx)
        refine (card_le_card (inter_subset_right : Z ∩ cls N ⊆ cls N)).trans ?_
        rw [inter_eq_right.mpr hz',(board_iff.mp hn).1.card_cls,(board_iff.mp hm).1.card_cls,en,em]
      have hz' : f.2 ∉ Z := fun h => hz (zx.lower h he hef)
      have cut₁ := zx.restrict (zx.low_sub he hz) (low_sub X e.2)
      have cut₂ : Initial (low X e.2) (low Y f.2) :=
        ((low_ini X _).trans xy).restrict (by
          intro i hi
          obtain ⟨hi,h⟩ := mem_low.mp hi
          exact mem_low.mpr ⟨xy.1 hi,h.trans_le hef⟩) (low_sub _ _)
      have em' : (Finset.card (M.erase e)) = l := by rw [card_erase_of_mem te.1,em]; omega
      rw [← cls_drop_inter (M := M) hz,← cls_drop_inter (M := N) hz']
      exact ih cut₂ cut₁ (te.drop hm) (tf.drop hn) em' en' ce cf le_rfl (Or.inl rfl)
    have hr := top.resolve_left hml
    have hfy := board_right hn tf.1
    have hf : f.2 ∉ X := by
      intro h
      obtain ⟨g,hl,hu⟩ := board_iff.mp hn
      have h' : cls N ⊆ X := fun x hx => xy.lower h (hu hx) (tf.cls_le x hx)
      have := g.le_rect hl h'
      omega
    have hf' : f.2 ∉ Z := fun h => hf (zx.1 h)
    rw [← cls_drop_inter (M := N) hf']
    have cut := xy.restrict (xy.low_sub hfy hf) (low_sub _ _)
    exact ih cut zx hm (tf.drop hn) em en' cm cf (by omega) (Or.inr hr)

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

theorem suf_sub (U : V) (i : ℕ) : suf U i ⊆ U := sdiff_subset

theorem pre_suf (U : V) (i : ℕ) : Before (pre U i) (suf U i) := (pre_ini U i).2

theorem pre_union (U : V) (i : ℕ) : pre U i ∪ suf U i = U := (pre_ini U i).sum

theorem pre_cut (U : V) (h : i ≤ j) : Initial (pre U i) (pre U j) :=
  (pre_ini U i).restrict ((pre_ini U i).subset (pre_ini U j)
    (by rw [pre_size,pre_size];omega)) (pre_sub _ _)

theorem pre_mono (U : V) (h : i ≤ j) : pre U i ⊆ pre U j := (pre_cut U h).1

@[simp] theorem pre_all (U : V) : pre U (Finset.card U) = U :=
  eq_of_subset_of_card_le (pre_sub _ _) (pre_len le_rfl).ge

@[simp] theorem pre_zero (U : V) : pre U 0 = ∅ :=
  card_eq_zero.mp (pre_len (Nat.zero_le _))

theorem Initial.compl_rev (h : Initial A U) : Initial (revV (U \ A)) (revV U) := by
  have e := congrArg revV h.sum
  rw [revV_union,union_comm] at e
  exact e ▸ initial_union h.2.rev

theorem rev_suf (U : V) (i : ℕ) : revV (suf U i) = pre (revV U) ((Finset.card U)-i) :=
  (pre_ini U i).compl_rev.eq (pre_ini _ _) (by
    change (Finset.card (revV (suf U i))) = _
    rw [revV_card,suf_len,pre_size,revV_card];omega)

theorem rev_pre (U : V) (h : i ≤ (Finset.card U)) : revV (pre U i) = suf (revV U) ((Finset.card U)-i) := by
  have e := rev_suf (revV U) ((Finset.card U)-i)
  rw [revV_twice,revV_card,Nat.sub_sub_self h] at e
  rw [← e,revV_twice]

theorem rect_cols (c : Color) (b : Bool) (A B : V) : rect c b A B ≤ (Finset.card B) := by
  obtain ⟨M,h,_,r,e⟩ := rect_max c b A B
  rw [← e,← h.card_cls]
  exact card_le_card r

def Gap (f : ℕ → ℕ) (d j : ℕ) : Prop := f j = d ∧ ∀ i < j, f i < d

theorem gap_exists {f : ℕ → ℕ} (e : f 0 = 0)
    (step : ∀ i, f (i+1) ≤ f i + 1) (h : d ≤ f z) : ∃ j ≤ z, Gap f d j := by
  have u : ∃ i, d ≤ f i := ⟨z,h⟩
  have sm : ∀ i < Nat.find u, f i < d := fun i hi => lt_of_not_ge (Nat.find_min u hi)
  refine ⟨Nat.find u,Nat.find_min' u h,le_antisymm ?_ (Nat.find_spec u),sm⟩
  cases hj : Nat.find u with
  | zero => rw [e];omega
  | succ i => have := sm i (by omega); have := step i;omega

def losses (c : Color) (b : Bool) (A U : V) (q : ℕ) : ℕ :=
  (Finset.card (pre U q)) - rect c b A (pre U q)

theorem losses_add (c : Color) (b : Bool) (A U : V) (q : ℕ) :
    losses c b A U q + rect c b A (pre U q) = (Finset.card (pre U q)) :=
  Nat.sub_add_cancel (rect_cols _ _ _ _)

theorem losses_gap (h : rect c b A U + d ≤ (Finset.card U)) : ∃ j ≤ (Finset.card U), Gap (losses c b A U) d j := by
  apply gap_exists
  · simp [losses]
  · intro i
    have := rect_mono c b (show A ⊆ A from Subset.rfl) (pre_mono U (show i ≤ i+1 by omega))
    unfold losses
    rw [pre_size,pre_size];omega
  · rw [losses,pre_all];omega

def misses (U : V) (M : Pairs) (j : ℕ) : ℕ := (Finset.card (pre U j \ cls M))

theorem misses_step (U : V) (M : Pairs) (i : ℕ) :
    misses U M (i+1) ≤ misses U M i + 1 := by
  have h := card_le_card (inter_subset_inter (pre_mono U (show i ≤ i+1 by omega))
    (show cls M ⊆ cls M from Subset.rfl))
  have x := card_sdiff_add_card_inter (pre U i) (cls M)
  have y := card_sdiff_add_card_inter (pre U (i+1)) (cls M)
  rw [pre_size] at x y
  unfold misses
  omega

theorem misses_mono (hi : i ≤ j) (hj : j ≤ l)
    (hm : M ∈ boards c b A (pre U j)) (hn : N ∈ boards c b A (pre U l))
    (em : (Finset.card M) = rect c b A (pre U j)) (en : (Finset.card N) = rect c b A (pre U l))
    (cm : Canon c b A (pre U j) (rect c b A (pre U j)) M)
    (cn : Canon c b A (pre U l) (rect c b A (pre U l)) N) :
    misses U M i ≤ misses U N i := by
  have h := canon_count (pre_cut U hj) (pre_cut U hi) hm hn em en cm cn
    (rect_mono _ _ Subset.rfl (pre_mono U hj)) (Or.inr rfl)
  have := card_sdiff_add_card_inter (pre U i) (cls M)
  have := card_sdiff_add_card_inter (pre U i) (cls N)
  unfold misses
  omega

theorem selector (h : Before A U) (g : Gap (losses c b A U) d j) :
    ∃ P : ℕ → ℕ, (∀ q, j ≤ q → P q ≤ j ∧
      ∃ M ∈ boards c b A (pre U q), (Finset.card M) = rect c b A (pre U q) ∧ misses U M (P q) = d) ∧
      (∀ q l, j ≤ q → q ≤ l → P l ≤ P q) := by
  choose F hf ef cf using fun q => canon_exists (c := c) (b := b)
    (h.sub Subset.rfl (pre_sub U q)) (m := rect c b A (pre U q)) le_rfl
  have hit : misses U (F j) j = d := by
    have hh := board_iff.mp (hf j)
    have hz := card_sdiff_add_card_eq_card hh.2.2
    rw [hh.1.card_cls,ef] at hz
    rw [← g.1,losses,misses];omega
  have get (q : ℕ) : ∃ i ≤ j, Gap (misses U (F (max j q))) d i := by
    apply gap_exists (by simp [misses]) (misses_step _ _)
    exact hit.ge.trans (misses_mono le_rfl (le_max_left _ _) (hf _) (hf _)
      (ef _) (ef _) (cf _) (cf _))
  choose P hp gp using get
  have pg (q : ℕ) (hq : j ≤ q) : Gap (misses U (F q)) d (P q) := by
    simpa only [max_eq_right hq] using gp q
  refine ⟨P,fun q hq => ⟨hp q,F q,hf q,ef q,(pg q hq).1⟩,?_⟩
  intro q l hq hl
  by_contra! hn
  have hlt := (pg l (hq.trans hl)).2 _ hn
  have hu := misses_mono ((hp q).trans hq) hl (hf _) (hf _) (ef _) (ef _) (cf _) (cf _)
  exact (not_lt_of_ge ((pg q hq).1.ge.trans hu)) hlt

theorem coupled_cuts {L R : ℕ} {P Q : ℕ → ℕ} (h : L+R ≤ z)
    (pl : ∀ q, L ≤ q → P q ≤ L) (pr : ∀ q, R ≤ q → Q q ≤ R)
    (ml : ∀ q l, L ≤ q → q ≤ l → P l ≤ P q)
    (mr : ∀ q l, R ≤ q → q ≤ l → Q l ≤ Q q) :
    ∃ p q, p ≤ L ∧ L ≤ q ∧ q ≤ z ∧ z ≤ q+R ∧ P q = p ∧ Q (z-p) = z-q := by
  let F := fun q => z - Q (z - P q)
  have bounds (q : ℕ) (hq : L ≤ q) : L ≤ F q ∧ F q ≤ z ∧ z ≤ F q+R := by
    have := pl q hq
    have := pr (z-P q) (by omega)
    unfold F;omega
  have ex : ∃ q, L ≤ q ∧ F q ≤ q := ⟨z,by omega,(bounds z (by omega)).2.1⟩
  let q := Nat.find ex
  obtain ⟨hx,hy⟩ : L ≤ q ∧ F q ≤ q := Nat.find_spec ex
  have hq := pl q hx
  obtain ⟨lb,ub,le⟩ := bounds q hx
  have mp := ml _ _ lb hy
  have mq := mr (z-P (F q)) (z-P q) (by have := pl _ lb;omega) (by omega)
  have hlow : q ≤ F q := Nat.find_min' ex ⟨lb, Nat.sub_le_sub_left mq z⟩
  have e : F q = q := le_antisymm hy hlow
  refine ⟨P q,q,hq,hx,by omega,by omega,rfl,?_⟩
  have := pr (z-P q) (by omega)
  unfold F at e;omega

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

theorem Clique.fill (h : Clique c b A) (af : Before A X)
    (bound : (Finset.card X) + rect c (!b) A X ≤ (Finset.card A)) :
    ∃ M, Pack c b (A ∪ X) M ∧ opn M ⊆ A ∧ (Finset.card M) = (Finset.card X) := by
  obtain ⟨L,J,alj,lj,el,ej⟩ := split_card (A := A)
    (l := (Finset.card A)-(Finset.card X)) (r := (Finset.card X)) (by omega)
  have la : L ⊆ A := alj ▸ subset_union_left
  have ja : J ⊆ A := alj ▸ subset_union_right
  obtain ⟨P,sh,op,cl⟩ := pair_up (af.sub ja Subset.rfl) ej
  obtain ⟨R,S,r,s,red,blue,dl,len⟩ := sh.paint c b
  have sj : opn S ⊆ J := op ▸ opn_sub s
  have rj : opn R ⊆ J := op ▸ opn_sub r
  have rx : cls R ⊆ X := cl ▸ cls_sub r
  have sx : cls S ⊆ X := cl ▸ cls_sub s
  have le := blue.le_rect (sj.trans ja) sx
  obtain ⟨I,il,ei⟩ := exists_subset_card_eq (s := L) (n := (Finset.card S)) (by omega)
  obtain ⟨N,ns,no,nc⟩ := pair_up (lj.sub il sj) (ei.trans blue.card_opn.symm)
  have ne : ends N ⊆ A := by
    rw [ends,no,nc];exact union_subset (il.trans la) (sj.trans ja)
  have d : Disjoint (ends N) (ends R) := by
    rw [ends,ends,no,nc,disjoint_union_right,disjoint_union_left]
    exact ⟨⟨lj.disjoint.mono il rj,dl.symm⟩,af.disjoint.mono (by simpa [ends,no,nc] using ne) rx⟩
  have hl : Before (opn N) (opn R) := by rw [no];exact lj.sub il rj
  have hu : Before (cls N) (cls R) := by rw [nc];exact af.sub (sj.trans ja) rx
  have ea : ends P ⊆ A ∪ X := by rw [ends,op,cl];exact union_subset_union ja Subset.rfl
  obtain ⟨h',eq⟩ := (h.pack ns ne).stack_eq red hl hu d (subset_union_left (s₂ := X)) ea
  refine ⟨_,h',by rw [opn_union,no];exact union_subset (il.trans la) (rj.trans ja),?_⟩
  have e1 := ns.card_opn
  have e2 := sh.card_cls
  rw [no,ei] at e1
  rw [cl] at e2
  omega

structure Blocks (c : Color) (b : Bool) (A U B : V) (k : ℕ) : Prop where
  au : Before A U
  ub : Before U B
  ab : Before A B
  left : Clique c b A
  right : Clique c (!b) B
  small : ∀ i, rank c i (A ∪ (U ∪ B)) < k

theorem Blocks.rev (h : Blocks c b A U B k) :
    Blocks (mirror c) (!b) (revV B) (revV U) (revV A) k := by
  refine ⟨h.ub.rev,h.au.rev,h.ab.rev,h.right.rev,by simpa using h.left.rev,?_⟩
  intro i
  rw [show revV B ∪ (revV U ∪ revV A) = revV (A ∪ (U ∪ B)) by
    simp only [revV_union];ac_rfl,rank_rev]
  exact h.small i

theorem Blocks.limit (h : Blocks c b A U B k) (i : Bool) :
    rect c i A U < k :=
  lt_of_le_of_lt (rect_mono c i subset_union_left
    (Subset.trans subset_union_left subset_union_right)) (h.small i)

theorem Blocks.tail (h : Blocks c b A U B k) (z : (Finset.card U) = k+d)
    (hm : Pack c b (U ∪ B) M) (mo : opn M ⊆ U) (mc : cls M ⊆ suf U q ∪ B)
    (md : (Finset.card (suf U q \ opn M)) = d) : (Finset.card A) + (Finset.card M) < k + rect c (!b) A (pre U q) := by
  let F := pre U q \ opn M
  have f : F ⊆ pre U q := sdiff_subset
  have fu := f.trans (pre_sub _ _)
  have fl : (Finset.card F) + (Finset.card M) = k := by
    have e := card_sdiff_add_card_eq_card mo
    have p : U \ opn M = F ∪ (suf U q \ opn M) := by
      rw [← union_sdiff_distrib,pre_union]
    rw [p,card_union_of_disjoint ((pre_suf U q).disjoint.mono f sdiff_subset),
      md,hm.card_opn] at e
    omega
  by_contra! hf
  have le := rect_mono c (!b) (show A ⊆ A from Subset.rfl) f
  obtain ⟨N,hn,no,ne⟩ := h.left.fill (h.au.sub Subset.rfl fu) (by omega)
  have co := (ends_right N).trans hn.vertices
  have hl := h.au.sub no mo
  have hh : Before (A ∪ F) (suf U q ∪ B) :=
    before_union_left.mpr
      ⟨before_union_right.mpr ⟨h.au.sub Subset.rfl (suf_sub _ _),h.ab⟩,
       before_union_right.mpr ⟨(pre_suf U q).sub f Subset.rfl,h.ub.sub fu Subset.rfl⟩⟩
  have hd : Disjoint (ends N) (ends M) := by
    apply Disjoint.mono_left hn.vertices
    rw [ends,disjoint_union_right,disjoint_union_left]
    exact ⟨⟨h.au.disjoint.mono_right mo,sdiff_disjoint⟩,hh.disjoint.mono_right mc⟩
  obtain ⟨u,eu⟩ := hn.stack_eq hm hl (hh.sub co mc) hd
    (union_subset_union Subset.rfl (fu.trans subset_union_left)) subset_union_right
  exact (not_le_of_gt (h.small b)) (by have := u.le; omega)

theorem Blocks.bridge (h : Blocks c b A U B k) (z : (Finset.card U) = k+d)
    (pq : p ≤ q) (hm : M ∈ boards c b (suf U p) B) (md : (Finset.card (suf U q \ opn M)) = d)
    (hn : Pack c b X N) (no : opn N ⊆ pre U p) (nc : cls N ⊆ suf U q \ opn M) :
    (Finset.card A) + (Finset.card N) + (Finset.card M) < k + rect c (!b) A (pre U q) := by
  obtain ⟨g,mo,mc⟩ := board_iff.mp hm
  have nu := no.trans (pre_sub _ _)
  have cu := nc.trans (sdiff_subset.trans (suf_sub _ _))
  have hd : Disjoint (ends N) (ends M) := by
    rw [ends,ends,disjoint_union_right,disjoint_union_left]
    exact ⟨⟨(pre_suf U p).disjoint.mono no mo,sdiff_disjoint.mono_left nc⟩,
      h.ub.disjoint.mono (union_subset nu cu) mc⟩
  have gn : Pack c b U N := hn.restrict (union_subset nu cu)
  obtain ⟨m,em⟩ := gn.stack_eq g ((pre_suf U p).sub no mo) (h.ub.sub cu mc) hd
    subset_union_left (union_subset_union (suf_sub U p) Subset.rfl)
  have hh : suf U q \ opn (N ∪ M) = suf U q \ opn M := by
    rw [opn_union]
    ext i
    simp only [mem_sdiff,mem_union]
    have ht : i ∈ opn N → i ∉ suf U q := fun hi => disjoint_left.mp
      ((pre_suf U q).disjoint.mono_left (no.trans (pre_mono _ pq))) hi
    tauto
  have le := h.tail (q := q) z m
    (by rw [opn_union];exact union_subset nu (mo.trans (suf_sub _ _)))
    (by rw [cls_union];exact union_subset_union (nc.trans sdiff_subset) mc) (hh ▸ md)
  omega

theorem board_rev (h : M ∈ boards c b A B) :
    revM M ∈ boards (mirror c) b (revV B) (revV A) := by
  obtain ⟨g,hl,hr⟩ := board_iff.mp h
  refine board_iff.mpr ⟨by rw [union_comm,← revV_union];exact g.rev,
    by rw [opn_rev];exact revV_sub hr,by rw [cls_rev];exact revV_sub hl⟩

theorem rev_sdiff (A B : V) : revV (A \ B) = revV A \ revV B := by ext;simp

theorem Blocks.separated (h : Blocks c b A U B k) (z : (Finset.card U) = k+d)
    (len : (Finset.card A) + (Finset.card B) + d + 1 = 2*k) {L R : ℕ} (g : Gap (losses c (!b) A U) d L)
    (r : Gap (losses (mirror c) b (revV B) (revV U)) d R) (sep : L+R ≤ (Finset.card U)) :
    False := by
  obtain ⟨P,pl,pm⟩ := selector h.au g
  obtain ⟨Q,qr,qm⟩ := selector h.ub.rev r
  obtain ⟨p,q,lp,lq,qe,_,ep,eq⟩ := coupled_cuts sep
    (fun i hi => (pl i hi).1) (fun i hi => (qr i hi).1) pm qm
  have pq := lp.trans lq
  have pe := pq.trans qe
  obtain ⟨S,hs,es,ds⟩ := (pl q lq).2
  obtain ⟨T,ht,et,dt⟩ := (qr ((Finset.card U)-p) (by omega)).2
  rw [ep,misses] at ds
  rw [eq,misses,← rev_suf U q] at dt
  rw [← rev_suf U p] at ht et
  rw [rect_rev] at et
  have gt := board_rev ht
  rw [mirror_twice,revV_twice,revV_twice] at gt
  have dr : (Finset.card (suf U q \ opn (revM T))) = d := by
    rw [opn_rev,← revV_card (suf U q \ revV (cls T)),rev_sdiff,revV_twice,dt]
  have hh := (pre_suf U q).sub ((show pre U p \ cls S ⊆ pre U p from sdiff_subset).trans
    (pre_mono _ pq)) (show suf U q \ opn (revM T) ⊆ suf U q from sdiff_subset)
  obtain ⟨E,sh,eo,ec⟩ := pair_up hh (ds.trans dr.symm)
  obtain ⟨H,J,h1,h2,ch,cj,_,ce⟩ := sh.paint c b
  have o1 := opn_sub h1
  have c1 := cls_sub h1
  have o2 := revV_sub (opn_sub h2)
  have c2 := revV_sub (cls_sub h2)
  rw [eo] at o1
  rw [ec] at c1
  rw [eo,rev_sdiff,rev_pre U pe,← opn_rev] at o2
  rw [ec,rev_sdiff,opn_rev,revV_twice,rev_suf] at c2
  have u := h.bridge z pq gt dr ch (o1.trans sdiff_subset) c1
  have gs := board_rev hs
  rw [rev_pre U qe] at gs
  have dl : (Finset.card (suf (revV U) ((Finset.card U)-p) \ opn (revM S))) = d := by
    rw [← rev_pre U pe,opn_rev,← rev_sdiff,revV_card,ds]
  have v := h.rev.bridge (by rw [revV_card,z])
    (Nat.sub_le_sub_left pq (Finset.card U)) gs dl cj.rev
    (by rw [opn_rev];exact c2.trans sdiff_subset) (by rw [cls_rev];exact o2)
  rw [Bool.not_not,← rev_suf,rect_rev,revM_card,revM_card,revV_card] at v
  rw [revM_card] at u
  have he := sh.card_opn
  rw [eo,ds] at he
  omega

structure Scheme (n u : ℕ) (c : Color) (b : Bool) (A U B : V) (k : ℕ) : Prop
    extends Blocks c b A U B k where
  faces : Facing n u c (A ∪ (U ∪ B)) b
  a : 2 ≤ (Finset.card A)
  bsize : 2 ≤ (Finset.card B)

theorem Scheme.rev (h : Scheme n u c b A U B k) :
    Scheme n u (mirror c) (!b) (revV B) (revV U) (revV A) k := by
  refine ⟨h.toBlocks.rev,?_,by simpa using h.bsize,by simpa using h.a⟩
  rw [show revV B ∪ (revV U ∪ revV A) = revV (A ∪ (U ∪ B)) by
    simp only [revV_union];ac_rfl]
  exact h.faces.rev

theorem Scheme.control (h : Scheme n u c b A U B k) (cut : U = X ∪ Y)
    (xy : Before X Y) :
    rect c (!b) A X + rect c b Y B + 2 ≤ k ∧
    rank c (!b) (A ∪ X) + rect c b Y B + 2 ≤ k ∧
    (Finset.card A) + (Finset.card X) + 3 * rect c b Y B + 3 ≤ 3*k := by
  have ax := h.au.sub Subset.rfl (show X ⊆ U from cut ▸ subset_union_left)
  have ay := h.au.sub Subset.rfl (show Y ⊆ U from cut ▸ subset_union_right)
  have xb := h.ub.sub (show X ⊆ U from cut ▸ subset_union_left) Subset.rfl
  have yb := h.ub.sub (show Y ⊆ U from cut ▸ subset_union_right) Subset.rfl
  have all : A ∪ (U ∪ B) = A ∪ X ∪ (Y ∪ B) := by rw [cut];ac_rfl
  have lr : Before (A ∪ X) (Y ∪ B) :=
    before_union_left.mpr ⟨before_union_right.mpr ⟨ay,h.ab⟩,before_union_right.mpr ⟨xy,xb⟩⟩
  have l := h.a.trans (card_le_card (show A ⊆ A ∪ X from subset_union_left))
  have r := h.bsize.trans (card_le_card (show B ⊆ Y ∪ B from subset_union_right))
  obtain ⟨dl,dr⟩ := h.faces.dominates _ _ all lr l r
  have le := rank_cat c b lr
  rw [← all] at le
  have sm := le.trans_lt (h.small b)
  have sl : rect c (!b) A X ≤ rank c (!b) (A ∪ X) :=
    rect_mono _ _ subset_union_left subset_union_right
  have sr : rect c b Y B ≤ rank c b (Y ∪ B) :=
    rect_mono _ _ subset_union_left subset_union_right
  have sub : A ∪ X ⊆ A ∪ (U ∪ B) := by rw [all];exact subset_union_left
  have hi : (Finset.card (A ∪ X)) < (Finset.card (A ∪ (U ∪ B))) := by
    rw [all,card_union_of_disjoint lr.disjoint];omega
  have good := h.faces.induced sub hi
  rw [Good,formula_side c (A ∪ X) b,formula,max_eq_left dl.le,
    card_union_of_disjoint ax.disjoint] at good
  omega

theorem losses_rev_add (c : Color) (b : Bool) (B U : V) (j : ℕ) :
    losses (mirror c) b (revV B) (revV U) ((Finset.card U)-j) + rect c b (suf U j) B = (Finset.card U)-j := by
  have := losses_add (mirror c) b (revV B) (revV U) ((Finset.card U)-j)
  rwa [← rev_suf,rect_rev,revV_card,suf_len] at this

theorem Scheme.slack (h : Scheme n u c b A U B k) (z : (Finset.card U) = k+d) (hj : j ≤ (Finset.card U)) :
    d+2 ≤ losses c (!b) A U j + losses (mirror c) b (revV B) (revV U) ((Finset.card U)-j) := by
  have le := (h.control (pre_union U j).symm (pre_suf U j)).1
  have left := losses_add c (!b) A U j
  rw [pre_len hj] at left
  have right := losses_rev_add c b B U j
  omega

theorem hole_pair (h : (Finset.card A) = 2) : ∃ x ∈ A, ∃ y ∈ A, x < y := by
  obtain ⟨x,L,rfl,hx,hl⟩ := take_first (card_pos.mp (by omega : 0 < (Finset.card A)))
  rw [card_insert_of_notMem hx] at h
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < (Finset.card L))
  exact ⟨x,mem_insert_self _ _,y,mem_insert_of_mem hy,hl x (mem_singleton_self _) y hy⟩

theorem hole_rev {w : ℤ} (hx : w ∈ X \ cls M) : -w ∈ revV X \ opn (revM M) := by
  simpa [opn_rev,rev_sdiff] using hx

theorem hole_rev' {w : ℤ} (hx : w ∈ X \ opn M) : -w ∈ revV X \ cls (revM M) := by
  simpa using hx

theorem opp_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

theorem Blocks.stall_force {v w : ℤ} (h : Blocks c b A U B k)
    (dec : U = X ∪ {v} ∪ Y) (xv : Before X {v}) (vy : Before {v} Y)
    (ms : M ∈ boards c (!b) A X) (nt : N ∈ boards c b Y B)
    (x0 : x ∈ X \ cls M) (y0 : y ∈ X \ cls M) (xy : x < y)
    (w0 : w ∈ Y \ opn N) (area : 2 * (Finset.card M) ≤ (Finset.card A))
    (limit : rank c (!b) (A ∪ (X ∪ {v})) ≤ (Finset.card M))
    (total : k ≤ (Finset.card M)+(Finset.card N)+2) : c y w ≠ b := by
  intro col
  obtain ⟨hm,mo,mc⟩ := board_iff.mp ms
  obtain ⟨hn,no,nc⟩ := board_iff.mp nt
  have xi := (mem_sdiff.mp x0).1
  have yi := (mem_sdiff.mp y0).1
  have wi := (mem_sdiff.mp w0).1
  have vv := mem_singleton_self v
  have ax := h.au.sub Subset.rfl (show X ⊆ U by rw [dec];exact subset_union_left.trans subset_union_left)
  have av := h.au.sub Subset.rfl (show {v} ⊆ U by rw [dec];exact subset_union_right.trans subset_union_left)
  have yb := h.ub.sub (show Y ⊆ U by rw [dec];exact subset_union_right) Subset.rfl
  have xb := before_union_left.mp (before_union_left.mp
    (show Before (X ∪ {v} ∪ Y) B from dec ▸ h.ub)).1
  have hx : x ∉ ends M := by
    rw [ends,mem_union,not_or]
    exact ⟨fun u => disjoint_left.mp ax.disjoint (mo u) xi,(mem_sdiff.mp x0).2⟩
  have forced : c x v = b := by
    by_contra he
    have eh : c x v = !b := opp_of_ne he
    have le := pair_stack hm (pack_empty c (!b) {v}) (before_union_left.mpr ⟨av,xv⟩)
      (mem_union_right _ xi) vv hx (by simp [ends,opn,cls])
      (ax.sub mo (singleton_subset_iff.mpr xi)) (by simp [Before,cls]) eh
    rw [union_assoc,card_empty] at le
    omega
  have vb : Before (X ∪ {v}) (Y ∪ B) := before_union_right.mpr
    ⟨before_union_left.mpr ⟨xv.trans vy (singleton_nonempty _),vy⟩,before_union_left.mpr xb⟩
  have p := pack_one (A := X ∪ {v}) (mem_union_left _ xi) (mem_union_right _ vv)
    (xv _ xi _ vv) forced
  have hy : y ∉ ends {(x,v)} := by
    have := xv y yi v vv
    simp [ends,opn,cls];omega
  have hw : w ∉ ends N := by
    rw [ends,mem_union,not_or]
    exact ⟨(mem_sdiff.mp w0).2,fun u => disjoint_left.mp yb.disjoint wi (nc u)⟩
  have le := pair_stack p hn vb (mem_union_left _ yi) (mem_union_left _ wi) hy hw
    (by simpa [Before,opn] using xy) (yb.sub (singleton_subset_iff.mpr wi) nc) col
  rw [card_singleton,← union_assoc,← dec] at le
  have cat := (rank_cat c b (before_union_right.mpr ⟨h.au,h.ab⟩)).trans_lt (h.small b)
  have low := h.left.lower area
  omega

theorem Scheme.stall {v : ℤ} (h : Scheme n u c b A U B k)
    (dec : U = X ∪ {v} ∪ Y) (xv : Before X {v}) (vy : Before {v} Y)
    (len : (Finset.card A) + (Finset.card B) + 4 = 2*k) (z : (Finset.card U) = k+3)
    (sx : (Finset.card X) = rect c (!b) A X + 2) (ty : (Finset.card Y) = rect c b Y B + 2) :
    False := by
  have left := h.control dec (before_union_left.mpr
    ⟨xv.trans vy (singleton_nonempty _),vy⟩)
  have re : revV U = revV Y ∪ {-v} ∪ revV X := by
    rw [dec,revV_union,revV_union,revV_singleton];ac_rfl
  have yv := vy.rev
  have vx := xv.rev
  rw [revV_singleton] at vx yv
  have right := h.rev.control re (before_union_left.mpr
    ⟨yv.trans vx (singleton_nonempty _),vx⟩)
  rw [card_union_of_disjoint xv.disjoint,card_singleton] at left
  rw [card_union_of_disjoint yv.disjoint,card_singleton,revV_card,revV_card,
    rect_rev,Bool.not_not] at right
  have size := z
  rw [dec,card_union_of_disjoint (before_union_left.mpr
    ⟨xv.trans vy (singleton_nonempty _),vy⟩).disjoint,card_union_of_disjoint xv.disjoint,
    card_singleton] at size
  obtain ⟨S,hs,so,sc,es⟩ := rect_max c (!b) A X
  obtain ⟨T,ht,to',tc,et⟩ := rect_max c b Y B
  have ms := board_iff.mpr ⟨hs,so,sc⟩
  have mt := board_iff.mpr ⟨ht,to',tc⟩
  have ds := card_sdiff_add_card_eq_card sc
  have dt := card_sdiff_add_card_eq_card to'
  rw [hs.card_cls] at ds
  rw [ht.card_opn] at dt
  obtain ⟨x,hx,y,hy,xy⟩ := hole_pair (by omega : (Finset.card (X \ cls S)) = 2)
  obtain ⟨w,hw,r,hr,wr⟩ := hole_pair (by omega : (Finset.card (Y \ opn T)) = 2)
  have col := h.stall_force dec xv vy ms mt hx hy xy hw (by omega) (by omega) (by omega)
  have mt' : revM T ∈ boards (mirror c) (!(!b)) (revV B) (revV Y) := by
    rw [Bool.not_not];exact board_rev mt
  have contra := h.rev.stall_force re yv vx mt' (board_rev ms) (hole_rev' hr)
    (hole_rev' hw) (neg_lt_neg wr) (hole_rev hy) (by rw [revM_card,revV_card];omega)
    (by rw [Bool.not_not,revM_card];omega) (by rw [revM_card,revM_card];omega)
  exact contra (by simpa [mirror] using opp_of_ne col)

theorem pre_step (hi : i < (Finset.card U)) :
    ∃ v, pre U (i+1) = pre U i ∪ {v} ∧ Before (pre U i) {v} ∧ Before {v} (suf U (i+1)) := by
  have g := pre_cut U (show i ≤ i+1 by omega)
  have len := g.len
  rw [pre_len hi.le,pre_len (show i+1 ≤ (Finset.card U) by omega)] at len
  obtain ⟨v,hv⟩ := card_eq_one.mp (by omega : (Finset.card (pre U (i+1) \ pre U i)) = 1)
  refine ⟨v,?_,?_,?_⟩
  · rw [← hv,g.sum]
  · rw [← hv];exact g.2
  · rw [← hv];exact (pre_suf U _).sub sdiff_subset Subset.rfl

theorem Scheme.middle (h : Scheme n u c b A U B k) (z : (Finset.card U) = k+d)
    (len : (Finset.card A) + (Finset.card B) + d + 1 = 2*k) : 4 ≤ d := by
  obtain ⟨L,ll,g⟩ := losses_gap (c := c) (b := !b) (A := A) (U := U) (d := d)
    (by have := h.limit (!b);omega)
  obtain ⟨R,rr,r⟩ := losses_gap (c := mirror c) (b := b) (A := revV B) (U := revV U)
    (d := d) (by rw [revV_card];have := h.rev.limit b;omega)
  rw [revV_card] at rr
  by_cases sep : L+R ≤ (Finset.card U)
  · exact False.elim (h.separated z len g r sep)
  by_contra! hd
  have l := h.slack z ll
  rw [g.1] at l
  have f := r.2 ((Finset.card U)-L) (by omega)
  have dd : d = 3 := by omega
  subst d
  let i := (Finset.card U)-R
  have il : i < L := by unfold i;omega
  have s := h.slack z (il.le.trans ll)
  have ie : (Finset.card U)-i = R := by unfold i;omega
  rw [ie,r.1] at s
  have e := g.2 i il
  have step : L = i+1 := by
    by_contra ne
    have a := h.slack z (show i+1 ≤ (Finset.card U) by omega)
    have t := g.2 (i+1) (by omega)
    have t' := r.2 ((Finset.card U)-(i+1)) (by omega)
    omega
  obtain ⟨v,hv,xv,vy⟩ := pre_step (show i < (Finset.card U) by omega)
  rw [← step] at hv vy
  have dec : U = pre U i ∪ {v} ∪ suf U L := by rw [← hv,pre_union]
  have sx := losses_add c (!b) A U i
  have ty := losses_rev_add c b B U L
  exact h.stall dec xv vy (by omega) z (by omega) (by rw [suf_len];omega)

variable {v w : ℤ} {P : V}

structure Front (n u : ℕ) (c : Color) (b : Bool) (A : V) (v : ℤ) (Y : V) : Prop where
  av : Before A {v}
  vy : Before {v} Y
  cl : Clique c b A
  face : Facing n u c (A ∪ ({v} ∪ Y)) b

theorem Front.ay (h : Front n u c b A v Y) : Before A Y :=
  h.av.trans h.vy (singleton_nonempty _)

theorem Front.bad (h : Front n u c b A v Y) (hp : Initial P A)
    (sz : 2 ≤ (Finset.card P)) (ix : x ∈ P) (col : c x v ≠ b) :
    3 ≤ (Finset.card P) ∧ ((Finset.card P) = 3 → ∃ p, Inp c b ((A \ P) ∪ Y) p ∧
      rank c b ((A \ P) ∪ Y) + 1 = rank c b (A ∪ ({v} ∪ Y))) := by
  let R := (A \ P) ∪ Y
  let Z := A ∪ ({v} ∪ Y)
  have pr : Before P R := before_union_right.mpr ⟨hp.2,h.ay.sub hp.1 Subset.rfl⟩
  have vr : v ∉ R := by
    rw [show R = _ ∪ Y from rfl,mem_union,not_or]
    exact ⟨fun e => disjoint_left.mp h.av.disjoint (mem_sdiff.mp e).1 (mem_singleton_self _),
      disjoint_left.mp h.vy.disjoint (mem_singleton_self _)⟩
  have de : Z = P ∪ ({v} ∪ R) := by
    unfold R Z
    calc
      _ = (P ∪ (A \ P)) ∪ ({v} ∪ Y) := by rw [hp.sum]
      _ = _ := by ac_rfl
  have sep := before_union_right.mpr ⟨h.av.sub hp.1 Subset.rfl,pr⟩
  have sub : R ⊆ Z := by rw [de];exact subset_union_right.trans subset_union_right
  have size : (Finset.card Z) = (Finset.card P) + (1+(Finset.card R)) := by
    rw [de,card_union_of_disjoint sep.disjoint,card_union_of_disjoint
      (disjoint_singleton_left.mpr vr),card_singleton]
  have hl : rank c b R + 1 ≤ rank c b Z := by
    have low := (h.cl.sub hp.1).lower (k := 1) (by omega)
    have ml := rank_mono c b (show P ∪ R ⊆ Z by
      rw [de];exact union_subset_union Subset.rfl subset_union_right)
    have := (rank_cat c b pr).trans ml
    omega
  have hu : rank c (!b) R + 1 ≤ rank c (!b) Z := by
    obtain ⟨M,hm,eq⟩ := rank_max c (!b) R
    have after : Before {v} (cls M) := by
      intro a ha z hz
      rw [mem_singleton.mp ha]
      obtain ⟨e,he,rfl⟩ := mem_image.mp hz
      rcases mem_union.mp (hm.right he) with t|t
      · have ea := (mem_sdiff.mp t).1
        have hlt := hm.orient _ he
        have e0 : e.1 ∈ A := by
          rcases mem_union.mp (hm.left he) with s|s
          · exact (mem_sdiff.mp s).1
          exact False.elim (lt_asymm hlt (h.ay _ ea _ s))
        have eh := h.cl _ e0 _ ea hlt
        have em := hm.mono _ he
        cases b <;> simp_all only [Bool.not_true,Bool.not_false,Bool.false_eq_true,Bool.true_eq_false]
      · exact h.vy _ (mem_singleton_self _) _ t
    have hv := hm.enlarge (show R ⊆ {v} ∪ R from subset_union_right)
    have le := pair_stack (pack_empty c (!b) P) hv sep ix (mem_union_left _ (mem_singleton_self v))
      (by simp [ends,opn,cls]) (fun e => vr (hm.vertices e)) (by simp [opn,Before]) after
      (opp_of_ne col)
    rw [← de,eq,card_empty] at le
    omega
  have eq : rank c b Z = rank c (!b) Z := h.face.equal
  have diag : (Finset.card Z) = 3 * rank c b Z + 2 := h.face.diag
  have good : Good c R := h.face.induced sub (show (Finset.card R) < (Finset.card Z) by omega)
  rw [Good,formula_side c R b,formula] at good
  refine ⟨by omega,?_⟩
  intro sp
  have tt : Tight c R := by
    rw [Tight,formula_side c R b,formula];omega
  have se : (Finset.card Z) = n := h.face.size
  obtain ⟨p,all⟩ := tt.in_port (h.face.cap.sub sub) h.face.small (by omega)
  exact ⟨p,all b,show rank c b R + 1 = rank c b Z by omega⟩

theorem Front.early (h : Front n u c b A v Y) (hp : Initial P A)
    (lo : 2 ≤ (Finset.card P)) (hi : (Finset.card P) ≤ 3) (ix : x ∈ P) : c x v = b := by
  by_contra ne
  obtain ⟨lb,port⟩ := h.bad hp lo ix ne
  obtain ⟨w,⟨hw,M,hm,eq,wn,wa⟩,le⟩ := port (by omega)
  obtain ⟨z,L,ez,nz,lz⟩ := take_last (A := P) (card_pos.mp (by omega))
  have l : (Finset.card L) = 2 := by
    have := congrArg card ez
    rw [card_insert_of_notMem nz] at this;omega
  have il : Initial L P := by rw [ez,← singleton_union,union_comm];exact initial_union lz
  obtain ⟨a,ha,y,hy,ay⟩ := hole_pair l
  have zv : z ∈ P := ez ▸ mem_insert_self _ _
  have ya := hp.1 (il.1 hy)
  have yv : c y v = b := by
    by_contra hu
    have := (h.bad (il.trans hp) (by omega) hy hu).1
    omega
  have az := lz a ha z (mem_singleton_self _)
  have yz := lz y hy z (mem_singleton_self _)
  have p := pack_one (il.1 ha) zv az (h.cl _ (hp.1 (il.1 ha)) _ (hp.1 zv) az)
  have y0 : y ∉ ends {(a,z)} := by simp [ends,opn,cls];omega
  let R := (A \ P) ∪ Y
  have pr : Before P R := before_union_right.mpr ⟨hp.2,h.ay.sub hp.1 Subset.rfl⟩
  have sep := before_union_right.mpr ⟨h.av.sub hp.1 Subset.rfl,pr⟩
  have ex : ∃ t ∈ {v} ∪ R, t ∉ ends M ∧ Before {t} (cls M) ∧ c y t = b := by
    rcases mem_union.mp hw with w1|w2
    · exact ⟨w,mem_union_right _ hw,wn,wa,h.cl y ya w (mem_sdiff.mp w1).1 (hp.2 _ (il.1 hy) _ w1)⟩
    · have vw := h.vy.sub Subset.rfl (singleton_subset_iff.mpr w2)
      refine ⟨v,mem_union_left _ (mem_singleton_self _),?_,vw.trans wa (singleton_nonempty _),yv⟩
      intro hv
      rcases mem_union.mp (hm.vertices hv) with t|t
      · exact disjoint_left.mp h.av.disjoint (mem_sdiff.mp t).1 (mem_singleton_self _)
      · exact disjoint_left.mp h.vy.disjoint (mem_singleton_self _) t
  obtain ⟨t,ht,tn,ta,yt⟩ := ex
  have ue := pair_stack p (hm.enlarge subset_union_right) sep (il.1 hy) ht y0 tn
    (by simpa [opn,Before] using ay) ta yt
  have de : P ∪ ({v} ∪ R) = A ∪ ({v} ∪ Y) := by
    unfold R
    calc
      _ = (P ∪ (A \ P)) ∪ ({v} ∪ Y) := by ac_rfl
      _ = _ := by rw [hp.sum]
  rw [de,eq,card_singleton] at ue
  omega

theorem Shape.separate (h : Shape M) (hk : N ⊆ M) {T : Pairs} (ht : T ⊆ M)
    (d : Disjoint N T) : Disjoint (ends N) (ends T) := by
  rw [disjoint_left]
  intro i hi hj
  have sep {e f} (he : e ∈ N) (hf : f ∈ T)
      (eq : e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2) : False := by
    have ef := h.unique (hk he) (ht hf) eq
    exact disjoint_left.mp d he (ef.symm ▸ hf)
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj <;>
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi <;> obtain ⟨f,hf,eq⟩ := mem_image.mp hj <;>
    exact sep he hf (by omega)

def flood (c : Color) (b : Bool) (v : ℤ) : Color := fun i j => if j = v then b else c i j

theorem Front.flood_clique (h : Front n u c b A v Y) :
    Clique (flood c b v) b (A ∪ {v}) := by
  intro i hi j hj hl
  rw [flood]
  split
  · rfl
  next hn =>
    have hj' := (mem_union.mp hj).resolve_right (fun e => hn (mem_singleton.mp e))
    rcases mem_union.mp hi with hi|hi
    · exact h.cl _ hi _ hj' hl
    · exact False.elim (lt_asymm hl (h.av _ hj' _ hi))

theorem Front.to_v (h : Front n u c b A v Y) (hu : x ∈ A ∪ ({v} ∪ Y)) (le : x ≤ v) :
    x ∈ A ∪ {v} := by
  rcases mem_union.mp hu with ha|ha
  · exact mem_union_left _ ha
  rcases mem_union.mp ha with hx|hx
  · exact mem_union_right _ hx
  · exact False.elim ((not_lt_of_ge le) (h.vy _ (mem_singleton_self _) _ hx))

theorem Front.repair (h : Front n u c b A v Y) (lo : 2 ≤ (Finset.card A)) (hi : (Finset.card A) ≤ 6)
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
  let P := pre A 3
  have p := pre_ini A 3
  have ps : (Finset.card P) = min 3 (Finset.card A) := pre_size _ _
  have xp : e.1 ∉ P := by
    intro hx
    rw [ev] at hc
    exact hc (h.early (P := P) p (by omega) (by omega) hx)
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
  have kl : (Finset.card K) ≤ 3 := by omega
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
      ⟨oN.disjoint,cN.disjoint.mono_left ((pre_sub A 3).trans subset_union_left)⟩) (pk hx)⟩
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
      exact h.early (P := P) p (by omega) (by omega) fo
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

theorem Front.flood_rank (h : Front n u c b A v Y) (lo : 2 ≤ (Finset.card A)) (hi : (Finset.card A) ≤ 6)
    (i : Bool) : rank (flood c b v) i (A ∪ ({v} ∪ Y)) ≤ rank c i (A ∪ ({v} ∪ Y)) := by
  obtain ⟨M,hm,eq⟩ := rank_max (flood c b v) i (A ∪ ({v} ∪ Y))
  rw [← eq]
  by_cases e : ∀ f ∈ M, c f.1 f.2 = i
  · exact (show Pack c i (A ∪ ({v} ∪ Y)) M from ⟨hm.toShape,hm.vertices,e⟩).le
  push Not at e
  obtain ⟨f,hf,col⟩ := e
  exact h.repair lo hi hm hf col

theorem Front.flood_face (h : Front n u c b A v Y) (lo : 2 ≤ (Finset.card A)) (hi : (Finset.card A) ≤ 6) :
    Facing n u (flood c b v) (A ∪ ({v} ∪ Y)) b := by
  have sm := h.flood_rank lo hi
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

theorem Scheme.length (h : Scheme n u c b A U B k) : (Finset.card A) + ((Finset.card U) + (Finset.card B)) = n := by
  have e := h.faces.size
  rw [card_union_of_disjoint (before_union_right.mpr ⟨h.au,h.ab⟩).disjoint,
    card_union_of_disjoint h.ub.disjoint] at e
  exact e

theorem Scheme.space (h : Scheme n u c b A U B k) (e : n+1 = 3*k) (big : k ≤ (Finset.card U)) :
    k+4 ≤ (Finset.card U) := by
  have := h.length
  have := h.middle (d := (Finset.card U)-k) (by omega) (by omega)
  omega

theorem Scheme.enlarge (h : Scheme n u c b A U B k) (e : n+1 = 3*k) (big : k ≤ (Finset.card U))
    (hi : (Finset.card A) ≤ 6) : ∃ c' A' U', Scheme n u c' b A' U' B k ∧ (Finset.card A') = (Finset.card A)+1 ∧ k ≤ (Finset.card U') := by
  have sp := h.space e big
  obtain ⟨v,W,he,hv,lv⟩ := take_first (A := U) (card_pos.mp (by omega))
  rw [← singleton_union] at he
  subst U
  have av := (before_union_right.mp h.au).1
  have aw := (before_union_right.mp h.au).2
  have vb := (before_union_left.mp h.ub).1
  have wb := (before_union_left.mp h.ub).2
  have front : Front n u c b A v (W ∪ B) :=
    ⟨av,before_union_right.mpr ⟨lv,vb⟩,h.left,by rw [← union_assoc {v} W B];exact h.faces⟩
  have eq : A ∪ {v} ∪ (W ∪ B) = A ∪ ({v} ∪ (W ∪ B)) := union_assoc _ _ _
  have size : (Finset.card (A ∪ {v})) = (Finset.card A)+1 := by rw [card_union_of_disjoint av.disjoint,card_singleton]
  have fr := front.flood_face h.a hi
  rw [← eq] at fr
  rw [card_union_of_disjoint lv.disjoint,card_singleton] at sp
  refine ⟨flood c b v,A ∪ {v},W,
    ⟨⟨before_union_left.mpr ⟨aw,lv⟩,wb,before_union_left.mpr ⟨h.ab,vb⟩,
      front.flood_clique,?_,?_⟩,fr,by have := h.a;omega,h.bsize⟩,size,by omega⟩
  · intro x hx y hy xy
    have lt := vb v (mem_singleton_self _) y hy
    simpa [flood,lt.ne'] using h.right _ hx _ hy xy
  · intro i
    rw [eq]
    apply (front.flood_rank h.a hi i).trans_lt
    rw [← union_assoc {v} W B]
    exact h.small i

theorem Scheme.seven (h : Scheme n u c b A U B k) (e : n+1 = 3*k) (big : k ≤ (Finset.card U))
    {t : ℕ} (enough : 7 ≤ (Finset.card A)+t) :
    ∃ c' A' U', Scheme n u c' b A' U' B k ∧ 7 ≤ (Finset.card A') ∧ k ≤ (Finset.card U') := by
  induction t generalizing c A U with
  | zero => exact ⟨c,A,U,h,by omega,big⟩
  | succ t ih =>
    by_cases ha : 7 ≤ (Finset.card A)
    · exact ⟨c,A,U,h,ha,big⟩
    obtain ⟨d,X,W,g,sz,big'⟩ := h.enlarge e big (by omega)
    exact ih g big' (by omega)

theorem Scheme.ten (h : Scheme n u c b A U B k) (e : n+1 = 3*k) (big : k ≤ (Finset.card U)) :
    10 ≤ k := by
  obtain ⟨c',A',U',g,la,bi⟩ := h.seven e big (t := 7) (by omega)
  obtain ⟨d,B',W,g',lb,w⟩ := g.rev.seven e (by simpa using bi) (t := 7) (by omega)
  have size := g'.length
  rw [revV_card] at size
  have sp := g'.space e w
  omega

theorem Facing.ten (h : Facing n u c A b) : 9 ≤ rank c b A := by
  let k := rank c b A + 1
  have dia : (Finset.card A) + 1 = 3*k := by have := h.diag;unfold k;omega
  have e : n+1 = 3*k := by rw [← h.size];exact dia
  have kp : 2 ≤ k := Nat.succ_le_succ (h.positive _)
  have sm (i : Bool) : rank c i A < k := by
    by_cases eq : i = b
    · rw [eq];exact Nat.lt_succ_self _
    rw [opp_of_ne eq,← h.equal];exact Nat.lt_succ_self _
  obtain ⟨L,C,ac,lc,sl⟩ := cut (A := A) (m := 2) (by omega)
  let j := if k = 2 then 1 else 2
  have len := congrArg card ac
  rw [card_union_of_disjoint lc.disjoint] at len
  have jj : j ≤ (Finset.card C) := by unfold j;split <;> omega
  obtain ⟨U,B,cb,ub,su,sb⟩ := split_card (A := C) (l := (Finset.card C)-j) (r := j) (by omega)
  rw [cb] at ac lc
  have au := (before_union_right.mp lc).1
  have ab := (before_union_right.mp lc).2
  have left := h.pair (show Initial L A by rw [ac];exact initial_union lc) sl.ge (by omega)
  have right : Clique c (!b) B := by
    have f := h.rev
    have hi : Initial (revV B) (revV A) := by
      rw [ac,revV_union,revV_union,union_comm,union_comm (revV U),union_assoc]
      exact initial_union (before_union_right.mpr ⟨ub.rev,ab.rev⟩)
    have sz : (Finset.card (revV B)) ≤ 2 := by rw [revV_card,sb];unfold j;split <;> omega
    by_cases hn : 2 ≤ (Finset.card (revV B))
    · simpa using (f.pair hi hn (by omega)).rev
    · have ht := rank_size c (!(!b)) B
      rw [revV_card] at hn
      exact clique_of_zero (by omega)
  have g : Blocks c b L U B k := ⟨au,ub,ab,left,right,fun i => by rw [← ac];exact sm i⟩
  have big : k ≤ (Finset.card U) := by unfold j at *;split at su <;> omega
  by_cases hz : k = 2
  · have z : (Finset.card U) = k+0 := by simp [j,hz] at su;omega
    have l : (Finset.card L)+(Finset.card B)+0+1 = 2*k := by simp [j,hz] at sb;omega
    have g0 (d : Color) (t : Bool) (X Y : V) : Gap (losses d t X Y) 0 0 :=
      ⟨by simp [losses],by intro i hi;omega⟩
    exact False.elim (g.separated z l (g0 _ _ _ _) (g0 _ _ _ _) (Nat.zero_le _))
  have f : Scheme n u c b L U B k :=
    ⟨g,by rw [← ac];exact h,sl.ge,by simp [sb,j,hz]⟩
  have := f.ten e big
  unfold k at this
  omega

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

theorem forces_lower (ht : 1 ≤ t) (le : t ≤ u) (h : Forces m u t) :
    2*u+t-1 ≤ m := by
  let p := fun e : Fin m × Fin m => e.1.val
  let q := fun e : Fin m × Fin m => e.2.val
  obtain ⟨b,J,cardJ,orient,sep,_,col⟩ := h (fun e => decide (q e < 2*u-1))
  have ce : (Finset.card (J.image q)) = (Finset.card J) := by
    apply card_image_of_injOn
    intro e he f hf eq
    by_contra hn
    exact (sep _ he _ hf hn).2.2.2 (Fin.val_inj.mp eq)
  cases b with
  | false =>
    have sub : J.image q ⊆ Ico (2*u-1) m := by
      intro x hx
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      exact mem_Ico.mpr ⟨le_of_not_gt (of_decide_eq_false (col _ he)),e.2.isLt⟩
    have sz := card_le_card sub
    rw [ce,Nat.card_Ico] at sz
    change (Finset.card J) = t at cardJ
    omega
  | true =>
    have co : (Finset.card (J.image p)) = (Finset.card J) := by
      apply card_image_of_injOn
      intro e he f hf eq
      by_contra hn
      exact (sep _ he _ hf hn).1 (Fin.val_inj.mp eq)
    have dis : Disjoint (J.image p) (J.image q) := by
      rw [disjoint_left]
      intro x hx hy
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      obtain ⟨f,hf,eq⟩ := mem_image.mp hy
      have ef : e.1 = f.2 := Fin.val_inj.mp eq.symm
      by_cases same : e = f
      · subst f;exact (orient _ he).ne ef
      exact (sep _ he _ hf same).2.1 ef
    have sub : J.image p ∪ J.image q ⊆ range (2*u-1) := by
      intro x hx
      rw [mem_range]
      rcases mem_union.mp hx with hx|hx
      · obtain ⟨e,he,rfl⟩ := mem_image.mp hx
        exact lt_trans (show p e < q e from orient e he) (of_decide_eq_true (col _ he))
      · obtain ⟨e,he,rfl⟩ := mem_image.mp hx
        exact of_decide_eq_true (col _ he)
    have sz := card_le_card sub
    rw [card_union_of_disjoint dis,co,ce,card_range] at sz
    change (Finset.card J) = u at cardJ
    omega

end

end CarlNonNestedRows

namespace CarlNonNestedRows

open Finset

noncomputable section

variable {A B C D U X Y Z P Q : V} {c : Color} {b : Bool} {M N : Pairs}
  {x y a : ℤ} {i j k l m n d w t u E L : ℕ}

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

end CarlNonNestedRows
