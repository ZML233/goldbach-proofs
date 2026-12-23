import Mathlib

/- Forest cuts in sparse graphs, an improved general threshold.
   The original conjecture of Kaneko was rediscovered by
   Chernyshev, Rauch and Rautenbach, arXiv:2409.17724, Conjecture 1.
   See also Hartel, Rauch and Rautenbach, arXiv:2512.21298.

   We use ideas of Bogdanov et al., arXiv:2505.16179v2, Sections 4-5,
   on the form of low-degree vertices and lifting independent cuts.
   Two alternative contractions in Clinch et al., arXiv:2412.16018,
   Theorem 4.2, motivate our counting proof of the Chen-Yu theorem.

   The new step is to allow additional independent sets of vertices
   to be deleted, with acyclic incidence graphs and restrictions on
   partner triangles. A weighted greedy colouring arranges thirteen
   such sets. Summing the independent-cut bounds gives the gain.
   All the arguments used here are formalized below. -/

namespace CarlForestCuts

open Finset

open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {W X Y Z L R A S T : Finset V} {v w : V}

noncomputable def nb (G : SimpleGraph V) (W : Finset V) (v : V) : Finset V :=
  W.filter (G.Adj v)

@[simp] theorem mem_nb : w ∈ nb G W v ↔ w ∈ W ∧ G.Adj v w := by simp [nb]

@[simp] theorem no_loop : v ∉ nb G W v := fun h => (mem_nb.mp h).2.ne rfl

theorem nb_sub : nb G W v ⊆ W := fun _ h => (mem_nb.mp h).1

theorem nb_mono (h : X ⊆ Y) : nb G X v ⊆ nb G Y v :=
  fun _ hy => mem_nb.mpr ⟨h (mem_nb.mp hy).1, (mem_nb.mp hy).2⟩

theorem nb_erase (G : SimpleGraph V) (X : Finset V) (v w : V) :
    nb G (X.erase w) v = (nb G X v).erase w := by ext; simp; tauto

@[simp] theorem nb_erase_self (G : SimpleGraph V) (X : Finset V) (v : V) :
    nb G (X.erase v) v = nb G X v := by rw [nb_erase, erase_eq_of_notMem no_loop]

theorem nb_union (G : SimpleGraph V) (X Y : Finset V) (v : V) :
    nb G (X ∪ Y) v = nb G X v ∪ nb G Y v := by ext; simp; tauto

theorem degree_split (G : SimpleGraph V) (h : Y ⊆ X) (v : V) :
    (nb G (X \ Y) v).card + (nb G Y v).card = (nb G X v).card := by
  rw [← card_union_of_disjoint (show Disjoint (nb G (X \ Y) v) (nb G Y v) from
    disjoint_sdiff_self_right.symm.mono nb_sub nb_sub), ← nb_union, sdiff_union_of_subset h]

noncomputable def arcs (G : SimpleGraph V) (X Y : Finset V) : ℕ :=
  ∑ v ∈ X, (nb G Y v).card

noncomputable def vol (G : SimpleGraph V) (X : Finset V) : ℕ := arcs G X X

theorem arcs_symm (G : SimpleGraph V) (X Y : Finset V) : arcs G X Y = arcs G Y X := by
  simp only [arcs, nb, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [G.adj_comm (v := j)]

@[simp] theorem arcs_single (G : SimpleGraph V) (X : Finset V) (v : V) :
    arcs G {v} X = (nb G X v).card := by simp [arcs]

theorem arcs_add (G : SimpleGraph V) (d : Disjoint X Y) (Z : Finset V) :
    arcs G (X ∪ Y) Z = arcs G X Z + arcs G Y Z := sum_union d

theorem arcs_add' (G : SimpleGraph V) (d : Disjoint X Y) (Z : Finset V) :
    arcs G Z (X ∪ Y) = arcs G Z X + arcs G Z Y := by
  rw [arcs_symm, arcs_add G d, arcs_symm G X, arcs_symm G Y]

theorem vol_union (G : SimpleGraph V) (d : Disjoint X Y) :
    vol G (X ∪ Y) = vol G X + vol G Y + 2 * arcs G X Y := by
  rw [vol, arcs_add G d, arcs_add' G d, arcs_add' G d, arcs_symm G Y X, vol, vol]
  omega

theorem vol_sdiff (G : SimpleGraph V) (h : X ⊆ W) :
    vol G W + vol G X = vol G (W \ X) + 2 * arcs G X W := by
  have d : Disjoint X (W \ X) := disjoint_sdiff_self_right
  have h₁ := vol_union G d
  have h₂ := arcs_add' G d X
  rw [union_sdiff_of_subset h] at h₁ h₂
  unfold vol at *
  omega

theorem arcs_insert (G : SimpleGraph V) (Y : Finset V) (h : v ∉ X) :
    arcs G (insert v X) Y = (nb G Y v).card + arcs G X Y := by
  simp [arcs, h]

theorem vol_insert (G : SimpleGraph V) (h : v ∉ X) :
    vol G (insert v X) = vol G X + 2 * (nb G X v).card := by
  have d : Disjoint ({v} : Finset V) X := by simpa using h
  rw [← singleton_union, vol_union G d, arcs_single]
  simp [vol, arcs, nb]

theorem vol_erase (G : SimpleGraph V) (h : v ∈ W) :
    vol G W = vol G (W.erase v) + 2 * (nb G W v).card := by
  simpa only [insert_erase h, nb_erase_self] using
    vol_insert G (notMem_erase v W)

theorem arcs_pos (hx : v ∈ X) (hy : w ∈ Y) (he : G.Adj v w) : 0 < arcs G X Y := by
  exact lt_of_lt_of_le (card_pos.mpr ⟨w, mem_nb.mpr ⟨hy, he⟩⟩)
    (single_le_sum (f := fun z => (nb G Y z).card) (fun _ _ => Nat.zero_le _) hx)

def Thin (G : SimpleGraph V) (S : Finset V) (v : V) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → G.Adj v x → G.Adj v y → x = y

def Stable (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → ¬ G.Adj x y

def Forest (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ T ⊆ S, T.Nonempty → ∃ v ∈ T, Thin G T v

def Clique (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → x ≠ y → G.Adj x y

def Level (G : SimpleGraph V) (W : Finset V) (c : V → Bool) : Prop :=
  ∀ ⦃x y⦄, x ∈ W → y ∈ W → G.Adj x y → c x = c y

def Mono (W : Finset V) (c : V → Bool) : Prop :=
  ∀ ⦃x y⦄, x ∈ W → y ∈ W → c x = c y

def Safe (G : SimpleGraph V) (W S : Finset V) : Prop :=
  ∀ c : V → Bool, Level G (W \ S) c → Mono (W \ S) c

def Solid (G : SimpleGraph V) (W : Finset V) : Prop :=
  ∀ S ⊆ W, Forest G S → Safe G W S

def Robust (G : SimpleGraph V) (W : Finset V) : Prop :=
  ∀ S ⊆ W, Stable G S → Safe G W S

theorem thin_iff : Thin G S v ↔ (nb G S v).card ≤ 1 := by
  rw [card_le_one_iff]
  simp only [Thin, mem_nb]
  grind

theorem Stable.forest (h : Stable G S) : Forest G S := by
  intro T hT hn
  obtain ⟨v,hv⟩ := hn
  exact ⟨v,hv,fun _ _ hx _ he => (h (hT hv) (hT hx) he).elim⟩

theorem Stable.vol_eq (h : Stable G S) : vol G S = 0 := by
  refine sum_eq_zero fun x hx => card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
  exact fun _ hy => h hx (mem_nb.mp hy).1 (mem_nb.mp hy).2

theorem Forest.weaken (h : Forest G S)
    (hsub : ∀ ⦃x y⦄, x ∈ S → y ∈ S → J.Adj x y → G.Adj x y) : Forest J S := by
  intro Q hQ hn
  obtain ⟨v,hv,ht⟩ := h Q hQ hn
  exact ⟨v,hv,fun _ _ hx hy ha hb =>
    ht hx hy (hsub (hQ hv) (hQ hx) ha) (hsub (hQ hv) (hQ hy) hb)⟩

theorem Forest.insert (h : Forest G S) (hv : Thin G S v) :
    Forest G (insert v S) := by
  intro Q hQ hn
  by_cases hq : v ∈ Q
  · refine ⟨v,hq,fun x y hx hy ha hb => hv ?_ ?_ ha hb⟩
    · exact (mem_insert.mp (hQ hx)).resolve_left ha.ne.symm
    · exact (mem_insert.mp (hQ hy)).resolve_left hb.ne.symm
  exact h Q (fun x hx => (mem_insert.mp (hQ hx)).resolve_left
    (fun e => hq (e ▸ hx))) hn

theorem not_forest (h : ¬ Forest G S) :
    ∃ T ⊆ S, T.Nonempty ∧ ∀ z ∈ T, 2 ≤ (nb G T z).card := by
  unfold Forest at h
  simp only [thin_iff] at h
  push Not at h
  exact h

theorem cyclic_three (h : ¬ Forest G S) : 3 ≤ S.card := by
  obtain ⟨T,ht,⟨x,hx⟩,hh⟩ := not_forest h
  have a : nb G T x ⊆ T.erase x := fun z hz =>
    mem_erase.mpr ⟨(mem_nb.mp hz).2.ne.symm,(mem_nb.mp hz).1⟩
  have := card_le_card a
  have := hh x hx
  have := card_le_card ht
  have := card_erase_add_one hx
  omega

theorem cyclic_volume (h : ¬ Forest G S) : 6 ≤ vol G S := by
  obtain ⟨T,ht,hn,hh⟩ := not_forest h
  have hf : ¬ Forest G T := by
    intro he
    obtain ⟨x,hx,hthin⟩ := he T (Subset.refl T) hn
    exact (Nat.not_succ_le_self 1) ((hh x hx).trans (thin_iff.mp hthin))
  calc
    6 ≤ ∑ _x ∈ T, 2 := by simp; have := cyclic_three hf; omega
    _ ≤ ∑ x ∈ T, (nb G S x).card := sum_le_sum fun x hx =>
      (hh x hx).trans (card_le_card (nb_mono ht))
    _ ≤ vol G S := sum_le_sum_of_subset ht

theorem Level.sub {c : V → Bool} (h : Level G W c) (hs : S ⊆ W) : Level G S c :=
  fun _ _ hx hy => h (hs hx) (hs hy)

theorem Clique.mono_color {c : V → Bool} (h : Clique G S)
    (hl : Level G S c) : Mono S c := by
  intro x y hx hy
  by_cases he : x = y
  · rw [he]
  exact hl hx hy (h hx hy he)

theorem Clique.sub (h : Clique G S) (hs : T ⊆ S) : Clique G T :=
  fun _ _ hx hy => h (hs hx) (hs hy)

noncomputable def bd (G : SimpleGraph V) (W X : Finset V) : Finset V :=
  (W \ X).filter (fun y => ∃ x ∈ X, G.Adj x y)

@[simp] theorem mem_bd : w ∈ bd G W X ↔ w ∈ W ∧ w ∉ X ∧ ∃ x ∈ X, G.Adj x w := by
  simp [bd, and_assoc]

theorem bd_sub : bd G W X ⊆ W := fun _ h => (mem_bd.mp h).1

theorem not_safe_bd (hX : X ⊆ W) (hn : X.Nonempty)
    (hw : w ∈ W) (h0 : w ∉ X) (h1 : w ∉ bd G W X) :
    ¬ Safe G W (bd G W X) := by
  intro H
  let c := fun v => decide (v ∈ X)
  have hl : Level G (W \ bd G W X) c := by
    intro x y hx hy e
    obtain ⟨hx1,hx2⟩ := mem_sdiff.mp hx
    obtain ⟨hy1,hy2⟩ := mem_sdiff.mp hy
    by_cases h : x ∈ X
    · have k : y ∈ X := by
        by_contra h'
        exact hy2 (mem_bd.mpr ⟨hy1,h',x,h,e⟩)
      simp [c,h,k]
    have k : y ∉ X := fun hy' => hx2 (mem_bd.mpr ⟨hx1,h,y,hy',e.symm⟩)
    simp [c,h,k]
  obtain ⟨x,hx⟩ := hn
  have hp : x ∉ bd G W X := fun k => (mem_bd.mp k).2.1 hx
  have := H c hl (mem_sdiff.mpr ⟨hX hx,hp⟩) (mem_sdiff.mpr ⟨hw,h1⟩)
  simp [c,hx,h0] at this

theorem bd_single (G : SimpleGraph V) (W : Finset V) (v : V) :
    bd G W {v} = nb G W v := by
  ext y
  simp only [mem_bd, mem_nb, mem_singleton, exists_eq_left]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.2.ne.symm,h.2⟩⟩

theorem not_safe_nb (G : SimpleGraph V) (hv : v ∈ W)
    (hn : (nb G W v).card + 1 < W.card) : ¬ Safe G W (nb G W v) := by
  intro hf
  have hh : ¬ W ⊆ insert v (nb G W v) := by
    intro k
    have := card_le_card k
    rw [card_insert_of_notMem no_loop] at this
    omega
  obtain ⟨x,hx,h'⟩ := not_subset.mp hh
  simp only [mem_insert,not_or] at h'
  apply not_safe_bd (singleton_subset_iff.mpr hv) (singleton_nonempty v) hx
    (by simpa using h'.1) (G := G)
  · rw [bd_single]
    exact h'.2
  rw [bd_single]
  exact hf

theorem Solid.cyclic (h : Solid G W) (hv : v ∈ W)
    (hn : (nb G W v).card + 1 < W.card) : ¬ Forest G (nb G W v) :=
  fun hf => not_safe_nb G hv hn (h _ nb_sub hf)

theorem Robust.not_stable (h : Robust G W) (hv : v ∈ W)
    (hn : (nb G W v).card + 1 < W.card) : ¬ Stable G (nb G W v) :=
  fun hf => not_safe_nb G hv hn (h _ nb_sub hf)

theorem Forest.acyclic (hf : Forest G S) :
    (G.induce (S : Set V)).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_free_cycleGraph]
  rintro n hn ⟨f⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  let g : Fin (k+3) → V := fun i => (f.toHom i).val
  have hg : Function.Injective g := fun _ _ he => f.injective (Subtype.ext he)
  let T := univ.image g
  have ht : T ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (f.toHom i).property
  obtain ⟨x,hx,hthin⟩ := hf T ht ⟨g 0,mem_image_of_mem _ (mem_univ _)⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  have hs : ((SimpleGraph.cycleGraph (k+3)).neighborFinset i).image g ⊆ nb G T (g i) := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact mem_nb.mpr ⟨mem_image_of_mem g (mem_univ j),
      SimpleGraph.induce_adj.mp (f.toHom.map_rel (SimpleGraph.mem_neighborFinset _ _ _ |>.mp hj))⟩
  have hh := (card_le_card hs).trans (thin_iff.mp hthin)
  rw [card_image_of_injective _ hg,SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.cycleGraph_degree_three_le] at hh
  omega

theorem safe_univ [Fintype V] (hc : (G.induce ((S : Set V)ᶜ)).Preconnected) :
    Safe G univ S := by
  intro c hl x y hx hy
  let T := (S : Set V)ᶜ
  have aux {a b : T} (p : (G.induce T).Walk a b) : c a.val = c b.val := by
    induction p with
    | nil => rfl
    | @cons u v w e _ ih =>
      exact (hl (mem_sdiff.mpr ⟨mem_univ _,u.property⟩)
        (mem_sdiff.mpr ⟨mem_univ _,v.property⟩) (SimpleGraph.induce_adj.mp e)).trans ih
  exact (hc ⟨x,(mem_sdiff.mp hx).2⟩ ⟨y,(mem_sdiff.mp hy).2⟩).elim aux

theorem vol_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    vol G univ = 2 * G.edgeFinset.card := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl fun x _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact congrArg Finset.card (by ext y; simp)

end CarlForestCuts

namespace CarlForestCuts

open Finset

open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {W X Y Z L R A S T : Finset V} {v w : V}

structure Minimal (G : SimpleGraph V) (W : Finset V) : Prop where
  size : 4 ≤ W.card
  solid : Solid G W
  few : 39 * vol G W + 284 < 188 * W.card
  lower : ∀ (J : SimpleGraph V) (X : Finset V),
    4 ≤ X.card → X.card < W.card → Solid J X → 188 * X.card ≤ 39 * vol J X + 284

theorem Minimal.save (m : Minimal G W) (h : Solid J X) (hc : 4 ≤ X.card)
    (hs : X.card < W.card) (he : 39 * vol J X + 188 * W.card ≤
       39 * vol G W + 188 * X.card) : False := by
  have := m.lower J X hc hs h
  have := m.few
  omega

def fill (G : SimpleGraph V) (D : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∨ (a ∈ D ∧ b ∈ D ∧ a ≠ b)
  symm := by
    constructor
    rintro a b (h|⟨u,v,w⟩)
    · exact .inl h.symm
    exact .inr ⟨v,u,w.symm⟩
  loopless := ⟨fun a h => h.elim (fun e => e.ne rfl) (fun e => e.2.2 rfl)⟩

theorem fill_le (X : Finset V) (h : G.Adj v w) : (fill G X).Adj v w := .inl h

theorem fill_full (G : SimpleGraph V) (X : Finset V) :
    Clique (fill G X) X := fun _ _ hx hy ne => .inr ⟨hx,hy,ne⟩

theorem fill_vol (G : SimpleGraph V) (h : X ⊆ W) :
    vol (fill G X) W + vol G X + X.card = vol G W + X.card * X.card := by
  have hnb : ∀ y ∈ W \ X, ∀ T, nb (fill G X) T y = nb G T y := by
    intro y hy T
    ext z
    simp [fill, (mem_sdiff.mp hy).2]
  have he : vol (fill G X) X + X.card = X.card * X.card := by
    have aux (x) (hx : x ∈ X) : (nb (fill G X) X x).card + 1 = X.card := by
      have eq : nb (fill G X) X x = X.erase x := by
        ext z
        rw [mem_nb,mem_erase]
        exact ⟨fun k => ⟨k.2.ne.symm,k.1⟩,fun k =>
          ⟨k.2,fill_full _ _ hx k.2 k.1.symm⟩⟩
      rw [eq,card_erase_add_one hx]
    have k := sum_congr (s₁ := X) (s₂ := X) rfl aux
    simpa [sum_add_distrib,vol,arcs] using k
  have eq : ∀ T, arcs (fill G X) (W \ X) T = arcs G (W \ X) T :=
    fun T => sum_congr rfl fun y hy => congrArg Finset.card (hnb y hy T)
  have aux (J : SimpleGraph V) : vol J W =
      vol J (W \ X) + vol J X + 2 * arcs J (W \ X) X := by
    simpa only [sdiff_union_of_subset h] using
      vol_union J (show Disjoint (W \ X) X from disjoint_sdiff_self_right.symm)
  rw [aux (fill G X), aux G, show vol (fill G X) (W \ X) = vol G (W \ X) from eq _,eq]
  omega

theorem mono_const {c : V → Bool} (h : Mono S c) :
    ∃ b : Bool, ∀ x ∈ S, c x = b := by
  rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · exact ⟨false,by simp⟩
  exact ⟨c x,fun _ hy => h hy hx⟩

theorem Safe.reinsert {c : V → Bool} (h : Safe G W S)
    (hl : Level G ((W \ L) \ S) c)
    (hc : Mono (bd G W L \ S) c) : Mono ((W \ L) \ S) c := by
  obtain ⟨b,hb⟩ := mono_const hc
  let f : V → Bool := fun x => if x ∈ L then b else c x
  have lift (x y : V) (hx : x ∈ L) (hy : y ∈ W \ S) (hn : y ∉ L)
      (he : G.Adj x y) : c y = b :=
    hb _ (mem_sdiff.mpr ⟨mem_bd.mpr ⟨(mem_sdiff.mp hy).1,hn,x,hx,he⟩,
      (mem_sdiff.mp hy).2⟩)
  have l : Level G (W \ S) f := by
    intro x y hx hy e
    by_cases px : x ∈ L <;> by_cases py : y ∈ L
    · simp [f,px,py]
    · simp [f,px,py,lift _ _ px hy py e]
    · simp [f,px,py,lift _ _ py hx px e.symm]
    simp [f,px,py]
    exact hl (by simp only [mem_sdiff] at *; tauto) (by simp only [mem_sdiff] at *; tauto) e
  intro x y hx hy
  simp only [mem_sdiff] at hx hy
  have he := h f l (mem_sdiff.mpr ⟨hx.1.1,hx.2⟩) (mem_sdiff.mpr ⟨hy.1.1,hy.2⟩)
  simpa [f,hx.1.2,hy.1.2] using he

theorem Solid.delete_fill (h : Solid G W) (L : Finset V) :
    Solid (fill G (bd G W L)) (W \ L) := by
  intro S hs hf c hl
  have sg : S ⊆ W := Subset.trans hs sdiff_subset
  have hg : Forest G S := hf.weaken fun _ _ _ _ => fill_le _
  apply (h S sg hg).reinsert (fun _ _ a b e => hl a b (fill_le _ e))
  have sub : bd G W L \ S ⊆ (W \ L) \ S := by
    intro x hx
    simp only [mem_sdiff,mem_bd] at *
    tauto
  exact ((fill_full _ _).sub sdiff_subset).mono_color (hl.sub sub)

theorem bound_of_degrees (a : ℕ) (h : ∀ x ∈ W, a ≤ (nb G W x).card) :
    a * W.card ≤ vol G W := by
  rw [mul_comm]
  simpa [vol,arcs] using (sum_le_sum h : ∑ _x ∈ W, a ≤ ∑ x ∈ W, (nb G W x).card)

theorem Minimal.five (m : Minimal G W) : 5 ≤ W.card := by
  have hdeg : ∀ x ∈ W, 3 ≤ (nb G W x).card := by
    intro x hx
    by_contra! hn
    exact hn.not_ge (cyclic_three (m.solid.cyclic hx (by have := m.size; omega)))
  have := m.size
  have := m.few
  have := bound_of_degrees _ hdeg
  omega

theorem Minimal.neighbor_vol (m : Minimal G W) (hv : v ∈ W) :
    (nb G W v).card * (nb G W v).card + 5 >
      vol G (nb G W v) + 3 * (nb G W v).card := by
  by_contra! h
  have hs := m.solid.delete_fill {v}
  rw [bd_single,sdiff_singleton_eq_erase] at hs
  have sub : nb G W v ⊆ W.erase v :=
    fun z hz => mem_erase.mpr ⟨(mem_nb.mp hz).2.ne.symm,nb_sub hz⟩
  have := fill_vol G sub
  have := card_erase_add_one hv
  have := vol_erase G hv
  have := m.five
  exact m.save hs (by omega) (by omega) (by omega)

theorem Minimal.four (m : Minimal G W) (hv : v ∈ W) :
    4 ≤ (nb G W v).card := by
  by_contra! h
  have := m.five
  have hf := m.solid.cyclic hv (by omega)
  have hx := cyclic_three hf
  have hy := cyclic_volume hf
  have e : (nb G W v).card = 3 := by omega
  have h' := m.neighbor_vol hv
  rw [e] at h'
  omega

theorem Minimal.six (m : Minimal G W) : 6 ≤ W.card := by
  have := bound_of_degrees 4 (fun x hx => m.four (v := x) hx)
  have := m.few
  omega

theorem Minimal.low_bound (m : Minimal G W) (hv : v ∈ W)
    (d : (nb G W v).card = 4) :
    ¬ Forest G (nb G W v) ∧ vol G (nb G W v) ≤ 8 := by
  have := m.six
  have a := m.neighbor_vol hv
  rw [d] at a
  exact ⟨m.solid.cyclic hv (by omega),by omega⟩

theorem thin_transfer {J : SimpleGraph V} {x y : V}
    (le : ∀ ⦃a b⦄, G.Adj a b → J.Adj a b)
    (hxy : J.Adj x y) (miss : ¬ G.Adj x y) (hy : y ∈ T.erase v)
    (ht : Thin J (T.erase v) x) : Thin G T x := by
  have aux (z : V) (hz : z ∈ T) (he : G.Adj x z) : z = v := by
    by_contra ne
    have e := ht (mem_erase.mpr ⟨ne,hz⟩) hy (le he) hxy
    exact miss (e ▸ he)
  exact fun _ _ ha hb ea eb => (aux _ ha ea).trans (aux _ hb eb).symm

theorem path_insert {x y : V} (he : x ≠ y) (hm : ¬ G.Adj x y)
    (hf : Forest (fill G {x,y}) S)
    (h : ∀ z ∈ S, G.Adj v z → z = x ∨ z = y) : Forest G (insert v S) := by
  have old : Forest G S := hf.weaken (fun _ _ _ _ => fill_le _)
  intro T sub hn
  by_cases ht : Thin G T v
  · by_cases hk : v ∈ T
    · exact ⟨v,hk,ht⟩
    exact old T (fun z hz => (mem_insert.mp (sub hz)).resolve_left
      (ne_of_mem_of_not_mem hz hk)) hn
  have s : T.erase v ⊆ S := by
    intro z hz
    exact (mem_insert.mp (sub (mem_erase.mp hz).2)).resolve_left (mem_erase.mp hz).1
  have rule (z : V) (hz : z ∈ T) (e : G.Adj v z) : z = x ∨ z = y :=
    h z (s (mem_erase.mpr ⟨e.ne.symm,hz⟩)) e
  have both : x ∈ T.erase v ∧ y ∈ T.erase v := by
    unfold Thin at ht
    push Not at ht
    obtain ⟨a,b,ha,hb,ea,eb,d⟩ := ht
    have qa : a ∈ T.erase v := mem_erase.mpr ⟨ea.ne.symm,ha⟩
    have qb : b ∈ T.erase v := mem_erase.mpr ⟨eb.ne.symm,hb⟩
    have := rule a ha ea
    have := rule b hb eb
    grind
  obtain ⟨z,hz,k⟩ := hf _ s ⟨x,both.1⟩
  refine ⟨z,(mem_erase.mp hz).2,?_⟩
  have exy : (fill G {x,y}).Adj x y := .inr ⟨by simp,by simp,he⟩
  by_cases e : G.Adj v z
  · rcases rule z (mem_erase.mp hz).2 e with rfl|rfl
    · exact thin_transfer (fun _ _ => fill_le _) exy hm both.2 k
    · exact thin_transfer (fun _ _ => fill_le _) exy.symm (fun e => hm e.symm) both.1 k
  intro a b ha hb ea eb
  exact k (mem_erase.mpr ⟨fun eq => e (eq ▸ ea.symm),ha⟩)
    (mem_erase.mpr ⟨fun eq => e (eq ▸ eb.symm),hb⟩) (fill_le _ ea) (fill_le _ eb)

theorem mono_via {c : V → Bool} {u : V} (hu : u ∈ S)
    (hh : ∀ z ∈ S, z ≠ u → J.Adj u z) (hl : Level J S c) : Mono S c := by
  have aux (x : V) (hx : x ∈ S) : c u = c x := by
    by_cases eq : x = u
    · rw [eq]
    exact hl hu hx (hh x hx eq)
  exact fun _ _ ha hb => (aux _ ha).symm.trans (aux _ hb)

theorem Solid.diagonal {x y : V} (h : Solid G W) (hv : v ∈ W)
    (d : (nb G W v).card = 4)
    (hx : x ∈ nb G W v) (hy : y ∈ nb G W v)
    (ne : x ≠ y) (hm : ¬ G.Adj x y)
    (all : ∀ z ∈ nb G W v, z ≠ x → z ≠ y → G.Adj x z ∧ G.Adj y z) :
    Solid (fill G {x,y}) (W.erase v) := by
  intro S hs hf c hl
  have hw := Subset.trans hs (erase_subset v W)
  have lg : Level G ((W.erase v) \ S) c := fun _ _ a b e => hl a b (fill_le _ e)
  have hsub : nb G W v \ S ⊆ W.erase v \ S := by
    intro z hz
    obtain ⟨a,b⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_nb.mp a).2.ne.symm,nb_sub a⟩,b⟩
  by_cases k : Mono (nb G W v \ S) c
  · have safe := h _ hw (hf.weaken (J := G) fun _ _ _ _ => fill_le _)
    rw [← sdiff_singleton_eq_erase] at lg ⊢
    exact safe.reinsert lg (by rwa [bd_single])
  have caseX : x ∈ S := by
    by_contra h'
    refine k (mono_via (mem_sdiff.mpr ⟨hx,h'⟩) ?_ (hl.sub hsub))
    intro z hz hn
    by_cases e : z = y
    · subst z; exact .inr ⟨by simp,by simp,ne⟩
    exact fill_le _ (all z (mem_sdiff.mp hz).1 hn e).1
  have caseY : y ∈ S := by
    by_contra h'
    refine k (mono_via (mem_sdiff.mpr ⟨hy,h'⟩) ?_ (hl.sub hsub))
    intro z hz hn
    by_cases e : z = x
    · subst z; exact .inr ⟨by simp,by simp,ne.symm⟩
    exact fill_le _ (all z (mem_sdiff.mp hz).1 e hn).2
  have size : 1 < (nb G W v \ S).card := by
    by_contra! h'
    exact k fun _ _ a b => congrArg c (card_le_one_iff.mp h' a b)
  have small : ∀ z ∈ S, G.Adj v z → z = x ∨ z = y := by
    intro z hz ez
    by_contra hn
    simp only [not_or] at hn
    have zd : z ∈ nb G W v := mem_nb.mpr ⟨hw hz,ez⟩
    have sub : ({z,x,y} : Finset V) ⊆ nb G W v ∩ S := by
      intro t ht
      rw [mem_inter]
      simp only [mem_insert,mem_singleton] at ht
      grind
    have hc := card_le_card sub
    rw [card_insert_of_notMem (by simp [hn.1,hn.2]),card_pair ne] at hc
    have := card_sdiff_add_card_inter (nb G W v) S
    omega
  have safe := h _ (insert_subset hv hw) (path_insert ne hm hf small)
  have eq : W.erase v \ S = W \ insert v S := by ext; simp; tauto
  rw [eq] at lg ⊢
  exact safe c lg

structure Trio (G : SimpleGraph V) (T : Finset V) : Prop where
  card : T.card = 3
  full : Clique G T

theorem clique_deg (h : Clique G S) (hv : v ∈ S) :
    (nb G S v).card + 1 = S.card := by
  have e : nb G S v = S.erase v := by
    ext z
    rw [mem_nb, mem_erase]
    exact ⟨fun k => ⟨k.2.ne.symm,k.1⟩,fun k => ⟨k.2,h hv k.2 k.1.symm⟩⟩
  rw [e,card_erase_add_one hv]

theorem leaf_full (hv : v ∈ S) (deg : S.card ≤ (nb G S v).card + 1) :
    ∀ w ∈ S, v ≠ w → G.Adj v w := by
  have s : nb G S v ⊆ S.erase v := fun z hz =>
    mem_erase.mpr ⟨(mem_nb.mp hz).2.ne.symm,nb_sub hz⟩
  have := card_erase_add_one hv
  have eq := eq_of_subset_of_card_le s (by omega)
  intro z hz he
  exact (mem_nb.mp (show z ∈ nb G S v by rw [eq]; exact mem_erase.mpr ⟨he.symm,hz⟩)).2

theorem core_trio (hh : ¬ Forest G S) (hs : S.card ≤ 4) :
    (∃ T ⊆ S, Trio G T) ∨ (∀ x ∈ S, 2 ≤ (nb G S x).card) := by
  obtain ⟨T,hT,hn,deg⟩ := not_forest hh
  rcases lt_or_eq_of_le (card_le_card hT) with lt|eq
  · obtain ⟨x,hx⟩ := hn
    have hne : nb G T x ⊆ T.erase x := fun z hz =>
      mem_erase.mpr ⟨(mem_nb.mp hz).2.ne.symm,nb_sub hz⟩
    have := card_erase_add_one hx
    have := card_le_card hne
    have := deg x hx
    exact .inl ⟨T,hT,by omega,fun u _ hu => leaf_full hu (by have := deg u hu; omega) _⟩
  have e := eq_of_subset_of_card_le hT eq.ge
  subst T
  exact .inr deg

theorem four_common {x y : V} (d : S.card = 4)
    (hs : ∀ a ∈ S, 2 ≤ (nb G S a).card)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (hm : ¬ G.Adj x y) :
    ∀ z ∈ S, z ≠ x → z ≠ y → G.Adj x z := by
  have sub : nb G S x ⊆ S \ {x,y} := by
    intro z hz
    refine mem_sdiff.mpr ⟨nb_sub hz,?_⟩
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨(mem_nb.mp hz).2.ne.symm,fun e => hm (e ▸ (mem_nb.mp hz).2)⟩
  have hp : ({x,y} : Finset V) ⊆ S := insert_subset hx (singleton_subset_iff.mpr hy)
  have hc := card_sdiff_add_card_eq_card hp
  rw [card_pair ne] at hc
  have he := eq_of_subset_of_card_le sub (by have := hs _ hx; omega)
  intro z hz ha hb
  exact (mem_nb.mp (show z ∈ nb G S x by rw [he]; simp [hz,ha,hb])).2

theorem Minimal.trio (m : Minimal G W) (hv : v ∈ W) (d : (nb G W v).card = 4) :
    ∃ T ⊆ nb G W v, Trio G T := by
  obtain ⟨cyc,lt⟩ := m.low_bound hv d
  rcases core_trio cyc d.le with h|h
  · exact h
  have hl : ¬ Clique G (nb G W v) := by
    intro ha
    have := bound_of_degrees 3 (W := nb G W v) (G := G)
      (fun z hz => by have := clique_deg ha hz; omega)
    omega
  unfold Clique at hl
  push Not at hl
  obtain ⟨x,y,hx,hy,ne,hm⟩ := hl
  have sa := m.solid.diagonal hv d hx hy ne hm (fun z hz a b =>
    ⟨four_common d h hx hy ne hm _ hz a b,
     four_common d h hy hx ne.symm (fun e => hm e.symm) _ hz b a⟩)
  have sub : ({x,y} : Finset V) ⊆ W.erase v := by
    exact insert_subset (mem_erase.mpr ⟨(mem_nb.mp hx).2.ne.symm,nb_sub hx⟩)
      (singleton_subset_iff.mpr (mem_erase.mpr ⟨(mem_nb.mp hy).2.ne.symm,nb_sub hy⟩))
  have hh := fill_vol G sub
  rw [card_pair ne] at hh
  have := card_erase_add_one hv
  have := vol_erase G hv
  have := m.six
  exact (m.save sa (by omega) (by omega) (by omega)).elim

theorem Trio.vol (h : Trio G T) : CarlForestCuts.vol G T = 6 := by
  have h' : ∀ z ∈ T, (nb G T z).card = 2 := fun z hz => by
    have := clique_deg h.full hz
    have := h.card
    omega
  unfold CarlForestCuts.vol arcs
  rw [sum_congr (s₁ := T) (s₂ := T) rfl h']
  simp [h.card]

theorem Minimal.extra_thin (m : Minimal G W) (hv : v ∈ W)
    (hd : (nb G W v).card = 4) (ht : Trio G T) (hs : T ⊆ nb G W v)
    (hw : w ∈ nb G W v) (hne : w ∉ T) : Thin G T w := by
  have hk := (m.low_bound hv hd).2
  have eq : insert w T = nb G W v :=
    eq_of_subset_of_card_le (insert_subset hw hs)
      (by rw [card_insert_of_notMem hne,ht.card,hd])
  rw [← eq,vol_insert G hne,ht.vol] at hk
  rw [thin_iff]
  omega

theorem Minimal.pair_cost (m : Minimal G W) (hv : v ∈ W) (hw : w ∈ W)
    (dv : (nb G W v).card = 4) (dw : (nb G W w).card = 4) (e : G.Adj v w) :
    let B := bd G W {v,w}
    vol G B + B.card + 4 < B.card * B.card := by
  intro B
  have sub : ({v,w} : Finset V) ⊆ W := insert_subset hv (singleton_subset_iff.mpr hw)
  have dsub : B ⊆ W \ {v,w} := fun z hz =>
    mem_sdiff.mpr ⟨(mem_bd.mp hz).1,(mem_bd.mp hz).2.1⟩
  have h := fill_vol G dsub
  have h₁ := vol_sdiff G sub
  have h₂ : vol G {v,w} = 2 := by
    rw [vol_insert G (by simp [e.ne])]
    have xa : nb G {w} v = {w} := by ext z; simp; grind
    have xb : nb G {w} w = ∅ := by ext z; simp; grind
    rw [vol,arcs_single,xa,xb]; simp
  have h₃ : arcs G {v,w} W = 8 := by
    rw [arcs_insert G _ (by simp [e.ne]), arcs_single,dv,dw]
  have hc := card_sdiff_add_card_eq_card sub
  rw [card_pair e.ne] at hc
  have := m.six
  by_contra! h'
  have hh : Solid (fill G B) (W \ {v,w}) := m.solid.delete_fill _
  exact m.save hh (by omega) (by omega) (by omega)

theorem vol_mono (G : SimpleGraph V) (hs : T ⊆ S) : vol G T ≤ vol G S := by
  have h := vol_union G (show Disjoint T (S \ T) from disjoint_sdiff_self_right)
  rw [union_sdiff_of_subset hs] at h
  omega

theorem cyclic_small {a b : V} (hc : ¬ Forest G S) (hs : S.card ≤ 4)
    (he : vol G S ≤ 7) (ha : a ∈ S) (hb : b ∈ S) (e : G.Adj a b) :
    ∃ T ⊆ S, Trio G T ∧ a ∈ T ∧ b ∈ T := by
  have aux (T : Finset V) (ht : T ⊆ S) (hh : Trio G T) :
      ∃ T ⊆ S, Trio G T ∧ a ∈ T ∧ b ∈ T := by
    have hl : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → x ∈ T := by
      intro x hx y hy e
      by_contra h
      have hp : 0 < (nb G S x).card := card_pos.mpr ⟨y,mem_nb.mpr ⟨hy,e⟩⟩
      have h₁ := vol_erase G hx
      have h₂ := vol_mono G (show T ⊆ S.erase x from fun z hz =>
        mem_erase.mpr ⟨ne_of_mem_of_not_mem hz h,ht hz⟩)
      rw [hh.vol] at h₂
      omega
    exact ⟨T,ht,hh,hl a ha b hb e,hl b hb a ha e.symm⟩
  rcases core_trio hc hs with ⟨T,ht,h⟩|deg
  · exact aux T ht h
  have := bound_of_degrees _ deg
  have := cyclic_three hc
  exact aux S (Subset.refl S) ⟨by omega,fun z _ hz =>
    leaf_full hz (by have := deg z hz; omega) _⟩

theorem Minimal.nine (m : Minimal G W) : 9 ≤ W.card := by
  have := bound_of_degrees 4 (fun x hx => m.four (v := x) hx)
  have := m.few
  omega

theorem Minimal.common {v w a b : V} (m : Minimal G W)
    (hv : v ∈ W) (hw : w ∈ W)
    (dv : (nb G W v).card = 4) (dw : (nb G W w).card = 4) (e : G.Adj v w)
    (va : a ∈ nb G W v) (vb : b ∈ nb G W v)
    (wa : a ∈ nb G W w) (wb : b ∈ nb G W w) (ab : G.Adj a b) : False := by
  let P := (nb G W v).erase w
  let Q := (nb G W w).erase v
  let B := bd G W {v,w}
  have eq : P ∪ Q = B := by
    ext z
    simp only [P,Q,B, mem_union,mem_erase,mem_nb,mem_bd,mem_insert,mem_singleton]
    constructor
    · rintro (⟨h,hz,ez⟩|⟨h,hz,ez⟩)
      · exact ⟨hz,not_or.mpr ⟨ez.ne.symm,h⟩,v,.inl rfl,ez⟩
      exact ⟨hz,not_or.mpr ⟨h,ez.ne.symm⟩,w,.inr rfl,ez⟩
    rintro ⟨hz,hn,z',hy,k⟩
    rcases hy with rfl|rfl
    · exact .inl ⟨(not_or.mp hn).2,hz,k⟩
    exact .inr ⟨(not_or.mp hn).1,hz,k⟩
  have ha : a ∈ P ∩ Q := mem_inter.mpr ⟨mem_erase.mpr ⟨(mem_nb.mp wa).2.ne.symm,va⟩,
    mem_erase.mpr ⟨(mem_nb.mp va).2.ne.symm,wa⟩⟩
  have hb : b ∈ P ∩ Q := mem_inter.mpr ⟨mem_erase.mpr ⟨(mem_nb.mp wb).2.ne.symm,vb⟩,
    mem_erase.mpr ⟨(mem_nb.mp vb).2.ne.symm,wb⟩⟩
  have small : B.card ≤ 4 := by
    have hp : P.card + 1 = (nb G W v).card := card_erase_add_one (mem_nb.mpr ⟨hw,e⟩)
    have hq : Q.card + 1 = (nb G W w).card := card_erase_add_one (mem_nb.mpr ⟨hv,e.symm⟩)
    have hl := one_lt_card.mpr ⟨a,ha,b,hb,ab.ne⟩
    have ht := card_union_add_card_inter P Q
    rw [eq] at ht
    omega
  have cyc : ¬ Forest G B := by
    intro f
    have ex : ¬ W ⊆ B ∪ {v,w} := by
      intro h
      have h₁ := card_le_card h
      have h₂ := card_union_le B {v,w}
      rw [card_pair e.ne] at h₂
      have := m.nine
      omega
    obtain ⟨t,ht,ht'⟩ := not_subset.mp ex
    simp only [mem_union,not_or] at ht'
    exact not_safe_bd (insert_subset hv (singleton_subset_iff.mpr hw))
      (by simp) ht ht'.2 ht'.1 (m.solid B bd_sub f)
  have cheap : vol G B ≤ 7 := by
    have h : vol G B + B.card + 4 < B.card * B.card := m.pair_cost hv hw dv dw e
    have := Nat.mul_le_mul_left B.card small
    omega
  have haB : a ∈ B := eq ▸ mem_union_left Q (mem_inter.mp ha).1
  have hbB : b ∈ B := eq ▸ mem_union_left Q (mem_inter.mp hb).1
  obtain ⟨T,hT,tri,aT,bT⟩ := cyclic_small cyc small cheap haB hbB ab
  have hne : ¬ T ⊆ {a,b} := by
    intro sub
    have hc := card_le_card sub
    rw [tri.card,card_pair ab.ne] at hc
    omega
  obtain ⟨z,zt,zab⟩ := not_subset.mp hne
  have aux {i j : V} (hi : i ∈ W) (hj : j ∈ W) (hd : (nb G W i).card = 4)
      (ij : G.Adj i j) (ai : a ∈ nb G W i) (bi : b ∈ nb G W i)
      (aj : a ∈ nb G W j) (bj : b ∈ nb G W j) (iz : G.Adj i z)
      (nj : j ∉ T) : False := by
    have eqt : T = {z,a,b} := by
      symm
      apply eq_of_subset_of_card_le
      · exact insert_subset zt (insert_subset aT (singleton_subset_iff.mpr bT))
      rw [card_insert_of_notMem zab,card_pair ab.ne,tri.card]
    have sub : T ⊆ nb G W i := by
      rw [eqt]
      exact insert_subset (mem_nb.mpr ⟨bd_sub (hT zt),iz⟩)
        (insert_subset ai (singleton_subset_iff.mpr bi))
    have ht := m.extra_thin hi hd tri sub (mem_nb.mpr ⟨hj,ij⟩) nj
    exact ab.ne (ht aT bT (mem_nb.mp aj).2 (mem_nb.mp bj).2)
  have nv : v ∉ T := fun k => (mem_bd.mp (hT k)).2.1 (by simp)
  have nw : w ∉ T := fun k => (mem_bd.mp (hT k)).2.1 (by simp)
  obtain ⟨i,hi,iz⟩ := (mem_bd.mp (hT zt)).2.2
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact aux hv hw dv e va vb wa wb iz nw
  exact aux hw hv dw e.symm wa wb va vb iz nv

end CarlForestCuts

namespace CarlForestCuts

open Finset

open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {W X Y Z L R A S T : Finset V} {v w : V}

noncomputable def charge (G : SimpleGraph V) (A X : Finset V) : ℕ :=
  vol G X + 2 * arcs G X A

theorem charge_union (G : SimpleGraph V) (A : Finset V) (h : Disjoint X Y) :
    charge G A (X ∪ Y) = charge G A X + charge G A Y + 2 * arcs G X Y := by
  simp only [charge, vol_union G h, arcs_add G h]
  omega

theorem charge_insert (G : SimpleGraph V) (h : Disjoint X A) (k : v ∉ X) :
    charge G A (insert v X) = charge G A X + 2 * (nb G (X ∪ A) v).card := by
  rw [charge,vol_insert G k,arcs_insert G A k,nb_union,
    card_union_of_disjoint (h.mono nb_sub nb_sub),charge]
  omega

theorem charge_cross (G : SimpleGraph V) (A X Y : Finset V) {x y : V}
    (hx : x ∈ X) (hy : y ∈ Y) (hx' : x ∉ Y) (hy' : y ∉ X) (he : G.Adj x y) :
    charge G A X + charge G A Y + 2 ≤
      charge G A (X ∪ Y) + charge G A (X ∩ Y) := by
  let L := X \ Y
  let R := Y \ X
  let I := X ∩ Y
  have d₁ : Disjoint I L := by simp [disjoint_left, I, L]; grind
  have d₂ : Disjoint I R := by simp [disjoint_left, I, R]; grind
  have d₃ : Disjoint L R := by simp [disjoint_left, L, R]; grind
  have xE : I ∪ L = X := by ext; simp [I,L]
  have yE : I ∪ R = Y := by ext; simp [I,R]; tauto
  have xyE : I ∪ (L ∪ R) = X ∪ Y := by ext; simp [I,L,R]; tauto
  have hl := charge_union G A d₁
  have hr := charge_union G A d₂
  have ht := charge_union G A (disjoint_union_right.mpr ⟨d₁,d₂⟩)
  rw [xE] at hl
  rw [yE] at hr
  rw [xyE, charge_union G A d₃, arcs_add' G d₃] at ht
  have hpos : 0 < arcs G L R :=
    arcs_pos (mem_sdiff.mpr ⟨hx,hx'⟩) (mem_sdiff.mpr ⟨hy,hy'⟩) he
  change _ ≤ _ + charge G A I
  omega

def fuse (G : SimpleGraph V) (v x : V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ (G.Adj a b ∨ (a = v ∧ G.Adj x b) ∨ (b = v ∧ G.Adj x a))
  symm := by
    constructor
    rintro a b ⟨hne,e|e|e⟩
    · exact ⟨hne.symm,.inl e.symm⟩
    · exact ⟨hne.symm,.inr (.inr e)⟩
    exact ⟨hne.symm,.inr (.inl e)⟩
  loopless := ⟨fun a h => h.1 rfl⟩

theorem fuse_far {x a b : V} (ha : a ≠ v) (hb : b ≠ v) :
    (fuse G v x).Adj a b ↔ G.Adj a b :=
  ⟨fun h => h.2.elim id fun t => t.elim (fun e => (ha e.1).elim)
    (fun e => (hb e.1).elim),fun h => ⟨h.ne,.inl h⟩⟩

theorem fuse_near {x b : V} (hb : b ≠ v) :
    (fuse G v x).Adj v b ↔ G.Adj v b ∨ G.Adj x b := by
  change _ ≠ _ ∧ (_ ∨ (_ ∧ _) ∨ (_ ∧ _)) ↔ _
  simp [hb,hb.symm]

theorem fuse_charge {x : V} (hv : v ∉ X) (ha : v ∉ A) :
    charge (fuse G v x) A X = charge G A X := by
  have h (Y : Finset V) (hy : v ∉ Y) : arcs (fuse G v x) X Y = arcs G X Y := by
    refine sum_congr rfl fun z hz => congrArg Finset.card ?_
    ext w
    rw [mem_nb,mem_nb]
    by_cases hw : w ∈ Y
    · rw [fuse_far (ne_of_mem_of_not_mem hz hv) (ne_of_mem_of_not_mem hw hy)]
    simp [hw]
  rw [charge,charge,vol,vol,h A ha,h X hv]

theorem fuse_nb {x : V} (hv : v ∉ X) :
    nb (fuse G v x) X v = nb G X v ∪ nb G X x := by
  ext w
  by_cases hw : w ∈ X
  · simp [hw,fuse_near (ne_of_mem_of_not_mem hw hv)]
  simp [hw]

theorem fuse_count {x : V} (h : Disjoint X A) (hv : v ∈ X)
    (hx : x ∉ X) (e : G.Adj v x) :
    charge G A (insert x X) = charge (fuse G v x) A X + 2 +
      2 * (nb G (X ∪ A) v ∩ nb G (X ∪ A) x).card := by
  have hh := h.mono_left (erase_subset v X)
  have va := disjoint_left.mp h hv
  have wv : v ∉ X.erase v ∪ A := by simp [va]
  have h₁ := charge_insert G hh (notMem_erase v X)
  have h₂ := charge_insert (fuse G v x) hh (notMem_erase v X)
  rw [insert_erase hv] at h₁ h₂
  rw [fuse_charge (notMem_erase _ _) va,fuse_nb wv] at h₂
  have h₃ : nb G (X.erase v ∪ A) v = nb G (X ∪ A) v := by
    simp only [nb_union,nb_erase_self]
  have h₄ : nb G (X ∪ A) x = insert v (nb G (X.erase v ∪ A) x) := by
    ext y
    by_cases hy : y = v
    · subst y; simp [hv,e.symm]
    simp [hy]
  have hk : v ∉ nb G (X.erase v ∪ A) x := fun h' => wv (nb_sub h')
  rw [h₃] at h₁ h₂
  have hi : nb G (X ∪ A) v ∩ nb G (X ∪ A) x =
      nb G (X ∪ A) v ∩ nb G (X.erase v ∪ A) x := by
    ext y
    by_cases hy : y = v
    · subst y; simp
    simp [hy]
  rw [charge_insert G h hx,hi,h₄,card_insert_of_notMem hk]
  have := card_union_add_card_inter (nb G (X ∪ A) v) (nb G (X.erase v ∪ A) x)
  omega

def Blocked (G : SimpleGraph V) (R A : Finset V) (v : V) : Prop :=
  ∀ X ⊆ R, v ∈ X → ¬ Stable G (bd G (R ∪ A) X)

theorem Blocked.fuse_vertex {x : V} (h : Blocked G R A v)
    (hx : x ∈ R) : Blocked (fuse G v x) (R.erase x) A v := by
  intro X hX hv hs
  have sub : insert x X ⊆ R := insert_subset hx (Subset.trans hX (erase_subset _ _))
  have lift {w : V} (hw : w ∈ bd G (R ∪ A) (insert x X)) :
      w ∈ bd (fuse G v x) (R.erase x ∪ A) X := by
    obtain ⟨hw,h0,y,hy,e⟩ := mem_bd.mp hw
    simp only [mem_insert,not_or] at h0
    have wv := ne_of_mem_of_not_mem hv h0.2
    refine mem_bd.mpr ⟨?_,h0.2,?_⟩
    · rcases mem_union.mp hw with k|k
      · exact mem_union_left _ (mem_erase.mpr ⟨h0.1,k⟩)
      exact mem_union_right _ k
    rcases mem_insert.mp hy with rfl|k
    · exact ⟨v,hv, (fuse_near wv.symm).mpr (.inr e)⟩
    exact ⟨y,k,⟨e.ne,.inl e⟩⟩
  exact h _ sub (mem_insert_of_mem hv) fun _ _ a b e =>
    hs (lift a) (lift b) ⟨e.ne,.inl e⟩

theorem vol_even (G : SimpleGraph V) (W : Finset V) : ∃ n, vol G W = 2*n := by
  induction W using Finset.induction_on with
  | empty => exact ⟨0,by simp [vol,arcs]⟩
  | @insert x T hx ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+(nb G T x).card,by rw [vol_insert G hx,hn]; omega⟩

theorem stable_block {v : V} (hd : Disjoint R A) (hv : v ∈ R)
    (hb : Blocked G R A v) : ∃ X ⊆ R, v ∈ X ∧ 4 * X.card ≤ charge G A X := by
  induction R using Finset.strongInductionOn generalizing G with
  | _ R ih =>
    by_contra bad
    push Not at bad
    have loose (X : Finset V) (hs : X ⊆ R) (hx : v ∈ X) :
        charge G A X + 2 ≤ 4 * X.card := by
      have h := bad X hs hx
      obtain ⟨n,hv'⟩ := vol_even G X
      unfold charge at *
      omega
    have ht := hb {v} (singleton_subset_iff.mpr hv) (mem_singleton_self v)
    rw [bd_single] at ht
    unfold Stable at ht
    push Not at ht
    obtain ⟨x,y,hx,hy,exy⟩ := ht
    obtain ⟨hx,ex⟩ := mem_nb.mp hx
    obtain ⟨hy,ey⟩ := mem_nb.mp hy
    have step (a b : V) (ha : a ∈ R) (ea : G.Adj v a) (eb : G.Adj v b)
        (eab : G.Adj a b) :
        ∃ X ⊆ R, v ∈ X ∧ a ∈ X ∧ b ∉ X ∧ b ∉ A ∧
          4 * X.card = charge G A X + 2 := by
      have hne := ea.ne
      have h₀ := erase_subset a R
      obtain ⟨X,hX,hvX,hk⟩ := ih (R.erase a) (erase_ssubset ha)
        (hd.mono_left h₀) (mem_erase.mpr ⟨hne,hv⟩) (hb.fuse_vertex ha)
      have han : a ∉ X := fun h' => notMem_erase a R (hX h')
      have sub := insert_subset ha (Subset.trans hX h₀)
      have hvt : v ∈ insert a X := mem_insert_of_mem hvX
      have hh := loose _ sub hvt
      have hc := fuse_count (hd.mono_left (Subset.trans hX h₀)) hvX han ea
      have hcard := card_insert_of_notMem han
      have hnb : b ∉ X ∪ A := by
        intro he
        have hp : 0 < (nb G (X ∪ A) v ∩ nb G (X ∪ A) a).card :=
          card_pos.mpr ⟨b, mem_inter.mpr ⟨mem_nb.mpr ⟨he,eb⟩,mem_nb.mpr ⟨he,eab⟩⟩⟩
        omega
      simp only [mem_union,not_or] at hnb
      exact ⟨_,sub,hvt,mem_insert_self _ _,by simp [eab.ne.symm,hnb.1],
        hnb.2, by omega⟩
    have one : x ∈ R ∨ y ∈ R := by
      by_contra h
      simp only [not_or] at h
      have h₁ := (mem_union.mp hx).resolve_left h.1
      have h₂ := (mem_union.mp hy).resolve_left h.2
      have h₃ : 1 < (nb G A v).card := one_lt_card.mpr
        ⟨x,mem_nb.mpr ⟨h₁,ex⟩,y,mem_nb.mpr ⟨h₂,ey⟩,exy.ne⟩
      have h₄ := loose {v} (singleton_subset_iff.mpr hv) (mem_singleton_self v)
      simp only [charge,arcs_single,card_singleton] at h₄
      omega
    have hxR : x ∈ R := by
      rcases one with k|k
      · exact k
      obtain ⟨_,_,_,_,_,h,_⟩ := step y x k ey ex exy.symm
      exact (mem_union.mp hx).resolve_right h
    obtain ⟨X,hX,vX,xX,yX,yA,keyX⟩ := step x y hxR ex ey exy
    obtain ⟨Y,hY,vY,yY,xY,_,keyY⟩ := step y x ((mem_union.mp hy).resolve_right yA) ey ex exy.symm
    have hi := loose _ (inter_subset_left.trans hX) (mem_inter.mpr ⟨vX,vY⟩)
    have hu := loose _ (union_subset hX hY) (mem_union_left Y vX)
    have hcross := charge_cross G A X Y xX yY xY yX exy
    have hc := card_union_add_card_inter X Y
    omega

theorem stable_pile (hd : Disjoint R A)
    (hp : ∀ X ⊆ R, X.Nonempty → ¬ Stable G (bd G (R ∪ A) X)) :
    4 * R.card ≤ charge G A R := by
  induction R using Finset.strongInductionOn generalizing A with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with e|⟨v,hv⟩
    · simp [e]
    obtain ⟨X,hX,vX,key⟩ := stable_block (G := G) hd hv
      (fun T ht hvt => hp T ht ⟨v,hvt⟩)
    have ss : R \ X ⊂ R := ⟨sdiff_subset,fun s => (mem_sdiff.mp (s hv)).2 vX⟩
    have d : Disjoint (R \ X) (X ∪ A) :=
      disjoint_union_right.mpr ⟨disjoint_sdiff_self_right.symm,hd.mono_left sdiff_subset⟩
    have h := ih _ ss d (by
      intro Y hY hn
      rw [← union_assoc,sdiff_union_of_subset hX]
      exact hp _ (Subset.trans hY sdiff_subset) hn)
    have h₀ := charge_union G A (show Disjoint (R \ X) X from disjoint_sdiff_self_right.symm)
    rw [sdiff_union_of_subset hX] at h₀
    have h₁ : charge G (X ∪ A) (R \ X) =
        charge G A (R \ X) + 2 * arcs G (R \ X) X := by
      rw [charge,arcs_add' G (hd.mono_left hX),charge]
      omega
    have hc := card_sdiff_add_card_eq_card hX
    omega

theorem Robust.bound (h : Robust G W) : 4 * W.card ≤ vol G W + 6 := by
  by_cases hh : W.card ≤ 1
  · omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (Nat.lt_of_not_ge hh)
  have he : ∃ a ∈ W, ∃ b ∈ W, G.Adj a b := by
    by_contra hn
    push Not at hn
    have h0 : (nb G W x).card = 0 :=
      card_eq_zero.mpr (eq_empty_of_forall_notMem fun _ hm =>
        hn x hx _ (mem_nb.mp hm).1 (mem_nb.mp hm).2)
    apply not_safe_nb G hx (by omega)
    exact h _ nb_sub (fun _ _ hi _ _ => hn x hx _ (mem_nb.mp hi).1 (mem_nb.mp hi).2)
  obtain ⟨a,ha,b,hb,e⟩ := he
  let A : Finset V := {a,b}
  have sub : A ⊆ W := insert_subset ha (singleton_subset_iff.mpr hb)
  have d : Disjoint (W \ A) A := disjoint_sdiff_self_right.symm
  have hip := stable_pile (G := G) d (by
    intro X hx hn hs
    rw [sdiff_union_of_subset sub] at hs
    have hh : ∀ z ∈ A, z ∈ bd G W X := by
      intro z hz
      by_contra h'
      exact not_safe_bd (Subset.trans hx sdiff_subset) hn (sub hz)
        (fun k => (mem_sdiff.mp (hx k)).2 hz) h' (h _ bd_sub hs)
    exact hs (hh a (by simp [A])) (hh b (by simp [A])) e)
  have v₀ := vol_union G d
  rw [sdiff_union_of_subset sub] at v₀
  have hc := card_sdiff_add_card_eq_card sub
  have ca : A.card = 2 := card_pair e.ne
  have va : 2 ≤ vol G A := by
    change 2 ≤ vol G (insert a {b})
    rw [vol_insert G (by simp [e.ne])]
    have ht : 0 < (nb G {b} a).card := card_pos.mpr
      ⟨b,mem_nb.mpr ⟨mem_singleton_self _,e⟩⟩
    omega
  unfold charge at hip
  omega

end CarlForestCuts

namespace CarlForestCuts

open Finset

open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {W X Y Z L R A S T : Finset V} {v w : V}

structure Frame (G : SimpleGraph V) (W : Finset V) where
  m : Minimal G W
  U : Finset V
  T : V → Finset V
  low : ∀ x, x ∈ U ↔ x ∈ W ∧ (nb G W x).card = 4
  sub : ∀ u ∈ U, T u ⊆ nb G (W \ U) u
  tri : ∀ u ∈ U, Trio G (T u)

theorem Trio.more {x : V} (h : Trio G T) (hx : x ∈ T) :
    ∃ a ∈ T, ∃ b ∈ T, G.Adj a b ∧ G.Adj x a ∧ G.Adj x b := by
  have hc := clique_deg h.full hx
  rw [h.card] at hc
  obtain ⟨a,ha,b,hb,e⟩ := one_lt_card.mp (show 1 < (nb G T x).card by omega)
  exact ⟨a,nb_sub ha,b,nb_sub hb,h.full (nb_sub ha) (nb_sub hb) e,
    (mem_nb.mp ha).2,(mem_nb.mp hb).2⟩

theorem Minimal.frame (h : Minimal G W) : Nonempty (Frame G W) := by
  let U := W.filter (fun x => (nb G W x).card = 4)
  have low (x) : x ∈ U ↔ x ∈ W ∧ (nb G W x).card = 4 := mem_filter
  have aux (u : V) : ∃ T : Finset V, u ∈ U → T ⊆ nb G (W \ U) u ∧ Trio G T := by
    by_cases hu : u ∈ U
    · obtain ⟨hw,hd⟩ := (low _).mp hu
      obtain ⟨T,sub,tr⟩ := h.trio hw hd
      refine ⟨T,fun _ => ⟨?_,tr⟩⟩
      intro v hv
      obtain ⟨hvW,uv⟩ := mem_nb.mp (sub hv)
      refine mem_nb.mpr ⟨mem_sdiff.mpr ⟨hvW,?_⟩,uv⟩
      intro hvU
      obtain ⟨a,ha,b,hb,e,ea,eb⟩ := tr.more hv
      exact h.common hw hvW hd ((low _).mp hvU).2 uv (sub ha) (sub hb)
        (mem_nb.mpr ⟨nb_sub (sub ha),ea⟩) (mem_nb.mpr ⟨nb_sub (sub hb),eb⟩) e
    exact ⟨∅,fun k => (hu k).elim⟩
  choose T hT using aux
  exact ⟨⟨h,U,T,low,fun u hu => (hT u hu).1,fun u hu => (hT u hu).2⟩⟩

namespace Frame

variable (F : Frame G W)

noncomputable def H : Finset V := W \ F.U

theorem us : F.U ⊆ W := fun x hx => ((F.low x).mp hx).1

theorem hs : F.H ⊆ W := sdiff_subset

theorem split : F.H.card + F.U.card = W.card := card_sdiff_add_card_eq_card F.us

theorem low_deg (hu : v ∈ F.U) : (nb G W v).card = 4 := ((F.low _).mp hu).2

theorem high (hv : v ∈ F.H) : 5 ≤ (nb G W v).card := by
  obtain ⟨hw,h⟩ := mem_sdiff.mp hv
  have hno : (nb G W v).card ≠ 4 := fun he => h ((F.low _).mpr ⟨hw,he⟩)
  have := F.m.four hw
  omega

theorem ts (hu : v ∈ F.U) : F.T v ⊆ F.H :=
  Subset.trans (F.sub _ hu) nb_sub

theorem tl (hu : v ∈ F.U) : F.T v ⊆ nb G W v :=
  Subset.trans (F.sub _ hu) (nb_mono F.hs)

theorem single_outside (hu : v ∈ F.U) :
    (nb G W v \ F.T v).card = 1 := by
  have h := card_sdiff_add_card_eq_card (F.tl hu)
  rw [(F.tri _ hu).card,F.low_deg hu] at h
  omega

theorem out_eq {x y : V} (hu : v ∈ F.U)
    (hx : x ∈ nb G W v) (hy : y ∈ nb G W v)
    (ax : x ∉ F.T v) (ay : y ∉ F.T v) : x = y :=
  card_le_one_iff.mp (F.single_outside hu).le
    (mem_sdiff.mpr ⟨hx,ax⟩) (mem_sdiff.mpr ⟨hy,ay⟩)

theorem match_thin (hu : v ∈ F.U) : Thin G F.U v := by
  intro x y hx hy ex ey
  exact F.out_eq hu (mem_nb.mpr ⟨F.us hx,ex⟩) (mem_nb.mpr ⟨F.us hy,ey⟩)
    (fun k => (mem_sdiff.mp (F.ts hu k)).2 hx) (fun k => (mem_sdiff.mp (F.ts hu k)).2 hy)

theorem no_cross (hu : v ∈ F.U) (hw : w ∈ F.U) (e : G.Adj v w) :
    Thin G (F.T v) w :=
  F.m.extra_thin (F.us hu) (F.low_deg hu) (F.tri _ hu) (F.tl hu)
    (mem_nb.mpr ⟨F.us hw,e⟩) (fun k => (mem_sdiff.mp (F.ts hu k)).2 hw)

def Clean (M : Finset V) (u : V) : Prop :=
  ∀ ⦃x y⦄, x ∈ F.T u → y ∈ F.T u → x ∈ M → y ∈ M → x = y

def Ready (X M : Finset V) : Prop :=
  ∀ u ∈ X, F.Clean M u ∨
    ∃ v ∈ F.U, G.Adj u v ∧ (v ∈ M ∨ (v ∈ X ∧ F.Clean M v))

theorem clean_extend {x : V} (hu : x ∈ F.U) (hv : v ∈ F.U) (hc : F.Clean S x) :
    F.Clean (insert v S) x := by
  have n : v ∉ F.T x := fun k => (mem_sdiff.mp (F.ts hu k)).2 hv
  intro a b ha hb ka kb
  exact hc ha hb ((mem_insert.mp ka).resolve_left (ne_of_mem_of_not_mem ha n))
    ((mem_insert.mp kb).resolve_left (ne_of_mem_of_not_mem hb n))

theorem next_remove (hx : X ⊆ F.U) (hr : F.Ready X S) (hv : v ∈ X) :
    F.Ready (X.erase v) (insert v S) := by
  intro u hu
  have hu' := (mem_erase.mp hu).2
  rcases hr _ hu' with c|⟨w,hw,e,h⟩
  · exact .inl (F.clean_extend (hx hu') (hx hv) c)
  refine .inr ⟨w,hw,e,?_⟩
  rcases h with h|⟨h,c⟩
  · exact .inl (mem_insert_of_mem h)
  by_cases e' : w = v
  · exact .inl (mem_insert.mpr (.inl e'))
  exact .inr ⟨mem_erase.mpr ⟨e',h⟩,F.clean_extend hw (hx hv) c⟩

theorem ready_lift (hx : X ⊆ F.U) (hs : S ⊆ W \ X) (hf : Forest G S)
    (hr : F.Ready X S) : Safe G (W \ X) S := by
  induction X using Finset.strongInductionOn generalizing S with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl|⟨x,h⟩
    · rw [sdiff_empty] at hs ⊢
      exact F.m.solid _ hs hf
    have choice : ∃ u ∈ X, F.Clean S u ∨ ∃ z ∈ S, G.Adj u z ∧ z ∉ F.T u := by
      rcases hr _ h with h'|⟨y,hy,e,h'|⟨k,c⟩⟩
      · exact ⟨x,h,.inl h'⟩
      · exact ⟨x,h,.inr ⟨y,h',e,fun l => (mem_sdiff.mp (F.ts (hx h) l)).2 hy⟩⟩
      exact ⟨y,k,.inl c⟩
    obtain ⟨u,hu,hc⟩ := choice
    have ku := hx hu
    have sub : X.erase u ⊆ F.U := Subset.trans (erase_subset u X) hx
    have ssub : S ⊆ W \ X.erase u :=
      fun _ hy => mem_sdiff.mpr ⟨(mem_sdiff.mp (hs hy)).1,
        fun k => (mem_sdiff.mp (hs hy)).2 (mem_erase.mp k).2⟩
    by_cases ho : ∃ z ∈ S, G.Adj u z ∧ z ∉ F.T u
    · obtain ⟨z,hz,uz,zn⟩ := ho
      have only (y : V) (hYW : y ∈ W) (uy : G.Adj u y) (hy : y ∉ S) : y ∈ F.T u := by
        by_contra ht
        have eq := F.out_eq ku (mem_nb.mpr ⟨hYW,uy⟩)
          (mem_nb.mpr ⟨(mem_sdiff.mp (hs hz)).1,uz⟩) ht zn
        exact hy (eq.symm ▸ hz)
      have ready : F.Ready (X.erase u) S := by
        intro a ha
        have ha' := (mem_erase.mp ha).2
        rcases hr _ ha' with k|⟨b,hb,ab,k⟩
        · exact .inl k
        refine .inr ⟨b,hb,ab,?_⟩
        rcases k with s|⟨bX,bC⟩
        · exact .inl s
        have ne : b ≠ u := by
          rintro rfl
          have hh := only a (F.us (hx ha')) ab.symm
            (fun s => (mem_sdiff.mp (hs s)).2 ha')
          exact (mem_sdiff.mp (F.ts ku hh)).2 (hx ha')
        exact .inr ⟨mem_erase.mpr ⟨ne,bX⟩,bC⟩
      have safe := ih _ (erase_ssubset hu) sub ssub hf ready
      have eq : W \ X = (W \ X.erase u) \ {u} := by
        ext y
        by_cases k : y = u
        · subst y; simp [hu]
        simp [k]
      rw [eq]
      intro c hl
      apply safe.reinsert hl
      rw [bd_single]
      have s₁ : nb G (W \ X.erase u) u \ S ⊆ F.T u := by
        intro q hq
        obtain ⟨hq',ns⟩ := mem_sdiff.mp hq
        exact only q (mem_sdiff.mp (nb_sub hq')).1 (mem_nb.mp hq').2 ns
      have s₂ : nb G (W \ X.erase u) u \ S ⊆ ((W \ X.erase u) \ {u}) \ S := by
        intro q hq
        obtain ⟨hq',ns⟩ := mem_sdiff.mp hq
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨nb_sub hq',
          fun p => (mem_nb.mp hq').2.ne.symm (mem_singleton.mp p)⟩,ns⟩
      exact ((F.tri _ ku).full.sub s₁).mono_color (hl.sub s₂)
    have ht : Thin G S u := by
      have clean := hc.resolve_right ho
      exact fun a b ha hb ea eb => clean
        (Classical.byContradiction fun hn => ho ⟨a,ha,ea,hn⟩)
        (Classical.byContradiction fun hn => ho ⟨b,hb,eb,hn⟩) ha hb
    have safe := ih _ (erase_ssubset hu) sub
      (insert_subset (mem_sdiff.mpr ⟨F.us ku,notMem_erase _ _⟩) ssub)
      (hf.insert ht) (F.next_remove hx hr hu)
    unfold Safe at *
    have eq : (W \ X.erase u) \ insert u S = (W \ X) \ S := by
      ext y
      by_cases k : y = u
      · subst y; simp [hu]
      simp [k]
    rwa [eq] at safe

def Clear (Z : Finset V) : Prop :=
  ∀ x ∈ Z, ∀ u ∈ F.U, x ∈ F.T u → ∃ y ∈ nb G F.U u, Disjoint (F.T y) Z

def Free (x : V) : Prop :=
  ∀ u ∈ F.U, x ∈ F.T u → ∃ y ∈ nb G F.U u, x ∉ F.T y

theorem lift (hz : Z ⊆ F.H) (hc : F.Clear Z)
    (hf : ∀ M ⊆ F.H \ Z, Stable G M → Forest G (Z ∪ M)) :
    Robust G (F.H \ Z) := by
  intro M hm h
  have clean (u : V) (hu : u ∈ F.U) (d : Disjoint (F.T u) Z) :
      F.Clean (Z ∪ M) u := by
    intro a b ha hb ma mb
    by_contra h'
    exact h ((mem_union.mp ma).resolve_left (disjoint_left.mp d ha))
      ((mem_union.mp mb).resolve_left (disjoint_left.mp d hb))
      ((F.tri _ hu).full ha hb h')
  have hr : F.Ready F.U (Z ∪ M) := by
    intro u hu
    by_cases d : Disjoint (F.T u) Z
    · exact .inl (clean _ hu d)
    obtain ⟨x,hx,hz⟩ := not_disjoint_iff.mp d
    obtain ⟨y,hy,dy⟩ := hc _ hz _ hu hx
    obtain ⟨hU,e⟩ := mem_nb.mp hy
    exact .inr ⟨y,hU,e,.inr ⟨hU,clean _ hU dy⟩⟩
  have hs := F.ready_lift (Subset.refl F.U)
    (union_subset hz (Subset.trans hm sdiff_subset)) (hf _ hm h) hr
  have eq : (F.H \ Z) \ M = F.H \ (Z ∪ M) := by ext; simp; tauto
  unfold Safe
  rw [eq]
  exact hs

theorem base : Robust G F.H := by
  have h : Robust G (F.H \ ∅) :=
    F.lift (empty_subset _) (by intro x hx; simp at hx)
      (fun _ _ k => by rw [empty_union]; exact k.forest)
  rwa [sdiff_empty] at h

theorem single (hv : v ∈ F.H) (ha : F.Free v) : Robust G (F.H.erase v) := by
  rw [← sdiff_singleton_eq_erase]
  refine F.lift (singleton_subset_iff.mpr hv) ?_ ?_
  · intro x hx u hu htu
    rw [mem_singleton.mp hx] at htu
    obtain ⟨y,hy,hn⟩ := ha u hu htu
    exact ⟨y,hy,by simpa using hn⟩
  intro M _ hm
  have h : Forest G (insert v M) := by
    intro T ht hn
    by_cases s : T ⊆ {v}
    · obtain ⟨w,hw⟩ := hn
      exact ⟨w,hw,fun _ _ h₁ h₂ _ _ => (mem_singleton.mp (s h₁)).trans
        (mem_singleton.mp (s h₂)).symm⟩
    obtain ⟨x,hx,k⟩ := not_subset.mp s
    have xm : x ∈ M := (mem_insert.mp (ht hx)).resolve_left
      (fun eq => k (mem_singleton.mpr eq))
    have key {y} (hy : y ∈ T) (ey : G.Adj x y) : y = v :=
      (mem_insert.mp (ht hy)).resolve_right (fun t => hm xm t ey)
    exact ⟨x,hx,fun _ _ a b e f => (key a e).trans (key b f).symm⟩
  rwa [singleton_union]

theorem budget (hz : Z ⊆ F.H) (hc : F.Clear Z) (hi : Stable G Z)
    (hf : ∀ M ⊆ F.H \ Z, Stable G M → Forest G (Z ∪ M)) :
    2 * arcs G Z F.H + 4 * F.H.card ≤ vol G F.H + 6 + 4 * Z.card := by
  have := (F.lift hz hc hf).bound
  have hv := vol_sdiff G hz
  rw [hi.vol_eq] at hv
  have := card_sdiff_add_card_eq_card hz
  omega

noncomputable def solo : Finset V :=
  F.U.filter fun u => (nb G F.U u).card = 0

theorem solos : F.solo ⊆ F.U := filter_subset _ _

theorem low_volume : vol G F.U + F.solo.card = F.U.card := by
  have he : vol G F.U = (F.U \ F.solo).card := by
    have aux (u : V) (hu : u ∈ F.U) :
        (nb G F.U u).card = if u ∈ F.solo then 0 else 1 := by
      have := thin_iff.mp (F.match_thin hu)
      simp only [solo,mem_filter,hu,true_and]
      split <;> omega
    unfold vol arcs
    rw [sum_congr (s₁ := F.U) (s₂ := F.U) rfl aux]
    have eq : (F.U.filter (fun x => x ∉ F.solo)) = F.U \ F.solo := by ext; simp
    rw [← eq, card_filter]
    exact sum_congr rfl fun i _ => by by_cases k : i ∈ F.solo <;> simp [k]
  rw [he,card_sdiff_add_card_eq_card F.solos]

theorem low_arcs : arcs G F.U W = 4 * F.U.card := by
  unfold arcs
  rw [sum_congr (s₁ := F.U) (s₂ := F.U) rfl (fun _ hu => F.low_deg hu)]
  simp [mul_comm]

theorem high_volume : vol G F.H + 8 * F.U.card + F.solo.card =
    vol G W + F.U.card := by
  have h := vol_sdiff G F.us
  rw [F.low_arcs] at h
  have := F.low_volume
  change _ + _ = vol G F.H + _ at h
  omega

theorem size_core : 6 ≤ F.H.card := by
  have := F.high_volume
  have := F.base.bound
  have := F.split
  have := F.m.nine
  have := F.m.few
  omega

end Frame

end CarlForestCuts

namespace CarlForestCuts

open Finset

open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {W X Y Z L R A S T : Finset V} {v w : V}

theorem add_star (hs : S ⊆ W) (hi : Stable G S)
    (hn : ∀ z ∈ Z, ¬ G.Adj v z)
    (hk : arcs G (nb G W v) Z ≤ 1) (hf : Forest G (Z ∪ S)) :
    Forest G (insert v Z ∪ S) := by
  intro T ht hnon
  rw [insert_union] at ht
  by_cases h : v ∈ T
  case neg =>
    exact hf T (fun x hx => (mem_insert.mp (ht hx)).resolve_left
      (ne_of_mem_of_not_mem hx h)) hnon
  by_cases thin : Thin G T v
  · exact ⟨v,h,thin⟩
  have key (y : V) (hy : y ∈ T) (e : G.Adj v y) :
      y ∈ S ∧ y ∈ nb G W v := by
    have h' := ((mem_union.mp ((mem_insert.mp (ht hy)).resolve_left e.ne.symm)).resolve_left
      fun k => hn y k e)
    exact ⟨h',mem_nb.mpr ⟨hs h',e⟩⟩
  have aux (y : V) (hy : y ∈ T) (e : G.Adj v y)
      (hy0 : (nb G Z y).card = 0) : Thin G T y := by
    have help (x : V) (hx : x ∈ T) (ey : G.Adj y x) : x = v := by
      rcases mem_insert.mp (ht hx) with h'|h'
      · exact h'
      rcases mem_union.mp h' with k|k
      · have hp : 0 < (nb G Z y).card := card_pos.mpr ⟨x,mem_nb.mpr ⟨k,ey⟩⟩
        omega
      exact (hi (key y hy e).1 k ey).elim
    exact fun x z hx hz ex ez => (help _ hx ex).trans (help _ hz ez).symm
  unfold Thin at thin
  push Not at thin
  obtain ⟨x,y,hx,hy,ex,ey,ne⟩ := thin
  have xl := (key x hx ex).2
  have yl := (key y hy ey).2
  have sub := insert_subset xl (singleton_subset_iff.mpr yl)
  have he : (nb G Z x).card + (nb G Z y).card ≤ 1 := by
    have hh := sum_le_sum_of_subset (f := fun i => (nb G Z i).card) sub
    rw [sum_insert (by simp [ne]),sum_singleton] at hh
    exact hh.trans hk
  rcases (show (nb G Z x).card = 0 ∨ (nb G Z y).card = 0 by omega) with k|k
  · exact ⟨x,hx,aux _ hx ex k⟩
  exact ⟨y,hy,aux _ hy ey k⟩

namespace Frame

variable (F : Frame G W)

noncomputable def marked (x : V) := (nb G F.U x).filter fun u => x ∈ F.T u

noncomputable def opposite (x z : V) : ℕ :=
  ∑ u ∈ F.marked x, ∑ v ∈ nb G F.U u, if z ∈ F.T v then 1 else 0

noncomputable def price (x z : V) : ℕ :=
  (if z ∈ nb G F.H x then 2 else 0) + 2 * F.opposite x z +
  if z ∈ insert x (nb G F.H x) then 0 else (nb G (nb G F.H x) z).card

theorem marked_sub (x : V) : F.marked x ⊆ nb G F.U x := filter_subset _ _

theorem low_price (h : ∑ z ∈ Z, F.price v z ≤ 1) (hz : w ∈ Z) :
    w ∉ nb G F.H v ∧ F.opposite v w = 0 := by
  have k := (single_le_sum (f := F.price v) (fun _ _ => Nat.zero_le _) hz).trans h
  unfold price at k
  by_cases he : w ∈ nb G F.H v
  · simp [he] at k
    omega
  exact ⟨he,by omega⟩

theorem opp_pos {u y x z : V} (hu : u ∈ F.U) (hx : x ∈ F.T u)
    (hy : y ∈ nb G F.U u) (hz : z ∈ F.T y) : 0 < F.opposite x z := by
  have hm : u ∈ F.marked x := mem_filter.mpr
    ⟨mem_nb.mpr ⟨hu,(mem_nb.mp (F.sub _ hu hx)).2.symm⟩,hx⟩
  have k := single_le_sum (f := fun i => ∑ j ∈ nb G F.U i,
      if z ∈ F.T j then 1 else 0) (fun _ _ => Nat.zero_le _) hm
  have k' := single_le_sum (f := fun j => if z ∈ F.T j then 1 else 0)
    (fun _ _ => Nat.zero_le _) hy
  exact lt_of_lt_of_le (by simp [hz]) (k'.trans k)

theorem clear_add (c : F.Clear Z) (f : F.Free v)
    (h : ∑ z ∈ Z, F.price v z ≤ 1) : F.Clear (insert v Z) := by
  intro z hz u hu ht
  rcases mem_insert.mp hz with rfl|hz
  · obtain ⟨y,hy,ny⟩ := f u hu ht
    refine ⟨y,hy,disjoint_left.mpr ?_⟩
    intro t hyt htz
    rcases mem_insert.mp htz with rfl|hk
    · exact ny hyt
    have hp := F.opp_pos hu ht hy hyt
    have := (F.low_price h hk).2
    omega
  obtain ⟨y,hy,d⟩ := c z hz u hu ht
  refine ⟨y,hy,disjoint_left.mpr ?_⟩
  intro t hyt htz
  rcases mem_insert.mp htz with ht'|hk
  · subst t
    have hp := F.opp_pos (mem_nb.mp hy).1 hyt
      (mem_nb.mpr ⟨hu,(mem_nb.mp hy).2.symm⟩) ht
    have := (F.low_price h hz).2
    omega
  exact disjoint_left.mp d hyt hk

structure Pack (Z : Finset V) : Prop where
  sub : Z ⊆ F.H
  clear : F.Clear Z
  stable : Stable G Z
  stars : ∀ M ⊆ F.H \ Z, Stable G M → Forest G (Z ∪ M)

theorem pack_empty : F.Pack ∅ := by
  refine ⟨empty_subset _,?_,?_,?_⟩
  · intro z hz; simp at hz
  · intro z _ hz; simp at hz
  intro M _ hM
  rw [empty_union]
  exact hM.forest

theorem pack_add (p : F.Pack Z) (hv : v ∈ F.H) (hn : v ∉ Z) (f : F.Free v)
    (h : ∑ z ∈ Z, F.price v z ≤ 1) : F.Pack (insert v Z) := by
  have no (z : V) (hz : z ∈ Z) : ¬ G.Adj v z :=
    fun e => (F.low_price h hz).1 (mem_nb.mpr ⟨p.sub hz,e⟩)
  refine ⟨insert_subset hv p.sub,F.clear_add p.clear f h,?_,?_⟩
  · intro x y hx hy e
    rcases mem_insert.mp hx with rfl|a <;> rcases mem_insert.mp hy with rfl|b
    · exact e.ne rfl
    · exact no _ b e
    · exact no _ a e.symm
    exact p.stable a b e
  intro M hm hs
  have sub : M ⊆ F.H \ Z := by
    intro y hy
    obtain ⟨k,t⟩ := mem_sdiff.mp (hm hy)
    exact mem_sdiff.mpr ⟨k,fun q => t (mem_insert_of_mem q)⟩
  refine add_star (W := F.H) (Subset.trans hm sdiff_subset) hs no ?_ (p.stars M sub hs)
  rw [arcs_symm]
  refine le_trans (sum_le_sum ?_) h
  intro z hz
  have ne := ne_of_mem_of_not_mem hz hn
  have k := (F.low_price h hz).1
  simp [price,ne,k]

end Frame

def Paintable (P : Finset V → Prop) (A : Finset V) : Prop :=
  ∃ C : Fin 13 → Finset V, (∀ i, C i ⊆ A) ∧ (∀ i, P (C i)) ∧
    ∀ f : V → ℕ, (∑ i, ∑ z ∈ C i, f z) = ∑ z ∈ A, f z

theorem paint (P : Finset V → Prop) (h0 : P ∅) {A : Finset V}
    (p : V → V → ℕ) (h : ∀ v ∈ A, (∑ z ∈ A, p v z) ≤ 25)
    (step : ∀ v ∈ A, ∀ Z ⊆ A, v ∉ Z → P Z → (∑ z ∈ Z, p v z) ≤ 1 → P (insert v Z)) :
    Paintable P A := by
  suffices aux : ∀ X ⊆ A, Paintable P X from aux A (Subset.refl _)
  intro X
  induction X using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ => ∅,fun _ => Subset.refl _,fun _ => h0,by simp⟩
  | @insert v X hn ih =>
    intro sub
    have hv := sub (mem_insert_self _ _)
    have hx := Subset.trans (subset_insert v X) sub
    obtain ⟨C,sc,pc,eq⟩ := ih hx
    have ex : ∃ i, (∑ z ∈ C i, p v z) ≤ 1 := by
      by_contra! k
      have ht : ∑ _i : Fin 13, 2 ≤ ∑ i, ∑ z ∈ C i, p v z :=
        sum_le_sum fun i _ => k i
      rw [eq] at ht
      have := (sum_le_sum_of_subset (f := p v) hx).trans (h v hv)
      simp at ht
      omega
    obtain ⟨j,hj⟩ := ex
    have nv : v ∉ C j := fun e => hn (sc j e)
    let D := fun i => if i = j then insert v (C i) else C i
    refine ⟨D,fun i => ?_,fun i => ?_,fun g => ?_⟩
    · unfold D
      split
      · exact insert_subset_insert v (sc _)
      exact Subset.trans (sc _) (subset_insert _ _)
    · unfold D
      split
      · subst i
        exact step _ hv _ (Subset.trans (sc _) hx) nv (pc _) hj
      exact pc i
    have key (i) : (∑ z ∈ D i, g z) = (if i = j then g v else 0) + ∑ z ∈ C i, g z := by
      by_cases e : i = j
      · subst i; simp [D,nv]
      simp [D,e]
    simp_rw [key]
    rw [sum_add_distrib,eq,sum_insert hn]
    simp

end CarlForestCuts

namespace CarlForestCuts

open Finset

open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {W X Y Z L R A S T : Finset V} {v w : V}

theorem edge_volume {a b : V} (ha : a ∈ S) (hb : b ∈ S) (e : G.Adj a b) :
    2 ≤ vol G S := by
  have h : 0 < (nb G S a).card := card_pos.mpr ⟨b,mem_nb.mpr ⟨hb,e⟩⟩
  rw [vol_erase G ha]
  omega

theorem unstable_volume (h : ¬ Stable G S) : 2 ≤ vol G S := by
  unfold Stable at h
  push Not at h
  obtain ⟨a,b,ha,hb,e⟩ := h
  exact edge_volume ha hb e

namespace Frame

variable (F : Frame G W)

noncomputable def excess (G : SimpleGraph V) (W : Finset V) (x : V) :=
  (nb G W x).card - 5

noncomputable def load (x : V) : ℕ :=
  ∑ y ∈ nb G F.H x, min 2 (excess G W y)

noncomputable def good : Finset V :=
  F.H.filter fun z => (nb G W z).card = 5 ∧ 3 ≤ (nb G F.H z).card ∧
    F.Free z ∧ F.load z ≤ 1

theorem good_sub : F.good ⊆ F.H := filter_subset _ _

theorem free_good (hv : v ∈ F.good) : F.Free v := (mem_filter.mp hv).2.2.2.1

theorem high_sum (hs : S ⊆ F.H) :
    arcs G S W = 5 * S.card + ∑ x ∈ S, excess G W x := by
  have key (x) (hx : x ∈ S) : (nb G W x).card = 5 + excess G W x := by
    have := F.high (hs hx)
    unfold excess
    omega
  unfold arcs
  rw [sum_congr (s₁ := S) (s₂ := S) rfl key,sum_add_distrib]
  simp [mul_comm]

theorem limit_nb (hv : v ∈ F.good) :
    arcs G (nb G F.H v) W ≤ 5 * (nb G F.H v).card + 1 := by
  have h := (mem_filter.mp hv).2.2.2.2
  have aux (x) (hx : x ∈ nb G F.H v) :
      min 2 (excess G W x) = excess G W x := by
    have h' := (single_le_sum (f := fun y => min 2 (excess G W y))
      (fun _ _ => Nat.zero_le _) hx).trans h
    omega
  rw [F.high_sum nb_sub]
  unfold load at h
  rw [sum_congr (s₁ := nb G F.H v) (s₂ := nb G F.H v) rfl aux] at h
  exact Nat.add_le_add_left h _

theorem marked_cost (v : V) :
    (∑ z ∈ F.good, F.opposite v z) ≤ 3 * (F.marked v).card := by
  unfold opposite
  rw [sum_comm,mul_comm,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun u hu => ?_
  have hw := nb_sub (F.marked_sub v hu)
  have hk := thin_iff.mp (F.match_thin hw)
  rw [sum_comm]
  calc
    _ ≤ ∑ _y ∈ nb G F.U u, 3 := by
      refine sum_le_sum fun y hy => ?_
      rw [← card_filter]
      refine (card_le_card ?_).trans (F.tri _ (nb_sub hy)).card.le
      exact fun _ ht => (mem_filter.mp ht).2
    _ ≤ 3 := by simp; omega

theorem marked_contacts (v : V) :
    2 * (F.marked v).card ≤ arcs G (nb G F.H v) F.U := by
  rw [arcs_symm]
  have sub : F.marked v ⊆ F.U := Subset.trans (F.marked_sub v) nb_sub
  calc
    _ = ∑ _x ∈ F.marked v, 2 := by simp [mul_comm]
    _ ≤ ∑ u ∈ F.marked v, (nb G (nb G F.H v) u).card := by
      refine sum_le_sum fun u hu => ?_
      have ht := F.tri _ (sub hu)
      have hv := (mem_filter.mp hu).2
      have hs : (F.T u).erase v ⊆ nb G (nb G F.H v) u := by
        intro z hz
        obtain ⟨ne,hz⟩ := mem_erase.mp hz
        exact mem_nb.mpr ⟨mem_nb.mpr ⟨F.ts (sub hu) hz,ht.full hv hz ne.symm⟩,
          (mem_nb.mp (F.sub _ (sub hu) hz)).2⟩
      have := card_le_card hs
      have := card_erase_add_one hv
      have := ht.card
      omega
    _ ≤ _ := sum_le_sum_of_subset sub

theorem marked_triangle (hm : (F.marked v).Nonempty) :
    ∃ x ∈ nb G F.H v, ∃ y ∈ nb G F.H v, G.Adj x y := by
  obtain ⟨u,hu⟩ := hm
  have hw := nb_sub (F.marked_sub v hu)
  obtain ⟨x,hx,y,hy,e,ex,ey⟩ := (F.tri _ hw).more (mem_filter.mp hu).2
  exact ⟨x,mem_nb.mpr ⟨F.ts hw hx,ex⟩,y,mem_nb.mpr ⟨F.ts hw hy,ey⟩,e⟩

theorem spare (hv : v ∈ F.good) (hm : (F.marked v).Nonempty)
    (hd : (nb G F.H v).card = 4) :
    (F.good ∩ nb G F.H v).card ≤ 3 ∨ 4 ≤ vol G (nb G F.H v) := by
  obtain ⟨x,hx,y,hy,e⟩ := F.marked_triangle hm
  by_cases h : x ∈ F.good
  · right
    have hrob := F.single (F.good_sub h) (F.free_good h)
    have hne := (mem_nb.mp hx).2.ne
    have vH := F.good_sub hv
    have hc := F.size_core
    have h₁ := card_erase_add_one (F.good_sub h)
    have h₂ := card_erase_add_one hx
    have hl := hrob.not_stable (mem_erase.mpr ⟨hne,vH⟩) (by rw [nb_erase]; omega)
    rw [nb_erase] at hl
    have := unstable_volume hl
    have hh : 0 < (nb G (nb G F.H v) x).card := card_pos.mpr
      ⟨y,mem_nb.mpr ⟨hy,e⟩⟩
    rw [vol_erase G hx]
    omega
  left
  have sub : F.good ∩ nb G F.H v ⊆ (nb G F.H v).erase x := by
    intro z hz
    obtain ⟨hz,k⟩ := mem_inter.mp hz
    exact mem_erase.mpr ⟨ne_of_mem_of_not_mem hz h,k⟩
  have := card_erase_add_one hx
  have := card_le_card sub
  omega

theorem direct_sum (v : V) :
    (∑ z ∈ F.good, if z ∈ nb G F.H v then 2 else 0) =
      2 * (F.good ∩ nb G F.H v).card := by
  rw [← sum_filter]
  have eq : (F.good.filter (fun z => z ∈ nb G F.H v)) = F.good ∩ nb G F.H v :=
    by ext; simp
  rw [eq]
  simp [mul_comm]

theorem walks_sum (hv : v ∈ F.good) :
    let N := nb G F.H v
    (∑ z ∈ F.good, if z ∈ insert v N then 0 else (nb G N z).card) +
      vol G N + arcs G N F.U ≤ 4*N.card + 1 := by
  intro N
  have sub : insert v N ⊆ F.H := insert_subset (F.good_sub hv) nb_sub
  have h : (∑ z ∈ F.good, if z ∈ insert v N then 0 else (nb G N z).card) ≤
      arcs G (F.H \ insert v N) N := by
    have hs : F.good \ insert v N ⊆ F.H \ insert v N := by
      intro z hz
      exact mem_sdiff.mpr ⟨F.good_sub (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩
    have eq : F.good \ insert v N = F.good.filter (fun z => z ∉ insert v N) :=
      by ext; simp
    have h₁ := sum_le_sum_of_subset (f := fun z => (nb G N z).card) hs
    rw [eq,sum_filter] at h₁
    simpa only [ite_not,arcs] using h₁
  have d : Disjoint (F.H \ insert v N) (insert v N) := disjoint_sdiff_self_right.symm
  have h₁ := arcs_add G d N
  have hn : v ∉ N := no_loop
  have key : nb G N v = N := by
    ext z
    rw [mem_nb]
    exact ⟨And.left,fun k => ⟨k,(mem_nb.mp k).2⟩⟩
  rw [sdiff_union_of_subset sub, arcs_insert G _ hn,key,arcs_symm G F.H N] at h₁
  have du : Disjoint F.H F.U := disjoint_sdiff_self_right.symm
  have h₂ := arcs_add' G du N
  have eqH : F.H ∪ F.U = W := sdiff_union_of_subset F.us
  rw [eqH] at h₂
  have h₃ : arcs G N W ≤ 5*N.card+1 := F.limit_nb hv
  unfold vol
  omega

theorem price_bound (hv : v ∈ F.good) : ∑ z ∈ F.good, F.price v z ≤ 25 := by
  let N := nb G F.H v
  let K := F.marked v
  have h₁ : N.card + (nb G F.U v).card = 5 :=
    (degree_split G F.us v).trans (mem_filter.mp hv).2.1
  have h₂ : 3 ≤ N.card := (mem_filter.mp hv).2.2.1
  have h₃ : K.card ≤ (nb G F.U v).card := card_le_card (F.marked_sub v)
  have h₄ : (F.good ∩ N).card ≤ N.card := card_le_card inter_subset_right
  have h₅ : 2 * K.card ≤ arcs G N F.U := F.marked_contacts v
  have h₆ : (∑ z ∈ F.good, F.opposite v z) ≤ 3 * K.card := F.marked_cost v
  have h₇ := F.walks_sum hv
  simp only [price,sum_add_distrib,← mul_sum,F.direct_sum]
  unfold N K at *
  by_cases h : (F.marked v).Nonempty
  · obtain ⟨x,hx,y,hy,e⟩ := F.marked_triangle h
    have := edge_volume hx hy e
    by_cases d : (nb G F.H v).card = 4
    · have := F.spare hv h d
      omega
    have := card_pos.mpr h
    omega
  rw [not_nonempty_iff_eq_empty.mp h,card_empty] at h₆
  by_cases d : (nb G F.H v).card = 5
  · have ev := (mem_filter.mp hv).2.1
    have nc := F.m.solid.cyclic (F.hs (F.good_sub hv)) (by have := F.m.nine; omega)
    have hn : nb G F.H v = nb G W v :=
      eq_of_subset_of_card_le (nb_mono F.hs) (by omega)
    have := cyclic_volume nc
    rw [← hn] at this
    omega
  omega

theorem color_bound :
    2 * arcs G F.good F.H + 13 * (4 * F.H.card) ≤
      13 * (vol G F.H + 6) + 4 * F.good.card := by
  obtain ⟨C,_,pack,eq⟩ := paint F.Pack F.pack_empty F.price
    (fun _ => F.price_bound) (fun _ hv _ _ hn p h =>
      F.pack_add p (F.good_sub hv) hn (F.free_good hv) h)
  have point (i : Fin 13) :
      2 * arcs G (C i) F.H + 4 * F.H.card ≤ vol G F.H + 6 + 4 * (C i).card :=
    F.budget (pack i).sub (pack i).clear (pack i).stable (pack i).stars
  have total := sum_le_sum (s := (univ : Finset (Fin 13))) fun i _ => point i
  have card : (∑ i, (C i).card) = F.good.card := by
    simpa using eq (fun _ => 1)
  have arcs_eq : (∑ i, arcs G (C i) F.H) = arcs G F.good F.H :=
    eq (fun x => (nb G F.H x).card)
  rw [sum_add_distrib,← mul_sum,arcs_eq,sum_add_distrib,← mul_sum _ (fun i => (C i).card),card] at total
  simpa using total

end Frame

end CarlForestCuts

namespace CarlForestCuts

open Finset

open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {W X Y Z L R A S T : Finset V} {v w : V}

namespace Frame

variable (F : Frame G W)

noncomputable def soloCost (x : V) :=
  ∑ u ∈ F.solo, if x ∈ F.T u then 1 else 0

noncomputable def pairCost (x : V) :=
  ∑ u ∈ F.U \ F.solo, ∑ y ∈ nb G F.U u, if x ∈ F.T u ∩ F.T y then 1 else 0

noncomputable def highCost (G : SimpleGraph V) (W : Finset V) (x : V) :=
  if 6 ≤ (nb G W x).card then (nb G W x).card - 2 else 0

theorem solo_total : (∑ x ∈ F.H, F.soloCost x) ≤ 3 * F.solo.card := by
  unfold soloCost
  rw [sum_comm,mul_comm,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun u hu => ?_
  rw [← card_filter]
  exact (card_le_card (show F.H.filter (fun x => x ∈ F.T u) ⊆ F.T u from
    fun _ ht => (mem_filter.mp ht).2)).trans (F.tri u (F.solos hu)).card.le

theorem pair_total : (∑ x ∈ F.H, F.pairCost x) + F.solo.card ≤ F.U.card := by
  suffices h : (∑ x ∈ F.H, F.pairCost x) ≤ (F.U \ F.solo).card from
    (Nat.add_le_add_right h _).trans (card_sdiff_add_card_eq_card F.solos).le
  unfold pairCost
  rw [sum_comm]
  calc
    _ ≤ ∑ _u ∈ F.U \ F.solo, 1 := by
      refine sum_le_sum fun u hu => ?_
      have hw := (mem_sdiff.mp hu).1
      rw [sum_comm]
      calc
        _ ≤ ∑ _y ∈ nb G F.U u, 1 := by
          refine sum_le_sum fun y hy => ?_
          obtain ⟨hU,e⟩ := mem_nb.mp hy
          have ht := F.no_cross hw hU e
          rw [← card_filter, card_le_one_iff]
          intro a b ha hb
          obtain ⟨ha,ha'⟩ := mem_inter.mp (mem_filter.mp ha).2
          obtain ⟨hb,hb'⟩ := mem_inter.mp (mem_filter.mp hb).2
          exact ht ha hb (mem_nb.mp (F.sub _ hU ha')).2 (mem_nb.mp (F.sub _ hU hb')).2
        _ ≤ _ := by simpa using thin_iff.mp (F.match_thin hw)
    _ = _ := by simp

theorem load_total :
    (∑ x ∈ F.H, F.load x) = ∑ y ∈ F.H, (nb G F.H y).card * min 2 (excess G W y) := by
  simp only [load,nb,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [G.adj_comm (u := y)]
  rw [← sum_filter,sum_const,smul_eq_mul]

theorem high_total :
    2 * (∑ x ∈ F.H, highCost G W x) + 3 * (∑ x ∈ F.H, F.load x) ≤
      26 * ∑ x ∈ F.H, excess G W x := by
  rw [F.load_total,mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun x hx => ?_
  have h := card_le_card (nb_mono (G := G) (v := x) F.hs)
  have h₁ := F.high hx
  unfold highCost excess
  rcases lt_trichotomy (nb G W x).card 6 with k|k|k
  · have e : (nb G W x).card = 5 := by omega
    simp [e]
  · simp [k]
    omega
  have m : min 2 ((nb G W x).card - 5) = 2 := by omega
  rw [m]
  split <;> omega

theorem solo_pos {u x : V} (hu : u ∈ F.solo) (hx : x ∈ F.T u) :
    0 < F.soloCost x := by
  have h := single_le_sum (f := fun y => if x ∈ F.T y then 1 else 0)
    (fun _ _ => Nat.zero_le _) hu
  exact lt_of_lt_of_le (by simp [hx]) h

theorem pair_pos {u v x : V} (hu : u ∈ F.U) (hv : v ∈ F.U)
    (h : G.Adj u v) (hx : x ∈ F.T u) (hy : x ∈ F.T v) : 2 ≤ F.pairCost x := by
  let f := fun i => ∑ j ∈ nb G F.U i, if x ∈ F.T i ∩ F.T j then 1 else 0
  have aux {a b : V} (ha : a ∈ F.U) (hb : b ∈ F.U) (e : G.Adj a b)
      (xa : x ∈ F.T a) (xb : x ∈ F.T b) : a ∈ F.U \ F.solo ∧ 1 ≤ f a := by
    have k := mem_nb.mpr ⟨hb,e⟩
    have hp := card_pos.mpr ⟨b,k⟩
    refine ⟨mem_sdiff.mpr ⟨ha,fun q => hp.ne' (mem_filter.mp q).2⟩,?_⟩
    have hl := single_le_sum (f := fun j => if x ∈ F.T a ∩ F.T j then 1 else 0)
      (fun _ _ => Nat.zero_le _) k
    exact le_trans (by simp [xa,xb]) hl
  obtain ⟨ua,uf⟩ := aux hu hv h hx hy
  obtain ⟨va,vf⟩ := aux hv hu h.symm hy hx
  have hs := sum_le_sum_of_subset (f := f) (insert_subset ua (singleton_subset_iff.mpr va))
  rw [sum_insert (by simp [h.ne]),sum_singleton] at hs
  exact le_trans (Nat.add_le_add uf vf) hs

theorem not_free_cost (hn : ¬ F.Free v) :
    (1 ≤ (nb G F.U v).card ∧ 1 ≤ F.soloCost v) ∨
    (2 ≤ (nb G F.U v).card ∧ 2 ≤ F.pairCost v) := by
  unfold Free at hn
  push Not at hn
  obtain ⟨u,hu,hv,hp⟩ := hn
  have ha : u ∈ nb G F.U v := mem_nb.mpr ⟨hu,(mem_nb.mp (F.sub u hu hv)).2.symm⟩
  by_cases h : (nb G F.U u).card = 0
  · exact .inl ⟨card_pos.mpr ⟨u,ha⟩,F.solo_pos (mem_filter.mpr ⟨hu,h⟩) hv⟩
  obtain ⟨w,hw⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  have hvw := hp w hw
  obtain ⟨hw',e⟩ := mem_nb.mp hw
  have hb : w ∈ nb G F.U v := mem_nb.mpr ⟨hw',(mem_nb.mp (F.sub w hw' hvw)).2.symm⟩
  exact .inr ⟨one_lt_card.mpr ⟨u,ha,w,hb,e.ne⟩,F.pair_pos hu hw' e hv hvw⟩

theorem vertex_cost (hv : v ∈ F.H) :
    2 * (nb G F.H v).card + (if v ∈ F.good then 4 else 0) ≤
    4 + (if v ∈ F.good then 2 * (nb G F.H v).card else 0) +
      2 * highCost G W v + 3 * F.load v + 4 * F.soloCost v + F.pairCost v := by
  by_cases hg : v ∈ F.good
  · simp only [hg, ↓reduceIte]; omega
  simp only [hg, ↓reduceIte]
  have he : (nb G F.H v).card + (nb G F.U v).card = (nb G W v).card :=
    degree_split G F.us v
  have h₀ := F.high hv
  by_cases h₁ : 6 ≤ (nb G W v).card
  · simp only [highCost,h₁,↓reduceIte]
    omega
  by_cases h₂ : 3 ≤ (nb G F.H v).card
  case neg => omega
  by_cases h₃ : F.load v ≤ 1
  case neg => omega
  have hf : ¬ F.Free v := fun f => hg
    (mem_filter.mpr ⟨hv,by omega,h₂,f,h₃⟩)
  have := F.not_free_cost hf
  omega

theorem retained :
    2 * vol G F.H + 4 * F.good.card + F.solo.card ≤
    4 * F.H.card + 2 * arcs G F.good F.H + 26 * (∑ x ∈ F.H, excess G W x) +
      12 * F.solo.card + F.U.card := by
  have h := sum_le_sum (s := F.H) fun x hx => F.vertex_cost hx
  have eq : F.H.filter (fun x => x ∈ F.good) = F.good :=
    by rw [filter_mem_eq_inter,inter_eq_right.mpr F.good_sub]
  simp only [sum_add_distrib,← sum_filter,eq,sum_const,smul_eq_mul,← mul_sum] at h
  change 2 * vol G F.H + F.good.card * 4 ≤
    F.H.card * 4 + 2 * arcs G F.good F.H +
      2 * (∑ x ∈ F.H, highCost G W x) + 3 * (∑ x ∈ F.H, F.load x) +
        4 * (∑ x ∈ F.H, F.soloCost x) + ∑ x ∈ F.H, F.pairCost x at h
  have := F.solo_total
  have := F.pair_total
  have := F.high_total
  omega

theorem impossible (F : Frame G W) : False := by
  have hd : Disjoint F.H F.U := disjoint_sdiff_self_right.symm
  have hw : F.H ∪ F.U = W := sdiff_union_of_subset F.us
  have hv := arcs_add G hd W
  rw [hw, F.high_sum (Subset.refl _), F.low_arcs] at hv
  change vol G W = _ at hv
  have := F.high_volume
  have := F.split
  have := F.retained
  have := F.color_bound
  have := F.m.few
  omega

end Frame

theorem local_bound (G : SimpleGraph V) (X : Finset V) (hn : 4 ≤ X.card)
    (h : Solid G X) : 188 * X.card ≤ 39 * vol G X + 284 := by
  induction k : X.card using Nat.strong_induction_on generalizing G X with
  | ind n ih =>
    by_contra! hb
    have m : Minimal G X := by
      refine ⟨hn,h,by rwa [k],?_⟩
      intro J W hw lt hs
      exact ih W.card (lt.trans_eq k) J W hw hs rfl
    obtain ⟨F⟩ := m.frame
    exact F.impossible

theorem forest_cut (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 4 ≤ n) (he : 39 * G.edgeFinset.card + 142 < 94 * n) :
    ∃ S : Set (Fin n), (G.induce S).IsAcyclic ∧ ¬ (G.induce Sᶜ).Preconnected := by
  by_contra! bad
  have h : Solid G univ := fun S _ hs => safe_univ (bad (S : Set (Fin n)) hs.acyclic)
  have key := local_bound G univ (by simpa using hn) h
  rw [vol_univ,card_univ,Fintype.card_fin] at key
  omega

end CarlForestCuts

theorem Conjectures.ArxivProblems.ForestCutLinearBound : (by
  classical
  exact
    ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), ∀ [DecidableRel G.Adj],
      4 ≤ n → 39 * G.edgeFinset.card + 142 < 94 * n →
      ∃ S : Set (Fin n), (G.induce S).IsAcyclic ∧ ¬ (G.induce Sᶜ).Preconnected) := by
  exact CarlForestCuts.forest_cut
