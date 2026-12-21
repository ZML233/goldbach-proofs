import Mathlib

import Conjectures.AntimagicGraphs.BipartiteMinDegreeFifteen

/- A sparse-core proof of the large average degree theorem of Eccles.

The proof uses the three label pools of Deng and Yu (arXiv:2612.08507)
through the weighted extension of the bipartite result proved in
BipartiteMinDegreeFifteen. Our core is chosen by a density potential.
We find two small disjoint edge sets by assigning slots in a maximum
cut. One will encode distinct quotients, the other nonzero residues.
Outside the core a different greedy argument works even with leaves,
provided that no two vertices have identical incident edge sets.
Thus exterior sums can all be kept divisible by three. -/
namespace Eccl
open Magic15
noncomputable section
open Finset Function
open scoped Classical
variable {ι E V α β W : Type} {n m d k : ℕ}
variable {s : Finset ι} {i j : ι}
variable [Fintype V] [DecidableEq V]
open SimpleGraph
variable {G : SimpleGraph V} [DecidableRel G.Adj] {X Y U : Finset V} {u v w : V}
variable {b : V → V} {r : V → Fin 3 → Sym2 V} {e : Sym2 V}
variable {H : Finset (Sym2 V)} {c : V → Bool} {S : Finset V} {p : V}
variable {l : V} {F A : V → R}
variable {q f g : Sym2 V → ℕ} {I J : V → ℕ}
variable {B : V → ℕ}
variable {K D T Z M E₀ : Finset (Sym2 V)} {C : Finset V}

/- We first extend the bipartite construction to arbitrary vertex
   weights. Its output will be used on only a sparse set of edges. -/
def total (H : Finset (Sym2 V)) (f : Sym2 V → ℕ) (x : V) :=
  ∑ e ∈ H, if x ∈ e then f e else 0

lemma sum_edges (G : SimpleGraph V) [DecidableRel G.Adj] (f : Sym2 V → ℕ) (x : V) :
    (∑ e ∈ G.incidenceFinset x, f e) = total G.edgeFinset f x := by
  rw [incidenceFinset_eq_filter,sum_filter]; rfl

set_option maxHeartbeats 800000 in
lemma weighted [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool)
    (hc : Proper G c) (hg : 15 ≤ G.minDegree) (W : V → ℕ) :
    ∃ f, Orders G.edgeFinset f ∧ Injective (fun x => W x + total G.edgeFinset f x) := by
  obtain ⟨Y,b,r,h⟩ := get_plan hg hc
  obtain ⟨S,p,hs⟩ := h.split hg hc
  let H := rest G Y r
  obtain ⟨q,hq,he⟩ := hs.orders (h.room hg) (fun x => (W x:R)+residues Y r x)
  obtain ⟨I,J,hi,hj,hl⟩ := leaf_order h (fun v => W v + starts H q Y.card v)
  let B := fun v => (W v + starts H q Y.card v) + controls Y r I J v
  have hsep : Separated Y p (b p) (fun v => (B v:R)) := by
    have heq : (fun v => (B v:R)) =
        fun v => value H column q v + ((W v:R)+residues Y r v) := by
      funext v
      simp only [B,Nat.cast_add,starts_mod,controls_mod r hi hj]
      ring
    rw [heq]
    exact he
  obtain ⟨K,hk,hf⟩ := finish_tips h hs.center hsep hl
  let f := writeLabels Y r q I J K
  refine ⟨f,h.labels hq hi hj hk,?_⟩
  have heq (x : V) : W x + total G.edgeFinset f x = sumAt Y r B K x := by
    rw [← sum_edges]
    unfold f
    rw [h.invoice]
    simp only [sumAt,bare,B,H,add_assoc]
  exact fun x y hxy => hf ((heq x).symm.trans (hxy.trans (heq y)))

def Inside (C : Finset V) (D : Finset (Sym2 V)) : Prop := ∀ e ∈ D, ∀ x ∈ e, x ∈ C
def Clean (D : Finset (Sym2 V)) : Prop := ∀ ⦃u v⦄, s(u,v) ∈ D → u ≠ v

lemma Inside.small (h : Inside C D) (he : K ⊆ D) : Inside C K :=
  fun e hh => h e (he hh)

lemma Clean.small (h : Clean D) (he : K ⊆ D) : Clean K :=
  fun _ _ hh => h (he hh)

lemma clean_edges (G : SimpleGraph V) [DecidableRel G.Adj] : Clean G.edgeFinset :=
  fun _ _ he => ((G.mem_edgeSet).mp (mem_edgeFinset.mp he)).ne

lemma atV_sub (D : Finset (Sym2 V)) (v : V) : atV D v ⊆ D := filter_subset _ _

lemma atV_mono (h : D ⊆ K) (v : V) : atV D v ⊆ atV K v :=
  fun _ h' => mem_filter.mpr ⟨h (mem_filter.mp h').1,(mem_filter.mp h').2⟩

set_option maxHeartbeats 800000 in
lemma peel (E : Finset (Sym2 V)) :
    ∃ C D, D ⊆ E ∧ Inside C D ∧ (E \ D).card ≤ 100*Fintype.card V ∧
      ∀ v ∈ C, 100 ≤ (atV D v).card := by
  let induced := fun U : Finset V => E.filter (fun e => ∀ x ∈ e, x ∈ U)
  let score := fun U => ((induced U).card:ℤ) - 100*(U.card:ℤ)
  obtain ⟨C,_,hc⟩ := exists_max_image univ score univ_nonempty
  have hd : induced C ⊆ E := filter_subset _ _
  refine ⟨C,induced C,hd,fun e he => (mem_filter.mp he).2,?_,?_⟩
  · have hu := hc univ (mem_univ _)
    have he : induced univ = E := by simp [induced]
    unfold score at hu
    rw [he,card_univ] at hu
    rw [card_sdiff_of_subset hd]
    omega
  intro x hx
  have hlow : (induced C) \ atV (induced C) x ⊆ induced (C.erase x) := by
    intro e he
    obtain ⟨ha,hb⟩ := mem_sdiff.mp he
    refine mem_filter.mpr ⟨hd ha,fun y hy => mem_erase.mpr ⟨?_,(mem_filter.mp ha).2 y hy⟩⟩
    exact fun hyx => hb (mem_filter.mpr ⟨ha,hyx ▸ hy⟩)
  have h₁ := card_le_card hlow
  rw [card_sdiff_of_subset (atV_sub _ _)] at h₁
  have h₂ := hc (C.erase x) (mem_univ _)
  unfold score at h₂
  have := card_erase_add_one hx
  omega

def cuts (D : Finset (Sym2 V)) (c : V → Bool) :=
  D.filter fun e => ∃ u v, s(u,v)=e ∧ c u ≠ c v

lemma in_cuts : s(u,v) ∈ cuts D c ↔ s(u,v) ∈ D ∧ c u ≠ c v := by
  rw [cuts,mem_filter]
  constructor
  · rintro ⟨h,x,y,he,hh⟩
    refine ⟨h,?_⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hh
    exact hh.symm
  exact fun ⟨h,h'⟩ => ⟨h,_,_,rfl,h'⟩

lemma cut_complement (hd : Clean D) (v : V) (c : V → Bool) :
    atV D v \ atV (cuts D c) v ⊆ atV (cuts D (update c v (!c v))) v := by
  intro e he
  obtain ⟨ha,hb⟩ := mem_sdiff.mp he
  obtain ⟨he,hv⟩ := mem_filter.mp ha
  obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp hv
  have hn := hd he
  have hh : c v = c w := by_contra fun h =>
    hb (mem_filter.mpr ⟨in_cuts.mpr ⟨he,h⟩,hv⟩)
  exact mem_filter.mpr ⟨in_cuts.mpr ⟨he,by simp [update_of_ne hn.symm,hh]⟩,hv⟩

lemma unaltered (D : Finset (Sym2 V)) (v : V) (c : V → Bool) :
    cuts D c \ atV (cuts D c) v ⊆
      cuts D (update c v (!c v)) \ atV (cuts D (update c v (!c v))) v := by
  intro e he
  obtain ⟨ha,hb⟩ := mem_sdiff.mp he
  have hnv : v ∉ e := fun hv => hb (mem_filter.mpr ⟨ha,hv⟩)
  induction e with
  | _ x y =>
    have he := in_cuts.mp ha
    rw [Sym2.mem_iff] at hnv
    refine mem_sdiff.mpr ⟨in_cuts.mpr ⟨he.1,?_⟩,fun hh => hnv (Sym2.mem_iff.mp
      (mem_filter.mp hh).2)⟩
    rw [update_of_ne (Ne.symm (not_or.mp hnv).1),update_of_ne (Ne.symm (not_or.mp hnv).2)]
    exact he.2

lemma crossing (hd : Clean D) (hc : ∀ v ∈ C, 100 ≤ (atV D v).card) :
    ∃ c, ∀ v ∈ C, 50 ≤ (atV (cuts D c) v).card := by
  obtain ⟨c,_,hh⟩ := exists_max_image univ (fun a : V → Bool => (cuts D a).card) univ_nonempty
  refine ⟨c,fun v hv => ?_⟩
  have ht := hh (update c v (!c v)) (mem_univ _)
  have ha := card_le_card (cut_complement hd v c)
  have hb := card_le_card (unaltered D v c)
  rw [card_sdiff_of_subset (atV_mono (show cuts D c ⊆ D from filter_subset _ _) v)] at ha
  rw [card_sdiff_of_subset (atV_sub _ _),card_sdiff_of_subset (atV_sub _ _)] at hb
  have := hc v hv
  have := card_le_card (atV_sub (cuts D (update c v (!c v))) v)
  have := card_le_card (show atV (cuts D c) v ⊆ cuts D c from filter_subset _ _)
  omega

def options (D : Finset (Sym2 V)) (s : V × Fin 17) := atV D s.1

lemma width (D : Finset (Sym2 V)) (S : Finset (V × Fin 17)) (e : Sym2 V) :
    (S.filter (fun s => e ∈ options D s)).card ≤ 34 := by
  induction e with
  | _ u v =>
    have hl : S.filter (fun i => s(u,v) ∈ options D i) ⊆
        ({u,v} : Finset V) ×ˢ (univ : Finset (Fin 17)) := by
      intro p hp
      have he := (mem_filter.mp (mem_filter.mp hp).2).2
      exact mem_product.mpr ⟨by simpa [Sym2.mem_iff] using he,mem_univ _⟩
    apply (card_le_card hl).trans
    rw [card_product,card_univ,Fintype.card_fin]
    have : ({u,v} : Finset V).card ≤ 2 := by
      simpa using card_insert_le u ({v} : Finset V)
    omega

set_option maxHeartbeats 800000 in
lemma select_slots [Nonempty V] (h : ∀ v ∈ C, 50 ≤ (atV D v).card) :
    ∃ g : V × Fin 17 → Sym2 V, Set.InjOn g ↑(C ×ˢ (univ : Finset (Fin 17))) ∧
      ∀ s ∈ C ×ˢ (univ : Finset (Fin 17)), g s ∈ options D s := by
  let x : V := Classical.ofNonempty
  haveI : Nonempty (Sym2 V) := ⟨s(x,x)⟩
  apply hall_on
  intro S hs
  let U := S.biUnion (options D)
  have H (p : V × Fin 17) (hp : p ∈ S) :
      34 ≤ ∑ e ∈ U, if e ∈ options D p then (1:ℕ) else 0 := by
    rw [sum_boole,Nat.cast_id]
    apply (show 34 ≤ (options D p).card from le_trans (by decide) (h p.1 (mem_product.mp (hs hp)).1)).trans
    exact card_le_card fun e he => mem_filter.mpr ⟨mem_biUnion.mpr ⟨p,hp,he⟩,he⟩
  have hh := sum_le_sum H
  rw [sum_comm (s:=S) (t:=U)] at hh
  have hf : (∑ _ ∈ S, (34:ℕ)) ≤ (∑ _ ∈ U, (34:ℕ)) := hh.trans (sum_le_sum fun e _ => by
    rw [sum_boole,Nat.cast_id];exact width D S e)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at hf
  change S.card ≤ U.card
  omega

def block (C : Finset V) (g : V × Fin 17 → Sym2 V) (a : Fin k → Fin 17) :=
  (C ×ˢ (univ : Finset (Fin k))).image (fun p => g (p.1,a p.2))

set_option maxHeartbeats 800000 in
lemma build_block {g : V × Fin 17 → Sym2 V}
    (hg : Set.InjOn g ↑(C ×ˢ (univ : Finset (Fin 17))))
    (he : ∀ s ∈ C ×ˢ (univ : Finset (Fin 17)), g s ∈ options D s)
    {a : Fin k → Fin 17} (ha : Injective a) :
    block C g a ⊆ D ∧ (block C g a).card ≤ k*Fintype.card V ∧
      ∀ v ∈ C, k ≤ (atV (block C g a) v).card := by
  have hi (v : V) (hv : v ∈ C) (i : Fin k) : g (v,a i) ∈ D ∧ v ∈ g (v,a i) :=
    mem_filter.mp (he _ (mem_product.mpr ⟨hv,mem_univ _⟩))
  refine ⟨?_,?_,?_⟩
  · intro e hh
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hh
    exact (hi _ (mem_product.mp hp).1 _).1
  · unfold block
    apply card_image_le.trans
    rw [card_product,card_univ,Fintype.card_fin,mul_comm]
    exact Nat.mul_le_mul_left _ (card_le_univ _)
  intro v hv
  let f := fun i => g (v,a i)
  have hf : Injective f := by
    intro i j he
    exact ha (congrArg Prod.snd (hg (mem_product.mpr ⟨hv,mem_univ _⟩)
      (mem_product.mpr ⟨hv,mem_univ _⟩) he))
  have hsub : univ.image f ⊆ atV (block C g a) v := by
    intro e hh
    obtain ⟨i,_,rfl⟩ := mem_image.mp hh
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(v,i),mem_product.mpr ⟨hv,mem_univ _⟩,rfl⟩,(hi _ hv i).2⟩
  simpa [card_image_of_injective _ hf] using card_le_card hsub

set_option maxHeartbeats 800000 in
lemma two_blocks [Nonempty V] (hd : ∀ v ∈ C, 50 ≤ (atV D v).card) :
    ∃ K P, K ⊆ D ∧ K.card ≤ 15*Fintype.card V ∧ (∀ v ∈ C, 15 ≤ (atV K v).card) ∧
      P ⊆ D ∧ P.card ≤ 2*Fintype.card V ∧ (∀ v ∈ C, 2 ≤ (atV P v).card) ∧ Disjoint P K := by
  obtain ⟨g,hg,he⟩ := select_slots hd
  let a : Fin 15 → Fin 17 := fun i => ⟨i.val,by omega⟩
  let b : Fin 2 → Fin 17 := fun i => ⟨i.val+15,by omega⟩
  obtain ⟨ha,ha',h₁⟩ := build_block hg he (a:=a) (fun _ _ h => Fin.ext (congrArg (fun i : Fin 17 => i.val) h))
  obtain ⟨hb,hb',h₂⟩ := build_block hg he (a:=b)
    (fun _ _ h => Fin.ext (Nat.add_right_cancel (congrArg (fun i : Fin 17 => i.val) h)))
  refine ⟨_,_,ha,ha',h₁,hb,hb',h₂,disjoint_left.mpr ?_⟩
  intro e hp hk
  obtain ⟨⟨x,i⟩,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨⟨y,j⟩,hy,h⟩ := mem_image.mp hk
  have hx' := (mem_product.mp hx).1
  have hy' := (mem_product.mp hy).1
  have heq : (y,a j) = (x,b i) := hg (mem_product.mpr ⟨hy',mem_univ _⟩)
    (mem_product.mpr ⟨hx',mem_univ _⟩) h
  have hj : j.val=i.val+15 := congrArg (fun z => z.2.val) heq
  omega

structure Layout (M : Finset (Sym2 V)) (C : Finset V)
    (D K H : Finset (Sym2 V)) (c : V → Bool) : Prop where
  simple : Clean M
  dense : 2091*Fintype.card V ≤ M.card
  core : D ⊆ M
  within : Inside C D
  few : (M \ D).card ≤ 100*Fintype.card V
  occupied : C.Nonempty
  shift : H ⊆ D
  length : H.card = 6*Fintype.card V
  pair : ∀ v ∈ C, 2 ≤ (atV H v).card
  separate : Disjoint H K
  sparse : K ⊆ D
  bound : K.card ≤ 15*Fintype.card V
  many : ∀ v ∈ C, 15 ≤ (atV K v).card
  cross : ∀ ⦃u v⦄, s(u,v) ∈ K → c u ≠ c v

set_option maxHeartbeats 800000 in
lemma layout [Nonempty V] (hs : Clean M) (hm : 2091*Fintype.card V ≤ M.card) :
    ∃ C D K H c, Layout M C D K H c := by
  obtain ⟨C,D,hd,hc,ht,hg⟩ := peel M
  obtain ⟨c,hr⟩ := crossing (hs.small hd) hg
  obtain ⟨K,P,hk,hk',hk'',hp,hp',hp'',hy⟩ := two_blocks hr
  have hsub : cuts D c ⊆ D := filter_subset _ _
  have ha := card_sdiff_add_card_eq_card hd
  have hb := card_sdiff_add_card_eq_card (hk.trans hsub)
  obtain ⟨H,hh,he,h₁⟩ := exists_subsuperset_card_eq
    (subset_sdiff.mpr ⟨hp.trans hsub,hy⟩) (show P.card ≤ 6*Fintype.card V by omega)
    (by omega)
  obtain ⟨h₂,h₃⟩ := subset_sdiff.mp he
  refine ⟨C,D,K,H,c,hs,hm,hd,hc,ht,?_,h₂,h₁,?_,h₃,hk.trans hsub,hk',hk'',
    fun _ _ h => (in_cuts.mp (hk h)).2⟩
  · have := Fintype.card_pos (α:=V)
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < D.card by omega)
    induction e with
    | _ x y => exact ⟨x,hc _ he x (by simp)⟩
  exact fun v hv => (hp'' v hv).trans (card_le_card (atV_mono hh v))

lemma Layout.hsub (h : Layout M C D K H c) : H ⊆ M := h.shift.trans h.core
lemma Layout.ksub (h : Layout M C D K H c) : K ⊆ M := h.sparse.trans h.core
lemma Layout.full (h : Layout M C D K H c) : H ∪ K ⊆ M := union_subset h.hsub h.ksub

def Distinguishes (T : Finset (Sym2 V)) (C : Finset V) : Prop :=
  ∀ ⦃x y⦄, x ∉ C → y ∉ C → (∀ e ∈ T, x ∈ e ↔ y ∈ e) → x = y

set_option maxHeartbeats 800000 in
lemma distinguishes (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : ∀ u v, G.Adj u v → ¬ (G.degree u = 1 ∧ G.degree v = 1))
    (ho : (univ.filter fun v => G.degree v = 0).card ≤ 1)
    (hD : Inside C D) : Distinguishes (G.edgeFinset \ D) C := by
  intro x y hx hy hh
  have same (e : Sym2 V) (he : e ∈ G.edgeFinset) : x ∈ e ↔ y ∈ e := by
    by_cases hd : e ∈ D
    · exact iff_of_false (fun h => hx (hD _ hd x h)) (fun h => hy (hD _ hd y h))
    exact hh _ (mem_sdiff.mpr ⟨he,hd⟩)
  have heq : G.incidenceFinset x = G.incidenceFinset y := by
    ext e
    rw [incidenceFinset_eq_filter,incidenceFinset_eq_filter,mem_filter,mem_filter]
    exact and_congr_right (same e)
  have hd : G.degree x = G.degree y := by
    rw [← card_incidenceFinset_eq_degree,← card_incidenceFinset_eq_degree,heq]
  by_contra hxy
  have only (e) (he : e ∈ G.incidenceFinset x) : e = s(x,y) := by
    rw [incidenceFinset_eq_filter,mem_filter] at he
    exact (Sym2.mem_and_mem_iff hxy).mp ⟨he.2,(same _ he.1).mp he.2⟩
  by_cases he : (G.incidenceFinset x).Nonempty
  · obtain ⟨e,he⟩ := he
    have h₁ : G.degree x = 1 := by
      rw [← card_incidenceFinset_eq_degree]
      exact le_antisymm (card_le_one_iff.mpr fun ha hb => (only _ ha).trans (only _ hb).symm)
        (card_pos.mpr ⟨_,he⟩)
    have he' := only e he
    subst e
    exact hn x y ((G.mem_incidenceSet x y).mp (mem_incidenceFinset.mp he)) ⟨h₁,hd.symm.trans h₁⟩
  have hz : G.degree x = 0 := by
    rw [← card_incidenceFinset_eq_degree,not_nonempty_iff_eq_empty.mp he,card_empty]
  exact hxy (card_le_one_iff.mp ho (mem_filter.mpr ⟨mem_univ _,hz⟩)
    (mem_filter.mpr ⟨mem_univ _,hd.symm.trans hz⟩))

lemma insert_total (he : e ∉ T) (f : Sym2 V → ℕ) (j : ℕ) (v : V) :
    total (insert e T) (update f e j) v = total T f v + if v ∈ e then j else 0 := by
  rw [total,total,sum_insert he,update_self,add_comm]
  refine congrArg (· + _) (sum_congr rfl fun a ha => ?_)
  rw [update_of_ne (show a ≠ e from fun heq => he (heq ▸ ha))]

structure Tagged (s : Finset ι) (P : Finset ℕ) (p : ι → ℕ) : Prop where
  inj : Set.InjOn p ↑s
  valid : ∀ i ∈ s, p i ∈ P

lemma Tagged.put [DecidableEq ι] {s : Finset ι} {a : ι} {P : Finset ℕ} {p : ι → ℕ}
    {x : ℕ} (h : Tagged s P p) (ha : a ∉ s) (hx : x ∈ P) (hn : x ∉ s.image p) :
    Tagged (insert a s) P (update p a x) := by
  have he : Set.EqOn (update p a x) p ↑s :=
    fun i hi => update_of_ne (ne_of_mem_of_not_mem hi ha) _ _
  constructor
  · rw [coe_insert,Set.injOn_insert (show a ∉ (s : Set ι) from ha),update_self]
    exact ⟨h.inj.congr he.symm,by rintro ⟨i,hi,h'⟩;exact hn (mem_image.mpr ⟨i,hi,(he hi).symm.trans h'⟩)⟩
  intro i hi
  rcases mem_insert.mp hi with rfl|hi
  · simpa using hx
  rw [he (show i ∈ (s : Set ι) from hi)]
  exact h.valid _ hi

set_option maxHeartbeats 800000 in
lemma Tagged.extend [DecidableEq ι] {s r : Finset ι} {P : Finset ℕ} {p : ι → ℕ}
    (h : Tagged s P p) (hs : s ⊆ r) (hr : r.card ≤ P.card) :
    ∃ q, Tagged r P q ∧ Set.EqOn q p ↑s := by
  by_cases hu : r ⊆ s
  · rw [Subset.antisymm hu hs]
    exact ⟨p,h,Set.eqOn_refl _ _⟩
  obtain ⟨a,ha,hn⟩ := exists_of_ssubset (show s ⊂ r from ⟨hs,hu⟩)
  have hb := insert_subset ha hs
  have hlt : (s.image p).card < P.card := by
    rw [card_image_of_injOn h.inj]
    have := card_le_card hb
    rw [card_insert_of_notMem hn] at this
    omega
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨q,hq,hq'⟩ := Tagged.extend (h.put hn hx hx') hb hr
  exact ⟨q,hq,fun i hi => (hq' (mem_insert_of_mem hi)).trans
    (update_of_ne (ne_of_mem_of_not_mem hi hn) _ _)⟩
termination_by r.card - s.card
decreasing_by
  rw [card_insert_of_notMem hn]
  have ht := card_le_card hb
  rw [card_insert_of_notMem hn] at ht
  omega

/- Label the edges touching the outside first. The invariant only
   separates pairs whose remaining incident edges coincide. -/
def Stable (T : Finset (Sym2 V)) (C : Finset V) (D : Finset (Sym2 V))
    (f : Sym2 V → ℕ) : Prop :=
  ∀ ⦃x y⦄, x ∉ C → y ∉ C → x ≠ y → (∀ e ∈ T \ D, x ∈ e ↔ y ∈ e) →
    total D f x ≠ total D f y

set_option maxHeartbeats 800000 in
lemma spare {P : Finset ℕ} (hD : D.card ≤ 100*Fintype.card V)
    (hP : 102*Fintype.card V < P.card) (e : Sym2 V) (f : Sym2 V → ℕ) :
    ∃ j ∈ P, j ∉ D.image f ∧ ∀ x ∈ e, ∀ y, total D f x + j ≠ total D f y := by
  induction e with
  | _ a b =>
    let bad := fun x => univ.image (fun y => total D f y - total D f x)
    have hm (x : V) : (bad x).card ≤ Fintype.card V := card_image_le.trans_eq card_univ
    have hl : (D.image f ∪ (bad a ∪ bad b)).card < P.card := by
      have := card_union_le (D.image f) (bad a ∪ bad b)
      have := card_union_le (bad a) (bad b)
      have := hm a
      have := hm b
      have := card_image_le (s:=D) (f:=f)
      omega
    obtain ⟨j,hj,hj'⟩ := exists_mem_notMem_of_card_lt_card hl
    rw [mem_union,mem_union,not_or,not_or] at hj'
    refine ⟨j,hj,hj'.1,?_⟩
    intro x hx y he
    have hm : j ∈ bad x := mem_image.mpr ⟨y,mem_univ _,by omega⟩
    rcases Sym2.mem_iff.mp hx with rfl|rfl
    · exact hj'.2.1 hm
    exact hj'.2.2 hm

set_option maxHeartbeats 800000 in
lemma Stable.put (h : Stable T C D f) (he : e ∉ D) (j : ℕ)
    (hj : ∀ x ∈ e, ∀ y, total D f x + j ≠ total D f y) :
    Stable T C (insert e D) (update f e j) := by
  intro x y hx hy hxy hsame
  rw [insert_total he,insert_total he]
  have old (hm : x ∈ e ↔ y ∈ e) : total D f x ≠ total D f y := by
    apply h hx hy hxy
    intro a ha
    by_cases h' : a = e
    · exact h'.symm ▸ hm
    exact hsame a (mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,fun hh =>
      (mem_insert.mp hh).elim h' (mem_sdiff.mp ha).2⟩)
  by_cases h₁ : x ∈ e <;> by_cases h₂ : y ∈ e
  · simpa only [h₁,h₂,ite_true,ne_eq,add_left_inj] using old (iff_of_true h₁ h₂)
  · simpa [h₁,h₂] using hj x h₁ y
  · simpa [h₁,h₂] using (hj y h₂ x).symm
  · simpa [h₁,h₂] using old (iff_of_false h₁ h₂)

lemma exterior {P : Finset ℕ} (h : Distinguishes T C) (ht : T.card ≤ 100*Fintype.card V)
    (hP : 102*Fintype.card V < P.card) (hd : D ⊆ T) :
    ∃ f, Tagged D P f ∧ Stable T C D f := by
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,⟨by simp,by simp⟩,?_⟩
    intro x y hx hy hxy hs
    rw [sdiff_empty] at hs
    exact (hxy (h hx hy hs)).elim
  | @insert e D he ih =>
    have hh := (subset_insert e D).trans hd
    obtain ⟨f,hf,hg⟩ := ih hh
    obtain ⟨j,hj,hj',ha⟩ := spare ((card_le_card hh).trans ht) hP e f
    exact ⟨_,hf.put he hj hj',hg.put he j ha⟩

def pushed (h : ℕ) (i : ℕ) := h+3*i
def reserve (h k : ℕ) := Icc 1 h ∪ (Icc 1 k).image (pushed h)
def pool (m h k : ℕ) := Icc 1 m \ reserve h k
def far (h k n : ℕ) := (Icc 1 (110*n)).image (fun i => h + 3*k + 3*i)

lemma Layout.enough (h : Layout M C D K H c) :
    (M \ (H ∪ K)).card ≤ (pool M.card H.card K.card).card := by
  have ha := card_sdiff_add_card_eq_card h.full
  rw [card_union_of_disjoint h.separate] at ha
  have hb : (reserve H.card K.card).card ≤ H.card+K.card := by
    have hi : ((Icc 1 K.card).image (pushed H.card)).card ≤ K.card :=
      card_image_le.trans (by rw [Nat.card_Icc]; omega)
    exact (card_union_le _ _).trans (Nat.add_le_add (by rw [Nat.card_Icc]; omega) hi)
  have ht := card_sdiff_add_card_inter (Icc 1 M.card) (reserve H.card K.card)
  have hle := card_le_card (inter_subset_right (s₁:=Icc 1 M.card) (s₂:=reserve H.card K.card))
  rw [Nat.card_Icc] at ht
  unfold pool
  omega

set_option maxHeartbeats 800000 in
lemma Layout.far_in (h : Layout M C D K H c) :
    far H.card K.card (Fintype.card V) ⊆ pool M.card H.card K.card := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  rw [mem_Icc] at hi
  have := h.dense
  have := h.bound
  have := h.length
  refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  intro h'
  rcases mem_union.mp h' with h'|h'
  · rw [mem_Icc] at h'
    omega
  obtain ⟨a,ha,he⟩ := mem_image.mp h'
  rw [mem_Icc] at ha
  unfold pushed at he
  omega

lemma Layout.far_out (h : Layout M C D K H c) {j : ℕ}
    (hj : j ∈ far H.card K.card (Fintype.card V)) : (j:R) = 0 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  rw [h.length]
  push_cast
  have h3 : (3:R) = 0 := by decide
  have h6 : (6:R) = 0 := by decide
  simp [h3,h6]

lemma far_card (h k n : ℕ) : (far h k n).card = 110*n := by
  rw [far,card_image_of_injective _ (show Injective (fun i => h+3*k+3*i) from
    fun x y hxy => by dsimp only at hxy;omega),Nat.card_Icc]
  omega

lemma Layout.out_sub (h : Layout M C D K H c) : M \ D ⊆ M \ (H ∪ K) :=
  sdiff_subset_sdiff Subset.rfl (union_subset h.shift h.sparse)

set_option maxHeartbeats 800000 in
lemma Layout.outside [Nonempty V] (h : Layout M C D K H c) (hd : Distinguishes (M \ D) C) :
    ∃ f, Tagged (M \ (H ∪ K)) (pool M.card H.card K.card) f ∧
      (∀ x ∉ C, (total (M \ (H ∪ K)) f x : R) = 0) ∧
      Set.InjOn (total (M \ (H ∪ K)) f) (↑C)ᶜ := by
  let P := far H.card K.card (Fintype.card V)
  have hp : 102*Fintype.card V < P.card := by
    rw [show P = far _ _ _ from rfl,far_card]
    have := Fintype.card_pos (α:=V)
    omega
  obtain ⟨f,hf,hs⟩ := exterior hd h.few hp Subset.rfl
  have hf' : Tagged (M \ D) (pool M.card H.card K.card) f :=
    ⟨hf.inj,fun e he => h.far_in (hf.valid e he)⟩
  obtain ⟨g,hg,hgf⟩ := hf'.extend h.out_sub h.enough
  have heq (x : V) (hx : x ∉ C) :
      total (M \ (H ∪ K)) g x = total (M \ D) f x := by
    unfold total
    refine (sum_subset h.out_sub ?_).symm.trans (sum_congr rfl fun e he => ?_)
    · intro e he hen
      have hn : e ∈ D := by_contra fun hh => hen (mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,hh⟩)
      exact if_neg (fun hh => hx (h.within _ hn _ hh))
    rw [hgf he]
  refine ⟨g,hg,?_,?_⟩
  · intro x hx
    rw [heq x hx,total,Nat.cast_sum]
    refine sum_eq_zero fun e he => ?_
    split
    · exact h.far_out (hf.valid _ he)
    exact Nat.cast_zero
  intro x hx y hy hxy
  rw [heq x hx,heq y hy] at hxy
  exact by_contra fun hn => hs hx hy hn (by simp) hxy

lemma no_sum (hd : Inside C H) (f : Sym2 V → ℕ) (hv : v ∉ C) : total H f v = 0 :=
  sum_eq_zero fun e he => if_neg (fun h => hv (hd _ he v h))

/- We can move residue from x to a vertex two steps away.
   The common neighbour retains its sum. -/
def halfSum (V : Type) [Fintype V] : (V → R) →ₗ[R] R :=
  (2:R) • leftSum univ

lemma halfSingle (x : V) : halfSum V (single x) = 2 := by
  simp [halfSum,left_eval,single]

lemma halfColumn (hs : Clean H) : ∀ e ∈ H, halfSum V (column e) = 1 := by
  intro e he
  induction e with
  | _ u v =>
    rw [col_eq (hs he),map_add,halfSingle,halfSingle]
    decide

set_option maxHeartbeats 800000 in
lemma Layout.transfer (h : Layout M C D K H c) (hx : u ∈ C) :
    ∃ z, z ≠ u ∧ spanH H (single u - single z) := by
  have hp := h.pair u hx
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (atV H u).card by omega)
  obtain ⟨he,hu⟩ := mem_filter.mp he
  obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hu
  have hy : y ∈ C := h.within _ (h.shift he) y (by simp)
  have hl := h.pair y hy
  obtain ⟨a,ha,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({s(y,u)} : Finset (Sym2 V)).card < (atV H y).card by rw [card_singleton]; omega)
  obtain ⟨ha,hy'⟩ := mem_filter.mp ha
  obtain ⟨z,rfl⟩ := Sym2.mem_iff_exists.mp hy'
  refine ⟨z,fun hz => hn (by rw [hz];simp),?_⟩
  have hg := h.simple.small h.hsub
  have hd := (span_col he).sub (span_col ha)
  rw [col_eq (hg he),col_eq (hg ha)] at hd
  convert hd using 1
  abel

set_option maxHeartbeats 800000 in
lemma Layout.adjust (h : Layout M C D K H c) (F : V → R) (ha : spanH H A)
    (U : Finset V) (hu : U ⊆ C) :
    ∃ B, spanH H B ∧ halfSum V B = halfSum V A ∧ ∀ x ∈ U, B x + F x ≠ 0 := by
  induction U using Finset.induction_on with
  | empty => exact ⟨A,ha,rfl,by simp⟩
  | @insert x U hx ih =>
    obtain ⟨B,hb,he,hg⟩ := ih ((subset_insert _ _).trans hu)
    obtain ⟨z,hzx,hz⟩ := h.transfer (hu (mem_insert_self _ _))
    obtain ⟨d,h₁,h₂⟩ := avoid_two (B x + F x) (B z + F z)
    refine ⟨_,hb.add (hz.scale d),?_,?_⟩
    · rw [map_add,map_smul,map_sub,halfSingle,halfSingle,sub_self,smul_zero,add_zero,he]
    intro w hw
    by_cases h' : w=x
    · subst w
      simp [single,hzx]
      convert h₁ using 2
      ring
    by_cases h'' : w=z
    · subst w
      simp [single,hzx.symm]
      convert h₂ using 2
      ring
    simpa [single,Ne.symm h',Ne.symm h''] using hg _ ((mem_insert.mp hw).resolve_left h')

lemma total_mod (H : Finset (Sym2 V)) (q : Sym2 V → ℕ) (v : V) :
    (total H q v : R) = value H column q v := by
  simpa [starts,total] using starts_mod H q 0 v

lemma Layout.residues (h : Layout M C D K H c) (W : V → ℕ) :
    ∃ q, Orders H q ∧ ∀ v ∈ C, ((W v + total H q v : ℕ) : R) ≠ 0 := by
  obtain ⟨p,hp⟩ := orders_exist H
  have ht := halfColumn (h.simple.small h.hsub)
  have hmass : halfSum V (value H column p) = mass H.card :=
    (combo_total _ ht (fun e => (p e : R))).trans (order_mass hp)
  obtain ⟨_,⟨a,rfl⟩,he,hg⟩ := h.adjust (fun v => (W v:R))
    (show spanH H (value H column p) from ⟨_,rfl⟩) C Subset.rfl
  rw [combo_total _ ht,hmass] at he
  obtain ⟨q,hq,hq'⟩ := permute_interval _ ht (le_of_eq h.length.symm) a he
  refine ⟨q,hq,fun v hv => ?_⟩
  rw [Nat.cast_add,total_mod,hq',add_comm]
  exact hg v hv

/- Carry the sparse bipartite graph to the subtype, so that
   weighted labelling is required only on its actual vertex set. -/
def onCore (C : Finset V) (K : Finset (Sym2 V)) (hk : Clean K) : SimpleGraph C where
  Adj x y := s(x.val,y.val) ∈ K
  symm := ⟨by intro x y h; rw [Sym2.eq_swap]; exact h⟩
  loopless := ⟨fun _ h => hk h rfl⟩

def up (C : Finset V) : Sym2 C → Sym2 V := Sym2.map Subtype.val

lemma up_inj (C : Finset V) : Injective (up C) := Sym2.map.injective Subtype.val_injective

lemma mem_up (x : C) (e : Sym2 C) : x.val ∈ up C e ↔ x ∈ e := by
  rw [up,Sym2.mem_map]
  exact ⟨by rintro ⟨y,hy,h⟩;exact Subtype.ext h ▸ hy,fun h => ⟨x,h,rfl⟩⟩

set_option maxHeartbeats 800000 in
lemma core_image (hd : Inside C K) (hk : Clean K) [DecidableRel (onCore C K hk).Adj] :
    (onCore C K hk).edgeFinset.image (up C) = K := by
  ext e
  constructor
  · intro he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    rw [mem_edgeFinset] at ha
    induction a with
    | _ x y => exact (SimpleGraph.mem_edgeSet _).mp ha
  intro he
  induction e with
  | _ x y =>
    let a : C := ⟨x,hd _ he x (by simp)⟩
    let b : C := ⟨y,hd _ he y (by simp)⟩
    exact mem_image.mpr ⟨s(a,b),mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet _).mpr he),rfl⟩

lemma core_degree (hd : Inside C K) (hk : Clean K) [DecidableRel (onCore C K hk).Adj] (x : C) :
    (onCore C K hk).degree x = (atV K x.val).card := by
  have he : atV K x.val = ((onCore C K hk).incidenceFinset x).image (up C) := by
    rw [incidenceFinset_eq_filter,atV]
    conv_lhs => rw [← core_image hd hk,filter_image]
    simp only [mem_up]
  rw [he,card_image_of_injective _ (up_inj C),card_incidenceFinset_eq_degree]

set_option maxHeartbeats 800000 in
lemma lift_labels {L : Finset (Sym2 C)} {p : Sym2 C → ℕ}
    (hi : L.image (up C) = K) (hp : Orders L p) :
    ∃ g, Orders K g ∧ ∀ x : C, total K g x.val = total L p x := by
  subst K
  let g := extend (up C) p (fun _ => 0)
  have he (a : Sym2 C) : g (up C a) = p a := (up_inj C).extend_apply _ _ _
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro a ha b hb hh
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    rw [he,he] at hh
    exact congrArg _ (hp.inj hx hy hh)
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    rw [he,card_image_of_injective _ (up_inj C)]
    exact hp.valid x hx
  intro x
  rw [total,total,sum_image (up_inj C).injOn]
  simp only [he,mem_up]

set_option maxHeartbeats 800000 in
lemma Layout.local_order (h : Layout M C D K H c) (W : V → ℕ) :
    ∃ g, Orders K g ∧ Set.InjOn (fun x => W x + total K g x) ↑C := by
  letI : Nonempty C := h.occupied.to_subtype
  have hd := h.within.small h.sparse
  have hk := h.simple.small h.ksub
  let G := onCore C K hk
  letI : DecidableRel G.Adj := Classical.decRel _
  have hp : Proper G (fun x => c x.val) := fun _ _ ha => h.cross ha
  have hm : 15 ≤ G.minDegree := by
    apply G.le_minDegree_of_forall_le_degree
    intro x
    rw [core_degree hd hk x]
    exact h.many _ x.property
  obtain ⟨p,ho,hi⟩ := weighted G _ hp hm (fun x => W x.val)
  obtain ⟨g,hg,he⟩ := lift_labels (core_image hd hk) ho
  refine ⟨g,hg,?_⟩
  intro x hx y hy hxy
  let a : C := ⟨x,hx⟩
  let b : C := ⟨y,hy⟩
  exact congrArg Subtype.val (hi (a₁:=a) (a₂:=b) (by
    dsimp only
    rw [← he,← he]
    exact hxy))

lemma mul_sum (K : Finset (Sym2 V)) (g : Sym2 V → ℕ) (v : V) :
    total K (pushed (6*n) ∘ g) v =
      3*(2*n*(atV K v).card + total K g v) := by
  have h (a : Sym2 V → ℕ) : total K a v = ∑ e ∈ atV K v, a e := by
    rw [atV,sum_filter,total]
  simp only [h,comp_apply,pushed,sum_add_distrib,sum_const,smul_eq_mul,← Finset.mul_sum]
  ring

set_option maxHeartbeats 800000 in
lemma Layout.resolve (h : Layout M C D K H c) (W : V → ℕ)
    (hr : ∀ x ∈ C, (W x : R) ≠ 0)
    (hz : ∀ x ∉ C, (W x : R) = 0)
    (ho : Set.InjOn W (↑C)ᶜ) :
    ∃ g, Orders K g ∧ Injective (fun x => W x + total K (pushed H.card ∘ g) x) := by
  obtain ⟨g,hg,hi⟩ := h.local_order
    (fun x => W x / 3 + 2*Fintype.card V * (atV K x).card)
  have h0 (v : V) (hv : v ∉ C) : total K (pushed H.card ∘ g) v = 0 :=
    no_sum (h.within.small h.sparse) _ hv
  have he (v : V) : ((W v + total K (pushed H.card ∘ g) v : ℕ) : R) = (W v:R) := by
    rw [h.length,mul_sum,Nat.cast_add,Nat.cast_mul]
    simp [show (3:R) = 0 by decide]
  refine ⟨_,hg,?_⟩
  intro x y hxy
  dsimp only at hxy
  have hav : (W x:R) = (W y:R) := (he x).symm.trans
    ((congrArg (fun t : ℕ => (t:R)) hxy).trans (he y))
  by_cases hx : x ∈ C
  · have hy : y ∈ C := by_contra fun hn => hr x hx (hav.trans (hz y hn))
    apply hi hx hy
    rw [h.length,mul_sum,mul_sum] at hxy
    dsimp only
    omega
  have hy : y ∉ C := fun hy => hr y hy (hav.symm.trans (hz x hx))
  rw [h0 x hx,h0 y hy,add_zero,add_zero] at hxy
  exact ho hx hy hxy

def patch (H K : Finset (Sym2 V)) (f q g : Sym2 V → ℕ) (e : Sym2 V) :=
  if e ∈ H then q e else if e ∈ K then pushed H.card (g e) else f e

lemma high_label (he : e ∈ M \ (H ∪ K)) :
    patch H K f q g e = f e := by
  have ht := not_or.mp (mt mem_union.mpr (mem_sdiff.mp he).2)
  simp [patch,ht.1,ht.2]

lemma mid_label (hs : Disjoint H K) (he : e ∈ K) :
    patch H K f q g e = pushed H.card (g e) := by
  simp [patch,he,show e ∉ H from fun hh => disjoint_left.mp hs hh he]

lemma low_label (he : e ∈ H) : patch H K f q g e = q e := by simp [patch,he]

lemma inject_union {s t : Finset ι} [DecidableEq ι] {p : ι → ℕ} {P : Finset ℕ}
    (hs : Set.InjOn p ↑s) (ht : Set.InjOn p ↑t)
    (hl : ∀ a ∈ s, p a ∈ P) (hr : ∀ a ∈ t, p a ∉ P) :
    Set.InjOn p ↑(s ∪ t) := by
  intro a ha b hb he
  rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
  · exact hs ha hb he
  · exact (hr b hb (he ▸ hl a ha)).elim
  · exact (hr a ha (he.symm ▸ hl b hb)).elim
  exact ht ha hb he

set_option maxHeartbeats 800000 in
lemma Layout.reserved (h : Layout M C D K H c) (f : Sym2 V → ℕ)
    (hq : Orders H q) (hg : Orders K g) :
    Tagged (H ∪ K) (reserve H.card K.card) (patch H K f q g) := by
  have hh (a) (ha : a ∈ H) : patch H K f q g a ∈ Icc 1 H.card := by
    rw [low_label ha]
    exact hq.valid _ ha
  constructor
  · refine inject_union ?_ ?_ hh ?_
    · intro a ha b hb he
      rw [low_label ha,low_label hb] at he
      exact hq.inj ha hb he
    · intro a ha b hb he
      rw [mid_label h.separate ha,mid_label h.separate hb] at he
      exact hg.inj ha hb (by unfold pushed at he;omega)
    intro a ha h'
    rw [mid_label h.separate ha,mem_Icc,pushed] at h'
    have := hg.bound ha
    omega
  intro a ha
  rcases mem_union.mp ha with ha|ha
  · exact mem_union_left _ (hh _ ha)
  rw [mid_label h.separate ha]
  exact mem_union_right _ (mem_image.mpr ⟨_,hg.valid _ ha,rfl⟩)

set_option maxHeartbeats 800000 in
lemma Layout.combined (h : Layout M C D K H c)
    (hf : Tagged (M \ (H ∪ K)) (pool M.card H.card K.card) f)
    (hq : Orders H q) (hg : Orders K g) :
    Orders M (patch H K f q g) := by
  have ht := h.reserved f hq hg
  constructor
  · have ha : Set.InjOn (patch H K f q g) ↑((H ∪ K) ∪ (M \ (H ∪ K))) :=
      inject_union ht.inj (hf.inj.congr (fun _ he => (high_label he).symm)) ht.valid
        (fun _ he => by rw [high_label he]; exact (mem_sdiff.mp (hf.valid _ he)).2)
    rwa [union_comm,sdiff_union_of_subset h.full] at ha
  intro a ha
  by_cases he : a ∈ H ∪ K
  · rcases mem_union.mp (ht.valid _ he) with hu|hu
    · exact mem_Icc.mpr ⟨(mem_Icc.mp hu).1,(mem_Icc.mp hu).2.trans (card_le_card h.hsub)⟩
    obtain ⟨i,hi,hp⟩ := mem_image.mp hu
    rw [← hp,pushed,mem_Icc]
    rw [mem_Icc] at hi
    have := h.length
    have := h.dense
    have := h.bound
    omega
  have hu := mem_sdiff.mpr ⟨ha,he⟩
  rw [high_label hu]
  exact (mem_sdiff.mp (hf.valid _ hu)).1

lemma Layout.bill (h : Layout M C D K H c) (f q g : Sym2 V → ℕ) (v : V) :
    total M (patch H K f q g) v =
    total (M \ (H ∪ K)) f v + total H q v + total K (pushed H.card ∘ g) v := by
  unfold total
  rw [← sum_sdiff h.full,sum_union h.separate,add_assoc]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun e he => by rw [high_label he]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun e he => by rw [low_label he]
  exact sum_congr rfl fun e he => by rw [mid_label h.separate he,comp_apply]

lemma Layout.label [Nonempty V] (h : Layout M C D K H c) (hd : Distinguishes (M \ D) C) :
    ∃ p, Orders M p ∧ Injective (total M p) := by
  obtain ⟨f,hf,hz,hi⟩ := h.outside hd
  let Z := M \ (H ∪ K)
  obtain ⟨q,hq,hr⟩ := h.residues (total Z f)
  let W := fun x => total Z f x + total H q x
  have he (x : V) (hx : x ∉ C) : W x = total Z f x := by
    rw [show W x = _ + _ from rfl,no_sum (h.within.small h.shift) q hx,add_zero]
  have hz' (x : V) (hx : x ∉ C) : (W x : R) = 0 := by rw [he _ hx]; exact hz _ hx
  obtain ⟨g,hg,hg'⟩ := h.resolve W hr hz' (hi.congr (fun x hx => (he x hx).symm))
  exact ⟨_,h.combined hf hq hg,fun x y hxy =>
    hg' ((h.bill f q g x).symm.trans (hxy.trans (h.bill f q g y)))⟩

set_option maxHeartbeats 800000 in
theorem finish (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : ∀ u v, G.Adj u v → ¬ (G.degree u = 1 ∧ G.degree v = 1))
    (ho : (univ.filter fun v => G.degree v = 0).card ≤ 1)
    (hm : 4182*Fintype.card V ≤ 2*G.edgeFinset.card) :
    ∃ f : Sym2 V → ℕ, Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
      Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e) := by
  cases isEmpty_or_nonempty V with
  | inl hem =>
    refine ⟨fun _ => 0,?_,fun x => isEmptyElim x⟩
    have he : G.edgeSet = ∅ := Set.eq_empty_of_forall_notMem (fun e => isEmptyElim e)
    have hc : G.edgeFinset = ∅ := by ext; simp [he]
    simp [he,hc]
  | inr hp =>
    obtain ⟨C,D,K,H,c,h⟩ := layout (clean_edges G) (by omega)
    obtain ⟨f,hf,hi⟩ := h.label (distinguishes G hn ho h.within)
    refine ⟨f,?_,?_⟩
    · refine ⟨fun e he => mem_Icc.mp (hf.valid e (mem_edgeFinset.mpr he)),
        fun _ he _ he' ht => hf.inj (mem_edgeFinset.mpr he) (mem_edgeFinset.mpr he') ht,?_⟩
      intro n hh
      have he : n ∈ G.edgeFinset.image f := by rw [orders_image hf];exact mem_Icc.mpr hh
      obtain ⟨e,he,ht⟩ := mem_image.mp he
      exact ⟨e,mem_edgeFinset.mp he,ht⟩
    intro x y he
    exact hi ((sum_edges G f x).symm.trans (he.trans (sum_edges G f y)))

end
end Eccl

theorem Conjectures.AntimagicGraphs.EcclesLargeAverageDegree : (by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ u v : V, G.Adj u v → ¬ (G.degree u = 1 ∧ G.degree v = 1)) →
    (Finset.univ.filter (fun v : V => G.degree v = 0)).card ≤ 1 →
    4182 * Fintype.card V ≤ 2 * G.edgeFinset.card →
    IsAntimagic G) := by
  intro IsAntimagic V _ _ G _ hn ho hm
  exact Eccl.finish G hn ho hm
