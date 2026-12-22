import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part26Spectrum
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part27Rank
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part28Sparse
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part30Gram
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part02Monic
-- SPDX-License-Identifier: Apache-2.0

-- Arena
namespace ShiftFactor
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] {T : Palette K}

namespace Palette

def below (T : Palette K) (i : T.Color) := T.I.filter (· < i)
def above (T : Palette K) (i : T.Color) := T.I.filter (i < ·)
abbrev Node (T : Palette K) := Point K × Finset T.P

end Palette

structure Arena (T : Palette K) where
  k : ℕ
  d : ℕ
  y : ℕ
  h : ℕ
  l : ℕ
  half : h+h<y
  large : l ≤ h
  low : 4*h ≤ T.low

namespace Arena
variable (a : Arena T)

def s := a.d+a.y
def J : ℝ := T.mult a.k
def N : ℝ := (Fintype.card K:ℝ)^a.y
def gap : ℝ := (Fintype.card K:ℝ)^a.h
def saving : ℝ := (Fintype.card K:ℝ)^a.l

lemma J_pos : 0<a.J := T.mult_pos _
lemma N_pos : 0<a.N := by unfold N;positivity
lemma gap_pos : 0<a.gap := by unfold gap;positivity
lemma saving_pos : 0<a.saving := by unfold saving;positivity
lemma hsmall : a.h ≤ T.low := by have := a.low;omega

def middle (D : Finset T.P) := T.full a.k D ∧ T.deg D=a.d
def outer (G : Finset T.P) := T.full (a.k+1) G ∧ T.deg G=a.s
def picked (A : Finset T.P) := T.single A ∧ T.deg A=a.y
def mids := (T.tower a.k).filter fun D => T.deg D=a.d
def lists := (T.tower (a.k+1)).filter fun G => T.deg G=a.s
def choices := (T.options T.I).filter fun A => T.deg A=a.y

@[simp] lemma mem_mids {D : Finset T.P} : D ∈ a.mids ↔ a.middle D := by
  simp [mids,middle]

@[simp] lemma mem_lists {G : Finset T.P} : G ∈ a.lists ↔ a.outer G := by
  simp [lists,outer]

@[simp] lemma mem_choices {A : Finset T.P} : A ∈ a.choices ↔ a.picked A := by
  simp [choices,picked,Palette.single]

variable [DecidableEq K]

def peak : ℝ := (majors K a.y a.l).card

def routes (G : Finset T.P) := (T.cuts G).filter a.middle

def conflict (f : Frame K) (x : T.Node) (i : T.Color) (M : Finset T.P) :=
  ∃ D ∈ T.cuts x.2, ∃ B ∈ T.options (T.below i),
  ∃ D' ∈ T.cuts x.2, ∃ B' ∈ T.options (T.below i),
    let v := T.value D * T.value B - T.value D' * T.value B'
    v ≠ 0 ∧ ¬f.repels x.1 (v*T.value M) (T.lo i)

def tight (f : Frame K) (x : T.Node) :=
  ∀ D ∈ T.cuts x.2, f.openAt x.1 (T.value D) a.y a.h

def tame (f : Frame K) (x : T.Node) :=
  ∀ i ∈ T.I, (∑ M ∈ T.options (T.above i) with conflict f x i M, T.fuel M) ≤ 1/a.gap

def good (f : Frame K) (x : T.Node) := a.tight f x ∧ a.tame f x

def legal (f : Frame K) (x : T.Node) :=
  x.1 ∈ f.deck a.s ∧ a.outer x.2 ∧ indiv x.1 ∧ a.good f x

def nodes (f : Frame K) :=
  ((f.deck a.s) ×ˢ a.lists).filter fun x => indiv x.1 ∧ a.good f x

@[simp] lemma mem_nodes (f : Frame K) {x : T.Node} : x ∈ a.nodes f ↔ a.legal f x := by
  simp only [nodes,mem_filter,mem_product,mem_lists,legal,and_assoc]

variable {a} {G D A : Finset T.P}

@[simp] lemma mem_routes : D ∈ a.routes G ↔ D ∈ T.cuts G ∧ a.middle D := mem_filter

lemma route_picked (hg : a.outer G) (hd : D ∈ a.routes G) : a.picked (G \ D) := by
  obtain ⟨hc,hm⟩ := mem_routes.mp hd
  have he := Palette.cut_deg (Palette.mem_cuts.mp hc).1
  rw [hg.2,hm.2,s] at he
  exact ⟨(Palette.mem_cuts.mp hc).2,Nat.add_left_cancel he⟩

lemma route_insert (hd : a.middle D) (ha : a.picked A) (he : Disjoint A D) :
    a.outer (D ∪ A) ∧ D ∈ a.routes (D ∪ A) := by
  refine ⟨⟨hd.1.join ha.1 he.symm,?_⟩,mem_routes.mpr ⟨Palette.cut_insert ha.1 he,hd⟩⟩
  rw [Palette.deg_join he.symm,hd.2,ha.2,s]

lemma route_sub (hd : D ∈ a.routes G) : D ⊆ G := (Palette.mem_cuts.mp (mem_routes.mp hd).1).1

lemma route_count (hg : a.outer G) : ((a.routes G).card:ℝ) ≤ a.J := by
  unfold J
  exact_mod_cast (card_filter_le _ _).trans_eq (Palette.cuts_card hg.1)

end Arena

end
end ShiftFactor

-- ColorSplit
namespace ShiftFactor.Palette
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] {T : Palette K}
  {A B D E G : Finset T.P} {L M : Finset T.Color} {p q : T.P} {i j : T.Color} {k l : ℕ}


def headSet (T : Palette K) (p : T.P) (A : Finset T.P) :=
  T.keep (T.above (T.color p)) A

def tailSet (T : Palette K) (p : T.P) (A : Finset T.P) :=
  T.keep (T.below (T.color p)) A

lemma above_sub (T : Palette K) (i : T.Color) : T.above i ⊆ T.I := filter_subset _ _
lemma below_sub (T : Palette K) (i : T.Color) : T.below i ⊆ T.I := filter_subset _ _

lemma head_options (ha : T.single A) (p : T.P) :
    T.headSet p A ∈ T.options (T.above (T.color p)) :=
  mem_options.mpr (ha.keep (T.above_sub _))

lemma tail_options (ha : T.single A) (p : T.P) :
    T.tailSet p A ∈ T.options (T.below (T.color p)) :=
  mem_options.mpr (ha.keep (T.below_sub _))

lemma tail_head (T : Palette K) (p : T.P) (A : Finset T.P) :
    Disjoint (T.tailSet p A) (T.headSet p A) := by
  refine disjoint_left.mpr fun _ h1 h2 => ?_
  exact (mem_filter.mp (mem_keep.mp h1).2).2.not_ge
    (mem_filter.mp (mem_keep.mp h2).2).2.le

variable [DecidableEq K]

lemma away_p (T : Palette K) (p : T.P) (A : Finset T.P) :
    p ∉ T.tailSet p A ∪ T.headSet p A := by
  intro h
  rcases mem_union.mp h with h|h <;> exact lt_irrefl _ (mem_filter.mp (mem_keep.mp h).2).2

lemma divide (ha : T.single A) (hp : p ∈ A) :
    A=insert p (T.tailSet p A ∪ T.headSet p A) := by
  ext q
  rw [mem_insert,mem_union,tailSet,headSet,mem_keep,mem_keep]
  constructor
  · intro hq
    rcases lt_trichotomy (T.color q) (T.color p) with h|h|h
    · exact .inr (.inl ⟨hq,mem_filter.mpr ⟨T.eligible _,h⟩⟩)
    · exact .inl (ha.unique hq hp h)
    exact .inr (.inr ⟨hq,mem_filter.mpr ⟨T.eligible _,h⟩⟩)
  rintro (rfl|⟨h,_⟩|⟨h,_⟩) <;> assumption

lemma factor (ha : T.single A) (hp : p ∈ A) :
    T.value A=T.val p*(T.value (T.tailSet p A)*T.value (T.headSet p A)) := by
  conv => lhs; rw [divide ha hp]
  rw [value,prod_insert (T.away_p p A),prod_union (T.tail_head p A)]
  rfl

omit [DecidableEq K] in
lemma greatest_touch (h : ¬Disjoint E A) :
    ∃ p ∈ E, p ∈ A ∧ Disjoint (T.headSet p A) E := by
  obtain ⟨p,hp,hm⟩ := exists_max_image (E ∩ A) T.color (by
    obtain ⟨p,hp,hq⟩ := not_disjoint_iff.mp h
    exact ⟨p,mem_inter.mpr ⟨hp,hq⟩⟩)
  obtain ⟨he,ha⟩ := mem_inter.mp hp
  refine ⟨p,he,ha,disjoint_left.mpr fun q hq hE => ?_⟩
  obtain ⟨h1,h2⟩ := mem_keep.mp hq
  exact (mem_filter.mp h2).2.not_ge (hm q (mem_inter.mpr ⟨hE,h1⟩))

end
end ShiftFactor.Palette

-- Detached
namespace ShiftFactor.Palette
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] {T : Palette K}
  {A B D E G : Finset T.P} {L M : Finset T.Color} {p q : T.P} {i j : T.Color} {k l : ℕ}

lemma fuel_le_one (T : Palette K) (A : Finset T.P) : T.fuel A ≤ 1 := by
  unfold fuel normP
  exact one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α:=K))) |>.trans_eq (div_one _)

variable [DecidableEq K]

def released (T : Palette K) (E : Finset T.P) (p : T.P) := if p ∉ E then T.rate p else 1

lemma release_eq (T : Palette K) (E A : Finset T.P) :
    T.fuel (A \ E) = ∏ p ∈ A, T.released E p := by
  have he : A \ E=A.filter (· ∉ E) := by ext p;simp
  rw [he,T.fuel_eq,prod_filter]
  rfl

lemma release_cap (hi : i ∈ T.I) (E : Finset T.P) :
    (∑ p ∈ T.bandSet i, T.released E p) ≤ (T.bound:ℝ)+E.card := by
  calc
    _ ≤ ∑ p ∈ T.bandSet i, (T.rate p + if p ∈ E then 1 else 0) := by
      refine sum_le_sum fun p _ => ?_
      by_cases hp : p ∈ E
      · simp [released,hp,(T.rate_pos p).le]
      simp [released,hp]
    _ ≤ _ := by
      rw [sum_add_distrib,rate_sum hi,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact add_le_add (T.cap i) (Nat.cast_le.mpr (card_le_card fun _ h => (mem_filter.mp h).2))

lemma released_sum (hl : L ⊆ T.I) (he : E.card ≤ k) :
    ∑ A ∈ T.options L, T.fuel (A \ E) ≤ ((T.bound:ℝ)+k)^T.u := by
  simp only [release_eq,sum_options]
  have h1 : (1:ℝ) ≤ T.bound := by exact_mod_cast T.one
  refine le_trans ?_ (pow_le_pow_right₀ (le_add_of_le_of_nonneg h1 (Nat.cast_nonneg k)) (card_le_card hl))
  rw [←prod_const]
  refine prod_le_prod₀ (fun i _ => sum_nonneg fun p _ => ?_)
    (fun i hi => (release_cap (hl hi) E).trans (by gcongr))
  unfold released
  split
  · exact (T.rate_pos _).le
  exact zero_le_one

lemma seen_le (A E : Finset T.P) (b x : T.Labels) :
    Box.seen A E b x ≤ T.fuel (A \ E) := by
  rw [Box.seen]
  exact (mul_le_of_le_one_right (Box.prob_pos _ _).le (Box.flag_le_one ..)).trans (T.prob_le _)

lemma release_split (ha : T.single A) (hp : p ∈ A) (he : p ∈ E)
    (hd : Disjoint (T.headSet p A) E) :
    T.fuel (A \ E)=T.fuel (T.headSet p A)*T.fuel (T.tailSet p A \ E) := by
  have h : A \ E=T.headSet p A ∪ (T.tailSet p A \ E) := by
    conv => lhs;rw [divide ha hp]
    ext q
    simp only [mem_sdiff,mem_insert,mem_union]
    have h1 : q=p → q ∈ E := fun hh => hh.symm ▸ he
    have h2 : q ∈ T.headSet p A → q ∉ E := fun hq => disjoint_left.mp hd hq
    tauto
  rw [h,fuel_join ((T.tail_head p A).symm.mono_right sdiff_subset)]

end
end ShiftFactor.Palette

-- Neighbor
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

def linked (a : Arena T) (D : Finset T.P) (x y : T.Node) :=
  D ∈ a.routes x.2 ∧ D ∈ a.routes y.2 ∧ T.value D ∣ area x.1 y.1

def adjacent (a : Arena T) (x y : T.Node) := a.linked (x.2 ∩ y.2) x y

def hit (x y : T.Node) := area x.1 y.1=T.value x.2-T.value y.2

def phaseAt (D : Finset T.P) (x y : T.Node) :=
  area x.1 y.1/T.value D-(T.value (x.2 \ D)-T.value (y.2 \ D))

def kernel (a : Arena T) (D : Finset T.P) (x y : T.Node) :=
  minorWave K a.y a.l (phaseAt D x y)

def entry (a : Arena T) (x y : T.Node) : ℝ :=
  if a.adjacent x y then a.kernel (x.2 ∩ y.2) x y else 0

def board (a : Arena T) (f : Frame K) : Board T.Node T.Line :=
  ⟨a.nodes f,Prod.snd,fun x => T.label x.1,a.entry⟩

lemma linked.symm (h : a.linked D x y) : a.linked D y x :=
  ⟨h.2.1,h.1,by rw [area_flip];exact dvd_neg.mpr h.2.2⟩

lemma adjacent.symm (h : a.adjacent x y) : a.adjacent y x := by
  rw [adjacent,inter_comm]
  exact linked.symm h

lemma linked.neg (h : a.linked D x y) : phaseAt D y x= -phaseAt D x y := by
  have he : area y.1 x.1/T.value D= -(area x.1 y.1/T.value D) := by
    apply mul_left_cancel₀ (T.nz D)
    rw [EuclideanDomain.mul_div_cancel' (T.nz _) h.symm.2.2,mul_neg,
      EuclideanDomain.mul_div_cancel' (T.nz _) h.2.2,area_flip]
  rw [phaseAt,phaseAt,he];ring

lemma linked.zero (h : a.linked D x y) : phaseAt D x y = 0 ↔ hit x y := by
  rw [phaseAt,sub_eq_zero,←mul_right_inj' (T.nz D),
    EuclideanDomain.mul_div_cancel' (T.nz _) h.2.2,mul_sub,
    Palette.cut_value (route_sub h.1),Palette.cut_value (route_sub h.2.1)]
  rfl

lemma linked.kernel_symm (h : a.linked D x y) : a.kernel D x y=a.kernel D y x := by
  rw [kernel,kernel,h.neg,minorWave,major,minor,minor,project_neg]
  simp only [neg_eq_zero]

lemma entry_symm (a : Arena T) (x y : T.Node) : a.entry x y=a.entry y x := by
  by_cases h : a.adjacent x y
  · rw [entry,entry,ite_eq_left h,ite_eq_left h.symm,inter_comm y.2]
    exact linked.kernel_symm h
  rw [entry,entry,ite_eq_right h,ite_eq_right (fun k => h k.symm)]

lemma board_symm (a : Arena T) (f : Frame K) : (a.board f).symm :=
  fun _ _ _ _ => a.entry_symm _ _

lemma entry_adj (h : a.entry x y ≠ 0) : a.adjacent x y := by
  by_contra hn
  exact h (ite_eq_right hn)

lemma diff_id (G D : Finset T.P) : G \ (G ∩ D)=G \ D := by
  ext p
  simp only [mem_sdiff,mem_inter];tauto

lemma adjacent.left (h : a.adjacent x y) (hx : a.outer x.2) : a.picked (x.2 \ y.2) := by
  have he := route_picked hx h.1
  rwa [diff_id] at he

lemma board_neighbors (a : Arena T) (f : Frame K) : (a.board f).neighbors T.u := by
  intro x hx y _ he
  have ha := (entry_adj he).left ((a.mem_nodes _).mp hx).2.1
  exact (ha.1.size.trans (Nat.mul_one _)).le

lemma linked.line (h : a.linked D x y) (hx : indiv x.1) (hy : indiv y.1) :
    Box.Agree D (T.label x.1) (T.label y.1) := (Palette.agree_iff hx hy).mpr h.2.2

lemma linked.bound (h : a.linked D x y) :
    |a.kernel D x y| ≤ (if hit x y then 1 else 0)+a.peak/a.N := by
  rw [kernel,minorWave,minor,major]
  refine (abs_sub _ _).trans (add_le_add ?_ (project_le _ _))
  rw [show (if phaseAt D x y=0 then (1:ℝ) else 0) = if hit x y then 1 else 0 by
    simp only [h.zero]]
  split <;> norm_num

lemma peak_nonneg (a : Arena T) : 0 ≤ a.peak := Nat.cast_nonneg _

end
end ShiftFactor.Arena

-- BundleSum
namespace ShiftFactor
open Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {I J : Type} {S : Finset I} {T : Finset J} {w : I → ℝ} {b : J → ℝ} {R : ℝ}

lemma cover_bound (r : J → I → Prop)
    (hw : ∀ x ∈ S, 0 ≤ w x)
    (hc : ∀ x ∈ S, w x ≠ 0 → ∃ i ∈ T, r i x)
    (hb : ∀ i ∈ T, ∀ U ⊆ S, (∀ x ∈ U, r i x ∧ w x ≠ 0) → (∑ x ∈ U, w x) ≤ b i) :
    ∑ x ∈ S, w x ≤ ∑ i ∈ T, b i := by
  let W (i : J) (x : I) := if r i x ∧ w x ≠ 0 then w x else 0
  have h (x : I) (hx : x ∈ S) : w x ≤ ∑ i ∈ T, W i x := by
    by_cases he : w x=0
    · simp [W,he]
    obtain ⟨i,hi,hr⟩ := hc x hx he
    refine le_trans ?_ (single_le_sum (f:=fun j => W j x) (fun _ _ =>
      ite_nonneg (hw x hx) le_rfl) hi)
    exact (ite_eq_left ⟨hr,he⟩).ge
  refine (sum_le_sum h).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  unfold W
  rw [←sum_filter]
  exact hb i hi _ (filter_subset _ _) fun _ hx => (mem_filter.mp hx).2

lemma group_bound (k : I → J) (hk : ∀ x ∈ S, k x ∈ T)
    (hb : ∀ i ∈ T, ∀ U ⊆ S, (∀ x ∈ U, k x=i) → (∑ x ∈ U, w x) ≤ b i) :
    ∑ x ∈ S, w x ≤ ∑ i ∈ T, b i := by
  rw [←sum_fiberwise_of_maps_to hk]
  exact sum_le_sum fun i hi => hb i hi _ (filter_subset _ _) fun _ hx => (mem_filter.mp hx).2

lemma group_const (k : I → J) (hk : ∀ x ∈ S, k x ∈ T)
    (hb : ∀ i ∈ T, ∀ U ⊆ S, (∀ x ∈ U, k x=i) → (∑ x ∈ U, w x) ≤ R) :
    ∑ x ∈ S, w x ≤ T.card*R := by
  rw [←nsmul_eq_mul,←sum_const]
  exact group_bound k hk hb

lemma sum_card_bound (hw : ∀ x ∈ S, w x ≤ R) (hr : 0≤R) {C : ℝ} (hs : (S.card:ℝ) ≤ C) :
    ∑ x ∈ S, w x ≤ C*R := by
  refine (sum_le_sum hw).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hs hr

lemma sum_subsingleton_bound (hw : ∀ x ∈ S, w x ≤ R) (hr : 0≤R)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x=y) : ∑ x ∈ S, w x ≤ R := by
  refine (sum_card_bound hw hr (C:=1) ?_).trans_eq (one_mul _)
  exact_mod_cast card_le_one.mpr (fun _ hx _ hy => hs _ hx _ hy)

lemma sum_positive_support (S : Finset I) (w : I → ℝ) :
    ∑ x ∈ S, w x = ∑ x ∈ S with w x ≠ 0, w x :=
  (sum_subset (filter_subset _ _) fun _ hx hn => not_ne_iff.mp fun he => hn
    (mem_filter.mpr ⟨hx,he⟩)).symm

end
end ShiftFactor

-- Sector
namespace ShiftFactor.Arena
open Polynomial Finset Box FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

variable {S : Finset T.Node}

lemma legal.deck (hx : a.legal f x) : x.1 ∈ f.deck a.s := hx.1
lemma legal.prim (hx : a.legal f x) : indiv x.1 := hx.2.2.1
lemma legal.out (hx : a.legal f x) : a.outer x.2 := hx.2.1
lemma legal.balanced (hx : a.legal f x) (hd : D ∈ a.routes x.2) :
    f.openAt x.1 (T.value D) a.y a.h := hx.2.2.2.1 _ (mem_routes.mp hd).1

lemma route_rebuild (hd : D ∈ a.routes G) : D ∪ (G \ D)=G :=
  union_sdiff_of_subset (route_sub hd)

lemma route_equal (hd : D ∈ a.routes G) (he : D ∈ a.routes A) (h : G \ D=A \ D) :
    G=A := (route_rebuild hd).symm.trans ((congrArg (D ∪ ·) h).trans (route_rebuild he))

lemma route_degree (hd : D ∈ a.routes G) : (T.value D).natDegree+a.y=a.s := by
  change T.deg D+a.y=a.d+a.y
  rw [(mem_routes.mp hd).2.2]

lemma linked.code (h : a.linked D x y) (hx : a.legal f x) (hy : a.legal f y) :
    area x.1 y.1/T.value D ∈ ball K a.y := by
  refine unmul_ball (T.nz D) (i:=a.s) ?_ (route_degree h.1).ge
  rw [EuclideanDomain.mul_div_cancel' (T.nz _) h.2.2]
  exact f.deck_area hx.deck hy.deck

lemma linked.shiftUnique (hx : a.legal f x) (hy : a.legal f y) (hz : a.legal f z)
    (h : a.linked D x y) (h' : a.linked D x z) (he : y.2 \ D=z.2 \ D)
    (ht : area x.1 y.1=area x.1 z.1) : y=z :=
  Prod.ext (f.area_unique hx.deck hx.prim hy.deck hz.deck ht) (route_equal h.2.1 h'.2.1 he)

lemma linked.hitUnique (hx : a.legal f x) (hy : a.legal f y) (hz : a.legal f z)
    (h : a.linked D x y) (h' : a.linked D x z) (he : y.2 \ D=z.2 \ D)
    (h1 : hit x y) (h2 : hit x z) : y=z :=
  shiftUnique hx hy hz h h' he (by rw [h1,h2,route_equal h.2.1 h'.2.1 he])

def cluster (a : Arena T) (f : Frame K) (x : T.Node) (D A : Finset T.P) (S : Finset T.Node) :=
  ∀ y ∈ S, a.legal f y ∧ a.linked D x y ∧ y.2 \ D=A

lemma cluster.inj (h : a.cluster f x D A S) : Set.InjOn Prod.fst (S : Set T.Node) := by
  intro y hy z hz he
  obtain ⟨_,h1,h2⟩ := h y hy
  obtain ⟨_,h3,h4⟩ := h z hz
  exact Prod.ext he (route_equal h1.2.1 h3.2.1 (h2.trans h4.symm))

lemma cluster.card (hx : a.legal f x) (h : a.cluster f x D A S) :
    (S.card:ℝ) ≤ a.N := by
  have hc : S.card ≤ (ball K a.y).card := by
    apply card_le_card_of_injOn (fun y => area x.1 y.1/T.value D)
    · exact fun y hy => (h y hy).2.1.code hx (h y hy).1
    intro y hy z hz he
    obtain ⟨h1,h2,h3⟩ := h y hy
    obtain ⟨h4,h5,h6⟩ := h z hz
    refine linked.shiftUnique hx h1 h4 h2 h5 (h3.trans h6.symm) ?_
    have hh := congrArg (T.value D*·) he
    dsimp only at hh
    rwa [EuclideanDomain.mul_div_cancel' (T.nz _) h2.2.2,
      EuclideanDomain.mul_div_cancel' (T.nz _) h5.2.2] at hh
  rw [ball_card] at hc
  unfold N
  exact_mod_cast hc

lemma cluster.hits (hx : a.legal f x) (h : a.cluster f x D A S) :
    (∑ y ∈ S, if hit x y then (1:ℝ) else 0) ≤ 1 := by
  rw [←sum_filter]
  refine sum_subsingleton_bound (fun _ _ => le_rfl) zero_le_one ?_
  intro y hy z hz
  obtain ⟨hy,h1⟩ := mem_filter.mp hy
  obtain ⟨hz,h2⟩ := mem_filter.mp hz
  obtain ⟨ha,hb,hc⟩ := h y hy
  obtain ⟨hd,he,hf⟩ := h z hz
  exact linked.hitUnique hx ha hd hb he (hc.trans hf.symm) h1 h2

lemma cluster.absolute (hx : a.legal f x) (h : a.cluster f x D A S) :
    ∑ y ∈ S, |a.kernel D x y| ≤ 1+a.peak := by
  refine (sum_le_sum fun y hy => (h y hy).2.1.bound).trans ?_
  rw [sum_add_distrib]
  refine add_le_add (h.hits hx) ?_
  have hn := div_nonneg a.peak_nonneg a.N_pos.le
  exact (sum_card_bound (fun _ _ => le_refl _) hn (h.card hx)).trans_eq
    (mul_div_cancel₀ _ a.N_pos.ne')

end
end ShiftFactor.Arena
