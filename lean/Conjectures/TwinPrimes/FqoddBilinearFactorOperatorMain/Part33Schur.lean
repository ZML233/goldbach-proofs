import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part31Arena
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part32Track
-- SPDX-License-Identifier: Apache-2.0

-- Schur
namespace ShiftFactor
open Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {I J : Type} {S : Finset I} {T : Finset J} {M : I → I → ℝ}
  {p : I → ℝ} {B C : ℝ}

def paid (S : Finset I) (p v : I → ℝ) := ∑ i ∈ S, p i*(v i)^2

def paired (S : Finset I) (M : I → I → ℝ) (p v w : I → ℝ) :=
  ∑ i ∈ S, ∑ j ∈ S, M i j*((p i*v i)*(p j*w j))

def Bilin (S : Finset I) (M : I → I → ℝ) (p : I → ℝ) (B : ℝ) :=
  ∀ v w, 2*|paired S M p v w| ≤ B*(paid S p v + paid S p w)

lemma schur_point {p q : ℝ} (v w x : ℝ) (hp : 0≤p) (hq : 0≤q) :
    2*|x*((p*v)*(q*w))| ≤ p*v^2*(|x| *q) + q*w^2*(|x| *p) := by
  have h : 2*(|v| *|w|) ≤ v^2+w^2 := by nlinarith [sq_nonneg (|v|-|w|),sq_abs v,sq_abs w]
  have hh := mul_le_mul_of_nonneg_left h (mul_nonneg (abs_nonneg x) (mul_nonneg hp hq))
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg hq]
  linarith only [hh]

lemma schur_bound (hp : ∀ i ∈ S, 0≤p i) (hs : ∀ i ∈ S, ∀ j ∈ S, M i j=M j i)
    (hr : ∀ i ∈ S, (∑ j ∈ S, |M i j| * p j) ≤ B) : Bilin S M p B := by
  intro v w
  have ht (z : I → ℝ) :
      (∑ i ∈ S, ∑ j ∈ S, p i*(z i)^2*(|M i j| * p j)) ≤ B*paid S p z := by
    rw [paid,mul_comm,sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (hr i hi) (mul_nonneg (hp i hi) (sq_nonneg _))
  have he (i : I) (hi : i ∈ S) :
      2*|∑ j ∈ S, M i j*((p i*v i)*(p j*w j))| ≤ ∑ j ∈ S,
      (p i*(v i)^2*(|M i j| * p j)+p j*(w j)^2*(|M j i| * p i)) := by
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ)≤2)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [hs j hj i hi]
    exact schur_point _ _ _ (hp i hi) (hp j hj)
  unfold paired
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ)≤2)).trans ?_
  rw [mul_sum,mul_add B]
  refine (sum_le_sum he).trans ?_
  simp only [sum_add_distrib]
  refine add_le_add (ht v) ?_
  rw [sum_comm]
  exact ht w

lemma Bilin.diff {N L : I → I → ℝ} (hm : Bilin S M p B) (hn : Bilin S N p C)
    (he : ∀ i ∈ S, ∀ j ∈ S, L i j=M i j-N i j) : Bilin S L p (B+C) := by
  intro v w
  have h : paired S L p v w=paired S M p v w-paired S N p v w := by
    simp only [paired,←sum_sub_distrib]
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [he i hi j hj,sub_mul]
  rw [h,add_mul]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num : (0:ℝ)≤2)).trans ?_
  rw [mul_add]
  exact add_le_add (hm v w) (hn v w)

end
end ShiftFactor

-- Classes
namespace ShiftFactor
open Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {I J : Type} {S : Finset I} {M L : I → I → ℝ} {p : I → ℝ} {B : ℝ}

lemma Bilin.group (k : I → J) (he : ∀ i ∈ S, ∀ j ∈ S, k i=k j → L i j=M i j)
    (hz : ∀ i ∈ S, ∀ j ∈ S, k i ≠ k j → L i j=0)
    (hb : ∀ U ⊆ S, (∀ i ∈ U, ∀ j ∈ U, k i=k j) → Bilin U M p B) : Bilin S L p B := by
  intro v w
  let T := S.image k
  let A (y : J) := S.filter (fun i => k i=y)
  have ht (i) (hi : i ∈ S) : k i ∈ T := mem_image_of_mem _ hi
  have hw (z : I → ℝ) : paid S p z=∑ y ∈ T, paid (A y) p z :=
    (sum_fiberwise_of_maps_to ht _).symm
  have hp : paired S L p v w=∑ y ∈ T, paired (A y) M p v w := by
    unfold paired
    rw [←sum_fiberwise_of_maps_to ht]
    refine sum_congr rfl fun y _ => sum_congr rfl fun i hi => ?_
    obtain ⟨hi,hy⟩ := mem_filter.mp hi
    refine Eq.trans (sum_subset (filter_subset (fun j => k j=y) S) ?_).symm ?_
    · intro j hj hn
      rw [hz i hi j hj (fun h => hn (mem_filter.mpr ⟨hj,h.symm.trans hy⟩)),zero_mul]
    exact sum_congr rfl fun j hj => by
      obtain ⟨hj,hy'⟩ := mem_filter.mp hj
      rw [he i hi j hj (hy.trans hy'.symm)]
  rw [hp,hw v,hw w]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ)≤2)).trans ?_
  rw [mul_sum,←sum_add_distrib,mul_sum]
  exact sum_le_sum fun y _ => hb (A y) (filter_subset _ _)
    (fun _ hi _ hj => (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) v w

lemma Bilin.empty (M : I → I → ℝ) (p : I → ℝ) (B : ℝ) : Bilin ∅ M p B := by
  intro v w
  simp [paired,paid]

lemma Bilin.cut {N : I → I → ℝ} (hm : Bilin S M p B)
    {C : ℝ} (hp : ∀ i ∈ S, 0≤p i) (hs : ∀ i ∈ S, ∀ j ∈ S, N i j=N j i)
    (hr : ∀ i ∈ S, (∑ j ∈ S, |N i j| * p j) ≤ C)
    (he : ∀ i ∈ S, ∀ j ∈ S, L i j=M i j-N i j) : Bilin S L p (B+C) :=
  hm.diff (schur_bound hp hs hr) he

end
end ShiftFactor

-- RowBlock
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

variable {S : Finset T.Node}

def rows (a : Arena T) (f : Frame K) (D : Finset T.P) :=
  (a.nodes f).filter (fun x => D ∈ a.routes x.2)

def key (D : Finset T.P) (x : T.Node) : T.Labels :=
  fun p => if p ∈ D then T.label x.1 p else none

def massAt (D : Finset T.P) (x : T.Node) := prob T.Line (x.2 \ D)

def excess (a : Arena T) (D : Finset T.P) (x y : T.Node) :=
  if x.2 ∩ y.2=D then (0:ℝ) else a.kernel D x y

def focused (a : Arena T) (D : Finset T.P) (x y : T.Node) :=
  if x.2 ∩ y.2=D then a.entry x y else 0

def overhead (a : Arena T) := (T.u*T.cost)*(1+a.peak)

lemma mem_rows : x ∈ a.rows f D ↔ a.legal f x ∧ D ∈ a.routes x.2 := by
  simp only [rows,mem_filter,mem_nodes]

lemma key_iff : key D x=key D y ↔ Box.Agree D (T.label x.1) (T.label y.1) := by
  refine ⟨?_,?_⟩
  · intro h p hp
    have he := congrFun h p
    simp only [key,ite_eq_left hp] at he
    exact he
  intro h
  funext p
  by_cases hp : p ∈ D
  · simp [key,h _ hp]
  simp [key,hp]

lemma linked_iff (hx : x ∈ a.rows f D) (hy : y ∈ a.rows f D) :
    a.linked D x y ↔ key D x=key D y := by
  obtain ⟨hx,hd⟩ := mem_rows.mp hx
  obtain ⟨hy,he⟩ := mem_rows.mp hy
  rw [key_iff,Palette.agree_iff hx.prim hy.prim]
  exact ⟨fun h => h.2.2,fun h => ⟨hd,he,h⟩⟩

lemma massAt_pos (D : Finset T.P) (x : T.Node) : 0 < massAt D x := prob_pos T.Line _

lemma massAt_le (hx : x ∈ a.rows f D) : massAt D x≤1/(Fintype.card K:ℝ)^a.y := by
  obtain ⟨hx,hd⟩ := mem_rows.mp hx
  refine (T.prob_le _).trans_eq ?_
  rw [Palette.fuel,normP,←(route_picked hx.out hd).2]
  rfl

lemma row_monic (hx : x ∈ a.rows f D) : T.value (x.2 \ D) ∈ monics K a.y := by
  obtain ⟨hx,hd⟩ := mem_rows.mp hx
  exact mem_monics.mpr ⟨T.monic _,(route_picked hx.out hd).2⟩

lemma row_inj (hs : S ⊆ a.rows f D) :
    Set.InjOn (fun x : T.Node => (x.1,T.value (x.2 \ D))) S := by
  intro x hx y hy he
  obtain ⟨h1,h2⟩ := Prod.mk.inj he
  exact Prod.ext h1 (route_equal (mem_rows.mp (hs hx)).2 (mem_rows.mp (hs hy)).2 (T.value_inj h2))

lemma full_block (hs : S ⊆ a.rows f D)
    (hl : ∀ x ∈ S, ∀ y ∈ S, a.linked D x y) :
    Bilin S (a.kernel D) (massAt D) (1/a.saving) := by
  rcases eq_empty_or_nonempty S with he|⟨z,hz⟩
  · rw [he];exact Bilin.empty _ _ _
  obtain ⟨hu,hd⟩ := mem_rows.mp (hs hz)
  intro v w
  exact Frame.sheet_weight hu.deck hu.prim (hu.balanced hd) a.half a.large (T.nz D)
    (route_degree hd) (S:=S) (v:=Prod.fst) (b:=fun x => T.value (x.2 \ D))
    (fun _ h => (mem_rows.mp (hs h)).1.deck) (fun _ h => row_monic (hs h))
    (fun y hy => (hl z hz y hy).2.2) (row_inj hs)
    (fun x _ => (massAt_pos D x).le) (fun _ h => massAt_le (hs h)) v w

lemma excess_touch (hx : x ∈ a.rows f D) (hy : y ∈ a.rows f D) (he : a.excess D x y ≠ 0) :
    ¬Disjoint (y.2 \ D) (x.2 \ D) := by
  intro h
  apply he
  refine ite_eq_left (Subset.antisymm ?_ (subset_inter (route_sub (mem_rows.mp hx).2)
    (route_sub (mem_rows.mp hy).2)))
  intro p hp
  by_contra hn
  exact disjoint_left.mp h (mem_sdiff.mpr ⟨(mem_inter.mp hp).2,hn⟩)
    (mem_sdiff.mpr ⟨(mem_inter.mp hp).1,hn⟩)

end
end ShiftFactor.Arena

-- Overlap
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

variable {S : Finset T.Node}

lemma excess_le (a : Arena T) (D : Finset T.P) (x y : T.Node) :
    |a.excess D x y| ≤ |a.kernel D x y| := by
  unfold excess
  split
  · rw [abs_zero];exact abs_nonneg _
  exact le_rfl

lemma cluster.excess_bound (hx : a.legal f x) (h : a.cluster f x D A S) :
    (∑ y ∈ S, |a.excess D x y| * massAt D y) ≤ T.fuel A*(1+a.peak) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.absolute hx) (T.fuel_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun y hy => ?_
  rw [mul_comm,massAt,(h y hy).2.2]
  exact mul_le_mul (T.prob_le A) (a.excess_le D x y) (abs_nonneg _) (T.fuel_pos _).le

lemma excess_sum (hs : S ⊆ a.rows f D) (hx : x ∈ a.rows f D)
    (hl : ∀ y ∈ S, a.linked D x y) :
    (∑ y ∈ S, |a.excess D x y| * massAt D y) ≤ a.overhead := by
  obtain ⟨hu,hd⟩ := mem_rows.mp hx
  let L := (T.options T.I).filter (fun A => ¬Disjoint A (x.2 \ D))
  let w (y : T.Node) := |a.excess D x y| * massAt D y
  have hm (y) (hy : y ∈ S.filter (fun y => w y ≠ 0)) : y.2 \ D ∈ L := by
    obtain ⟨hy,hn⟩ := mem_filter.mp hy
    obtain ⟨hv,he⟩ := mem_rows.mp (hs hy)
    exact mem_filter.mpr ⟨Palette.mem_options.mpr (route_picked hv.out he).1,
      excess_touch (mem_rows.mpr ⟨hu,hd⟩) (hs hy) (fun hh => hn (by simp [w,hh]))⟩
  have hh : (x.2 \ D).card=T.u := (route_picked hu.out hd).1.size.trans (Nat.mul_one _)
  have hc := T.touch (x.2 \ D)
  rw [hh] at hc
  rw [sum_positive_support S w]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (add_nonneg zero_le_one a.peak_nonneg))
  rw [sum_mul]
  refine group_bound (fun y => y.2 \ D) hm ?_
  intro A _ U hU hA
  have h : a.cluster f x D A U := fun y hy =>
    let hv := (mem_filter.mp (hU hy)).1
    ⟨(mem_rows.mp (hs hv)).1,hl _ hv,hA _ hy⟩
  exact h.excess_bound hu

lemma focused_bound (a : Arena T) (f : Frame K) (D : Finset T.P) :
    Bilin (a.rows f D) (a.focused D) (massAt D) (1/a.saving+a.overhead) := by
  refine Bilin.group (key D) (M:=a.focused D) (fun _ _ _ _ _ => rfl) ?_ ?_
  · intro x hx y hy hk
    rw [focused]
    split
    · rename_i he
      apply ite_eq_right
      intro ha
      unfold adjacent at ha
      rw [he] at ha
      exact hk ((linked_iff hx hy).mp ha)
    exact rfl
  intro S hs hh
  have hl (x) (hx : x ∈ S) (y) (hy : y ∈ S) :=
    (linked_iff (hs hx) (hs hy)).mpr (hh x hx y hy)
  refine (full_block hs hl).cut (N:=a.excess D) (fun x _ => (massAt_pos _ x).le)
    ?_ (fun x hx => excess_sum hs (hs hx) (hl x hx)) ?_
  · intro x hx y hy
    rw [excess,excess,inter_comm x.2,(hl x hx y hy).kernel_symm]
  intro x hx y hy
  rw [focused,excess]
  by_cases he : x.2 ∩ y.2=D
  · have ha : a.adjacent x y := by rw [adjacent,he];exact hl x hx y hy
    rw [ite_eq_left he,ite_eq_left he,entry,ite_eq_left ha,sub_zero,he]
  rw [ite_eq_right he,ite_eq_right he,sub_self]

end
end ShiftFactor.Arena

-- Focused
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

lemma prob_split (hd : D ∈ a.routes x.2) :
    prob T.Line x.2=prob T.Line D*massAt D x := by
  rw [massAt,←prob_union sdiff_disjoint.symm,route_rebuild hd]

lemma common_eq (hx : a.legal f x) (hy : a.legal f y) (ha : a.adjacent x y) :
    (a.board f).common x y=
    prob T.Line (x.2 ∩ y.2)*massAt (x.2 ∩ y.2) x*massAt (x.2 ∩ y.2) y := by
  change (𝔼 w, gates x.2 y.2 (T.label x.1) (T.label y.1) w)=_
  have he := linked.line (adjacent.symm ha) hy.prim hx.prim
  rw [gate_avg,flag_on he,one_mul,←prob_split ha.1,massAt,inter_comm,diff_id]

lemma focused_term (hx : a.legal f x) (hy : a.legal f y) (v w : T.Node → ℝ) :
    a.entry x y*((a.board f).common x y*(v x*w y)) =
    ∑ D ∈ a.mids, prob T.Line D*(a.focused D x y*
      ((massAt D x*v x)*(massAt D y*w y))) := by
  by_cases he : a.entry x y=0
  · simp [he,focused]
  have ha := entry_adj he
  have hm := a.mem_mids.mpr (mem_routes.mp ha.1).2
  rw [sum_eq_single_of_mem _ hm]
  · rw [common_eq hx hy ha,focused,ite_eq_left rfl];ring
  exact fun _ _ hn => by rw [focused,ite_eq_right (Ne.symm hn),zero_mul,mul_zero]

lemma focused_rows (hx : x ∈ a.nodes f) (hy : y ∈ a.nodes f)
    (he : a.focused D x y ≠ 0) : x ∈ a.rows f D ∧ y ∈ a.rows f D := by
  rw [focused] at he
  split at he
  · rename_i hd
    subst D
    have ha := entry_adj he
    exact ⟨mem_filter.mpr ⟨hx,ha.1⟩,mem_filter.mpr ⟨hy,ha.2.1⟩⟩
  exact (he rfl).elim

lemma focused_sum (a : Arena T) (f : Frame K) (D : Finset T.P) (v w : T.Node → ℝ) :
    paired (a.nodes f) (a.focused D) (massAt D) v w=
      paired (a.rows f D) (a.focused D) (massAt D) v w := by
  have hs : a.rows f D ⊆ a.nodes f := filter_subset _ _
  unfold paired
  symm
  refine Eq.trans ?_ (sum_subset hs ?_)
  · refine sum_congr rfl fun x hx => sum_subset hs fun y hy hn => ?_
    rw [not_ne_iff.mp (fun h => hn (focused_rows (D:=D) (hs hx) hy h).2),zero_mul]
  intro x hx hn
  refine sum_eq_zero fun y hy => ?_
  rw [not_ne_iff.mp (fun h => hn (focused_rows (D:=D) hx hy h).1),zero_mul]

lemma scalar_sum (a : Arena T) (f : Frame K) (v w : T.Node → ℝ) :
    (a.board f).scalar v w =
      ∑ D ∈ a.mids, prob T.Line D*paired (a.rows f D) (a.focused D) (massAt D) v w := by
  change (∑ x ∈ a.nodes f, ∑ y ∈ a.nodes f,
    a.entry x y*((a.board f).common x y*(v x*w y)))=_
  simp only [←focused_sum]
  simp only [paired,mul_sum]
  rw [sum_comm (s:=a.mids)]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm (s:=a.mids)]
  exact sum_congr rfl fun _ hy =>
    focused_term ((a.mem_nodes f).mp hx) ((a.mem_nodes f).mp hy) v w

end
end ShiftFactor.Arena

-- StaticResult
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

def constantRate (a : Arena T) := 1/a.saving+a.overhead

lemma constantRate_nonneg (a : Arena T) : 0 ≤ a.constantRate := by
  have := a.saving_pos
  have := a.peak_nonneg
  have := T.cost_pos
  unfold constantRate overhead
  positivity

lemma total_paid (a : Arena T) (f : Frame K) (v : T.Node → ℝ) :
    (∑ D ∈ a.mids, prob T.Line D*paid (a.rows f D) (massAt D) v) ≤
    a.J*(a.board f).weight v := by
  change _ ≤ a.J*∑ x ∈ a.nodes f, prob T.Line x.2*(v x)^2
  simp only [paid,rows,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun x hx => ?_
  simp only [mul_ite,mul_zero]
  rw [←sum_filter]
  have hm := (a.mem_nodes _).mp hx
  refine sum_card_bound ?_ (mul_nonneg (prob_pos T.Line _).le (sq_nonneg _)) ?_
  · intro D hd
    rw [prob_split (x:=x) (mem_filter.mp hd).2,mul_assoc]
  refine le_trans ?_ (route_count hm.out)
  exact Nat.cast_le.mpr (card_le_card fun _ hd => (mem_filter.mp hd).2)

lemma sector_bound (a : Arena T) (f : Frame K) (D : Finset T.P) (v w : T.Node → ℝ) :
    2*|prob T.Line D * paired (a.rows f D) (a.focused D) (massAt D) v w| ≤
      a.constantRate*(prob T.Line D*paid (a.rows f D) (massAt D) v+
        prob T.Line D*paid (a.rows f D) (massAt D) w) := by
  rw [abs_mul,abs_of_pos (prob_pos T.Line D),mul_left_comm,←mul_add,
    mul_left_comm a.constantRate]
  exact mul_le_mul_of_nonneg_left (a.focused_bound f D v w) (prob_pos T.Line D).le

theorem board_static (a : Arena T) (f : Frame K) :
    (a.board f).Static (a.constantRate*a.J) := by
  intro v w
  rw [scalar_sum]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ)≤2)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun D _ => a.sector_bound f D v w).trans ?_
  rw [←mul_sum,sum_add_distrib,mul_assoc a.constantRate,mul_add a.J]
  exact mul_le_mul_of_nonneg_left (add_le_add (a.total_paid f v) (a.total_paid f w))
    a.constantRate_nonneg

end
end ShiftFactor.Arena

-- HotRow
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

variable {θ : T.Labels} {S : Finset T.Node} {n : ℕ}

def hot (a : Arena T) (n : ℕ) :=
  plain T+a.J*changing T n*(1+a.peak)/a.gap

def active (a : Arena T) (x : T.Node) (E : Finset T.P) (θ : T.Labels) (y : T.Node) :=
  if Disjoint E (y.2 \ x.2) then 0 else |a.entry x y| * seen (y.2 \ x.2) E (T.label y.1) θ

lemma hot_nonneg (a : Arena T) (n : ℕ) : 0 ≤ a.hot n := add_nonneg (plain_nonneg _) (div_nonneg
    (mul_nonneg (mul_nonneg a.J_pos.le (changing_nonneg _ _))
      (add_nonneg zero_le_one a.peak_nonneg)) a.gap_pos.le)

lemma active_nonneg (a : Arena T) (x : T.Node) (E : Finset T.P) (θ : T.Labels) (y : T.Node) :
    0 ≤ a.active x E θ y := by
  unfold active
  split
  · exact le_rfl
  exact mul_nonneg (abs_nonneg _) (seen_nonneg ..)

lemma active_nonzero (h : a.active x E θ y ≠ 0) :
    a.adjacent x y ∧ ∃ p ∈ E, visit x y E θ p := by
  unfold active at h
  split at h
  · exact (h rfl).elim
  rename_i he
  exact ⟨entry_adj fun hv => h (by simp [hv]),visit.exists_of_seen he
    fun hv => h (by rw [hv,mul_zero])⟩

lemma active_le (ha : a.adjacent x y) (E : Finset T.P) (θ : T.Labels) :
    a.active x E θ y ≤
    (if hit x y then T.fuel ((y.2 \ x.2) \ E) else 0) +
      a.peak/a.N*T.fuel ((y.2 \ x.2) \ E) := by
  have h1 : |a.entry x y| * seen (y.2 \ x.2) E (T.label y.1) θ ≤
      ((if hit x y then 1 else 0)+a.peak/a.N)*T.fuel ((y.2 \ x.2) \ E) :=
    mul_le_mul ((congrArg abs (ha.eq rfl)).le.trans (linked.bound ha))
      (Palette.seen_le _ _ _ _) (seen_nonneg ..)
      (add_nonneg (ite_nonneg zero_le_one le_rfl) (div_nonneg a.peak_nonneg a.N_pos.le))
  rw [add_mul,ite_mul,one_mul,zero_mul] at h1
  unfold active
  split
  · exact (mul_nonneg (abs_nonneg _) (seen_nonneg ..)).trans h1
  exact h1

lemma family.row (hx : a.legal f x) (hp : p ∈ E) (he : E.card ≤ n)
    (hs : ∀ y ∈ S, a.family f x E θ p y) :
    ∑ y ∈ S, a.active x E θ y ≤ a.hot n := by
  refine (sum_le_sum fun y hy => active_le (hs y hy).2.1 E θ).trans ?_
  rw [sum_add_distrib,←sum_filter]
  refine (add_le_add (family.hit_bound hx hp he hs) (family.compare hx he hs)).trans_eq ?_
  unfold hot
  ring

lemma active_sum (hx : a.legal f x) (he : E.card ≤ n) (θ : T.Labels) :
    (∑ y ∈ a.nodes f, a.active x E θ y) ≤ n*a.hot n := by
  have hs : (E.card:ℝ) ≤ n := by exact_mod_cast he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (a.hot_nonneg n))
  rw [←nsmul_eq_mul,←sum_const]
  refine cover_bound (fun p y => a.adjacent x y ∧ visit x y E θ p)
    (fun _ _ => active_nonneg ..) ?_ ?_
  · intro y _ h
    obtain ⟨ha,p,hp,hv⟩ := active_nonzero h
    exact ⟨p,hp,ha,hv⟩
  intro p hp U hu hu'
  exact family.row hx hp he fun y hy => ⟨(a.mem_nodes _).mp (hu hy),(hu' y hy).1⟩

end
end ShiftFactor.Arena

-- Operator
namespace ShiftFactor.Arena
open Polynomial Finset Box
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {T : Palette K}
  {a : Arena T} {f : Frame K} {x y z : T.Node} {G D A B E : Finset T.P} {p : T.P}

variable {n : ℕ} {r : ℝ}

def rowRate (a : Arena T) (n : ℕ) (r : ℝ) :=
  r⁻¹*a.cold+r*(n*a.hot n)

def normRate (a : Arena T) (n : ℕ) (r : ℝ) :=
  a.constantRate*a.J+2^T.u*a.rowRate n r

lemma light_bound (hr : 0<r) (a : Arena T) (f : Frame K) (x y : T.Node)
    (E : Finset T.P) (θ : T.Labels) :
    (a.board f).light r E x y θ ≤
      r⁻¹*(|a.entry x y| * T.fuel (y.2 \ x.2))+r*a.active x E θ y := by
  change |a.entry x y| * (price r (y.2 \ x.2) E * seen (y.2 \ x.2) E (T.label y.1) θ) ≤ _
  rw [mul_left_comm,price,active]
  by_cases h : Disjoint E (y.2 \ x.2)
  · rw [ite_eq_left h,ite_eq_left h,mul_zero,add_zero]
    have hh := Palette.seen_le (y.2 \ x.2) E (T.label y.1) θ
    rw [sdiff_eq_self_of_disjoint h.symm] at hh
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (abs_nonneg _)) (by positivity)
  rw [ite_eq_right h,ite_eq_right h]
  exact le_add_of_nonneg_left (mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (T.fuel_pos _).le))

theorem board_row (hr : 0<r) (a : Arena T) (f : Frame K) (n : ℕ) :
    (a.board f).RowOk n r (a.rowRate n r) := by
  intro x hx E he _ θ
  have hu := (a.mem_nodes f).mp hx
  refine (sum_le_sum fun y _ => light_bound hr a f x y E θ).trans ?_
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (hu.basic.cold_bound (S:=a.nodes f) fun _ hy => ((a.mem_nodes f).mp hy).basic) (inv_nonneg.mpr hr.le))
    (mul_le_mul_of_nonneg_left (active_sum hu he θ) hr.le)

theorem operator_bound (a : Arena T) (f : Frame K) {B : ℝ} (hr : 1≤r)
    (hb : a.normRate n r ≤ B) : (a.board f).Controlled n B :=
  Board.control hr (a.board_symm f) (a.board_neighbors f)
    (a.board_row (lt_of_lt_of_le zero_lt_one hr) f n) (a.board_static f) hb

theorem column_bound (a : Arena T) (f : Frame K) {B : ℝ} (hr : 1≤r)
    (hb : a.normRate n r ≤ B) (hp : 0 < B) {t : ℕ} (he : T.u*t ≤ n) (x : T.Node) :
    𝔼 θ, (a.board f).column x t θ ≤ (B^2)^t*prob T.Line x.2 :=
  (a.operator_bound f hr hb).column hp (a.board_symm f) (a.board_neighbors f) he x

theorem column_sparse (a : Arena T) (f : Frame K) (x : T.Node) (t : ℕ) :
    Sparse ∅ (T.u*(a.k+1)+(T.u*t+T.u*t)) ((a.board f).column x t) :=
  Board.column_sparse (a.board_symm f) (a.board_neighbors f)
    (fun _ hy => ((a.mem_nodes f).mp hy).out.1.size.le) x t

end
end ShiftFactor.Arena
