import Conjectures.BenGreen.GowersFixed.Independence

-- SPDX-License-Identifier: Apache-2.0

/-! Common factors for a finite tuple of coefficients. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {P Q : Coeff ι K V}

def On (D : SystemEq ι K V) (t : Finset ι) (P : Coeff ι K V) :=
  ∀ e ∈ D, Slots K t (P e)

lemma Good.on (h : Good D s P) (hd : Block D I) : On D (s \ I) P := by
  intro e he
  rw [← hd _ he]
  exact h e he

lemma On.good (h : On D (s \ I) P) (hd : Block D I) : Good D s P :=
  fun e he => by rw [hd _ he]; exact h e he

lemma captured_zero (h : ∀ e ∈ D, Belongs E t (P e)) : Captured E D t P r :=
  ⟨∅,proper_empty.1,by simp,fun e he => (h e he).extend subset_union_left⟩

lemma Captured.out (h : Captured E D t P 0) (he : e ∈ D) : Belongs E t (P e) := by
  obtain ⟨F,_,hc,h⟩ := h
  rw [Nat.le_zero,card_eq_zero] at hc
  simpa [hc] using h e he

lemma Captured.replace (h : Captured E D t P r) (he : ∀ e ∈ D, Belongs E t (Q e - P e)) :
    Captured E D t Q r := by
  obtain ⟨F,hv,hc,hf⟩ := h
  refine ⟨F,hv,hc,fun e he' => ?_⟩
  simpa only [sub_add_cancel] using ((he e he').extend (subset_union_left (s₂ := F))).add
    (hf e he')

lemma Captured.congr (h : Captured E D t P r) (he : ∀ e ∈ D, Q e = P e) :
    Captured E D t Q r := h.replace fun e he' => by rw [he _ he',sub_self]; exact .zero

lemma Captured.extend (h : Captured E D t P r) (he : E ⊆ F) : Captured F D t P r := by
  obtain ⟨G,hv,hc,hf⟩ := h
  exact ⟨G,hv,hc,fun _ hd => (hf _ hd).extend (union_subset_union he Subset.rfl)⟩

lemma Captured.add (h : Captured E D t P m) (h' : Captured E D t Q n) :
    Captured E D t (P+Q) (m+n) := by
  obtain ⟨F,hv,hc,hf⟩ := h
  obtain ⟨G,hw,hd,hg⟩ := h'
  exact ⟨F ∪ G,hv.union hw,(card_union_le ..).trans (Nat.add_le_add hc hd),
    fun _ he => ((hf _ he).extend (union_subset_union Subset.rfl subset_union_left)).add
      ((hg _ he).extend (union_subset_union Subset.rfl subset_union_right))⟩

lemma Captured.split (h : Captured E D t P r) (hv : Valid s E) :
    ∃ Q : Coeff ι K V, On D t Q ∧ (∀ e ∈ D, Belongs E t (Q e)) ∧ Captured ∅ D t (P-Q) r := by
  obtain ⟨F,hF,hc,hf⟩ := h
  have hx (e) (he : e ∈ D) := belong_partition (hf _ he) (Subset.rfl : E ∪ F ⊆ E ∪ F)
  choose! Q hq hr using hx
  exact ⟨Q,fun _ he => (hq _ he).slots hv,hq,F,hF,hc,fun _ he => (hr _ he).extend subset_union_right⟩

lemma Captured.comb (h : Captured E D (s \ I) P r) (hd : Block D I) (hi : I.Nonempty)
    (ht : I ⊆ s) (hv : Valid s D) : Short E s (Tensor.comb D P) r := by
  obtain ⟨F,hF,hc,hf⟩ := h
  refine ⟨F,proper_up hF (sdiff_ssubset ht hi),hc,Belongs.sum fun e he => ?_⟩
  apply belong_other (hv e he).2.1 (hv e he).2.2
  rw [hd _ he]
  exact hf e he

def entries (D : SystemEq ι K V) (t : Finset ι) (P : Coeff ι K V) :=
  D.image fun a => (t,P a)

omit [Field K] [AddCommGroup V] [Module K V] in
lemma entries_size : (entries D t P).card ≤ D.card := card_image_le

omit [Field K] [AddCommGroup V] [Module K V] in
lemma entry_mem (he : e ∈ D) : (t,P e) ∈ entries D t P := mem_image.mpr ⟨e,he,rfl⟩

lemma entries_valid (ht : t.Nonempty) (h : On D t P) : Valid t (entries D t P) := by
  intro a ha
  obtain ⟨e,he,rfl⟩ := mem_image.mp ha
  exact ⟨ht,Subset.rfl,h _ he⟩

lemma capture_all (E : SystemEq ι K V) (ht : t.Nonempty) (h : On D t P) :
    Captured E D t P D.card :=
  ⟨_,entries_valid ht h,entries_size,fun _ he => belong_mem (mem_union_right _ (entry_mem he))⟩

lemma capture_union (h : Captured E A t P m) (h' : Captured E B t P n) (hd : D ⊆ A ∪ B) :
    Captured E D t P (m+n) := by
  obtain ⟨F,hv,hc,hf⟩ := h
  obtain ⟨G,hw,hb,hg⟩ := h'
  refine ⟨F ∪ G,hv.union hw,(card_union_le ..).trans (Nat.add_le_add hc hb),fun e he => ?_⟩
  rcases mem_union.mp (hd he) with he|he
  · exact (hf e he).extend (union_subset_union Subset.rfl subset_union_left)
  exact (hg e he).extend (union_subset_union Subset.rfl subset_union_right)

end BGFixed.Tensor

end

/-! A minimal set of coordinates for a linear family of tuples. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

section
variable {X α : Type} [AddCommGroup X] [Module K X] {T : Finset α}
  {R : α → X →ₗ[K] K}

def Detects (T : Finset α) (R : α → X →ₗ[K] K) (U : Finset α) :=
  ∀ x, (∀ e ∈ U, R e x = 0) → ∀ e ∈ T, R e x = 0

def Pivots (R : α → X →ₗ[K] K) (U : Finset α) :=
  ∀ e ∈ U, ∃ x, R e x = 1 ∧ ∀ a ∈ U, a ≠ e → R a x = 0

lemma pivots (T : Finset α) (R : α → X →ₗ[K] K) :
    ∃ U, U ⊆ T ∧ Detects T R U ∧ Pivots R U := by
  obtain ⟨U,⟨hu,h⟩,hm⟩ := minimize (P := fun U => U ⊆ T ∧ Detects T R U)
    ⟨T,Subset.rfl,fun _ a => a⟩ card
  refine ⟨U,hu,h,?_⟩
  intro e he
  have hh : ¬ Detects T R (U.erase e) := fun h =>
    (card_lt_card (erase_ssubset he)).not_ge (hm _ ⟨(erase_subset ..).trans hu,h⟩)
  unfold Detects at hh
  push Not at hh
  obtain ⟨x,hx,a,ha,hn⟩ := hh
  have hne : R e x ≠ 0 := by
    intro hz
    apply hn
    apply h x _ a ha
    intro z h'
    by_cases heq : z = e
    · rwa [heq]
    exact hx z (mem_erase.mpr ⟨heq,h'⟩)
  refine ⟨(R e x)⁻¹ • x,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hne],?_⟩
  exact fun z h' hne => by rw [map_smul,hx _ (mem_erase.mpr ⟨hne,h'⟩),smul_zero]

lemma Detects.read {U : Finset α} (h : Detects T R U) :
    ∃ S : (U → K) →ₗ[K] X, ∀ x, ∀ e ∈ T, R e (S fun z => R z.val x) = R e x := by
  let W : X →ₗ[K] (U → K) := LinearMap.pi fun z => R z.val
  obtain ⟨S,hS⟩ := Line.section_exists W
  refine ⟨S,fun x e he => sub_eq_zero.mp ?_⟩
  rw [← map_sub]
  apply h _ _ e he
  intro a ha
  rw [map_sub]
  exact sub_eq_zero.mpr (congrFun (hS _ (LinearMap.mem_range_self W x)) ⟨a,ha⟩)
end

variable {X : Type} [AddCommGroup X] [Module K X]
  {H : SystemEq ι K V} {Z : Eqn ι K V → X →ₗ[K] Form ι K V}
  {Y : (ι → V) → X}

def tuple (Z : Eqn ι K V → X →ₗ[K] Form ι K V) : X →ₗ[K] Coeff ι K V :=
  LinearMap.pi Z

def plug (Z : Eqn ι K V → X →ₗ[K] Form ι K V) (Y : (ι → V) → X) : Coeff ι K V :=
  fun e z => Z e (Y z) z

def TupleOn (H : SystemEq ι K V) (t : Finset ι)
    (Z : Eqn ι K V → X →ₗ[K] Form ι K V) := ∀ e ∈ H, ∀ x, Slots K t (Z e x)

lemma pivot_capture (hY : Slots K J Y) (hj : J.Nonempty)
    {R : Eqn ι K V → X →ₗ[K] K} (hd : Detects H R D) :
    Captured E H J (fun e z => R e (Y z)) D.card := by
  obtain ⟨S,hS⟩ := hd.read
  let P : Coeff ι K V := fun e z => R e (Y z)
  have hP : On D J P := fun e _ => hY.post (R e)
  refine ⟨entries D J P,entries_valid hj hP,entries_size,fun e he => ?_⟩
  let _ : DecidableEq D := fun a b => Classical.propDecidable (a=b)
  have heq : (fun z => R e (Y z)) = ∑ d : D, ((R e).comp S) (Pi.single d 1) • P d.val := by
    funext z
    rw [← hS (Y z) e he,Finset.sum_apply]
    have hu := combine_basis ((R e).comp S) (fun d : D => R d.val (Y z))
    simpa only [P,LinearMap.comp_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using hu
  change Belongs _ _ (fun z => R e (Y z))
  rw [heq]
  exact .sum fun d _ => (belong_mem (e := (J,P d.val)) (mem_union_right _
    (entry_mem d.property))).scale _

end BGFixed.Tensor

end

/-! Reading a block of full-support labels by its pivots. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {X : Type} [AddCommGroup X] [Module K X]
  {H : SystemEq ι K V} {Z : Eqn ι K V → X →ₗ[K] Form ι K V}
  {Y : (ι → V) → X}

def readAt (Z : Eqn ι K V → X →ₗ[K] Form ι K V) (e : Eqn ι K V) : X →ₗ[K] K :=
  (LinearMap.proj 0).comp (Z e)

lemma Pivots.top (hp : Pivots (readAt Z) D) (hd : D ⊆ H) (he : e ∈ D)
    (hz : TupleOn H ∅ Z) :
    ∃ x, comb D (tuple Z x) = e.2 := by
  obtain ⟨x,hx,h0⟩ := hp e he
  refine ⟨x,?_⟩
  rw [comb,sum_eq_single_of_mem _ he]
  · change e.2 * Z e x = e.2
    have h : Z e x = 1 := by
      rw [slot_const (hz _ (hd he) x)]
      change Z e x 0 = 1 at hx
      rw [hx,one_smul]
    rw [h,mul_one]
  intro a ha hne
  change a.2 * Z a x = 0
  have hh : Z a x 0 = 0 := h0 a ha hne
  have h : Z a x = 0 := by
    rw [slot_const (hz _ (hd ha) x),hh,zero_smul]
  rw [h,mul_zero]

lemma pivot_bound [Fintype X] (hs : Strong (B ∪ H) m) (hb : Proper I B)
    (hh : Valid I H) (hi : Block H I) (hz : TupleOn H ∅ Z)
    (h : ∀ x, Short B I (comb H (tuple Z x)) r) (hd : D ⊆ H)
    (hp : Pivots (readAt Z) D) : m * D.card ≤ r := by
  have hl : B ⊆ low (B ∪ H) I :=
    fun _ he => mem_low.mpr ⟨mem_union_left _ he,proper_lt hb he⟩
  have hm : D ⊆ level (B ∪ H) I :=
    fun _ he => mem_level.mpr ⟨mem_union_right _ (hd he),hi _ (hd he)⟩
  refine (hs I).bound hm ((combMap H).comp (tuple Z)) (fun x => (h x).extend hl) ?_
  intro e he
  obtain ⟨x,hx⟩ := hp.top hd he hz
  refine ⟨x,?_⟩
  change Belongs _ _ (e.2 - comb H (tuple Z x))
  rw [← comb_sdiff _ hd,hx,show ∀ f : Form ι K V, e.2 - (f + e.2) = 0 - f from
    fun f => by abel]
  refine belong_sub .zero (comb_belong (hh.mono Subset.rfl sdiff_subset) ?_
    (.of_sub (sdiff_subset_sdiff subset_union_right Subset.rfl)))
  intro a ha
  rw [hi _ (sdiff_subset ha),sdiff_self]
  exact hz _ (sdiff_subset ha) _

lemma restore_top [Fintype X] (hs : Strong (B ∪ H) m) (hm : 1 ≤ m) (hb : Proper I B)
    (hh : Valid I H) (hi : Block H I) (hz : TupleOn H ∅ Z)
    (h : ∀ x, Short B I (comb H (tuple Z x)) r) (hY : Slots K J Y) (hj : J.Nonempty) :
    Captured B H J (plug Z Y) r := by
  obtain ⟨D,hd,hd',hp⟩ := pivots H (readAt Z)
  have hh' := pivot_bound hs hb hh hi hz h hd hp
  refine ((pivot_capture (E := B) hY hj hd').le ((Nat.le_mul_of_pos_left _ hm).trans hh')).congr ?_
  intro e he
  exact funext fun z => (hz e he (Y z)).same z 0 (by simp)

end BGFixed.Tensor

end

/-! Combining all components of a tuple into a single multilinear form. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {X : Type} [AddCommGroup X] [Module K X]
  {H : SystemEq ι K V} {Z : Eqn ι K V → X →ₗ[K] Form ι K V}
  {Y : (ι → V) → X}

def Ample (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  ∀ (α : Type) [Fintype α], ∃ T : V →ₗ[K] (α → K), Surjective T

def labeled (H : SystemEq ι K V) (j : ι) (T : V →ₗ[K] (H → K))
    (Z : Eqn ι K V → X →ₗ[K] Form ι K V) : X →ₗ[K] Form ι K V where
  toFun x := ∑ e : H, (fun z => T (z j) e) * Z e.val x
  map_add' x y := by simp only [map_add,mul_add,sum_add_distrib]
  map_smul' c x := by simp only [map_smul,RingHom.id_apply,mul_smul_comm,smul_sum]

variable {T : V →ₗ[K] (H → K)}

lemma labeled_at (hj : j ∉ t) (hz : TupleOn H t Z) (ht : Surjective T)
    (he : e ∈ H) : ∃ v, ∀ x z, labeled H j T Z x (update z j v) = Z e x z := by
  let a : H := ⟨e,he⟩
  obtain ⟨v,hv⟩ := ht (Pi.single a 1)
  refine ⟨v,fun x z => ?_⟩
  change (∑ b : H, (fun u : ι → V => T (u j) b) * Z b.val x) (update z j v) = _
  rw [Finset.sum_apply,Fintype.sum_eq_single a]
  · rw [Pi.mul_apply,update_self,hv,Pi.single_eq_same,one_mul]
    exact (hz e he x).off hj z v
  intro b hb
  rw [Pi.mul_apply,update_self,hv,Pi.single_eq_of_ne hb,zero_mul]

lemma short_labeled (hj : j ∉ t) {x : X} (h : Captured B H t (tuple Z x) r)
    (T : V →ₗ[K] (H → K)) :
    Short (core B t) (insert j t) (labeled H j T Z x) r := by
  obtain ⟨F,hf,hc,hb⟩ := h
  have ht : t ⊂ insert j t := ssubset_insert hj
  refine ⟨F,proper_up hf ht,hc,Belongs.sum fun e _ => ?_⟩
  rw [mul_comm]
  have hx : Belongs (core B t ∪ F) t (Z e.val x) := by
    refine (belong_core (hb _ e.property)).extend fun a ha => ?_
    obtain ⟨ha,ht⟩ := mem_core.mp ha
    rcases mem_union.mp ha with hm|hm
    · exact mem_union_left _ (mem_core.mpr ⟨hm,ht⟩)
    exact mem_union_right _ hm
  apply belong_times hx ht.1
  rw [show insert j t \ t = {j} by ext; simp; grind]
  exact (Slots.index K j).post ((LinearMap.proj e).comp T)

def pull (Y : (ι → V) → X) (Z : Eqn ι K V → X →ₗ[K] Form ι K V)
    (s J : Finset ι) (j : ι) (a : Eqn ι K V) : Eqn ι K V :=
  if j ∈ a.1 then ((s \ a.1) ∪ J,plug Z Y a) else a

lemma pull_valid (ha : a.1 ⊂ insert j t) (hn : a.1.Nonempty)
    (hf : Slots K a.1 a.2) (hd : Disjoint (insert j t) J) (hY : Slots K J Y)
    (hZ : ∀ x, Slots K (insert j t \ a.1) (Z a x)) :
    let b := pull Y Z (insert j t) J j a
    b.1.Nonempty ∧ b.1 ⊆ t ∪ J ∧ Slots K b.1 b.2 := by
  dsimp only [pull]
  split
  next h =>
    refine ⟨(sdiff_nonempty.mpr ha.2).mono subset_union_left,
      union_subset_union ?_ Subset.rfl,apply_slot _ hZ hY (hd.mono_left sdiff_subset)⟩
    intro i hi
    obtain ⟨hi,hx⟩ := mem_sdiff.mp hi
    exact (mem_insert.mp hi).resolve_left (by rintro rfl; contradiction)
  next h =>
    refine ⟨hn,Subset.trans ?_ subset_union_left,hf⟩
    exact fun i hi => (mem_insert.mp (ha.1 hi)).resolve_left (by rintro rfl; contradiction)

end BGFixed.Tensor

end

/-! Substituting a multilinear label into a common list of generators. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {X : Type} [AddCommGroup X] [Module K X]
  {H : SystemEq ι K V} {Z : Eqn ι K V → X →ₗ[K] Form ι K V}
  {Y : (ι → V) → X}

def cutLin (j : ι) (v : V) : Form ι K V →ₗ[K] Form ι K V where
  toFun f z := f (update z j v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Field K] [AddCommGroup V] [Module K V] in
lemma pull_set_in (hj : j ∉ t) (ha : I ⊆ insert j t) (hd : Disjoint (insert j t) J) :
    (t ∪ J) \ ((insert j t \ I) ∪ J) = I.erase j := by
  ext i
  have hx : i ∈ I → i ∈ insert j t := fun h => ha h
  have hy : i ∈ insert j t → i ∉ J := fun h => disjoint_left.mp hd h
  simp only [mem_insert,mem_union,mem_erase,mem_sdiff] at *
  grind

omit [Field K] [AddCommGroup V] [Module K V] in
lemma pull_set_out (hj : j ∉ t) (ha : I ⊆ insert j t) (hd : Disjoint (insert j t) J) :
    (t ∪ J) \ I = (insert j t \ I).erase j ∪ J := by
  ext i
  have hx : i ∈ I → i ∈ insert j t := fun h => ha h
  have hy : i ∈ insert j t → i ∉ J := fun h => disjoint_left.mp hd h
  simp only [mem_insert,mem_union,mem_erase,mem_sdiff] at *
  grind

lemma pull_belong (hj : j ∉ t) (ha : a.1 ⊂ insert j t) (hn : a.1.Nonempty)
    (hf : Slots K a.1 a.2) (hd : Disjoint (insert j t) J) (hY : Slots K J Y)
    (hZ : ∀ x, Slots K (insert j t \ a.1) (Z a x))
    (hm : pull Y Z (insert j t) J j a ∈ E) (v : V) :
    Belongs E (t ∪ J) (fun z => a.2 (update z j v) * Z a (Y z) (update z j v)) := by
  have hsub := (pull_valid ha hn hf hd hY hZ).2.1
  by_cases h : j ∈ a.1
  · have h' : j ∉ insert j t \ a.1 := fun hx => (mem_sdiff.mp hx).2 h
    have hc (z : ι → V) : Z a (Y z) (update z j v) = plug Z Y a z :=
      (hZ (Y z)).off h' _ _
    rw [pull,ite_eq_left h] at hm hsub
    have hu : Slots K ((t ∪ J) \ ((insert j t \ a.1) ∪ J)) (fun z => a.2 (update z j v)) := by
      rw [pull_set_in hj ha.1 hd]; exact hf.cut _ _
    have hx := Belongs.prod hm hsub hu
    rw [mul_comm] at hx
    simp only [hc]
    exact hx
  rw [pull,ite_eq_right h] at hm hsub
  simp only [hf.off h]
  refine Belongs.prod (u := fun z => Z a (Y z) (update z j v)) hm hsub ?_
  rw [pull_set_out hj ha.1 hd]
  exact apply_slot ((cutLin j v).comp (Z a)) (fun x => (hZ x).cut _ _) hY
    (hd.mono_left ((erase_subset ..).trans sdiff_subset))

lemma pull_list (hj : j ∉ t) (hd : Disjoint (insert j t) J) (hY : Slots K J Y)
    (hb : Valid t B) (hf : Proper (insert j t) F)
    (hZ : ∀ a ∈ B ∪ F, ∀ x, Slots K (insert j t \ a.1) (Z a x)) :
    ∃ G, Valid (t ∪ J) G ∧ G.card ≤ F.card ∧
    ∀ v : V, Belongs (B ∪ G) (t ∪ J) (fun z => comb (B ∪ F) (tuple Z (Y z)) (update z j v)) := by
  let G := F.image (pull Y Z (insert j t) J j)
  have hp := proper_union (proper_up hb (ssubset_insert hj)) hf
  have hg : Valid (t ∪ J) G := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact pull_valid (proper_lt hf he) (hf.1 _ he).1 (hf.1 _ he).2.2 hd hY
      (hZ e (mem_union_right _ he))
  refine ⟨G,hg,card_image_le,fun v => ?_⟩
  let Q := fun (a : Eqn ι K V) (z : ι → V) => a.2 (update z j v) * Z a (Y z) (update z j v)
  have hx : (fun z => comb (B ∪ F) (tuple Z (Y z)) (update z j v)) = ∑ a ∈ B ∪ F, Q a := by
    funext z
    rw [comb,Finset.sum_apply,Finset.sum_apply]
    rfl
  rw [hx]
  refine Belongs.sum fun a ha => pull_belong hj (proper_lt hp ha) (hp.1 _ ha).1
    (hp.1 _ ha).2.2 hd hY (hZ _ ha) ?_ v
  rcases mem_union.mp ha with ha|ha
  · rw [pull,ite_eq_right (show j ∉ a.1 from fun h => hj ((hb _ ha).2.1 h))]
    exact mem_union_left _ ha
  exact mem_union_right _ (mem_image.mpr ⟨a,ha,rfl⟩)

end BGFixed.Tensor

end

/-! Restoring the physical variables represented by a single displayed label. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {X : Type} [AddCommGroup X] [Module K X]
  {H : SystemEq ι K V} {Z : Eqn ι K V → X →ₗ[K] Form ι K V}
  {Y : (ι → V) → X}

variable {p C M : ℕ}

lemma pull_label (hj : j ∉ t) (hd : Disjoint (insert j t) J) (hY : Slots K J Y)
    (hb : Valid t B) (hf : Proper (insert j t) F) (hz : TupleOn H t Z)
    {T : V →ₗ[K] (H → K)} (ht : Surjective T)
    (h : ∀ x, Belongs (B ∪ F) (insert j t) (labeled H j T Z x)) :
    Captured B H (t ∪ J) (plug Z Y) F.card := by
  obtain ⟨R,hR,hr⟩ := resolver (B ∪ F) (insert j t)
  let Q (a : Eqn ι K V) := (LinearMap.proj a).comp (R.comp (labeled H j T Z))
  have hQ : ∀ a ∈ B ∪ F, ∀ x, Slots K (insert j t \ a.1) (Q a x) :=
    fun a ha x => hR _ _ ha
  obtain ⟨G,hg,hc,hw⟩ := pull_list hj hd hY hb hf hQ
  refine ⟨G,hg,hc,fun e he => ?_⟩
  obtain ⟨v,hv⟩ := labeled_at hj hz ht he
  have hx : (fun z => comb (B ∪ F) (tuple Q (Y z)) (update z j v)) = plug Z Y e := by
    funext z
    change comb (B ∪ F) (R (labeled H j T Z (Y z))) (update z j v) = _
    rw [hr _ (h _)]
    exact hv (Y z) z
  rw [← hx]
  exact hw v

lemma joint_plug [Fintype X] (ha : Ample K V) (hj : j ∉ t)
    (hd : Disjoint (insert j t) J) (hY : Slots K J Y) (hz : TupleOn H t Z)
    (hb : Valid s B) (hs : Strong B m) (hdet : Det (insert j t) K V m C)
    (h : ∀ x, Captured B H t (tuple Z x) r) :
    Captured B H (t ∪ J) (plug Z Y) (C*r) := by
  obtain ⟨T,hT⟩ := ha H
  have hv := core_valid hb t
  have hp := proper_up hv (ssubset_insert hj)
  obtain ⟨F,hf,hc,hcap⟩ := hdet _ hp (hs.sub core_sub) (labeled H j T Z) r
    (fun x => short_labeled hj (h x) T)
  exact ((pull_label hj hd hY hv hf hz hT hcap).extend core_sub).le hc

def Restore (s : Finset ι) (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    (m C : ℕ) : Prop :=
  ∀ (J I : Finset ι), J.Nonempty → J ⊆ s → 2 ≤ I.card → I ⊆ s \ J →
  ∀ B H : SystemEq ι K V, Valid (s \ J) (B ∪ H) → Disjoint B H → Block H I →
    (∀ e ∈ B, ¬ I ⊆ e.1) → Strong (B ∪ H) m →
  ∀ {X : Type} [AddCommGroup X] [Module K X] [Fintype X]
    (Z : Eqn ι K V → X →ₗ[K] Form ι K V) (Y : (ι → V) → X),
    TupleOn H ((s \ J) \ I) Z → Slots K J Y → ∀ r,
    (∀ x, Short B (s \ J) (comb H (tuple Z x)) r) →
    Captured B H (s \ I) (plug Z Y) (C*r)

lemma Restore.mono (h : Restore s K V m n) (hk : m ≤ k) : Restore s K V k n :=
  fun _ _ a b c d _ _ e f g u w => h _ _ a b c d _ _ e f g u (w.mono Subset.rfl hk)

omit [Field K] [AddCommGroup V] [Module K V] in
lemma restore_set (hj : J ⊆ s) (hi : I ⊆ s \ J) : ((s \ J) \ I) ∪ J = s \ I := by
  ext a
  have h₁ : a ∈ J → a ∈ s := fun h => hj h
  have h₂ : a ∈ I → a ∈ s \ J := fun h => hi h
  simp only [mem_sdiff,mem_union] at *
  tauto

lemma restore (ha : Ample K V) (hm : 1 ≤ m)
    (hdet : DetUp ι K V n m C) (hmark : MarkedUp ι K V n m p)
    (hc : s.card ≤ n+1) : Restore s K V m (1+C*p) := by
  intro J I hj hs h2 hi B H hv hd hh ho hst X _ _ _ Z Y hz hY r hr
  have hvB := hv.mono Subset.rfl subset_union_left
  have hpB : Proper (s \ J) B :=
    ⟨hvB,fun e he heq => ho e he (by rwa [heq])⟩
  rw [← restore_set hs hi]
  by_cases heq : I = s \ J
  · subst I
    rw [sdiff_self] at hz ⊢
    change TupleOn H ∅ Z at hz
    rw [Finset.bot_eq_empty,empty_union]
    exact (restore_top hst hm hpB (hv.mono Subset.rfl subset_union_right) hh hz hr hY hj).le
      (Nat.le_mul_of_pos_left _ (by omega))
  have hi' : I ⊂ s \ J := Finset.ssubset_iff_subset_ne.mpr ⟨hi,heq⟩
  have hi0 : I.Nonempty := card_pos.mp (by omega)
  have hpH := proper_up (show Valid I H from fun _ h => ⟨(hv _ (mem_union_right _ h)).1,
    (hh _ h).subset,(hv _ (mem_union_right _ h)).2.2⟩) hi'
  have hn : (s \ J).card ≤ n := by have := card_lt_card (sdiff_ssubset hs hj); omega
  have hg (x) := hmark _ hn B H I (proper_union hpB hpH) hd hh hi0 hi' ho hst
    (tuple Z x) (On.good (fun a h => hz _ h x) hh) r (hr x)
  obtain ⟨j,hj'⟩ := hi0
  have hje : j ∉ (s \ J) \ I := fun h => (mem_sdiff.mp h).2 hj'
  have hsub : insert j ((s \ J) \ I) ⊆ s \ J := insert_subset (hi hj') sdiff_subset
  have hl := joint_plug ha hje (sdiff_disjoint.mono_left hsub) hY hz hvB
    (hst.sub subset_union_left) (hdet _ ((card_le_card hsub).trans hn)) hg
  exact hl.le (by rw [add_mul,mul_assoc]; omega)

end BGFixed.Tensor

end

/-! Restoring a label after discarding a bounded number of scalar coordinates. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {X : Type} [AddCommGroup X] [Module K X]
  {H : SystemEq ι K V} {Z : Eqn ι K V → X →ₗ[K] Form ι K V}
  {Y : (ι → V) → X}

variable {α : Type} [Fintype α] {Y' : (ι → V) → α → K}
  {Z' : Eqn ι K V → (α → K) →ₗ[K] Form ι K V} {C : ℕ}

def coords (J : Finset ι) (Y' : (ι → V) → α → K) : SystemEq ι K V :=
  univ.image (fun a => (J,fun x => Y' x a))

lemma coords_valid (hj : J.Nonempty) (h : Slots K J Y') : Valid J (coords J Y') := by
  intro a ha
  obtain ⟨e,_,rfl⟩ := mem_image.mp ha
  exact ⟨hj,Subset.rfl,h.post (LinearMap.proj e)⟩

lemma coords_apply (hsub : J ⊆ t) (T : (α → K) →ₗ[K] Form ι K V)
    (hT : ∀ u, Slots K (t \ J) (T u)) :
    Belongs (coords J Y') t (fun z => T (Y' z) z) := by
  have hq : (fun z => T (Y' z) z) =
      ∑ a, (fun z : ι → V => Y' z a) * T (Pi.single a 1) := by
    funext z
    rw [combine_basis T (Y' z),Finset.sum_apply,Finset.sum_apply]
    rfl
  rw [hq]
  exact .sum fun a _ => .prod (mem_image.mpr ⟨a,mem_univ _,rfl⟩) hsub (hT _)

lemma coords_captured (hj : J.Nonempty) (hsub : J ⊆ t)
    (hY : Slots K J Y') (hZ : TupleOn H (t \ J) Z') :
    Captured B H t (plug Z' Y') (Fintype.card α) := by
  refine ⟨coords J Y',(coords_valid hj hY).mono hsub Subset.rfl,
    card_image_le.trans_eq card_univ,fun e he => ?_⟩
  exact (coords_apply hsub (Z' e) (hZ e he)).extend subset_union_right

lemma Restore.kernel [Fintype X] (h : Restore s K V m C)
    (hj : J.Nonempty) (hs : J ⊆ s) (h2 : 2 ≤ I.card) (hi : I ⊆ s \ J)
    (hv : Valid (s \ J) (B ∪ H)) (hd : Disjoint B H) (hh : Block H I)
    (ho : ∀ e ∈ B, ¬ I ⊆ e.1) (hst : Strong (B ∪ H) m)
    (hz : TupleOn H ((s \ J) \ I) Z) (hY : Slots K J Y)
    (T : X →ₗ[K] (α → K))
    (hr : ∀ x, T x = 0 → Short B (s \ J) (comb H (tuple Z x)) r) :
    Captured B H (s \ I) (plug Z Y) (C*r + Fintype.card α) := by
  obtain ⟨S,hS⟩ := Line.section_exists T
  let π := LinearMap.id - S.comp T
  have hπ (x) : T (π x) = 0 := by
    change T (x - S (T x)) = 0
    rw [map_sub,hS _ (LinearMap.mem_range_self T x),sub_self]
  have h₁ := h _ _ hj hs h2 hi B H hv hd hh ho hst (fun e => (Z e).comp π) Y
    (fun e he x => hz e he (π x)) hY r (fun x => hr _ (hπ x))
  have hsub : J ⊆ s \ I := by rw [← restore_set hs hi]; exact subset_union_right
  have heq : (s \ I) \ J = (s \ J) \ I := by ext; simp; tauto
  have h₂ := coords_captured (B := B) (Z' := fun e => (Z e).comp S)
    (H := H) hj hsub (hY.post T) (by rw [heq]; exact fun e he x => hz e he (S x))
  refine (h₁.add h₂).congr fun e _ => ?_
  funext z
  change Z e (Y z) z = Z e (Y z - S (T (Y z))) z + Z e (S (T (Y z))) z
  rw [map_sub,Pi.sub_apply,sub_add_cancel]

end BGFixed.Tensor

end

/-! Displaying one block of generators modulo the rest of an ideal. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {P Q : Coeff ι K V}

structure Display (B D : SystemEq ι K V) (s : Finset ι) (f : Form ι K V)
    (P : Coeff ι K V) : Prop where
  good : Good D s P
  rem : Belongs B s (f-comb D P)

lemma display (hf : Belongs (B ∪ D) s f) (hd : Block D J) :
    ∃ P, Display B D s f P ∧ (¬ J ⊆ s → P = 0) := by
  by_cases hs : J ⊆ s
  · obtain ⟨g,h,hg,hh,rfl⟩ := belong_split hf
    obtain ⟨P,hP,rfl⟩ := expand hh
    exact ⟨P,⟨hP,by rwa [add_sub_cancel_right]⟩,fun h => False.elim (h hs)⟩
  have h : Belongs B s f := by
    refine (belong_core hf).extend fun a ha => ?_
    obtain ⟨ha,hi⟩ := mem_core.mp ha
    exact (mem_union.mp ha).resolve_right fun h => hs (by rwa [← hd a h])
  exact ⟨0,⟨good_zero,by rwa [comb_zero,sub_zero]⟩,fun _ => rfl⟩

lemma Display.times (h : Display B D t f P) (ht : t ⊆ s) (hg : Slots K (s \ t) g)
    (ha : ∀ a ∈ D, a.1 ⊆ t ∨ P a = 0) :
    Display B D s (f*g) (fun a => P a*g) := by
  constructor
  · intro a he
    change Slots K _ (P a*g)
    rcases ha a he with hi|hi
    · rw [← sdiff_union_sdiff_cancel ht hi,union_comm]
      exact slots_mul (h.good _ he) hg (sdiff_disjoint.symm.mono_left sdiff_subset)
    rw [hi,zero_mul]
    exact Slots.const_zero _
  rw [comb_mul,← sub_mul]
  exact belong_times h.rem ht hg

lemma Display.sum {α : Type} {S : Finset α} {Z : α → Coeff ι K V} {f : α → Form ι K V}
    (h : ∀ a ∈ S, Display B D s (f a) (Z a)) :
    Display B D s (∑ a ∈ S, f a) (∑ a ∈ S, Z a) := by
  constructor
  · intro d hd
    rw [Finset.sum_apply]
    exact Slots.sum fun a ha => (h a ha).good d hd
  change Belongs B s (_ - combMap D _)
  rw [map_sum,← sum_sub_distrib]
  exact .sum fun a ha => (h _ ha).rem

lemma Display.unique (h : Display B D s f P) (h' : Display B D s g Q)
    (ht : Tested s B D) (hx : Belongs B s (f-g)) :
    ∀ a ∈ D, Belongs B (s \ a.1) (P a-Q a) := by
  refine ht (P-Q) (h.good.sub h'.good) ?_
  rw [comb_sub,show comb D P - comb D Q = (f-g) - ((f-comb D P) - (g-comb D Q)) by abel]
  exact belong_sub hx (belong_sub h.rem h'.rem)

def weigh (D : SystemEq ι K V) (P : Coeff ι K V) : (D → K) →ₗ[K] Form ι K V :=
  synth (fun a : D => P a.val)

def values (D : SystemEq ι K V) (z : ι → V) (a : D) : K := a.val.2 z

omit [DecidableEq ι] [AddCommGroup V] [Module K V] in
lemma weigh_apply (D : SystemEq ι K V) (P : Coeff ι K V) (x : D → K) :
    weigh D P x = ∑ d : D, x d • P d.val := rfl

lemma values_slots (hv : Valid s D) (hd : Block D J) : Slots K J (values D) := by
  apply Slots.pi
  intro a
  rw [← hd _ a.property]
  exact (hv _ a.property).2.2

omit [DecidableEq ι] [AddCommGroup V] [Module K V] in
lemma weigh_values (D : SystemEq ι K V) (P : Coeff ι K V) (z : ι → V) :
    weigh D P (values D z) z = comb D P z := by
  rw [weigh_apply,comb,Finset.sum_apply,Finset.sum_apply,← sum_attach D]
  rfl

lemma Good.weigh (h : Good D t P) (hd : Block D J) (x : D → K) :
    Slots K (t \ J) (Tensor.weigh D P x) := by
  rw [weigh_apply]
  exact Slots.sum fun a _ => ((h.on hd) _ a.property).post (x a • LinearMap.id)

lemma Display.compare (h : Display B D s f P) (h' : Display B D s g Q)
    (ht : Tested s B D) (hx : Belongs B s (f-g)) (hd : Block D J) (x : D → K) :
    Belongs B (s \ J) (weigh D P x - weigh D Q x) := by
  rw [weigh_apply,weigh_apply,← sum_sub_distrib]
  refine .sum fun a _ => ?_
  rw [← smul_sub,← hd _ a.property]
  exact (h.unique h' ht hx _ a.property).scale (x a)

omit [DecidableEq ι] [AddCommGroup V] [Module K V] in
lemma weigh_mul (D : SystemEq ι K V) (P : Coeff ι K V) (g : Form ι K V) (x : D → K) :
    weigh D (fun a => P a*g) x = weigh D P x * g := by
  simp only [weigh_apply,sum_mul,smul_mul_assoc]

omit [DecidableEq ι] [AddCommGroup V] [Module K V] in
lemma weigh_sum {α : Type} (D : SystemEq ι K V) (S : Finset α)
    (Q : α → Coeff ι K V) (x : D → K) :
    weigh D (∑ a ∈ S, Q a) x = ∑ a ∈ S, weigh D (Q a) x := by
  simp only [weigh_apply,Finset.sum_apply,smul_sum]
  rw [sum_comm]

end BGFixed.Tensor

end

/-! A displayed block in a short presentation has short coefficients on a large kernel. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {P Q : Coeff ι K V}

omit [Field K] [AddCommGroup V] [Module K V] in
lemma cut_rem (hj : J ⊆ I) : (s \ J) \ (I \ J) = s \ I := by
  ext i
  have hi : i ∈ J → i ∈ I := fun h => hj h
  simp only [mem_sdiff]; tauto

omit [Field K] [AddCommGroup V] [Module K V] in
lemma cut_strict (hj : J ⊆ I) (hi : I ⊂ s) : I \ J ⊂ s \ J := by
  refine ⟨sdiff_subset_sdiff hi.1 Subset.rfl,fun h => hi.2 ?_⟩
  intro i hh
  by_cases hx : i ∈ J
  · exact hj hx
  exact (mem_sdiff.mp (h (mem_sdiff.mpr ⟨hh,hx⟩))).1

lemma error_rank (hi : I ⊂ s) (hg : Slots K (s \ I) g) (hd : Block D J)
    (hP : Good D I P) (hz : ¬ J ⊆ I → P = 0) (x : D → K) (hx : weigh D P x 0 = 0) :
    SmallPR (s \ J) (weigh D P x * g) 1 := by
  have hw := hP.weigh hd x
  by_cases hj : J ⊆ I
  · by_cases he : J = I
    · rw [he,sdiff_self] at hw
      have h : weigh D P x = 0 := by rw [slot_const hw,hx,zero_smul]
      rw [h,zero_mul]
      exact short_zero
    exact smallPR_pair hw (by rw [cut_rem hj]; exact hg) (cut_strict hj hi)
      (sdiff_nonempty.mpr fun h => he (Subset.antisymm hj h))
  have h : weigh D P x = 0 := by simp [weigh_apply,hz hj]
  rw [h,zero_mul]
  exact short_zero

lemma error_display (h : Inside (B ∪ D) s f r) (hd : Block D J) :
    ∃ (Q : Coeff ι K V) (R : SystemEq ι K V) (T : (D → K) →ₗ[K] (R → K)),
      R.card ≤ r ∧ Display B D s f Q ∧
      ∀ x, T x = 0 → SmallPR (s \ J) (weigh D Q x) r := by
  obtain ⟨R,hp,hc,hcov,hf⟩ := h
  obtain ⟨P,hP,rfl⟩ := expand hf
  have ht (a) (ha : a ∈ R) := display (hcov _ ha) hd
  choose! Z hz hzero using ht
  let Q : Eqn ι K V → Coeff ι K V := fun a d => Z a d * P a
  let T : (D → K) →ₗ[K] (R → K) :=
    LinearMap.pi fun a : R => (LinearMap.proj 0).comp (weigh D (Z a.val))
  refine ⟨∑ a ∈ R, Q a,R,T,hc,Display.sum ?_,fun x hx => ?_⟩
  · intro a ha
    refine (hz a ha).times (hp.1 _ ha).2.1 (hP _ ha) fun d hd' => ?_
    by_cases hj : J ⊆ a.1
    · exact .inl (by rwa [hd d hd'])
    exact .inr (by rw [hzero a ha hj]; rfl)
  rw [weigh_sum]
  refine (Short.sum (w := fun _ => 1) (fun a ha => ?_)).le (by simpa)
  unfold Q
  rw [weigh_mul]
  exact error_rank (proper_lt hp ha) (hP _ ha) hd (hz a ha).good (hzero a ha) x
    (congrFun hx ⟨a,ha⟩)

end BGFixed.Tensor

end

/-! Eliminating one newly introduced scalar support modulo a bounded error. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {P : Coeff ι K V} {H : SystemEq ι K V} {C : ℕ}

lemma high_display (hi : I ⊆ s) (hh : Block H I) (hv : Valid s H) (hd : Block D J)
    (hp : ∀ e ∈ H, Belongs (B ∪ D) (s \ I) (P e)) :
    ∃ (Q : Coeff ι K V) (Z : Eqn ι K V → (D → K) →ₗ[K] Form ι K V),
      Display B D s (comb H P) Q ∧ TupleOn H ((s \ J) \ I) Z ∧
      (∀ x, weigh D Q x = comb H (tuple Z x)) ∧
      ∀ e ∈ H, Belongs B (s \ I) (P e - plug Z (values D) e) := by
  have ht (e) (he : e ∈ H) := display (hp _ he) hd
  choose! W hw hz using ht
  let U : Eqn ι K V → Coeff ι K V := fun e d => W e d * e.2
  let Z (e) := weigh D (W e)
  refine ⟨∑ e ∈ H, U e,Z,?_,?_,?_,?_⟩
  · have heq : comb H P = ∑ e ∈ H, P e * e.2 := sum_congr rfl fun _ _ => mul_comm ..
    rw [heq]
    refine Display.sum fun e he => (hw _ he).times sdiff_subset ?_ ?_
    · rw [Finset.sdiff_sdiff_eq_self hi,← hh e he]
      exact (hv e he).2.2
    intro d h
    by_cases hJ : J ⊆ s \ I
    · exact .inl (by rwa [hd d h])
    exact .inr (by rw [hz e he hJ]; rfl)
  · intro e he x
    rw [show (s \ J) \ I = (s \ I) \ J by ext; simp; tauto]
    exact (hw e he).good.weigh hd x
  · intro x
    rw [weigh_sum]
    exact sum_congr rfl fun e _ => (weigh_mul D (W e) e.2 x).trans (mul_comm ..)
  intro e he
  have heq : plug Z (values D) e = comb D (W e) := funext fun z => weigh_values D _ z
  rw [heq]
  exact (hw e he).rem

lemma Short.core (h : Short B s f r) : Short (Tensor.core B s) s f r := by
  obtain ⟨F,hF,hc,hf⟩ := h
  refine ⟨F,hF,hc,(belong_core hf).extend fun a ha => ?_⟩
  obtain ⟨ha,hsub⟩ := mem_core.mp ha
  exact mem_union.mpr ((mem_union.mp ha).imp (fun h => mem_core.mpr ⟨h,hsub⟩) id)

lemma block_capture [Fintype K] (h : Restore s K V m C) (hj : J.Nonempty)
    (hs : J ⊆ s) (h2 : 2 ≤ I.card) (hi : I ⊆ s \ J)
    (hb : Valid s B) (hv : Valid s H) (hv' : Valid s D)
    (hh : Block H I) (hd : Block D J) (hdis : Disjoint B H)
    (ho : ∀ e ∈ B, ¬ I ⊆ e.1) (hst : Strong (B ∪ H) m)
    (hp : ∀ e ∈ H, Belongs (B ∪ D) (s \ I) (P e))
    (ht : Tested s B D) (hrem : Belongs B s (comb H P - f))
    (hf : Inside (B ∪ D) s f r) : Captured B H (s \ I) P ((C+1)*r) := by
  obtain ⟨Q,Z,hQ,hz,hq,he⟩ := high_display (hi.trans sdiff_subset) hh hv hd hp
  obtain ⟨W,R,T,hc,hw,hr⟩ := error_display hf hd
  have hvH : Valid (s \ J) H := fun e h => ⟨(hv e h).1,by rwa [hh _ h],(hv e h).2.2⟩
  have hshort (x) (hx : T x = 0) :
      Short (core B (s \ J)) (s \ J) (comb H (tuple Z x)) r := by
    rw [← hq]
    exact (((hr _ hx).extend (empty_subset B)).shift
      (hQ.compare hw ht hrem hd x)).core
  have hx := h.kernel hj hs h2 hi ((core_valid hb _).union hvH)
    (hdis.mono_left core_sub) hh (fun _ he => ho _ (core_sub he))
    (hst.sub (union_subset_union core_sub Subset.rfl)) hz (values_slots hv' hd) T hshort
  refine ((hx.extend core_sub).replace he).le ?_
  rw [Fintype.card_coe,add_mul,one_mul]
  omega

end BGFixed.Tensor

end

/-! Removing one support while preserving a short relation at the next stage. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {P : Coeff ι K V} {H N : SystemEq ι K V} {C c w : ℕ} {L : Finset ι → Prop}

structure Working (s I : Finset ι) (L : Finset ι → Prop)
    (E H N : SystemEq ι K V) (m : ℕ) : Prop where
  high : I ⊂ s
  size : 2 ≤ I.card
  lower : Proper s E
  marked : Valid s H
  new : Valid (s \ I) N
  openL : Within L (E ∪ N)
  separate : Disjoint E N
  sepH : Disjoint (E ∪ N) H
  lev : Block H I
  avoid : ∀ e ∈ E, ¬ I ⊆ e.1
  strong : Strong ((E ∪ N) ∪ H) m

lemma Working.pos (h : Working s I L E H N m) : I.Nonempty :=
  card_pos.mp (lt_of_lt_of_le (by decide) h.size)

lemma Working.below (h : Working s I L E H N m) : Proper s (E ∪ N) :=
  proper_union h.lower (proper_up h.new (sdiff_ssubset h.high.1 h.pos))

lemma Working.omit (h : Working s I L E H N m) (ha : a ∈ E ∪ N) : ¬ I ⊆ a.1 := by
  rcases mem_union.mp ha with ha|ha
  · exact h.avoid _ ha
  obtain ⟨j,hj⟩ := h.pos
  exact fun hh => (mem_sdiff.mp ((h.new _ ha).2.1 (hh hj))).2 hj

lemma Working.sub (h : Working s I L E H N m) (ha : A ⊆ N) : Working s I L E H A m := by
  have hh : E ∪ A ⊆ E ∪ N := union_subset_union Subset.rfl ha
  exact ⟨h.high,h.size,h.lower,h.marked,h.new.mono Subset.rfl ha,h.openL.sub hh,
    h.separate.mono_right ha,h.sepH.mono_left hh,h.lev,h.avoid,
    h.strong.sub (union_subset_union hh Subset.rfl)⟩

lemma Working.deplete [Fintype K] (h : Working s I L E H N m)
    (hf : FreeFor s K V L m) (hc : InCost s K V L m c) (hr : Restore s K V m C)
    (hD : D ⊆ N) (hd : Block D J) (hn : D.Nonempty)
    (he : Short E s (comb H P) w) (hp : ∀ e ∈ H, Belongs (E ∪ N) (s \ I) (P e)) :
    Captured (E ∪ (N \ D)) H (s \ I) P (((C+1)*c)*w) := by
  let B := E ∪ (N \ D)
  have hsum : B ∪ D = E ∪ N := by unfold B; rw [union_assoc,sdiff_union_of_subset hD]
  have hsub : B ⊆ E ∪ N := union_subset_union Subset.rfl sdiff_subset
  obtain ⟨a,ha⟩ := hn
  have hj : J.Nonempty := by rw [← hd _ ha]; exact (h.new _ (hD ha)).1
  have ht : J ⊆ s \ I := by rw [← hd _ ha]; exact (h.new _ (hD ha)).2.1
  have hi : I ⊆ s \ J := fun i hi => mem_sdiff.mpr
    ⟨h.high.1 hi,fun hx => (mem_sdiff.mp (ht hx)).2 hi⟩
  have hdis : Disjoint B D :=
    disjoint_union_left.mpr ⟨h.separate.mono_right hD,sdiff_disjoint⟩
  have hs := h.strong.sub (subset_union_left (s₂ := H))
  have htest : Tested s B D := by
    have hfree : Free s (B ∪ D) := by rw [hsum]; exact hf _ h.below h.openL hs
    exact hfree.test hdis (h.below.1.mono Subset.rfl (hD.trans subset_union_right)) hd
  obtain ⟨f,hf',hsmall⟩ := he.split
  have hmain := short_iff.mp ((captured_zero (r := 0) hp).comb h.lev h.pos h.high.1 h.marked)
  have hx : Belongs (E ∪ N) s f := by
    simpa only [sub_sub_cancel] using belong_sub hmain (hf'.extend subset_union_left)
  have hi' : Inside (B ∪ D) s f (c*w) := by
    rw [hsum]
    exact hc _ h.below h.openL hs f hx w hsmall
  rw [mul_assoc]
  exact block_capture hr hj (ht.trans sdiff_subset) h.size hi
    (h.below.1.mono Subset.rfl hsub) h.marked
    (h.below.1.mono Subset.rfl (hD.trans subset_union_right))
    h.lev hd (h.sepH.mono_left hsub) (fun _ he => h.omit (hsub he))
    (h.strong.sub (union_subset_union hsub Subset.rfl)) (by rwa [hsum])
    htest (hf'.extend subset_union_left) hi'

lemma Working.next (h : Working s I L E H N m)
    (he : Short E s (comb H P) w) (hc : Captured (E ∪ N) H (s \ I) P r) :
    ∃ Q, (∀ e ∈ H, Belongs (E ∪ N) (s \ I) (Q e)) ∧ Short E s (comb H Q) (w+r) ∧
      Captured E H (s \ I) (P-Q) r := by
  obtain ⟨Q,_,hq,hcost⟩ := hc.split h.below.1
  have hrs := hcost.extend (empty_subset E)
  refine ⟨Q,hq,?_,hrs⟩
  have hx := he.sub (hrs.comb h.lev h.pos h.high.1 h.marked)
  rwa [comb_sub,sub_sub_cancel] at hx

end BGFixed.Tensor

end

/-! Iterating over the distinct supports of the added scalar rows. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {P : Coeff ι K V} {H N : SystemEq ι K V} {C c w : ℕ} {L : Finset ι → Prop}

def workPrice (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => a + workPrice a n * (1+a)

def supports (N : SystemEq ι K V) := N.image Prod.fst

omit [Field K] [AddCommGroup V] [Module K V] in
lemma level_gone (ha : a ∈ N) :
    supports (N \ level N a.1) ⊂ supports N := by
  refine ⟨image_subset_image sdiff_subset,fun h => ?_⟩
  obtain ⟨e,he,hi⟩ := mem_image.mp (h (mem_image.mpr ⟨a,ha,rfl⟩))
  obtain ⟨he,hn⟩ := mem_sdiff.mp he
  exact hn (mem_level.mpr ⟨he,hi⟩)

lemma supports_le (hv : Valid s N) : (supports N).card ≤ 2^s.card := by
  rw [← card_powerset]
  apply card_le_card
  intro I h
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  exact mem_powerset.mpr (hv e he).2.1

lemma Working.iterate [Fintype K] (h : Working s I L E H N m)
    (hf : FreeFor s K V L m) (hc : InCost s K V L m c) (hr : Restore s K V m C)
    (he : Short E s (comb H P) w) (hp : ∀ e ∈ H, Belongs (E ∪ N) (s \ I) (P e))
    (hn : (supports N).card ≤ n) :
    Captured E H (s \ I) P (workPrice ((C+1)*c) n * w) := by
  induction n generalizing N P w with
  | zero =>
    apply captured_zero
    have hx : N = ∅ := by simpa [supports] using hn
    simpa [hx] using hp
  | succ n ih =>
    rcases N.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · apply captured_zero
      simpa using hp
    let D := level N a.1
    have hd := h.deplete hf hc hr (D := D) level_sub (block_level _ _) ⟨a,mem_level.mpr ⟨ha,rfl⟩⟩
      he hp
    have h' := h.sub (show N \ D ⊆ N from sdiff_subset)
    obtain ⟨Q,hQ,hw,hrest⟩ := h'.next he hd
    have hlt : (supports (N \ D)).card ≤ n := Nat.le_of_lt_succ
      ((card_lt_card (level_gone ha)).trans_le hn)
    have hu := ih h' hw hQ hlt
    have hh := hrest.add hu
    rwa [sub_add_cancel,
      show (C+1)*c*w + workPrice ((C+1)*c) n * (w + (C+1)*c*w) =
        workPrice ((C+1)*c) (n+1) * w by rw [workPrice]; ring] at hh

def overCost (s : Finset ι) (C c : ℕ) := workPrice ((C+1)*c) (2^s.card)

lemma Working.finish [Fintype K] (h : Working s I L E H N m)
    (hf : FreeFor s K V L m) (hc : InCost s K V L m c) (hr : Restore s K V m C)
    (he : Short E s (comb H P) w) (hp : ∀ e ∈ H, Belongs (E ∪ N) (s \ I) (P e)) :
    Captured E H (s \ I) P (overCost s C c * w) :=
  h.iterate hf hc hr he hp (supports_le (h.new.mono sdiff_subset Subset.rfl))

end BGFixed.Tensor

end

/-! Restricting the working list to surviving marked rows and low scalar additions. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {P : Coeff ι K V} {H N : SystemEq ι K V} {L : Finset ι → Prop}

lemma survivors_short (hp : Proper s (E ∪ H))
    (hP : Good H s P) (h : Belongs E s (comb H P)) :
    Short (E ∩ A) s (comb (H ∩ A) P) ((E ∪ H) \ A).card := by
  let D := (E ∪ H) \ A
  have hi : E ⊆ E ∩ A ∪ D := by
    intro a he
    by_cases hx : a ∈ A
    · exact mem_union_left _ (mem_inter.mpr ⟨he,hx⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_left _ he,hx⟩)
  have hs : H \ (H ∩ A) ⊆ D := by
    intro a he
    obtain ⟨he,hx⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨mem_union_right _ he,fun hh => hx (mem_inter.mpr ⟨he,hh⟩)⟩
  have hb := comb_belong
    ((hp.1.mono Subset.rfl subset_union_right).mono Subset.rfl
      (sdiff_subset (t := H ∩ A))) (hP.mono sdiff_subset) (.of_sub (hs.trans
        (subset_union_right (s₁ := E ∩ A))))
  refine ⟨D,proper_sub hp sdiff_subset,le_rfl,?_⟩
  have hx := belong_sub (h.extend hi) hb
  rwa [← comb_sdiff P (show H ∩ A ⊆ H from inter_subset_left),add_sub_cancel_left] at hx

lemma survivors_work (hj : j ∈ I) (ht : I ⊂ s) (h2 : 2 ≤ I.card) (ho : OpenAt L j)
    (hp : Proper s (E ∪ H)) (hw : Within L E) (hno : ∀ a ∈ E, ¬ I ⊆ a.1)
    (hd : Disjoint E H) (hh : Block H I) (hg : Proper s G) (hs : Strong G m)
    (ha : A ⊆ G) :
    Working s I L (E ∩ A) (H ∩ A) (core (G \ A) (s \ I)) m := by
  let N := core (G \ A) (s \ I)
  have hne : Disjoint A N := sdiff_disjoint.symm.mono_right core_sub
  have hn : Valid (s \ I) N := core_valid (hg.1.mono Subset.rfl sdiff_subset) _
  have he : E ∩ A ⊆ E ∪ H := inter_subset_left.trans subset_union_left
  have hH : H ∩ A ⊆ E ∪ H := inter_subset_left.trans subset_union_right
  refine ⟨ht,h2,proper_sub hp he,hp.1.mono Subset.rfl hH,hn,
    (hw.sub inter_subset_left).union ?_,hne.mono_left inter_subset_right,
    disjoint_union_left.mpr ⟨hd.mono inter_subset_left inter_subset_left,
      hne.symm.mono_right inter_subset_right⟩,
    hh.sub inter_subset_left,fun _ he => hno _ (mem_inter.mp he).1,hs.sub ?_⟩
  · exact fun a h => ho _ (fun hi => (mem_sdiff.mp ((hn a h).2.1 hi)).2 hj)
  exact union_subset (union_subset (inter_subset_right.trans ha) (core_sub.trans sdiff_subset))
    (inter_subset_right.trans ha)

lemma survivors_mem (hj : I.Nonempty) (hh : Block H I) (ha : A ⊆ E ∪ H)
    (h : Belongs G (s \ I) f) : Belongs ((E ∩ A) ∪ core (G \ A) (s \ I)) (s \ I) f := by
  refine (belong_core (omit_others hh hj h)).extend fun a he => ?_
  obtain ⟨he,hsub⟩ := mem_core.mp he
  obtain ⟨he,hn⟩ := mem_sdiff.mp he
  by_cases hx : a ∈ A
  · exact mem_union_left _ (mem_inter.mpr ⟨(mem_union.mp (ha hx)).resolve_right hn,hx⟩)
  exact mem_union_right _ (mem_core.mpr ⟨mem_sdiff.mpr ⟨he,hx⟩,hsub⟩)

lemma survivors_back (hh : Block H I) (ht : I ⊂ s) (hP : Good H s P)
    (h : Captured (E ∩ A) (H ∩ A) (s \ I) P (m*((E ∪ H) \ A).card)) :
    Captured E H (s \ I) P ((m+1)*((E ∪ H) \ A).card) := by
  have ht' : (s \ I).Nonempty := sdiff_nonempty.mpr ht.2
  have hc := capture_all E ht' (D := H \ A) (P := P)
    (fun _ he => hP.on hh _ (sdiff_subset he))
  have hs : H ⊆ H ∩ A ∪ (H \ A) := by rw [union_comm,sdiff_union_inter]
  have hr := capture_union (h.extend inter_subset_left) hc hs
  apply hr.le
  rw [add_mul,one_mul]
  exact Nat.add_le_add_left (card_le_card (sdiff_subset_sdiff subset_union_right Subset.rfl)) _

end BGFixed.Tensor

end

/-! Independence at a new maximal support by minimizing the cost of its coefficients. -/
noncomputable section
namespace BGFixed.Tensor
open Finset Function Module Chart
open scoped BigOperators Classical

variable {ι K V : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
  {s t u I J : Finset ι} {E F G A B D : SystemEq ι K V} {f g h : (ι → V) → K}
  {e a : Eqn ι K V} {k m n r : ℕ} {i j : ι}

variable {H : SystemEq ι K V} {L : Finset ι → Prop} {b c C M : ℕ}

lemma top_exact [Fintype K] (hR : Ready s K V M b)
    (hr : Restore s K V M C) (hf : FreeFor s K V L M) (hc : InCost s K V L M c)
    (hj : j ∈ I) (h2 : 2 ≤ I.card) (ht : I ⊂ s) (ho : OpenAt L j)
    (hp : Proper s (E ∪ H)) (hw : Within L E) (hno : ∀ a ∈ E, ¬ I ⊆ a.1)
    (hd : Disjoint E H) (hh : Block H I)
    (hs : Strong (E ∪ H) (need s b (overCost s C c+2))) : Tested s E H := by
  intro P hP hcomb
  have hn := sdiff_nonempty.mpr ht.2
  have hex : ∃ v, Captured E H (s \ I) P v := ⟨_,capture_all E hn (hP.on hh)⟩
  obtain ⟨v,hv,hmin⟩ := minimize hex id
  obtain ⟨F,hF,hcF,hcap⟩ := hv
  have hpF := proper_up hF (sdiff_ssubset ht.1 (show I.Nonempty from ⟨j,hj⟩))
  obtain ⟨G,A,hg,hS,hcov,hret,hz,_⟩ := strong_extend hR hp hs (by omega) hpF
  have hx := survivors_work hj ht h2 ho hp hw hno hd hh hg hS hret.now
  have he := survivors_short (A := A) hp hP hcomb
  have hy := hx.finish hf hc hr he fun e hem => survivors_mem ⟨j,hj⟩ hh hret.old
    (hcov.apply ((hcap e (mem_inter.mp hem).1).extend
      (union_subset_union subset_union_left Subset.rfl)))
  have hh' := survivors_back hh ht hP hy
  have hv' := hmin _ hh'
  simp only [id_eq] at hv'
  rw [add_mul,one_mul] at hv'
  rw [add_mul,two_mul] at hz
  have hzero : ((E ∪ H) \ A).card = 0 := by omega
  rw [hzero,mul_zero] at hh'
  intro e hem
  rw [hh _ hem]
  exact hh'.out hem

lemma ready_of_det (h : DetUp ι K V n m C) (hm : m ≤ M) (hc : s.card ≤ n+1) :
    Ready s K V M (C*M+1) := by
  refine ⟨by omega,fun I hi => ⟨C,by omega,?_⟩⟩
  exact (h I (by have := card_lt_card hi; omega)).mono hm le_rfl

lemma escalate [Fintype K] (hdet : DetUp ι K V n m c) (hr : Restore s K V m C)
    (hc : s.card ≤ n+1) (k : ℕ) : ∃ l, k ≤ l ∧ Escalate s K V k l := by
  let b := c * max k m + 1
  let M := max (max k m) (need s b 1)
  let l := need s (c*M+1) (overCost s C (2+3*b^s.card)+2)
  have h₁ : m ≤ M := le_trans (le_max_right _ _) (le_max_left ..)
  have h₂ : k ≤ M := le_trans (le_max_left _ _) (le_max_left ..)
  refine ⟨max k l,le_max_left ..,?_⟩
  intro j I L hj h2 ht hd ho hf E H hp hw hno hdis hh hs
  have hfree := hf.mono (le_max_left k m)
  have hx := inside_of_free (ready_of_det hdet (le_max_right k m) hc) hd ho hfree
  exact top_exact (ready_of_det hdet h₁ hc) (hr.mono h₁) (hf.mono h₂)
    (hx.mono (le_max_right ..)) hj h2 ht ho hp hw hno hdis hh
    (hs.mono Subset.rfl (le_max_right k l))

theorem free_step [Fintype K] (ha : Ample K V) (hm : 1 ≤ m)
    (hdet : DetUp ι K V n m c) (hmark : MarkedUp ι K V n m C)
    (hfree : FreeUp ι K V n m) (hc : s.card ≤ n+1) :
    ∃ M, FreeAt s K V M := by
  rcases s.eq_empty_or_nonempty with rfl|⟨j,hj⟩
  · exact ⟨0,free_small (by simp)⟩
  have h := hfree (s.erase j) (by rw [card_erase_of_mem hj]; omega)
  exact ascend_all hj h (escalate hdet (restore ha hm hdet hmark hc) hc)

end BGFixed.Tensor

end
