import Conjectures.AbelianCayleyHamilton.ProductAndQuotientEngine.Foundation

section


namespace HamTorus
open AddSubgroup

variable {A : Type} [AddCommGroup A]

abbrev row (a : A) := QuotientAddGroup.mk' (zmultiples a)
noncomputable def width (a b : A) := addOrderOf (row a b)

@[simp] lemma row_self (a : A) : row a a = 0 :=
  (QuotientAddGroup.eq_zero_iff a).mpr (mem_zmultiples a)

lemma row_eq {a x y : A} : row a x = row a y ↔ ∃ i : ℤ, i • a = y - x := by
  rw [eq_comm,← sub_eq_zero,← map_sub]
  exact (QuotientAddGroup.eq_zero_iff (N := zmultiples a) (y-x)).trans mem_zmultiples_iff

lemma row_eq_min {a b : A} {i j : ℕ} (hi : i < width a b) (hj : j < width a b) :
    i • row a b = j • row a b ↔ i = j :=
  ⟨fun h => (nsmul_eq_nsmul_iff_modEq.mp h).eq_of_lt_of_lt hi hj,by rintro rfl; rfl⟩

lemma width_pos [Fintype A] (a b : A) : 0 < width a b := addOrderOf_pos _

def Spans (a b : A) : Prop := ∀ x, ∃ i j : ℤ, x = i • a + j • b

lemma Spans.symm {a b : A} (h : Spans a b) : Spans b a := by
  intro x
  obtain ⟨i,j,e⟩ := h x
  exact ⟨j,i,e.trans (add_comm _ _)⟩

lemma spans_iff {a b : A} :
    Spans a b ↔ zmultiples (row a b) = ⊤ := by
  constructor
  · intro h
    rw [eq_top_iff]
    intro q _
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (zmultiples a) q
    obtain ⟨i,j,e⟩ := h x
    rw [mem_zmultiples_iff]
    refine ⟨j,?_⟩
    change _ = row a x
    rw [e,map_add,map_zsmul,map_zsmul,row_self,smul_zero,zero_add]
  · intro h x
    have hx : row a x ∈ zmultiples (row a b) := by rw [h]; trivial
    obtain ⟨j,hj⟩ := mem_zmultiples_iff.mp hx
    rw [←map_zsmul] at hj
    obtain ⟨i,hi⟩ := row_eq.mp hj
    exact ⟨i,j,(eq_sub_iff_add_eq.mp hi).symm⟩

lemma Spans.width_eq [Fintype A] {a b : A} (h : Spans a b) :
    width a b = Nat.card (A ⧸ zmultiples a) :=
  addOrderOf_eq_card_of_zmultiples_eq_top (spans_iff.mp h)

lemma Spans.card_eq [Fintype A] {a b : A} (h : Spans a b) :
    Nat.card A = width a b * addOrderOf a := by
  rw [h.width_eq,←Nat.card_zmultiples]
  exact card_eq_card_quotient_mul_card_addSubgroup _

lemma Spans.width_le [Fintype A] {a b : A} (_h : Spans a b) : width a b ≤ addOrderOf b := by
  apply Nat.le_of_dvd (addOrderOf_pos b)
  apply addOrderOf_dvd_of_nsmul_eq_zero
  rw [←map_nsmul,addOrderOf_nsmul_eq_zero,map_zero]

lemma Spans.width_step [Fintype A] {a b : A} (h : Spans a b) (hn : 3 ≤ addOrderOf a)
    (hd : width b a ≤ 2) : width a b • b ≠ 0 := by
  intro hz
  have h' : addOrderOf b ≤ width a b :=
    Nat.le_of_dvd (width_pos a b) (addOrderOf_dvd_of_nsmul_eq_zero hz)
  have he := h.width_le.antisymm h'
  have hcard := h.card_eq.symm.trans h.symm.card_eq
  rw [←he,mul_comm (width b a)] at hcard
  have := Nat.eq_of_mul_eq_mul_left (width_pos a b) hcard
  omega

lemma translate_zsmul (f : A → ℤ) (a : A) (h : ∀ x, f (x+a) = f x)
    (x : A) (k : ℤ) : f (x + k • a) = f x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [add_smul,one_zsmul,← add_assoc,h]
    exact ih
  | pred i ih =>
    rw [sub_smul,one_zsmul,←add_sub_assoc]
    rw [← h (x + -(i : ℤ) • a - a),sub_add_cancel]
    exact ih

lemma equal_on_rows {a : A} {f : A → ℤ} (h : ∀ x, f (x+a) = f x)
    {x y : A} (he : row a x = row a y) : f x = f y := by
  obtain ⟨i,hi⟩ := row_eq.mp he
  have := translate_zsmul f a h x i
  rw [hi,add_sub_cancel] at this
  exact this.symm

lemma constant_rows [Fintype A] {a b : A} {f : A → ℤ} (hspan : Spans a b)
    (h : ∀ x, f (x+a) = f x)
    (hs : ∀ i : ℕ, i+1 < width a b → f ((i+1) • b) = f (i • b)) :
    ∀ x, f x = f 0 := by
  have hnat (i : ℕ) (hi : i < width a b) : f (i • b) = f 0 := by
    induction i with
    | zero => simp
    | succ i ih => exact (hs i hi).trans (ih (by omega))
  intro x
  obtain ⟨i,j,hx⟩ := hspan x
  let r : ℕ := (j % ↑(width a b)).toNat
  have hw : 0 < (width a b : ℤ) := by exact_mod_cast width_pos a b
  have h0 := Int.emod_nonneg j hw.ne'
  have h1 := Int.emod_lt_of_pos j hw
  have hr : r < width a b := by unfold r; omega
  apply Eq.trans _ (hnat r hr)
  apply equal_on_rows h
  rw [hx,map_add,map_zsmul,map_zsmul,row_self,smul_zero,zero_add,map_nsmul]
  rw [←Nat.cast_smul_eq_nsmul ℤ]
  unfold r
  rw [Int.toNat_of_nonneg h0,Int.emod_def,sub_smul,mul_smul]
  change _ = _ - (↑(addOrderOf (row a b)) : ℤ) • _
  rw [smul_comm, Nat.cast_smul_eq_nsmul, addOrderOf_nsmul_eq_zero,smul_zero,sub_zero]

end HamTorus

end

section


namespace HamTorus

variable {A : Type} [AddCommGroup A] {a b : A} {S : Finset A}

structure Directions (a b : A) : Prop where
  a0 : a ≠ 0
  b0 : b ≠ 0
  a2 : a ≠ -a
  b2 : b ≠ -b
  ab : a ≠ b
  anb : a ≠ -b

lemma Directions.flip (d : Directions a b) : Directions b a :=
  ⟨d.b0,d.a0,d.b2,d.a2,d.ab.symm,fun h => d.anb (by rw [h,neg_neg])⟩

lemma nondegenerate {u : A} (h : 3 ≤ addOrderOf u) : u ≠ 0 ∧ u ≠ -u := by
  constructor
  · rintro rfl
    simp at h
  · intro he
    have hz : (2:ℕ) • u = 0 := by rw [two_nsmul,← eq_neg_iff_add_eq_zero]; exact he
    have := Nat.le_of_dvd (by decide : 0 < 2) (addOrderOf_dvd_of_nsmul_eq_zero hz)
    omega

lemma mkDirections (ha : 3 ≤ addOrderOf a) (hb : 3 ≤ width a b) : Directions a b := by
  obtain ⟨ha0,ha2⟩ := nondegenerate ha
  obtain ⟨hb0,hb2⟩ := nondegenerate (u:=row a b) hb
  refine ⟨ha0,fun e => hb0 (by rw [e,map_zero]),ha2,?_,?_,?_⟩
  · intro h
    exact hb2 (by conv_lhs => rw [h,map_neg])
  · intro h
    exact hb0 (by rw [←h,row_self])
  · intro h
    exact hb0 (by rw [show b = -a by rw [h,neg_neg],map_neg,row_self,neg_zero])

def Apart (a : A) (S : Finset A) : Prop := ∀ s ∈ S, s+a ∉ S

lemma Apart.prev (h : Apart a S) (x : A) (hx : x ∈ S) : x-a ∉ S := by
  intro hu
  exact h _ hu (by rw [sub_add_cancel]; exact hx)

def exchange (a b : A) (S : Finset A) : SimpleGraph A :=
  SimpleGraph.fromRel fun x y =>
    (y = x+a ∧ x ∉ S ∧ x-b ∉ S) ∨ (y = x+b ∧ (x ∈ S ∨ x-a ∈ S))

lemma adj_iff (d : Directions a b) (x y : A) :
    (exchange a b S).Adj x y ↔
      (y = x+a ∧ x ∉ S ∧ x-b ∉ S) ∨
      (y = x-a ∧ x-a ∉ S ∧ x-a-b ∉ S) ∨
      (y = x+b ∧ (x ∈ S ∨ x-a ∈ S)) ∨
      (y = x-b ∧ (x-b ∈ S ∨ x-a-b ∈ S)) := by
  rw [exchange,SimpleGraph.fromRel_adj]
  have h1 : x = y+a ↔ y = x-a := by rw [eq_sub_iff_add_eq,eq_comm]
  have h2 : x = y+b ↔ y = x-b := by rw [eq_sub_iff_add_eq,eq_comm]
  have hp : y = x+a → x ≠ y := by rintro rfl; simpa [sub_eq_add_neg] using d.a0
  have hq : y = x+b → x ≠ y := by rintro rfl; simpa [sub_eq_add_neg] using d.b0
  have hm : y = x-a → x ≠ y := by rintro rfl; simpa [sub_eq_add_neg] using d.a0
  have hn : y = x-b → x ≠ y := by rintro rfl; simpa [sub_eq_add_neg] using d.b0
  have ht : x-b-a = x-a-b := by abel
  rw [h1,h2]
  grind

lemma two (d : Directions a b) (ha : Apart a S) (hb : Apart b S) :
    HamDecomp.Two (exchange a b S) := by
  intro x
  have h1 := ha.prev x
  have h2 := hb.prev x
  have h3 := hb.prev (x-a)
  have h4 := ha.prev (x-b)
  rw [show x-b-a = x-a-b by abel] at h4
  have ha2 : x+a ≠ x-a := by simpa [sub_eq_add_neg] using d.a2
  have hb2 : x+b ≠ x-b := by simpa [sub_eq_add_neg] using d.b2
  have hab : x+a ≠ x+b := by simpa using d.ab
  have hanb : x+a ≠ x-b := by simpa [sub_eq_add_neg] using d.anb
  have hnab : x-a ≠ x+b := by simpa [sub_eq_add_neg] using d.flip.anb.symm
  have hnanb : x-a ≠ x-b := by simpa [sub_eq_add_neg] using d.ab
  by_cases h0 : x ∈ S
  · have ha0 := h1 h0
    have hb0 := h2 h0
    by_cases h : x-a-b ∈ S
    · exact ⟨_,_,hb2,by simp [adj_iff d,h0,h,ha0,hb0]⟩
    · exact ⟨_,_,hnab,by simp [adj_iff d,h0,h,ha0,hb0]⟩
  · by_cases hx : x-a ∈ S
    · have h := h3 hx
      by_cases hy : x-b ∈ S
      · exact ⟨_,_,hb2,by simp [adj_iff d,h0,hx,hy,h]⟩
      · exact ⟨_,_,hab,by simp [adj_iff d,h0,hx,hy,h]⟩
    · by_cases hy : x-b ∈ S
      · have h := h4 hy
        exact ⟨_,_,hnanb,by simp [adj_iff d,h0,hx,hy,h]⟩
      · by_cases h : x-a-b ∈ S
        · exact ⟨_,_,hanb,by simp [adj_iff d,h0,hx,hy,h]⟩
        · exact ⟨_,_,ha2,by simp [adj_iff d,h0,hx,hy,h]⟩

lemma cover (d : Directions a b) (x y : A) :
    (SimpleGraph.addCayley ({a,-a,b,-b} : Set A)).Adj x y ↔
      (exchange a b S).Adj x y ∨ (exchange b a S).Adj x y := by
  have he (u : A) : -x+y = u ↔ y = x+u := by rw [neg_add_eq_iff_eq_add]
  have hr (u : A) : -y+x = u ↔ y = x-u := by
    rw [neg_add_eq_iff_eq_add,eq_sub_iff_add_eq,eq_comm]
  rw [SimpleGraph.addCayley_adj,adj_iff d,adj_iff d.flip,show x-b-a=x-a-b by abel]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,he,hr,sub_neg_eq_add,← sub_eq_add_neg]
  have hp : y = x+a → x ≠ y := by rintro rfl; simpa [sub_eq_add_neg] using d.a0
  have hq : y = x+b → x ≠ y := by rintro rfl; simpa [sub_eq_add_neg] using d.b0
  have hm : y = x-a → x ≠ y := by rintro rfl; simpa [sub_eq_add_neg] using d.a0
  have hn : y = x-b → x ≠ y := by rintro rfl; simpa [sub_eq_add_neg] using d.b0
  grind

lemma disjoint (d : Directions a b) (x y : A) :
    (exchange a b S).Adj x y → ¬ (exchange b a S).Adj x y := by
  rw [adj_iff d,adj_iff d.flip,show x-b-a=x-a-b by abel]
  have ha2 : x+a ≠ x-a := by simpa [sub_eq_add_neg] using d.a2
  have hb2 : x+b ≠ x-b := by simpa [sub_eq_add_neg] using d.b2
  have hab : x+a ≠ x+b := by simpa using d.ab
  have hanb : x+a ≠ x-b := by simpa [sub_eq_add_neg] using d.anb
  have hnab : x-a ≠ x+b := by simpa [sub_eq_add_neg] using d.flip.anb.symm
  have hnanb : x-a ≠ x-b := by simpa [sub_eq_add_neg] using d.ab
  grind

structure Respects (a b : A) (S : Finset A) (f : A → ℤ) : Prop where
  same : ∀ x, x ∉ S → x-b ∉ S → f (x+a) = f x
  switched : ∀ s ∈ S, f (s+b) = f s ∧ f (s+b+a) = f (s+a)

lemma connected_of_constant (d : Directions a b)
    (h : ∀ f, Respects a b S f → ∀ x, f x = f 0) : (exchange a b S).Connected := by
  classical
  constructor
  intro u v
  let H := exchange a b S
  let f : A → ℤ := fun x => if H.Reachable u x then 1 else 0
  have he (x y : A) (hxy : H.Adj x y) : f y = f x := by
    have hn : H.Reachable u x ↔ H.Reachable u y :=
      ⟨fun h => h.trans hxy.reachable, fun h => h.trans hxy.reachable.symm⟩
    simp [f,hn]
  have hf : Respects a b S f := by
    constructor
    · intro x hx hy
      exact he _ _ ((adj_iff d _ _).mpr (.inl ⟨rfl,hx,hy⟩))
    · intro s hs
      refine ⟨he _ _ ((adj_iff d _ _).mpr (.inr (.inr (.inl ⟨rfl,.inl hs⟩)))),?_⟩
      rw [show s+b+a = s+a+b by abel]
      exact he _ _ ((adj_iff d _ _).mpr (.inr (.inr (.inl ⟨rfl,.inr (by simpa using hs)⟩))))
  have hs := (h f hf v).trans (h f hf u).symm
  have hr : H.Reachable u u := .rfl
  simpa [f,hr] using hs

end HamTorus

end

section


namespace HamTorus
open Finset
noncomputable section
open Classical
variable {A : Type} [AddCommGroup A] {a b : A} {S : Finset A} {f : A → ℤ}

def changeAt (a : A) (S : Finset A) (f : A → ℤ) (x : A) :=
  if x ∈ S then f (x+a) - f x else 0

lemma difference (hf : Respects a b S f) (hb : Apart b S) (x : A) :
    f (x+a) - f x = changeAt a S f x + changeAt a S f (x-b) := by
  by_cases h : x ∈ S
  · simp [changeAt,h,hb.prev x h]
  by_cases h' : x-b ∈ S
  · have he := hf.switched (x-b) h'
    rw [sub_add_cancel] at he
    simp [changeAt,h,h',he]
  simp [changeAt,h,h',hf.same x h h']

def weight (a : A) (S : Finset A) (f : A → ℤ) (y : A ⧸ AddSubgroup.zmultiples a) :=
  ∑ x ∈ S, if row a x = y then f (x+a) - f x else 0

variable [Fintype A]

lemma weight_all (y : A ⧸ AddSubgroup.zmultiples a) :
    weight a S f y = ∑ x : A, if row a x = y then changeAt a S f x else 0 := by
  unfold weight
  have h (x : A) : (if row a x = y then changeAt a S f x else 0) =
      if x ∈ S then if row a x = y then f (x+a)-f x else 0 else 0 := by
    by_cases hx : x ∈ S <;> simp only [changeAt] <;> split_ifs <;> grind
  simp_rw [h]
  rw [sum_ite_mem,univ_inter]

lemma balance (hf : Respects a b S f) (hb : Apart b S)
    (y : A ⧸ AddSubgroup.zmultiples a) :
    weight a S f (y + row a b) = -weight a S f y := by
  let z := y + row a b
  have ht : (∑ x : A, if row a x = z then f (x+a) else 0) =
      ∑ x : A, if row a x = z then f x else 0 := by
    apply Fintype.sum_equiv (Equiv.addRight a)
    intro x
    simp only [Equiv.coe_addRight,map_add,row_self,add_zero]
  have h0 : (∑ x : A, if row a x = z then f (x+a)-f x else 0) = 0 := by
    rw [←sub_eq_zero,←sum_sub_distrib] at ht
    refine Eq.trans ?_ ht
    apply sum_congr rfl
    intro x _
    split_ifs <;> simp
  have hshift : (∑ x : A, if row a x = z then changeAt a S f (x-b) else 0) =
      weight a S f y := by
    rw [weight_all]
    symm
    apply Fintype.sum_equiv (Equiv.addRight b)
    intro x
    simp only [z,Equiv.coe_addRight,map_add,add_left_inj,add_sub_cancel_right]
  rw [eq_neg_iff_add_eq_zero,←hshift,weight_all,←sum_add_distrib]
  refine Eq.trans ?_ h0
  apply sum_congr rfl
  intro x _
  dsimp only [z]
  split_ifs <;> simp only [difference hf hb,add_zero]

structure OddCap (m n : ℕ) : Prop where
  pos : 0 < m
  odd : Odd m
  le : m ≤ n
  cover : n ≤ m+1

lemma weight_zero {m : ℕ} (hm : OddCap m (width a b))
    (hf : Respects a b S f) (hb : Apart b S)
    (hcover : ∀ x ∈ S, f (x+a) ≠ f x → ∃ i : ℕ, i < m ∧ row a x = i • row a b)
    (i : ℕ) : weight a S f (i • row a b) = 0 := by
  have hp (j : ℕ) :
      weight a S f (j • row a b) = (-1:ℤ)^j * weight a S f 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [succ_nsmul,balance hf hb,ih,pow_succ]
      ring
  have hw := hp m
  rw [hm.odd.neg_one_pow,neg_one_mul] at hw
  have h0 : weight a S f 0 = 0 := by
    rcases hm.le.eq_or_lt with e|e
    · have hs : m • row a b = 0 := by rw [e]; exact addOrderOf_nsmul_eq_zero _
      rw [hs] at hw
      omega
    · have hz : weight a S f (m • row a b) = 0 := by
        apply sum_eq_zero
        intro x hx
        by_cases hx0 : f (x+a) = f x
        · simp [hx0]
        obtain ⟨k,hk,he⟩ := hcover x hx hx0
        rw [he,ite_eq_right (fun h => hk.ne ((row_eq_min (hk.trans e) e).mp h))]
      omega
  rw [hp,h0,mul_zero]

omit [Fintype A] in
lemma isolated_zero {x : A} (hx : x ∈ S) (hw : weight a S f (row a x) = 0)
    (hother : ∀ z ∈ S, z ≠ x → row a z = row a x → f (z+a) = f z) :
    f (x+a) = f x := by
  unfold weight at hw
  rw [sum_eq_single_of_mem x hx,ite_eq_left rfl,sub_eq_zero] at hw
  · exact hw
  · intro z hz hn
    split
    · exact sub_eq_zero.mpr (hother z hz hn ‹_›)
    · rfl

end
end HamTorus

end

section


namespace HamTorus
open Finset
noncomputable section
open Classical

structure Plan {A : Type} [AddCommGroup A] (a b : A) where
  m : ℕ
  c : ℕ
  L : ℕ
  hm : OddCap m (width a b)
  hc : OddCap c (width b a)
  he : Even L
  hsum : m = L + c
  ha : 3 ≤ addOrderOf a
  hn : 3 ≤ width a b
  hspan : Spans a b

namespace Plan
variable {A : Type} [AddCommGroup A] {a b : A} (t : Plan a b)

def col (i : ℕ) := if i < t.L then i % 2 else i-t.L
def point (i : ℕ) := i • b + t.col i • a
def sites := (range t.m).image t.point

include t in
lemma directions : Directions a b := mkDirections t.ha t.hn

lemma col_prefix {i : ℕ} (h : i ≤ t.L) : t.col i = i % 2 := by
  have := Nat.even_iff.mp t.he
  unfold col
  split <;> omega

lemma col_tail (i : ℕ) : t.col (t.L+i) = i := by simp [col]

@[simp] lemma col_zero : t.col 0 = 0 := t.col_prefix (Nat.zero_le _)

@[simp] lemma point_zero : t.point 0 = 0 := by simp [point]

lemma point_prefix {i : ℕ} (hi : i ≤ t.L) : t.point i = i • b + (i % 2) • a := by
  rw [point,t.col_prefix hi]

lemma point_tail (i : ℕ) : t.point (t.L+i) = (t.L+i) • b + i • a := by rw [point,col_tail]

@[simp] lemma point_L : t.point t.L = t.L • b := by simpa using t.point_tail 0

lemma point_mem {i : ℕ} (hi : i < t.m) : t.point i ∈ t.sites :=
  mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩

@[simp] lemma zero_mem : 0 ∈ t.sites := by simpa using t.point_mem t.hm.pos

lemma site {s : A} (hs : s ∈ t.sites) : ∃ i < t.m, t.point i = s := by
  obtain ⟨i,hi,e⟩ := mem_image.mp hs
  exact ⟨i,mem_range.mp hi,e⟩

lemma L_lt : t.L < t.m := by have := t.hsum; have := t.hc.pos; omega

lemma row_point (i : ℕ) : row a (t.point i) = i • row a b := by
  rw [point,map_add,map_nsmul,map_nsmul,row_self,smul_zero,add_zero]

lemma column_point (i : ℕ) : row b (t.point i) = t.col i • row b a := by
  rw [point,map_add,map_nsmul,map_nsmul,row_self,smul_zero,zero_add]

lemma row_inj {x y : A} (hx : x ∈ t.sites) (hy : y ∈ t.sites)
    (he : row a x = row a y) : x = y := by
  obtain ⟨i,hi,rfl⟩ := t.site hx
  obtain ⟨j,hj,rfl⟩ := t.site hy
  rw [row_point,row_point,row_eq_min (hi.trans_le t.hm.le) (hj.trans_le t.hm.le)] at he
  rw [he]

lemma apart_a : Apart a t.sites := by
  intro x hx hy
  have he := t.row_inj hx hy (by rw [map_add,row_self,add_zero])
  exact t.directions.a0 (by simpa using he)

lemma col_ne {i : ℕ} (_hi : i+1 < t.m) : t.col i ≠ t.col (i+1) := by
  by_cases h : i < t.L
  · rw [t.col_prefix h.le,t.col_prefix h]
    omega
  unfold col
  rw [ite_eq_right h,ite_eq_right (by omega : ¬i+1<t.L)]
  omega

variable [Fintype A]

lemma col_small {i : ℕ} (hi : i < t.m) : t.col i < addOrderOf a := by
  have := t.ha
  have := t.hsum
  have := t.hc.le.trans t.hspan.symm.width_le
  unfold col
  split <;> omega

lemma apart_b : Apart b t.sites := by
  intro x hx hy
  obtain ⟨i,hi,rfl⟩ := t.site hx
  obtain ⟨j,hj,he⟩ := t.site hy
  have hr := congrArg (row a) he
  rw [map_add,row_point,row_point,← succ_nsmul] at hr
  have hj' := hj.trans_le t.hm.le
  rcases lt_or_eq_of_le (show i+1 ≤ width a b from Nat.le_trans hi t.hm.le) with hi'|hi'
  · have e := (row_eq_min hj' hi').mp hr
    subst j
    rw [point,point,succ_nsmul,add_right_comm (i • b) b] at he
    have hk : t.col (i+1) • a = t.col i • a := add_left_cancel (add_right_cancel he)
    exact t.col_ne hj ((nsmul_eq_nsmul_iff_modEq.mp hk.symm).eq_of_lt_of_lt
      (t.col_small hi) (t.col_small hj))
  · rw [hi',show width a b • row a b = 0 from addOrderOf_nsmul_eq_zero _] at hr
    have hzero : j = 0 := (row_eq_min hj' (width_pos a b)).mp (by simpa using hr)
    subst j
    rw [point_zero,point,add_right_comm,←succ_nsmul,hi'] at he
    have hm := t.hm.le
    have hl := t.L_lt
    have hsum := t.hsum
    have hiL : i = t.L+(t.c-1) := by omega
    rw [hiL,col_tail] at he
    have hcol := congrArg (row b) he
    rw [map_zero,map_add,map_nsmul,map_nsmul,row_self,smul_zero,zero_add] at hcol
    have hc := t.hc.le
    have hc' : t.c-1 = 0 := (row_eq_min (by omega : t.c-1 < width b a)
      (width_pos b a)).mp (by simpa using hcol.symm)
    rw [hc',zero_smul,add_zero] at he
    exact t.hspan.width_step t.ha (by have := t.hc.cover; omega) he.symm

lemma horizontal : (exchange a b t.sites).Connected := by
  apply connected_of_constant t.directions
  intro f hf
  have hz := weight_zero t.hm hf t.apart_b (by
    intro x hx _
    obtain ⟨i,hi,rfl⟩ := t.site hx
    exact ⟨i,hi,t.row_point i⟩)
  have hs (s : A) (hmem : s ∈ t.sites) : f (s+a) = f s := by
    have hw : weight a t.sites f (row a s) = 0 := by
      obtain ⟨i,_,rfl⟩ := t.site hmem
      rw [row_point]
      exact hz i
    exact isolated_zero hmem hw (fun z hm hn he => (hn (t.row_inj hm hmem he)).elim)
  have hchange (x : A) : changeAt a t.sites f x = 0 := by
    unfold changeAt
    split
    · exact sub_eq_zero.mpr (hs x ‹_›)
    · rfl
  have h (x : A) : f (x+a) = f x := by
    rw [←sub_eq_zero,difference hf t.apart_b,hchange,hchange,add_zero]
  apply constant_rows t.hspan h
  intro i hi
  have hmem := t.point_mem (by have := t.hm.cover; omega : i < t.m)
  calc
    _ = f (t.point i+b) := equal_on_rows h (by rw [map_add,map_nsmul,row_point,succ_nsmul])
    _ = f (t.point i) := (hf.switched _ hmem).1
    _ = _ := equal_on_rows h (by rw [row_point,map_nsmul])

end Plan
end
end HamTorus

end

section


namespace HamTorus.Plan
open Finset
noncomputable section
open Classical
variable {A : Type} [AddCommGroup A] {a b : A} (t : Plan a b) {g : A → ℤ}

lemma free_vertical (hg : Respects b a t.sites g) {x : A} {i : ℕ}
    (hi : i < t.m) (hx : row a x = i • row a b)
    (h0 : x ≠ t.point i) (h1 : x-a ≠ t.point i) : g (x+b) = g x := by
  have hm := t.point_mem hi
  apply hg.same
  · exact fun h => h0 (t.row_inj h hm (hx.trans (t.row_point i).symm))
  · exact fun h => h1 (t.row_inj h hm (by rw [map_sub,row_self,sub_zero,hx,row_point]))

lemma tri (hg : Respects b a t.sites g) {i : ℕ} (hi : 0 < i) (hiL : i ≤ t.L) :
    g (i • b+a) = g (i • b) ∧ g (i • b+a+a) = g (i • b) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have h1 := (hg.switched _ (t.point_mem (hiL.trans_lt t.L_lt))).1
  have h2 := (hg.switched _ (t.point_mem (show i < t.m by have := t.L_lt; omega))).2
  rw [t.point_prefix hiL] at h1
  rw [t.point_prefix (show i ≤ t.L by omega)] at h2
  have hba : ∀ x : A, x+a+b = x+b+a := fun x => by abel
  by_cases hi0 : i % 2=0
  · rw [show (i+1) % 2=1 by omega,one_smul] at h1
    rw [hi0,zero_smul,add_zero,hba,← succ_nsmul] at h2
    exact ⟨h2,h1.trans h2⟩
  · rw [show (i+1) % 2=0 by omega,zero_smul,add_zero] at h1
    rw [show i % 2=1 by omega,one_smul,hba,hba (i • b),←succ_nsmul] at h2
    exact ⟨h1,h2.trans h1⟩

lemma outside_even (hg : Respects b a t.sites g) {i : ℕ} (hi : i ≤ t.L) (h0 : i % 2=0) :
    g ((i+1) • b+a+a) = g (i • b+a+a) := by
  rw [succ_nsmul,show i • b+b+a+a=i • b+a+a+b by abel]
  apply t.free_vertical hg (hi.trans_lt t.L_lt)
  · rw [map_add,map_add,map_nsmul,row_self,add_zero,add_zero]
  · rw [point_prefix t hi,h0,zero_smul,add_zero,add_assoc]
    intro h
    have he : a+a=0 := (by simpa using h)
    exact t.directions.a2 (eq_neg_iff_add_eq_zero.mpr he)
  · rw [point_prefix t hi,h0,zero_smul,add_zero,add_sub_cancel_right]
    simpa using t.directions.a0

lemma outside_odd (hg : Respects b a t.sites g) {i : ℕ} (hi : i ≤ t.L) (h1 : i % 2=1) :
    g ((i+1) • b) = g (i • b) := by
  rw [succ_nsmul]
  apply t.free_vertical hg (hi.trans_lt t.L_lt)
  · rw [map_nsmul]
  · rw [point_prefix t hi,h1,one_smul]
    simpa using t.directions.a0
  · rw [point_prefix t hi,h1,one_smul,sub_eq_add_neg]
    simpa using t.directions.a2.symm

lemma middle (hg : Respects b a t.sites g) {i : ℕ} (hi : 0 < i) (hiL : i ≤ t.L) :
    g (i • b) = g (a+a) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hi0 : i % 2=0
    · rw [←(t.tri hg hi hiL).2,t.outside_even hg (by omega) hi0]
      by_cases hiz : i=0
      · simp [hiz]
      · rw [(t.tri hg (by omega : 0 < i) (by omega)).2]
        exact ih (by omega) (by omega)
    · rw [t.outside_odd hg (by omega) (by omega)]
      exact ih (by omega) (by omega)

lemma interior (hg : Respects b a t.sites g) {i : ℕ} (hi : 0 < i) (hiL : i < t.L) :
    g (t.point i+b) = g (t.point i) := by
  rw [t.point_prefix hiL.le]
  by_cases h0 : i % 2=0
  · rw [h0,zero_smul,add_zero,←succ_nsmul,
      t.middle hg (by omega : 0 < i+1) hiL,t.middle hg hi hiL.le]
  · rw [show i % 2=1 by omega,one_smul,add_right_comm,←succ_nsmul,
      (t.tri hg (by omega : 0 < i+1) hiL).1,(t.tri hg hi hiL.le).1,
      t.middle hg (by omega : 0 < i+1) hiL,t.middle hg hi hiL.le]

lemma active_col (hg : Respects b a t.sites g) {i : ℕ} (hi : i < t.m)
    (he : g (t.point i+b) ≠ g (t.point i)) :
    t.col i < t.c ∧ (i = 0 ∨ t.L ≤ i) := by
  by_cases hz : i=0
  · subst i
    exact ⟨by rw [col_zero]; exact t.hc.pos,.inl rfl⟩
  have hL : t.L ≤ i := le_of_not_gt (fun h => he (t.interior hg (by omega) h))
  rw [col,ite_eq_right (not_lt.mpr hL)]
  exact ⟨by have := t.hsum; omega,.inr hL⟩

variable [Fintype A]

lemma col_zero_sum (hg : Respects b a t.sites g) (i : ℕ) :
    weight b t.sites g (i • row b a) = 0 := by
  apply weight_zero t.hc hg t.apart_a _ i
  intro x hx he
  obtain ⟨k,hk,rfl⟩ := t.site hx
  exact ⟨t.col k,(t.active_col hg hk he).1,t.column_point k⟩

lemma active_mem (hg : Respects b a t.sites g) {s : A} (hs : s ∈ t.sites)
    (hne : g (s+b) ≠ g s) : s = 0 ∨ s = t.L • b := by
  obtain ⟨i,hi,rfl⟩ := t.site hs
  obtain ⟨hci,h0|hL⟩ := t.active_col hg hi hne
  · left
    rw [h0,point_zero]
  by_cases hil : i=t.L
  · right
    rw [hil,point_L]
  exfalso
  apply hne
  have hws : weight b t.sites g (row b (t.point i)) = 0 := by
    rw [column_point]
    exact t.col_zero_sum hg _
  apply isolated_zero hs hws
  intro z hz hzi he
  by_contra hz'
  obtain ⟨j,hj,rfl⟩ := t.site hz
  obtain ⟨hcj,hj'⟩ := t.active_col hg hj hz'
  rw [column_point,column_point,row_eq_min (hcj.trans_le t.hc.le)
    (hci.trans_le t.hc.le)] at he
  rw [show t.col i = i-t.L by simp [col,not_lt.mpr hL]] at he
  rcases hj' with rfl|hLj
  · rw [col_zero] at he
    omega
  · rw [col,ite_eq_right (not_lt.mpr hLj)] at he
    exact hzi (congrArg t.point (by omega))

end
end HamTorus.Plan

end

section


namespace HamTorus.Plan
open Finset
noncomputable section
open Classical
variable {A : Type} [AddCommGroup A] {a b : A} (t : Plan a b) {g : A → ℤ}

def spike (b : A) (g : A → ℤ) (x : A) : ℤ := if x = 0 then g b - g 0 else 0

def patch (g : A → ℤ) (x : A) : ℤ :=
  ∑ i ∈ range t.L, spike b g (x - (i+1) • b)

def repair (g : A → ℤ) (x : A) := g x - t.patch g x - t.patch g (x-a)

lemma patch_shift (x : A) : t.patch g (x+b) - t.patch g x =
    spike b g x - spike b g (x-t.L • b) := by
  unfold patch
  have hs (i : ℕ) : x+b-(i+1) • b = x-i • b := by rw [succ_nsmul]; abel
  simp_rw [hs]
  rw [← neg_sub,←sum_sub_distrib]
  have hh := sum_range_sub (fun i : ℕ => spike b g (x-i • b)) t.L
  simpa only [zero_smul,sub_zero,neg_sub] using congrArg Neg.neg hh

lemma patch_zero {i : ℕ} (hi : i < t.m) (hi' : i = 0 ∨ t.L < i) {x : A}
    (hx : row a x = i • row a b) : t.patch g x = 0 := by
  apply sum_eq_zero
  intro j hj
  have hj' := mem_range.mp hj
  unfold spike
  apply ite_eq_right
  intro he
  rw [sub_eq_zero] at he
  rw [he,map_nsmul] at hx
  have hj1 : j+1 < width a b := Nat.lt_of_le_of_lt hj' (t.L_lt.trans_le t.hm.le)
  have := (row_eq_min hj1 (hi.trans_le t.hm.le)).mp hx
  omega

lemma repair_eq {i : ℕ} (hi : i < t.m) (hi' : i = 0 ∨ t.L < i) {x : A}
    (hx : row a x = i • row a b) : t.repair g x = g x := by
  have hx' : row a (x-a) = i • row a b := by rw [map_sub,row_self,sub_zero,hx]
  rw [repair,t.patch_zero hi hi' hx,t.patch_zero hi hi' hx',sub_zero,sub_zero]

lemma repair_base {x : A} (hx : row a x = 0) : t.repair g x = g x :=
  t.repair_eq t.hm.pos (.inl rfl) (by rw [zero_smul,hx])

variable [Fintype A]

lemma endpoint (hg : Respects b a t.sites g) (x : A) :
    changeAt b t.sites g x = spike b g x - spike b g (x-t.L • b) := by
  have h0 : weight b t.sites g 0 = 0 := by simpa using t.col_zero_sum hg 0
  have hL : t.L • b ∈ t.sites := by simpa using t.point_mem t.L_lt
  have hrest (z : A) (hz : z ∈ t.sites) (hn : z ≠ 0) (hn' : z ≠ t.L • b) :
      g (z+b) = g z := by
    by_contra h
    exact hn' ((t.active_mem hg hz h).resolve_left hn)
  by_cases hl : t.L • b = 0
  · have hh : g (0+b) = g 0 := by
      apply isolated_zero t.zero_mem (by rw [map_zero]; exact h0)
      intro y hy hy0 _
      exact hrest y hy hy0 (by rwa [hl])
    rw [hl,sub_zero,sub_self,changeAt]
    split
    · rename_i hx
      apply sub_eq_zero.mpr
      by_cases hx0 : x=0
      · rwa [hx0]
      exact hrest x hx hx0 (by rwa [hl])
    · rfl
  have hsum : (g (t.L • b+b)-g (t.L • b)) + (g b - g 0) = 0 := by
    unfold weight at h0
    rw [←sum_erase_add _ _ t.zero_mem] at h0
    rw [sum_eq_single_of_mem (t.L • b) (mem_erase.mpr ⟨hl,hL⟩)] at h0
    · simpa only [map_nsmul,row_self,smul_zero,map_zero,ite_true,zero_add] using h0
    · intro z hz hn
      obtain ⟨hne,hmem⟩ := mem_erase.mp hz
      rw [hrest z hmem hne hn,sub_self,ite_self]
  by_cases hx : x=0
  · subst x
    simp [changeAt,spike,t.zero_mem,hl]
  by_cases hx' : x=t.L • b
  · subst x
    simp [changeAt,spike,hL,hl]
    omega
  have hh : x-t.L • b ≠ 0 := by rwa [Ne,sub_eq_zero]
  simp only [spike,ite_eq_right hx,ite_eq_right hh,sub_zero,changeAt]
  split
  · exact sub_eq_zero.mpr (hrest x ‹_› hx hx')
  · rfl

lemma fixed (hg : Respects b a t.sites g) (x : A) : t.repair g (x+b) = t.repair g x := by
  have h := difference hg t.apart_a x
  rw [t.endpoint hg,t.endpoint hg,←t.patch_shift,←t.patch_shift] at h
  rw [repair,repair,show x+b-a=x-a+b by abel]
  omega

lemma repaired_constant (hg : Respects b a t.sites g) : ∀ x, t.repair g x = t.repair g 0 := by
  apply constant_rows t.hspan.symm (t.fixed hg)
  intro i hi
  by_cases h0 : i=0
  · subst i
    simp only [zero_smul,zero_add,one_smul]
    rw [t.repair_base (row_self _),t.repair_base (map_zero _)]
    simpa using (hg.switched _ t.zero_mem).1
  have hi' : t.L+i < t.m := by have := t.hc.cover; have := t.hsum; omega
  have hi'' : t.L < t.L+i := by omega
  have hr : row a (t.point (t.L+i)+a) = (t.L+i) • row a b := by rw [map_add,row_self,add_zero,row_point]
  have hv : row b (t.point (t.L+i)) = i • row b a := by rw [column_point,col_tail]
  calc
    _ = t.repair g (t.point (t.L+i)+a) :=
      equal_on_rows (t.fixed hg) (by rw [map_add,hv,map_nsmul,succ_nsmul])
    _ = g (t.point (t.L+i)+a) := t.repair_eq hi' (.inr hi'') hr
    _ = g (t.point (t.L+i)) := (hg.switched _ (t.point_mem hi')).1
    _ = t.repair g (t.point (t.L+i)) :=
      (t.repair_eq hi' (.inr hi'') (t.row_point _)).symm
    _ = _ := equal_on_rows (t.fixed hg) (by rw [hv,map_nsmul])

lemma vertical : (exchange b a t.sites).Connected := by
  apply connected_of_constant t.directions.flip
  intro g hg
  have hc := t.repaired_constant hg
  have hv (x : A) : changeAt b t.sites g x = 0 := by
    rw [t.endpoint hg]
    by_cases hL : t.L = 0
    · simp [hL]
    have h := hc (a+a)
    rw [t.repair_base (by rw [map_add,row_self,add_zero]),t.repair_base (map_zero _)] at h
    have hb := t.middle hg (by decide : 0 < 1) (by omega)
    rw [one_smul,h] at hb
    simp [spike,hb]
  have hb (x : A) : g (x+b) = g x := by
    rw [←sub_eq_zero,difference hg t.apart_a,hv,hv,add_zero]
  have hp : g b = g 0 := by simpa using hb 0
  intro x
  simpa [repair,patch,spike,hp] using hc x

end
end HamTorus.Plan

end

section


namespace HamTorus
open HamDecomp

lemma cap_exists (n : ℕ) (hn : 0 < n) : ∃ m, OddCap m n := by
  by_cases ho : Odd n
  · exact ⟨n,hn,ho,le_rfl,by omega⟩
  rw [Nat.odd_iff] at ho
  exact ⟨n-1,by omega,Nat.odd_iff.mpr (by omega),by omega,by omega⟩

variable {A : Type} [AddCommGroup A] [Fintype A] {a b : A}

lemma solve_ordered (hs : Spans a b) (ha : 3 ≤ addOrderOf a)
    (hn : 3 ≤ width a b) (hd : width b a ≤ width a b) :
    PermDecomp (SimpleGraph.addCayley ({a,-a,b,-b} : Set A)) 2 := by
  obtain ⟨m,hm⟩ := cap_exists _ (width_pos a b)
  obtain ⟨c,hc⟩ := cap_exists _ (width_pos b a)
  have hm' := Nat.odd_iff.mp hm.odd
  have hc' := Nat.odd_iff.mp hc.odd
  have hcm := hc.le.trans (hd.trans hm.cover)
  let t : Plan a b := ⟨m,c,m-c,hm,hc,Nat.even_iff.mpr (by omega),by omega,ha,hn,hs⟩
  exact twoDecomp t.horizontal t.vertical
    (two t.directions t.apart_a t.apart_b)
    (two t.directions.flip t.apart_b t.apart_a)
    (cover t.directions) (disjoint t.directions)

lemma solve (hs : Spans a b) (ha : 3 ≤ addOrderOf a) (hn : 3 ≤ width a b) :
    PermDecomp (SimpleGraph.addCayley ({a,-a,b,-b} : Set A)) 2 := by
  rcases le_total (width b a) (width a b) with h|h
  · exact solve_ordered hs ha hn h
  · have he : ({a,-a,b,-b} : Set A) = {b,-b,a,-a} := by
      ext x
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      tauto
    rw [he]
    exact solve_ordered hs.symm (hn.trans hs.width_le) (hn.trans h) h

end HamTorus

namespace HamDecomp
open HamTorus AddSubgroup

theorem twisted (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]
    (K : AddSubgroup A) (a b : A)
    (ha : AddSubgroup.closure ({a} : Set A) = K) (hk : 3 ≤ Nat.card K)
    (hb : AddSubgroup.closure ({QuotientAddGroup.mk' K b} : Set (A ⧸ K)) = ⊤)
    (hq : 3 ≤ Nat.card (A ⧸ K)) :
    HasHamiltonDecomp (SimpleGraph.addCayley ({a,-a,b,-b} : Set A)) 2 := by
  rw [← zmultiples_eq_closure] at ha
  subst K
  rw [← zmultiples_eq_closure] at hb
  have hs : Spans a b := spans_iff.mpr hb
  rw [Nat.card_zmultiples] at hk
  have hn : 3 ≤ width a b := by rw [hs.width_eq]; exact hq
  have hcard : 3 ≤ Fintype.card A := by
    rw [←Nat.card_eq_fintype_card, hs.card_eq]
    exact hk.trans (Nat.le_mul_of_pos_left _ (width_pos a b))
  exact (perm_iff _ _ hcard).mpr (HamTorus.solve hs hk hn)

end HamDecomp

end

section


namespace HamDecomp
open scoped Fin.CommRing
open SimpleGraph HamTorus AddSubgroup

private lemma torus_adj (m n : ℕ) :
    boxProd (cycleGraph (m+2)) (cycleGraph (n+2)) =
      addCayley ({(1,0),-(1,0),(0,1),-(0,1)} : Set (Fin (m+2) × Fin (n+2))) := by
  apply SimpleGraph.ext
  funext p q
  apply propext
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  have he {D : Type} [AddCommGroup D] [One D] (x y : D) :
      -x+y = -(1:D) ↔ x-y=1 := by
    rw [←neg_inj,neg_neg,neg_add,neg_neg,←sub_eq_add_neg]
  have hz {D : Type} [AddCommGroup D] (x y : D) : -x+y=0 ↔ y=x := by
    rw [neg_add_eq_zero,eq_comm]
  have hp {D : Type} [AddCommGroup D] [One D] (x y : D) :
      -x+y = (1:D) ↔ y-x=1 := by rw [sub_eq_add_neg,add_comm]
  rw [boxProd_adj,cycleGraph_adj,cycleGraph_adj,addCayley_adj]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq,Prod.mk_add_mk,
    Prod.neg_mk,neg_zero,he,hz,hp,ne_eq]
  have haa : a-a ≠ (1:Fin (m+2)) := by simp
  have hbb : b-b ≠ (1:Fin (n+2)) := by simp
  grind

theorem plain (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    HasHamiltonDecomp (SimpleGraph.boxProd (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n)) 2 := by
  obtain ⟨m,rfl⟩ : ∃ k, m=k+2 := ⟨m-2,by omega⟩
  obtain ⟨n,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  rw [torus_adj]
  let A := Fin (m+2) × Fin (n+2)
  let a : A := (1,0)
  let b : A := (0,1)
  let F : A →+ Fin (m+2) := AddMonoidHom.fst _ _
  let H : A →+ Fin (n+2) := AddMonoidHom.snd _ _
  have hFa : F a = 1 := rfl
  have hFb : F b = 0 := rfl
  have hHa : H a = 0 := rfl
  have hHb : H b = 1 := rfl
  have hs : Spans a b := by
    rintro ⟨i,j⟩
    refine ⟨(i.val:ℤ),(j.val:ℤ),?_⟩
    rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
    apply Prod.ext
    · change i = F (i.val • a + j.val • b)
      rw [map_add,map_nsmul,map_nsmul,hFa,hFb,nsmul_one,smul_zero,add_zero,Fin.cast_val_eq_self]
    · change j = H (i.val • a + j.val • b)
      rw [map_add,map_nsmul,map_nsmul,hHa,hHb,nsmul_one,smul_zero,zero_add,Fin.cast_val_eq_self]
  have ha : 3 ≤ Nat.card (zmultiples a) := by
    rw [Nat.card_zmultiples]
    have e := congrArg F (addOrderOf_nsmul_eq_zero a)
    rw [map_nsmul,hFa,nsmul_one,map_zero,Fin.natCast_eq_zero] at e
    exact hm.trans (Nat.le_of_dvd (addOrderOf_pos _) e)
  have hb : 3 ≤ Nat.card (A ⧸ zmultiples a) := by
    rw [←hs.width_eq]
    have he : row a (width a b • b) = 0 := by rw [map_nsmul]; exact addOrderOf_nsmul_eq_zero _
    obtain ⟨k,hk⟩ := row_eq.mp (he.trans (map_zero (row a)).symm)
    have h2 := congrArg H hk
    rw [map_zsmul,map_sub,map_nsmul,map_zero,hHa,hHb,smul_zero,nsmul_one,
      zero_sub,zero_eq_neg,Fin.natCast_eq_zero] at h2
    exact hn.trans (Nat.le_of_dvd (width_pos _ _) h2)
  exact twisted A (zmultiples a) a b (zmultiples_eq_closure a).symm ha
    ((zmultiples_eq_closure (row a b)).symm.trans (spans_iff.mp hs)) hb

end HamDecomp

end

section


namespace HamDecomp
namespace BlueProof
open SimpleGraph Finset

variable {V : Type} [DecidableEq V] {G R B : SimpleGraph V}
    {t v x u w : V} {m : ℕ} [hm0 : NeZero m]

def sideV (i : Fin m) := i.val = 1 ∨ i.val = 2
def sideU (i : Fin m) := i.val ≤ 1 ∨ m=4
def upDown (d : ℕ) (i j : Fin m) := (j=i+1 ∧ BV m d i.val) ∨ (i=j+1 ∧ BV m d j.val)

instance (i : Fin m) : Decidable (sideV i) := by unfold sideV; infer_instance
instance (i : Fin m) : Decidable (sideU i) := by unfold sideU; infer_instance
instance (d : ℕ) (i j : Fin m) : Decidable (upDown d i j) := by unfold upDown BV; infer_instance

lemma table (hm : m=3 ∨ m=4) (i : Fin m) :
    ∃ r s : Fin m,
      (sideV i → i ≠ r) ∧ (sideU i → i ≠ s) ∧ (sideV i → sideU i → r ≠ s) ∧
      (∀ j, upDown 1 i j ↔ sideV i ∧ j = r) ∧
      (∀ j, upDown 4 i j ↔ sideU i ∧ j = s) ∧
      (∀ j, upDown 3 i j ↔ sideV i ∧ j = r ∨ sideU i ∧ j = s) := by
  rcases hm with rfl|rfl
  · have he : hm0 = (⟨by decide⟩ : NeZero 3) := Subsingleton.elim _ _
    subst hm0
    revert i
    decide
  · have he : hm0 = (⟨by decide⟩ : NeZero 4) := Subsingleton.elim _ _
    subst hm0
    revert i
    decide

def graph (B : SimpleGraph V) (t v x u : V) (m : ℕ) [NeZero m] (hm : m=3 ∨ m=4) :
    SimpleGraph (Fin m × V) where
  Adj p q :=
    (p.1 = q.1 ∧ B.Adj p.2 q.2 ∧ ¬ BVLink m v x u p.1.val p.2 q.2) ∨
    p.2 = q.2 ∧ upDown (tags t v x u p.2) p.1 q.1
  symm := by
    constructor
    rintro ⟨i,a⟩ ⟨j,b⟩
    simp only [BVLink,upDown]
    have hb : B.Adj a b ↔ B.Adj b a := B.adj_comm _ _
    grind
  loopless := by
    constructor
    rintro ⟨i,a⟩
    have hi : i ≠ i+1 := by
      rcases hm with rfl|rfl
      · exact (by decide : ∀ j : Fin 3, j.val ≠ (j.val+1) % 3) i ∘ congrArg Fin.val
      · exact (by decide : ∀ j : Fin 4, j.val ≠ (j.val+1) % 4) i ∘ congrArg Fin.val
    simp [upDown,hi]

variable {hm : m=3 ∨ m=4}

lemma rule (i j : Fin m) (a b : V) :
    (graph B t v x u m hm).Adj (i,a) (j,b) ↔
      (i = j ∧ B.Adj a b ∧ ¬ BVLink m v x u i.val a b) ∨
        a = b ∧ upDown (tags t v x u a) i j := Iff.rfl

omit [DecidableEq V] in
lemma other (hb : Two B) {a z : V} (haz : B.Adj a z) :
    ∃ r, z ≠ r ∧ ∀ y, B.Adj a y ↔ y = z ∨ y = r := by
  obtain ⟨r,s,hrs,h⟩ := hb a
  rw [h] at haz
  rcases haz with rfl|rfl
  · exact ⟨s,hrs,h⟩
  · exact ⟨r,hrs.symm,fun y => (h y).trans or_comm⟩

lemma regular (h : Setup G R B t v x u w) (hm : m=3 ∨ m=4) :
    Two (graph B t v x u m hm) := by
  have hn := h.pos
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
  obtain ⟨⟨htv,htx,htu,_⟩,⟨hvx,hvu,_⟩,⟨hxu,_⟩,_⟩ := hn
  rintro ⟨i,a⟩
  obtain ⟨r,s,hr,hs,hrs,hrv,hsu,hrsx⟩ := table hm i
  by_cases hax : a=x
  · subst a
    have hb := h.tb.neighbors h.vx.symm h.xu hvu
    let p := if sideV i then (r,x) else (i,v)
    let q := if sideU i then (s,x) else (i,u)
    refine ⟨p,q,?_,?_⟩
    · unfold p q
      split_ifs <;> simp only [ne_eq,Prod.mk.injEq] <;> grind
    · rintro ⟨j,b⟩
      have ht : tags t v x u x = 3 := by simp [tags,Ne.symm hvx,Ne.symm htx]
      rw [rule,ht,hrsx,hb]
      change _ ↔ _
      unfold p q
      have hv : (i.val=1 ∨ i.val=2) ↔ sideV i := Iff.rfl
      have hu : (i.val≤1 ∨ m=4) ↔ sideU i := Iff.rfl
      simp only [BVLink,hv,hu]
      split_ifs <;> simp only [Prod.mk.injEq] <;> grind
  by_cases hav : a=v
  · subst a
    obtain ⟨z,hz,hb⟩ := other h.tb h.vx
    let p := if sideV i then (r,v) else (i,x)
    refine ⟨p,(i,z),?_,?_⟩
    · unfold p
      split_ifs <;> simp only [ne_eq,Prod.mk.injEq] <;> grind
    · rintro ⟨j,b⟩
      have ht : tags t v x u v = 1 := by simp [tags]
      rw [rule,ht,hrv,hb]
      unfold p
      have hv : (i.val=1 ∨ i.val=2) ↔ sideV i := Iff.rfl
      simp only [BVLink,hv]
      split_ifs <;> simp only [Prod.mk.injEq] <;> grind
  by_cases hau : a=u
  · subst a
    obtain ⟨z,hz,hb⟩ := other h.tb h.xu.symm
    let p := if sideU i then (s,u) else (i,x)
    refine ⟨p,(i,z),?_,?_⟩
    · unfold p
      split_ifs <;> simp only [ne_eq,Prod.mk.injEq] <;> grind
    · rintro ⟨j,b⟩
      have ht : tags t v x u u = 4 := by simp [tags,Ne.symm hvu,Ne.symm htu,Ne.symm hxu]
      rw [rule,ht,hsu,hb]
      unfold p
      have hu : (i.val≤1 ∨ m=4) ↔ sideU i := Iff.rfl
      simp only [BVLink,hu]
      split_ifs <;> simp only [Prod.mk.injEq] <;> grind
  obtain ⟨y,z,hyz,hb⟩ := h.tb a
  refine ⟨(i,y),(i,z),by simpa using hyz,?_⟩
  rintro ⟨j,b⟩
  rw [rule,hb]
  have hup : ¬upDown (tags t v x u a) i j := by
    by_cases hat : a=t <;> simp [upDown,BV,tags,hav,hat,hax,hau,htv]
  simp only [hup,BVLink,Prod.mk.injEq]
  grind

end BlueProof
end HamDecomp

end

section


namespace HamDecomp.BlueProof
open SimpleGraph Finset
variable {V : Type} {B : SimpleGraph V}

lemma cut_vertex [Fintype V] (h : Two B) (hc : B.Connected) (x : V)
    (f : V → ℤ) (hf : ∀ a b, B.Adj a b → a ≠ x → b ≠ x → f a = f b)
    {a b : V} (ha : a ≠ x) (hb : b ≠ x) : f a = f b := by
  classical
  obtain ⟨p,_,hp⟩ := h.orient hc
  let g : V → ℤ := fun y => if y=x then f (p x) else f y
  have hpx (y : V) : B.Adj y (p y) := (hp _ _).mpr (.inl rfl)
  have he (y : V) (hy : y ≠ p⁻¹ x) : g (p y) = g y := by
    have hny : p y ≠ x := fun e => hy (by rw [←e]; simp)
    by_cases h : y=x
    · simp [g,h]
    · simp [g,hny,h,hf _ _ (hpx y) h hny]
  have hh (y : V) : g (p y) = g y := by
    by_cases hy : y=p⁻¹ x
    · subst y
      have hsum : (∑ z, (g (p z) - g z)) = 0 := by
        rw [sum_sub_distrib,Equiv.sum_comp p g,sub_self]
      rw [sum_eq_single_of_mem _ (mem_univ (p⁻¹ x))
        (fun z _ hz => sub_eq_zero.mpr (he z hz))] at hsum
      exact sub_eq_zero.mp hsum
    · exact he y hy
  have hd : ∀ y, g y = g a := by
    apply closedCover hc (fun y => g y = g a) ⟨a,rfl⟩
    intro r hr s hsr
    rcases (hp _ _).mp hsr with rfl|rfl
    · rw [hh,hr]
    · rw [←hh (p⁻¹ r)]
      simpa using hr
  simpa [g,ha,hb] using (hd b).symm

lemma conn_of_labels [Nonempty V] (h :
    ∀ f : V → ℤ, (∀ a b, B.Adj a b → f a = f b) → ∀ a b, f a = f b) : B.Connected := by
  classical
  constructor
  intro u v
  let f : V → ℤ := fun x => if B.Reachable u x then 1 else 0
  have hf (x y : V) (hxy : B.Adj x y) : f x = f y := by
    have hn : B.Reachable u x ↔ B.Reachable u y :=
      ⟨fun h => h.trans hxy.reachable, fun h => h.trans hxy.reachable.symm⟩
    simp [f,hn]
  have hs := h f hf u v
  have hr : B.Reachable u u := .rfl
  simpa [f,hr] using hs
end HamDecomp.BlueProof

end

section


namespace HamDecomp
open SimpleGraph

namespace BlueProof

variable {V : Type} [Fintype V] [DecidableEq V]
    {G R B : SimpleGraph V} {t v x u w : V} {m : ℕ} [NeZero m]

lemma first_of_adj (f : Fin m → ℤ) (h : ∀ i : Fin m, i.val+1 < m → f i = f (i+1)) :
    ∀ i, f i = f 0 := by
  rintro ⟨i,hi⟩
  induction i with
  | zero => rfl
  | succ i ih =>
    let j : Fin m := ⟨i,by omega⟩
    have he : j+1 = (⟨i+1,hi⟩ : Fin m) := by
      apply Fin.ext
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < m)]
      change (i+1) % m = _
      exact Nat.mod_eq_of_lt hi
    rw [←he,←h j hi]
    exact ih j.isLt

lemma conn (h : Setup G R B t v x u w) (hm : m=3 ∨ m=4) :
    (graph B t v x u m hm).Connected := by
  have hn := h.pos
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
  obtain ⟨⟨htv,htx,htu,_⟩,⟨hvx,hvu,_⟩,⟨hxu,_⟩,_⟩ := hn
  have : Nonempty V := ⟨v⟩
  apply conn_of_labels
  intro f hf
  have hrow (i : Fin m) (a : V) (ha : a ≠ x) : f (i,a) = f (i,v) := by
    refine cut_vertex h.tb h.cb x (fun z => f (i,z)) ?_ ha hvx
    intro p q hpq hpx hqx
    apply hf
    exact (rule _ _ _ _).mpr (.inl ⟨rfl,hpq,by simp [BVLink,hpx,hqx]⟩)
  have hv (i : Fin m) : f (i,v) = f (0,v) := by
    refine first_of_adj (fun j => f (j,v)) ?_ i
    intro j hj
    by_cases hj1 : j.val=1
    · apply hf
      apply (rule _ _ _ _).mpr
      exact .inr ⟨rfl,.inl ⟨rfl,hj,.inr (.inl ⟨by simp [tags],hj1⟩)⟩⟩
    · rw [←hrow _ u (Ne.symm hxu),←hrow (j+1) u (Ne.symm hxu)]
      apply hf
      apply (rule _ _ _ _).mpr
      have ht : tags t v x u u = 4 := by simp [tags,Ne.symm hvu,Ne.symm htu,Ne.symm hxu]
      exact .inr ⟨rfl,.inl ⟨rfl,hj,.inr (.inr ⟨ht,by omega⟩)⟩⟩
  have hx (i : Fin m) : f (i,x) = f (0,x) := by
    refine first_of_adj (fun j => f (j,x)) ?_ i
    intro j hj
    apply hf
    apply (rule _ _ _ _).mpr
    have ht : tags t v x u x = 3 := by simp [tags,Ne.symm hvx,Ne.symm htx]
    exact .inr ⟨rfl,.inl ⟨rfl,hj,.inl ht⟩⟩
  have h0 : f (0,x) = f (0,v) := by
    apply hf
    exact (rule _ _ _ _).mpr (.inl ⟨rfl,h.vx.symm,by simp [BVLink,hxu,hvu]⟩)
  have hs (p : Fin m × V) : f p = f (0,v) := by
    obtain ⟨i,y⟩ := p
    by_cases hy : y=x
    · subst y
      exact (hx i).trans h0
    exact (hrow i y hy).trans (hv i)
  exact fun p q => (hs p).trans (hs q).symm

end BlueProof

theorem blue_exists {V : Type} [Fintype V] [DecidableEq V]
    {G R B : SimpleGraph V} {v t x u w : V} {m : ℕ} [NeZero m]
    (h : Setup G R B t v x u w) (hm : m = 3 ∨ m = 4) :
    ∃ Q : SimpleGraph (Fin m × V), Blue B v t x u Q :=
  ⟨BlueProof.graph B t v x u m hm,BlueProof.conn h hm,BlueProof.regular h hm,
    fun _ _ _ _ => Iff.rfl⟩

end HamDecomp

end
