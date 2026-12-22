import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part26Spectrum
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part02Monic
import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part03Count
-- SPDX-License-Identifier: Apache-2.0

-- Rank
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] {y i j l : ℕ} {ω : Freq K y} {P : K[X]}

lemma null_grow (h : 1 < (nulls ω i (j+1)).card) :
    (nulls ω i (j+1)).card * Fintype.card K ≤ (nulls ω (i+1) j).card := by
  obtain ⟨R,hr,hr0⟩ := null_nonzero h
  obtain ⟨P,hp,hmax⟩ := exists_max_image (nulls ω i (j+1)) degree ⟨R,hr⟩
  have hp0 : P ≠ 0 := by
    intro he
    have hu := hmax R hr
    rw [he,degree_zero,le_bot_iff,degree_eq_bot] at hu
    exact hr0 hu
  obtain ⟨h1,h2⟩ := mem_nulls.mp hp
  rw [←card_univ,←card_product]
  apply card_le_card_of_injOn (fun z : K[X] × K => z.1+C z.2*(X*P))
  · rintro ⟨Q,c⟩ hz
    obtain ⟨hv,hw⟩ := mem_nulls.mp (mem_product.mp hz).1
    exact mem_nulls.mpr ⟨ball_add (ball_mono hv (Nat.le_succ i)) (ballC (ballX h1) c),
      (hw.mono (Nat.le_succ j)).add (h2.shift.scale c)⟩
  rintro ⟨A,a⟩ ha ⟨B,b⟩ hb he
  change A+C a*(X*P)=B+C b*(X*P) at he
  have hu : a=b := by
    by_contra hn
    have hh := (degree_sub_le A B).trans (max_le
      (hmax A (mem_product.mp ha).1) (hmax B (mem_product.mp hb).1))
    have ht : A-B=C (b-a)*(X*P) := by rw [map_sub,sub_mul];linear_combination he
    rw [ht,degree_C_mul (sub_ne_zero.mpr (Ne.symm hn)),degree_eq_natDegree
      (mul_ne_zero X_ne_zero hp0),degree_eq_natDegree hp0,natDegree_mul X_ne_zero hp0,
      natDegree_X] at hh
    norm_cast at hh;omega
  subst b
  exact Prod.ext (add_right_cancel he) rfl

variable [DecidableEq K]

theorem minor_rank (hm : ω ∉ majors K y l) (hi : l ≤ i) (hj : l ≤ j) (he : i+j=y) :
    (nulls ω i j).card * Fintype.card K^l ≤ Fintype.card K^i := by
  induction j, hj using Nat.le_induction generalizing i with
  | base =>
    rw [null_flip]
    have h : (nulls ω l (y-l)).card ≤ 1 := le_of_not_gt (mt small_null_major hm)
    rw [show y-l=i by omega] at h
    exact (Nat.mul_le_mul_right _ h).trans_eq (one_mul _)
  | succ j hj ih =>
    rcases le_or_gt (nulls ω i (j+1)).card 1 with h|h
    · exact (Nat.mul_le_mul_right _ h).trans ((one_mul _).le.trans (Nat.pow_le_pow_right
        Fintype.card_pos hi))
    apply le_of_mul_le_mul_right _ (Fintype.card_pos (α:=K))
    rw [mul_right_comm,←pow_succ]
    exact (Nat.mul_le_mul_right _ (null_grow h)).trans (ih (by omega) (by omega))

lemma minor_nulls (hm : ω ∉ majors K y l) (hi : l ≤ i) (hj : l ≤ j) (he : i+j=y) :
    (nulls ω i j).card ≤ Fintype.card K^(i-l) := by
  apply le_of_mul_le_mul_right _ (show 0 < Fintype.card K^l by positivity)
  rw [←pow_add,Nat.sub_add_cancel hi]
  exact minor_rank hm hi hj he

end
end ShiftFactor

-- Plane
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] {u v w z : Point K} {A B D : K[X]}

def first (K : Type) [Field K] : Point K := (1,0)
def area (u v : Point K) := u.1*v.2-u.2*v.1
def combine (u v z : Point K) := z.1 • u + z.2 • v
def indiv (u : Point K) := IsCoprime u.1 u.2

lemma area_flip (u v : Point K) : area u v = -area v u := by unfold area;ring
lemma area_self (u : Point K) : area u u = 0 := by unfold area;ring
lemma area_add (u v w : Point K) : area u (v+w) = area u v + area u w := by
  simp only [area,Prod.fst_add,Prod.snd_add];ring
lemma area_sub (u v w : Point K) : area u (v-w) = area u v - area u w := by
  simp only [area,Prod.fst_sub,Prod.snd_sub];ring
lemma area_sub_left (u v w : Point K) : area (u-v) w = area u w - area v w := by
  simp only [area,Prod.fst_sub,Prod.snd_sub];ring
lemma area_add_left (u v w : Point K) : area (u+v) w = area u w + area v w := by
  simp only [area,Prod.fst_add,Prod.snd_add];ring
lemma area_neg (u v : Point K) : area u (-v) = -area u v := by simp [area];ring
lemma area_mul (u v : Point K) (A : K[X]) : area u (A • v) = A * area u v := by
  simp [area];ring
lemma area_mul_left (u v : Point K) (A : K[X]) : area (A • u) v = A * area u v := by
  simp [area];ring
lemma area_first (u : Point K) : area (first K) u = u.2 := by simp [area,first]
lemma combine_first (u v : Point K) : combine u v (first K) = u := by simp [combine,first]

lemma indiv_first (K : Type) [Field K] : indiv (first K) := isCoprime_one_left

lemma indiv.complement (h : indiv u) : ∃ v, area u v = 1 := by
  obtain ⟨a,b,he⟩ := h
  exact ⟨(-b,a),by simp only [area];linear_combination he⟩

lemma area_unit (h : area u v = 1) : indiv u := by
  exact ⟨v.2,-v.1,by unfold area at h;linear_combination h⟩

lemma area_combine (u v z w : Point K) :
    area (combine u v z) (combine u v w) = area u v * area z w := by
  simp [combine,area];ring

lemma area_solve (u v z : Point K) : area u v • z = area z v • u + area u z • v := by
  ext1 <;> simp [area] <;> ring

lemma combine_coords (h : area u v=1) (z : Point K) :
    z = area z v • u + area u z • v := by simpa [h] using area_solve u v z

lemma area_zero (hu : indiv u) (h : area u v=0) : ∃ A : K[X], v=A • u := by
  obtain ⟨z,hz⟩ := hu.complement
  exact ⟨area v z,by simpa [h] using combine_coords hz v⟩

lemma combine_inj (h : area u v ≠ 0) : Function.Injective (combine u v) := by
  intro z w he
  have h1 := congrArg (area u) he
  have h2 := congrArg (fun x => area x v) he
  simp only [combine,area_add,area_add_left,area_mul,area_mul_left,area_self,mul_zero,
    zero_add,add_zero] at h1 h2
  exact Prod.ext (mul_right_cancel₀ h h2) (mul_right_cancel₀ h h1)

lemma unit_compose (h : area u v=1) (hz : indiv z) : indiv (combine u v z) := by
  obtain ⟨w,hw⟩ := hz.complement
  exact area_unit (v:=combine u v w) (by rw [area_combine,h,hw,one_mul])

lemma three_areas (u v z w : Point K) :
    area u v * area z w = area u z * area v w - area u w * area v z := by
  unfold area;ring

end
end ShiftFactor

-- Box
namespace ShiftFactor.Box
open Finset Function
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators

variable {P : Type} {V : P → Type}

abbrev Env (V : P → Type) := ∀ i, V i

def Agree (E : Finset P) (a b : Env V) := ∀ i ∈ E, a i = b i

def Reads (E : Finset P) (f : Env V → ℝ) :=
  ∀ ⦃x y⦄, Agree E x y → f x = f y

variable [DecidableEq P]

def paste (E : Finset P) (a x : Env V) : Env V :=
  fun i => if i ∈ E then a i else x i

def flag (E : Finset P) (a x : Env V) : ℝ := if Agree E a x then 1 else 0

variable {A B E : Finset P} {a x y : Env V} {i : P} {f g : Env V → ℝ}

omit [DecidableEq P] in
lemma Agree.symm (h : Agree E a x) : Agree E x a := fun _ hj => (h _ hj).symm

omit [DecidableEq P] in
lemma Agree.trans (h : Agree E a x) (h' : Agree E x y) : Agree E a y :=
  fun _ hj => (h _ hj).trans (h' _ hj)

omit [DecidableEq P] in
lemma Agree.sub (h : Agree E a x) (hs : A ⊆ E) : Agree A a x := fun _ hj => h _ (hs hj)

lemma Reads.mul (ha : Reads A f) (hb : Reads B g) : Reads (A ∪ B) (fun x => f x*g x) :=
  fun _ _ h => congrArg₂ _ (ha (h.sub subset_union_left)) (hb (h.sub subset_union_right))

omit [DecidableEq P] in
lemma Reads.add (ha : Reads A f) (hb : Reads A g) : Reads A (fun x => f x+g x) :=
  fun _ _ h => congrArg₂ _ (ha h) (hb h)

omit [DecidableEq P] in
lemma Reads.mono (ha : Reads A f) (hs : A ⊆ B) : Reads B f := fun _ _ h => ha (h.sub hs)

lemma Reads.update (ha : Reads A f) (hi : i ∉ A) (x : Env V) (a : V i) :
    f (update x i a) = f x := ha fun j hj => update_of_ne (fun (he : j=i) => hi (he ▸ hj)) _ _

lemma Reads.paste (ha : Reads A f) (hd : Disjoint A E) (x a : Env V) :
    f (Box.paste E a x)=f x :=
  ha fun _ hj => ite_eq_right (disjoint_left.mp hd hj)

omit [DecidableEq P] in
lemma flag_on (h : Agree E a x) : flag E a x=1 := ite_eq_left h

omit [DecidableEq P] in
lemma flag_off (h : ¬Agree E a x) : flag E a x=0 := ite_eq_right h

omit [DecidableEq P] in
lemma flag_cases (E : Finset P) (a x : Env V) : flag E a x=0 ∨ flag E a x=1 :=
  (em _).elim (fun h => .inr (flag_on h)) (fun h => .inl (flag_off h))

omit [DecidableEq P] in
lemma flag_nonneg (E : Finset P) (a x : Env V) : 0 ≤ flag E a x := by
  rcases flag_cases E a x with h|h <;> simp [h]

omit [DecidableEq P] in
lemma flag_le_one (E : Finset P) (a x : Env V) : flag E a x ≤ 1 := by
  rcases flag_cases E a x with h|h <;> simp [h]

omit [DecidableEq P] in
lemma reads_flag (E : Finset P) (a : Env V) : Reads E (flag E a) := by
  intro x y h
  unfold flag
  simp only [show Agree E a x ↔ Agree E a y from ⟨(·.trans h),(·.trans h.symm)⟩]

omit [DecidableEq P] in
@[simp] lemma flag_empty (a x : Env V) : flag ∅ a x=1 := flag_on fun _ hi => (notMem_empty _ hi).elim

lemma paste_in (h : i ∈ E) (a x : Env V) : paste E a x i=a i := ite_eq_left h

lemma paste_out (h : i ∉ E) (a x : Env V) : paste E a x i=x i := ite_eq_right h

lemma paste_of (h : Agree E a x) : paste E a x=x := by
  ext i
  by_cases hi : i ∈ E
  · exact (paste_in hi a x).trans (h i hi)
  exact paste_out hi a x

lemma flag_mul (A B : Finset P) (a b x : Env V) :
    flag A a x*flag B b x=flag (A ∩ B) a b*flag (A ∪ B) (paste A a b) x := by
  have h : Agree A a x ∧ Agree B b x ↔ Agree (A ∩ B) a b ∧ Agree (A ∪ B) (paste A a b) x := by
    constructor
    · rintro ⟨ha,hb⟩
      refine ⟨fun i hi => (ha i (mem_inter.mp hi).1).trans (hb i (mem_inter.mp hi).2).symm,?_⟩
      intro i hi
      by_cases hv : i ∈ A
      · rw [paste_in hv,ha i hv]
      rw [paste_out hv,hb i ((mem_union.mp hi).resolve_left hv)]
    rintro ⟨ht,hu⟩
    have ha : Agree A a x := fun i hi => (paste_in hi a b).symm.trans (hu i (mem_union_left _ hi))
    refine ⟨ha,?_⟩
    intro i hi
    by_cases hv : i ∈ A
    · exact (ht i (mem_inter.mpr ⟨hv,hi⟩)).symm.trans (ha i hv)
    exact (paste_out hv a b).symm.trans (hu i (mem_union_right _ hi))
  simp only [flag,ite_mul,one_mul,zero_mul,←ite_and,h]

lemma flag_paste (A B : Finset P) (a b x : Env V) :
    flag A a (paste B b x) = flag (A ∩ B) a b * flag (A \ B) a x := by
  have h : Agree A a (paste B b x) ↔ Agree (A ∩ B) a b ∧ Agree (A \ B) a x := by
    constructor
    · intro h
      exact ⟨fun i hi => (h i (mem_inter.mp hi).1).trans (paste_in (mem_inter.mp hi).2 b x),
        fun i hi => (h i (mem_sdiff.mp hi).1).trans (paste_out (mem_sdiff.mp hi).2 b x)⟩
    rintro ⟨h1,h2⟩ i hi
    by_cases hv : i ∈ B
    · rw [paste_in hv,h1 i (mem_inter.mpr ⟨hi,hv⟩)]
    rw [paste_out hv,h2 i (mem_sdiff.mpr ⟨hi,hv⟩)]
  simp only [flag,ite_mul,one_mul,zero_mul,←ite_and,h]

end
end ShiftFactor.Box

-- Resample
namespace ShiftFactor.Box
open Finset Function
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators

variable {P : Type} [DecidableEq P] {V : P → Type}

def exchange (i : P) (u : Env V × V i) : Env V × V i := (update u.1 i u.2,u.1 i)

lemma exchange_invol (i : P) : Involutive (exchange (V:=V) i) := by
  rintro ⟨x,v⟩
  simp [exchange]

variable [Fintype P] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

lemma resample (i : P) (f : Env V → ℝ) :
    𝔼 x, f x = 𝔼 x, 𝔼 a, f (update x i a) := by
  have h := Fintype.expect_equiv (exchange_invol (V:=V) i).toPerm
    (fun u => f (update u.1 i u.2)) (fun u => f u.1) (fun _ => rfl)
  rw [←univ_product_univ,expect_product,expect_product] at h
  simp only [Fintype.expect_const] at h
  exact h.symm

def chance (V : P → Type) [∀ i, Fintype (V i)] (i : P) : ℝ :=
  1/(Fintype.card (V i) : ℝ)

def prob (V : P → Type) [∀ i, Fintype (V i)] (E : Finset P) := ∏ i ∈ E, chance V i

omit [Fintype P] [DecidableEq P] in
lemma prob_pos (V : P → Type) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] (E : Finset P) :
    0 < prob V E :=
  prod_pos fun _ _ => by unfold chance;positivity

omit [Fintype P] [∀ i, Nonempty (V i)] in
lemma prob_union {A B : Finset P} (h : Disjoint A B) :
    prob V (A ∪ B)=prob V A*prob V B := prod_union h

variable {E G : Finset P} {i : P} {f g : Env V → ℝ}

omit [Fintype P] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] in
lemma flag_insert [∀ i, DecidableEq (V i)] (hi : i ∉ E) (a x : Env V) (v : V i) :
    flag (insert i E) a (update x i v) = if a i=v then flag E a x else 0 := by
  have h : Agree (insert i E) a (update x i v) ↔ a i=v ∧ Agree E a x := by
    simp only [Agree,forall_mem_insert,update_self]
    refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
    rw [update_of_ne (show j ≠ i from fun he => hi (he ▸ hj))]
  simp only [flag,h,ite_and]

lemma flag_independent (hf : Reads G f) (hd : Disjoint E G) (a : Env V) :
    𝔼 x, flag E a x*f x = prob V E * 𝔼 x, f x := by
  induction E using Finset.induction_on with
  | empty => simp [prob]
  | @insert i E hi ih =>
    obtain ⟨h1,h2⟩ := disjoint_insert_left.mp hd
    have hm : prob V (insert i E)=chance V i*prob V E := prod_insert hi
    rw [resample i,hm,mul_assoc,←ih h2,mul_expect]
    refine expect_congr rfl fun x _ => ?_
    simp only [flag_insert hi,hf.update h1,ite_mul,zero_mul]
    rw [Fintype.expect_eq_sum_div_card,sum_ite_eq,ite_eq_left (mem_univ _)]
    unfold chance
    ring

lemma avg_flag (E : Finset P) (a : Env V) : 𝔼 x, flag E a x = prob V E := by
  simpa using flag_independent (f:=fun _ => 1) (G:=∅) (fun _ _ _ => rfl)
    (disjoint_empty_right (s:=E)) a

end
end ShiftFactor.Box

-- Slope
namespace ShiftFactor
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {F : Type} [Field F] {x y z t : F}

def direction (x y : F) : Option F := if x=0 then none else some (y/x)

lemma direction_eq (h : x ≠ 0 ∨ y ≠ 0) (k : z ≠ 0 ∨ t ≠ 0) :
    direction x y=direction z t ↔ x*t-y*z=0 := by
  rw [sub_eq_zero]
  by_cases hx : x=0
  · have hy := h.resolve_left (not_not.mpr hx)
    simp [direction,hx,hy,eq_comm]
  by_cases hz : z=0
  · have ht := k.resolve_left (not_not.mpr hz)
    simp [direction,hx,hz,ht]
  simp only [direction,ite_eq_right hx,ite_eq_right hz,Option.some.injEq,
    div_eq_div_iff hx hz,mul_comm t x]
  exact eq_comm

namespace Palette

variable {K : Type} [Field K] [Fintype K] {T : Palette K}

abbrev FieldAt (T : Palette K) (p : T.P) := AdjoinRoot (T.val p)
abbrev Line (T : Palette K) (p : T.P) := Option (T.FieldAt p)
abbrev Labels (T : Palette K) := Box.Env T.Line

instance irreducible (p : T.P) : Fact (Irreducible (T.val p)) := ⟨(T.prime p).2⟩

instance finiteAt (p : T.P) : Fintype (AdjoinRoot (T.val p)) :=
  let _ : Module.Finite K (AdjoinRoot (T.val p)) := (T.prime p).1.finite_adjoinRoot
  let _ := Module.finite_of_finite K (M:=AdjoinRoot (T.val p))
  Fintype.ofFinite _

def remAt (T : Palette K) (p : T.P) := AdjoinRoot.mk (T.val p)

def label (T : Palette K) (z : Point K) : T.Labels :=
  fun p => direction (T.remAt p z.1) (T.remAt p z.2)

variable {u v : Point K} {p : T.P} {A : Finset T.P} {f : K[X]}

lemma vanishes : T.remAt p f=0 ↔ T.val p ∣ f := AdjoinRoot.mk_eq_zero

lemma reduced (hu : indiv u) (p : T.P) : T.remAt p u.1 ≠ 0 ∨ T.remAt p u.2 ≠ 0 := by
  by_contra! he
  exact (T.prime p).2.not_isUnit (hu.isUnit_of_dvd' (vanishes.mp he.1) (vanishes.mp he.2))

lemma label_eq (hu : indiv u) (hv : indiv v) (p : T.P) :
    T.label u p=T.label v p ↔ T.val p ∣ area u v := by
  unfold label
  rw [direction_eq (reduced hu p) (reduced hv p),←vanishes,area,map_sub,map_mul,map_mul]

lemma agree_iff (hu : indiv u) (hv : indiv v) :
    Box.Agree A (T.label u) (T.label v) ↔ T.value A ∣ area u v := by
  simp only [Box.Agree,label_eq hu hv,value_dvd]

lemma chance_eq (T : Palette K) (p : T.P) :
    Box.chance T.Line p=1/(normP (T.val p)+1) := by
  rw [Box.chance,Fintype.card_option,Nat.cast_add,Nat.cast_one,normP_eq (T.prime p)]

lemma chance_le (T : Palette K) (p : T.P) : Box.chance T.Line p ≤ T.rate p := by
  rw [T.chance_eq,rate]
  exact one_div_le_one_div_of_le (by unfold normP;positivity) (by linarith)

lemma prob_le (T : Palette K) (A : Finset T.P) : Box.prob T.Line A ≤ T.fuel A := by
  rw [T.fuel_eq]
  exact prod_le_prod₀ (fun _ _ => by rw [T.chance_eq];unfold normP;positivity)
    (fun p _ => T.chance_le p)

end Palette

end
end ShiftFactor

-- Centered
namespace ShiftFactor.Box
open Finset Function
open scoped Classical ComplexConjugate
noncomputable section

open scoped BigOperators

variable {P : Type} [DecidableEq P] {V : P → Type} [∀ i, Fintype (V i)]
  {E G : Finset P} {f g : Env V → ℝ}

structure Pure (E : Finset P) (f : Env V → ℝ) : Prop where
  reads : Reads E f
  centered : ∀ i ∈ E, ∀ x : Env V, 𝔼 a, f (update x i a) = 0

lemma Pure.add (hf : Pure E f) (hg : Pure E g) : Pure E (fun x => f x+g x) :=
  ⟨hf.reads.add hg.reads,fun i hi x => by
    rw [expect_add_distrib,hf.centered i hi,hg.centered i hi,add_zero]⟩

lemma Pure.scale (hf : Pure E f) (c : ℝ) : Pure E (fun x => c*f x) :=
  ⟨fun _ _ h => congrArg (c*·) (hf.reads h),fun i hi x => by
    rw [←mul_expect,hf.centered i hi,mul_zero]⟩

lemma Pure.zero (E : Finset P) : Pure (V:=V) E (fun _ => 0) :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => expect_const_zero _⟩

lemma Pure.const (c : ℝ) : Pure (V:=V) ∅ (fun _ => c) :=
  ⟨fun _ _ _ => rfl,fun _ hi => (notMem_empty _ hi).elim⟩

def delta (i : P) (a x : Env V) : ℝ := if a i=x i then 1 else 0

def osc (E : Finset P) (a x : Env V) := ∏ i ∈ E, (delta i a x-chance V i)

omit [DecidableEq P] [∀ i, Fintype (V i)] in
lemma prod_delta (E : Finset P) (a x : Env V) : (∏ i ∈ E, delta i a x) = flag E a x := by
  by_cases h : Agree E a x
  · rw [flag_on h]
    exact prod_eq_one fun _ hi => ite_eq_left (h _ hi)
  rw [flag_off h]
  unfold Agree at h
  push Not at h
  obtain ⟨i,hi,h⟩ := h
  exact prod_eq_zero hi (ite_eq_right h)

omit [DecidableEq P] in
lemma reads_osc (E : Finset P) (a : Env V) : Reads E (osc E a) := by
  intro x y h
  exact prod_congr rfl fun i hi => by rw [delta,delta,h i hi]

lemma osc_expand (E : Finset P) (a x : Env V) :
    flag E a x = ∑ S ∈ E.powerset, prob V (E \ S) * osc S a x := by
  have h := prod_add (fun i => delta i a x-chance V i) (chance V) E
  simp only [sub_add_cancel,prod_delta] at h
  exact h.trans (sum_congr rfl fun _ _ => mul_comm _ _)

variable [∀ i, Nonempty (V i)]

lemma osc_pure (E : Finset P) (a : Env V) : Pure E (osc E a) := by
  refine ⟨reads_osc E a,?_⟩
  intro i hi x
  have h (v : V i) : osc E a (update x i v) =
      ((if a i=v then 1 else 0)-chance V i)*osc (E.erase i) a x := by
    unfold osc
    rw [←mul_prod_erase E _ hi,delta,update_self]
    exact congrArg (_ * ·) ((reads_osc (E.erase i) a).update (notMem_erase _ _) x v)
  simp only [h]
  rw [←expect_mul,expect_sub_distrib,Fintype.expect_const,Fintype.expect_eq_sum_div_card,
    sum_ite_eq,ite_eq_left (mem_univ _),chance,sub_self,zero_mul]

variable [Fintype P]

lemma Pure.vanish (hf : Pure E f) (hg : Reads G g) (h : ¬E ⊆ G) :
    𝔼 x, f x*g x=0 := by
  obtain ⟨i,hi,hn⟩ := not_subset.mp h
  rw [resample i]
  exact expect_eq_zero fun x _ => by
    simp only [hg.update hn]
    rw [←expect_mul,hf.centered i hi,zero_mul]

lemma Pure.orthogonal (hf : Pure E f) (hg : Pure G g) (h : E ≠ G) :
    𝔼 x, f x*g x=0 := by
  by_cases he : E ⊆ G
  · simp only [mul_comm (f _)]
    exact hg.vanish hf.reads (fun hh => h (Subset.antisymm he hh))
  exact hf.vanish hg.reads he

end
end ShiftFactor.Box
