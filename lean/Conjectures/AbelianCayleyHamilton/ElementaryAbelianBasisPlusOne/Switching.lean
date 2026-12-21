import Mathlib
import Conjectures.AbelianCayleyHamilton.PrimeSquaredOrder

/- The orthogonal lift and switch tree are inspired by Alspach, Caliskan
   and Kreher, Discrete Math. 313 (2013), 1475-1489,
   doi:10.1016/j.disc.2013.03.005. Here we construct the switches in
   voltage coordinates. An isotropic relation of binary profiles controls
   the first lifted circuit. Conservation of edge weight keeps track of
   all circuits and the complementary vertical factor at once. -/

namespace LiftOdd
noncomputable section
open Finset Function CaySq
open scoped Classical
variable {p n m i j k l r : ℕ} [Fact p.Prime]
variable {z a b c s t u v : ZMod p}

/- The transfer along a switched cycle is controlled by a symmetric
   pairing of binary profiles. -/
abbrev B := ZMod 2
abbrev Profile (p : ℕ) := ZMod p → B

def unitAt (z x : ZMod p) : B := if x = z then 1 else 0
def pair (z : ZMod p) : Profile p := unitAt z + unitAt (z+1)
def inner (f g : Profile p) := ∑ x, f x * g x

lemma twice (x : B) : x+x=0 :=
  (show ∀ y : B, y+y=0 by decide) x

lemma cancel (x y z : B) (h : x+y=z) : x=z+y := by rw [← h,add_assoc,twice,add_zero]

lemma inner_add (f g h : Profile p) : inner (f+g) h = inner f h + inner g h := by
  simp only [inner,Pi.add_apply,add_mul,sum_add_distrib]

lemma inner_right (f g h : Profile p) : inner f (g+h) = inner f g + inner f h := by
  simp only [inner,Pi.add_apply,mul_add,sum_add_distrib]

lemma inner_sym (f g : Profile p) : inner f g = inner g f := by
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

lemma inner_unit (f : Profile p) (z : ZMod p) : inner f (unitAt z) = f z := by
  simp [inner,unitAt]

lemma inner_pair (f : Profile p) (z : ZMod p) : inner f (pair z) = f z + f (z+1) := by
  rw [pair,inner_right,inner_unit,inner_unit]

lemma pair_left (z : ZMod p) : pair z z = 1 := by simp [pair,unitAt]
lemma pair_right (z : ZMod p) : pair z (z+1) = 1 := by simp [pair,unitAt]

lemma inner_diag (z : ZMod p) : inner (pair z) (pair z) = 0 := by
  rw [inner_pair,pair_left,pair_right,twice]

lemma inner_cross (z x : ZMod p) :
    inner (pair z) (pair x) = unitAt (z+1) x + unitAt (x+1) z := by
  rw [inner_pair,pair]
  simp only [Pi.add_apply,unitAt,add_left_inj]
  rw [show (if x+1 = z then (1:B) else 0) = (if z=x+1 then 1 else 0) by simp [eq_comm]]
  rw [show ∀ a b c : B, (a+b)+(c+a)=b+c by decide]

lemma adjacent (hp : 2 < p) (z : ZMod p) : inner (pair z) (pair (z+1)) = 1 := by
  have hn : z ≠ z+1+1 := by
    intro he
    have ht : z = z+2 := by rw [← one_add_one_eq_two,← add_assoc];exact he
    exact two_ne hp (by simpa [eq_comm] using ht)
  simp [inner_cross,unitAt,hn]

variable {f g h d : Profile p}

def Pulse (z : ZMod p) (f g : Profile p) : Prop :=
  f z = f (z+1) ∧ g z = g (z+1) ∧ ∀ x, x ≠ z → x ≠ z+1 → f x = g x

def Link (o : Option (ZMod p)) (f g : Profile p) : Prop :=
  match o with
  | none => f=g
  | some z => Pulse z f g

lemma Pulse.reverse (ht : Pulse z f g) : Pulse z g f :=
  ⟨ht.2.1,ht.1,fun x ha hb => (ht.2.2 x ha hb).symm⟩

set_option maxHeartbeats 1000000 in
lemma Pulse.cases (ht : Pulse z f g) : f=g ∨ f=g+pair z := by
  by_cases h : f z = g z
  · left
    funext x
    by_cases ha : x=z
    · exact ha.symm ▸ h
    by_cases hb : x=z+1
    · rw [hb,← ht.1,← ht.2.1,h]
    exact ht.2.2 _ ha hb
  have h₁ := (show ∀ x y : B, x ≠ y → x=y+1 by decide) _ _ h
  right
  funext x
  rw [Pi.add_apply]
  by_cases ha : x=z
  · rw [ha,pair_left,h₁]
  by_cases hb : x=z+1
  · rw [hb,← ht.1,← ht.2.1,pair_right,h₁]
  simp [pair,unitAt,ha,hb,ht.2.2 _ ha hb]

lemma Pulse.inner_eq (hf : Pulse z f g) (hh : Pulse z d h) : inner f d = inner g h := by
  have he (x y : Profile p) (ha : Pulse z x y) (u : Profile p) (hu : u z=u (z+1)) :
      inner x u = inner y u := by
    rcases ha.cases with rfl|rfl
    · rfl
    rw [inner_add,inner_sym (pair z) u,inner_pair,hu,twice,add_zero]
  rw [he f g hf d hh.1,inner_sym g d,he d h hh g hf.2.1,inner_sym h g]

structure Coupling (p : ℕ) [Fact p.Prime] where
  rel : Profile p → Profile p → Prop
  zero : rel 0 0
  translate : ∀ ⦃f g⦄, rel f g → ∀ c : B, rel (fun i => f i+c) (fun i => g i+c)
  iso : ∀ ⦃f g h d⦄, rel f g → rel h d → inner f h = inner g d

def initial (s : ZMod p) : Coupling p where
  rel f g := ∀ z, f z = g (z-s)
  zero := fun _ => rfl
  translate := fun _ _ h c i => congrArg (· + c) (h i)
  iso := by
    intro f g h d hf hh
    simpa only [inner,hf,hh,sub_eq_add_neg,Equiv.coe_addRight] using
      Equiv.sum_comp (Equiv.addRight (-s)) (fun x => g x * d x)

def Coupling.next (Q : Coupling p) (o : Option (ZMod p)) : Coupling p where
  rel f g := ∃ h, Q.rel h g ∧ Link o h f
  zero := ⟨0,Q.zero,by cases o <;> simp [Link,Pulse]⟩
  translate := by
    rintro f g ⟨h,hh,hl⟩ c
    refine ⟨_,Q.translate hh c,?_⟩
    cases o with
    | none => exact congrArg (fun u : Profile p => fun x => u x+c) (show h=f from hl)
    | some z =>
      change Pulse z h f at hl
      exact ⟨congrArg (· + c) hl.1,congrArg (· + c) hl.2.1,fun x ha hb =>
        congrArg (· + c) (hl.2.2 _ ha hb)⟩
  iso := by
    rintro f g a b ⟨x,hx,hl⟩ ⟨y,hy,hm⟩
    rw [← Q.iso hx hy]
    cases o with
    | none => rw [show f=x from Eq.symm hl,show a=y from Eq.symm hm]
    | some z => exact (Pulse.inner_eq (show Pulse z x f from hl) hm).symm

variable {Q : Coupling p} {o : Option (ZMod p)}

def danger (Q : Coupling p) := univ.filter fun z : ZMod p => Q.rel (pair z) 0
def gaps (Q : Coupling p) :=
  univ.filter fun z : ZMod p => ∃ f, Q.rel f f ∧ f z ≠ f (z+1)
def Flip (Q : Coupling p) (z : ZMod p) :=
  ∃ f, Q.rel f (f+pair z) ∧ f z = f (z+1)
def Pass (Q : Coupling p) (o : Option (ZMod p)) :=
  ∀ z, o = some z → z ∉ danger Q

lemma danger_size (hp : 2 < p) (Q : Coupling p) : (danger Q).card ≤ p/2 := by
  let D := danger Q
  have hd : Disjoint (D.image (· + 1)) D := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have he := Q.iso (mem_filter.mp hx).2 (mem_filter.mp hz').2
    rw [adjacent hp] at he
    simp [inner] at he
  have hi := card_le_univ (D.image (· + 1) ∪ D)
  rw [card_union_of_disjoint hd,card_image_of_injective _ (fun _ _ h => add_right_cancel h),
    ZMod.card] at hi
  change D.card ≤ p/2
  omega

lemma last_danger (Q : Coupling p) (z : ZMod p) : z ∈ danger (Q.next (some z)) := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,0,Q.zero,?_,?_,?_⟩
  · rfl
  · rw [pair_left,pair_right]
  intro x ha hb
  simp [pair,unitAt,ha,hb]

lemma danger_flip (hz : z ∈ danger Q) : Flip Q z := by
  have he : pair z + pair z = 0 := by ext;exact twice _
  exact ⟨pair z,he.symm ▸ (mem_filter.mp hz).2,by rw [pair_left,pair_right]⟩

lemma back_zero (hs : Pass Q o) (hf : Q.rel f 0) (ht : Link o f 0) : f = 0 := by
  cases o with
  | none => exact ht
  | some z =>
    rcases (show Pulse z f 0 from ht).cases with he|he
    · exact he
    rw [zero_add] at he
    exact (hs z rfl (mem_filter.mpr ⟨mem_univ _,he ▸ hf⟩)).elim

lemma gap_good (h : z ∈ gaps Q) : ¬ Flip Q z := by
  obtain ⟨f,hf,he⟩ := (mem_filter.mp h).2
  rintro ⟨g,hg,_⟩
  have ht := Q.iso hf hg
  rw [inner_right,inner_pair] at ht
  have h₁ : f z + f (z+1) = 0 := by simpa using ht.symm
  exact he ((show ∀ a b : B, a+b=0 → a=b by decide) _ _ h₁)

lemma trim (h : ¬ Flip Q z) : gaps (Q.next (some z)) ⊆ (gaps Q).erase z := by
  intro x hx
  obtain ⟨f,⟨g,hg,ht⟩,he⟩ := (mem_filter.mp hx).2
  change Pulse z g f at ht
  have hne : x ≠ z := by intro h';subst x;exact he ht.2.1
  refine mem_erase.mpr ⟨hne,mem_filter.mpr ⟨mem_univ _,f,?_,he⟩⟩
  rcases ht.reverse.cases with rfl|ha
  · exact hg
  exact (h ⟨g,ha ▸ hg,ht.1⟩).elim

set_option maxHeartbeats 1000000 in
lemma symmetric_sum (T : ZMod p → ZMod p → B) (hs : ∀ x y, T x y = T y x)
    (hd : ∀ x, T x x = 0) : ∑ x, ∑ y, T x y = 0 := by
  let U := fun x y => if x.val < y.val then T x y else 0
  have he (x y : ZMod p) : T x y = U x y + U y x := by
    rcases lt_trichotomy x.val y.val with h|h|h
    · simp [U,h,not_lt_of_ge h.le]
    · have : x=y := by simpa using congrArg (fun k : ℕ => (k:ZMod p)) h
      subst y
      simp [hd,U]
    simp [U,h,not_lt_of_ge h.le,hs x y]
  calc
    _ = ∑ x, ∑ y, (U x y + U y x) := sum_congr rfl fun x _ => sum_congr rfl fun y _ => he _ _
    _ = 0 := by
      simp only [sum_add_distrib]
      rw [sum_comm (f:=fun x y => U y x),twice]

set_option maxHeartbeats 1000000 in
lemma available (ho : p % 2=1) (Q : Coupling p) : ∃ z, ¬Flip Q z := by
  by_contra! hn
  unfold Flip at hn
  choose F hF he using hn
  let T := fun i j => inner (F i) (pair j) + unitAt (i+1) j
  have hd (i) : T i i = 0 := by simp [T,inner_pair,he i,twice,unitAt]
  have hs (i j) : T i j = T j i := by
    have ht := Q.iso (hF i) (hF j)
    rw [inner_add,inner_right,inner_right,inner_sym (pair i) (F j),inner_cross] at ht
    have law : ∀ a b c d e : B, a=(a+b)+(c+(d+e)) → b+d=c+e := by decide
    exact law _ _ _ _ _ ht
  have hu (i) : ∑ j, T i j = 1 := by
    have h₁ : ∑ j, F i (j+1) = ∑ j, F i j := Equiv.sum_comp (Equiv.addRight 1) _
    simp only [T,inner_pair,sum_add_distrib,h₁,twice,zero_add]
    simp [unitAt]
  have ht := symmetric_sum T hs hd
  simp only [hu,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one] at ht
  have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp ht
  omega

set_option maxHeartbeats 1000000 in
lemma terminal (Q : Coupling p) (hg : (gaps Q).card ≤ 1) (hf : Q.rel f f) (x y : ZMod p) :
    f x = f y := by
  by_cases h : (gaps Q).Nonempty
  · obtain ⟨a,ha⟩ := h
    have he (z : ZMod p) (hz : z ≠ a) : f z = f (z+1) :=
      by_contra fun he => hz (card_le_one_iff.mp hg (mem_filter.mpr ⟨mem_univ _,f,hf,he⟩) ha)
    have ht := one_gap (L:=fun z => ((f z).val:ℤ)) (s:=(1:ZMod p)) one_ne_zero a
      (fun z hz => by rw [he z hz]) x y
    exact (show ∀ u v : B, (u.val:ℤ)=v.val → u=v by decide) _ _ ht
  have he (z : ZMod p) : f z = f (z+1) :=
    by_contra fun hn => h ⟨z,mem_filter.mpr ⟨mem_univ _,f,hf,hn⟩⟩
  have hi (n : ℕ) : f 0 = f n := by
    induction n with
    | zero => simp
    | succ n ih => rw [ih,Nat.cast_succ]; exact he _
  simpa using (hi x.val).symm.trans (hi y.val)

set_option maxHeartbeats 1000000 in
lemma back (hs : Pass Q o) (hf : Q.rel f h) (ht : Link o f g)
    (k : B) (hg : ∀ z, g z = k) (hh : ∀ z, h z = k) : ∀ z, f z=k := by
  have he : Q.rel (fun i => f i+k) 0 := by
    have hu := Q.translate hf k
    rwa [show (fun i => h i+k) = (0:Profile p) by funext i;rw [hh,twice];rfl] at hu
  have hl : Link o (fun i => f i+k) 0 := by
    cases o with
    | none =>
      funext x
      rw [show f = g from ht,hg,twice]
      rfl
    | some z =>
      change Pulse z f g at ht
      refine ⟨congrArg (· + k) ht.1,rfl,?_⟩
      intro x ha hb
      exact (congrArg (· + k) ((ht.2.2 _ ha hb).trans (hg x))).trans (twice k)
  exact fun z => (show ∀ a b : B, a+b=0 → a=b by decide) _ _ (congrFun (back_zero hs he hl) z)

def Trace (s : ZMod p) (L : ℕ → Option (ZMod p)) (m : ℕ) (Q : Coupling p) :=
  ∀ (F : ℕ → Profile p) (h : Profile p), (initial s).rel (F 0) h →
    (∀ i < m, Link (L i) (F i) (F (i+1))) →
    Q.rel (F m) h ∧ (∀ k : B, (∀ z, F m z=k) → (∀ z, h z=k) → ∀ i ≤ m, ∀ z, F i z=k)

lemma Trace.start (s : ZMod p) (L : ℕ → Option (ZMod p)) : Trace s L 0 (initial s) := by
  exact fun F h he _ => ⟨he,fun k hf _ i hi z => by rw [Nat.eq_zero_of_le_zero hi,hf]⟩

lemma Trace.step {L R : ℕ → Option (ZMod p)} (h : Trace s L m Q)
    (he : ∀ i < m, R i = L i) (hs : Pass Q (R m)) : Trace s R (m+1) (Q.next (R m)) := by
  intro F f h₀ ht
  obtain ⟨ha,hb⟩ := h F f h₀ (fun i hi => he i hi ▸ ht _ (by omega : i < m+1))
  have hl := ht m (by omega)
  refine ⟨⟨_,ha,hl⟩,?_⟩
  intro k hf hh i hi z
  rcases Nat.eq_or_lt_of_le hi with rfl|hi
  · exact hf _
  exact hb _ (back hs ha hl k hf hh) hh i (by omega) z

set_option maxHeartbeats 1000000 in
lemma closing_step (ho : p % 2=1) (Q : Coupling p) (h : (gaps Q).card + m ≤ n)
    (hm : m < n) :
    ∃ z : ZMod p, Pass Q (some z) ∧ (gaps (Q.next (some z))).card + m < n := by
  by_cases hu : (gaps Q).Nonempty
  · obtain ⟨z,hz⟩ := hu
    have hf := gap_good hz
    refine ⟨z,fun u he hu => hf (danger_flip (Option.some.inj he ▸ hu)),?_⟩
    have := card_le_card (trim hf)
    have := card_erase_add_one hz
    omega
  obtain ⟨z,hz⟩ := available ho Q
  refine ⟨z,fun u he hu => hz (danger_flip (Option.some.inj he ▸ hu)),?_⟩
  have hh := (trim hz).trans (erase_subset _ _)
  rw [not_nonempty_iff_eq_empty.mp hu] at hh
  rw [subset_empty.mp hh,card_empty,zero_add]
  exact hm

/- Vertices are numbered 0,...,n-1 along the main cycle. Every
   vertex except the last has one edge directed to a later vertex.
   Chords use a separate color coordinate at each endpoint. -/
structure Tree (p n : ℕ) where
  dst : ℕ → ℕ
  kind : ℕ → ℕ
  left : ℕ → ZMod p
  right : ℕ → ZMod p
  later : ∀ i, i+1 < n → i < dst i ∧ dst i < n
  plain : ∀ i, i+1 < n → kind i=0 → dst i=i+1 ∧ left i=0 ∧ right i=0
  few : ∀ k, k ≠ 0 → ((Finset.range (n-1)).filter fun i => kind i=k).card < p
  early : ∀ i, i+1 < n → kind i≠0 → dst i+p < n
  distinct : ∀ i, i+1 < n → kind i≠0 → ∀ j, j+1 < n → kind j≠0 →
    (dst i = dst j → i=j) ∧ dst i ≠ j ∧ (p=3 → dst i+1 ≠ dst j)

def Tree.play (D : Tree p n) (g : ℕ → ZMod p) (i : ℕ) :=
  if D.kind i=0 then some (g i) else none

def Tree.color (D : Tree p n) (g : ℕ → ZMod p) (i : ℕ) := g i + D.right i
def Tree.tint (D : Tree p n) (g : ℕ → ZMod p) (i : ℕ) := g i + D.left i

structure Legal (D : Tree p n) (g : ℕ → ZMod p) (m : ℕ) : Prop where
  meet : ∀ i j, i < j → j < m → D.dst i = j → D.color g i ≠ D.tint g j
  same : ∀ i j, i < j → j < m → D.dst i = D.dst j → D.color g i ≠ D.color g j
  shades : ∀ i j, i < j → j < m → D.kind j ≠ 0 → D.kind i = D.kind j → g i ≠ g j

variable {D : Tree p n} {G : ℕ → ZMod p}

def Usable (D : Tree p n) (G : ℕ → ZMod p) (m : ℕ) (x : ZMod p) :=
  ∀ i < m, (D.dst i=m → D.color G i ≠ x+D.left m) ∧
    (D.dst i=D.dst m → D.color G i ≠ x+D.right m) ∧
    (D.kind m≠0 → D.kind i=D.kind m → G i ≠ x)

set_option maxHeartbeats 1000000 in
lemma Legal.push (h : Legal D G m) (hu : Usable D G m z) : Legal D (update G m z) (m+1) := by
  constructor
  · intro i j hij hj he
    rw [Tree.color,update_of_ne (show i≠m by omega)]
    by_cases ht : j=m
    · subst ht;rw [Tree.tint,update_self];exact (hu _ hij).1 he
    rw [Tree.tint,update_of_ne ht]
    exact h.meet _ _ hij (by omega) he
  · intro i j hij hj he
    rw [Tree.color,update_of_ne (show i≠m by omega)]
    by_cases ht : j=m
    · subst ht;rw [Tree.color,update_self];exact (hu _ hij).2.1 he
    rw [Tree.color,update_of_ne ht]
    exact h.same _ _ hij (by omega) he
  intro i j hij hj hk he
  rw [update_of_ne (show i≠m by omega)]
  by_cases ht : j=m
  · subst ht;rw [update_self];exact (hu _ hij).2.2 hk he
  rw [update_of_ne ht]
  exact h.shades _ _ hij (by omega) hk he

lemma free_color (S : Finset (ZMod p)) (h : S.card < p) : ∃ x, x ∉ S := by
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (univ : Finset (ZMod p)).card by rw [card_univ,ZMod.card];exact h)
  exact ⟨x,hx⟩

set_option maxHeartbeats 1000000 in
lemma Tree.chord (D : Tree p n) (G : ℕ → ZMod p) (hm : m+1<n) (hk : D.kind m≠0) :
    ∃ z, Usable D G m z := by
  let S := (Finset.range (n-1)).filter fun i => D.kind i = D.kind m
  have hmem : m ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),rfl⟩
  have ht : S.card < p := D.few _ hk
  let x := D.color G (m-1) - D.left m
  have hlt : (insert x ((S.erase m).image G)).card < p := by
    have := card_insert_le x ((S.erase m).image G)
    have := card_image_le (s:=S.erase m) (f:=G)
    have := card_erase_add_one hmem
    omega
  obtain ⟨z,hz⟩ := free_color _ hlt
  refine ⟨z,?_⟩
  intro i hi
  have hi' : i+1 < n := by omega
  have hd := D.later m hm
  refine ⟨?_,?_,?_⟩
  · intro he hx
    by_cases hn : D.kind i=0
    · have := (D.plain i hi' hn).1
      apply hz
      apply mem_insert.mpr
      left
      rw [show x = D.color G (m-1) - D.left m from rfl,show m-1=i by omega,hx,add_sub_cancel_right]
    exact (D.distinct i hi' hn m hm hk).2.1 he
  · intro he
    by_cases hn : D.kind i=0
    · have := (D.plain i hi' hn).1
      omega
    exact ((ne_of_lt hi) ((D.distinct i hi' hn m hm hk).1 he)).elim
  intro _ he hx
  have hh : i ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩
  exact hz (mem_insert_of_mem (mem_image.mpr ⟨i,mem_erase.mpr ⟨ne_of_lt hi,hh⟩,hx⟩))

def incoming (D : Tree p n) (m x : ℕ) :=
  (Finset.range m).filter fun i => D.kind i ≠ 0 ∧ D.dst i=x

def banned (D : Tree p n) (G : ℕ → ZMod p) (m : ℕ) :=
  (incoming D m m ∪ incoming D m (m+1)).image (D.color G)

set_option maxHeartbeats 1000000 in
lemma banned_card (D : Tree p n) (G : ℕ → ZMod p) (hm : m+1<n) :
    (banned D G m).card ≤ 2 ∧ (p=3 → (banned D G m).card ≤ 1) := by
  have ht (x i j : ℕ) (hi : i ∈ incoming D m x) (hj : j ∈ incoming D m x) : i=j := by
    obtain ⟨hi,hi',he⟩ := mem_filter.mp hi
    obtain ⟨hj,hj',he'⟩ := mem_filter.mp hj
    rw [mem_range] at hi hj
    exact (D.distinct i (by omega) hi' j (by omega) hj').1 (he.trans he'.symm)
  have h₁ (x) : (incoming D m x).card ≤ 1 := card_le_one.mpr fun i hi j hj => ht x i j hi hj
  have hc : (banned D G m).card ≤ (incoming D m m).card + (incoming D m (m+1)).card :=
    card_image_le.trans (card_union_le _ _)
  refine ⟨hc.trans (Nat.add_le_add (h₁ m) (h₁ (m+1))),?_⟩
  intro hp
  by_cases ha : (incoming D m m).Nonempty
  · obtain ⟨i,hi⟩ := ha
    have he : incoming D m (m+1) = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨j,hj⟩
      obtain ⟨hi,hi',he⟩ := mem_filter.mp hi
      obtain ⟨hj,hj',he'⟩ := mem_filter.mp hj
      rw [mem_range] at hi hj
      exact (D.distinct i (by omega) hi' j (by omega) hj').2.2 hp (by rw [he,he'])
    rw [he,card_empty,add_zero] at hc
    exact hc.trans (h₁ _)
  rw [not_nonempty_iff_eq_empty.mp ha,card_empty,zero_add] at hc
  exact hc.trans (h₁ _)

def Last (D : Tree p n) (G : ℕ → ZMod p) (m : ℕ) (Q : Coupling p) :=
  ∀ i, i+1=m → D.kind i=0 → G i ∈ danger Q

set_option maxHeartbeats 1000000 in
lemma main_ok (hm : m+1<n) (hk : D.kind m=0) (hl : Last D G m Q)
    (hz : z ∉ banned D G m) (hh : Pass Q (some z)) : Usable D G m z := by
  intro i hi
  have h₁ := (D.plain m hm hk)
  have hi' : i+1 < n := by omega
  have ha (he : D.dst i=m ∨ D.dst i=m+1) : D.color G i ≠ z := by
    intro ht
    by_cases h : D.kind i=0
    · obtain ⟨h₂,_,h₃⟩ := D.plain i hi' h
      rw [Tree.color,h₃,add_zero] at ht
      exact hh z rfl (ht ▸ hl i (by omega) h)
    apply hz
    refine mem_image.mpr ⟨i,mem_union.mpr ?_,ht⟩
    rcases he with he|he
    · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr hi,h,he⟩)
    exact Or.inr (mem_filter.mpr ⟨mem_range.mpr hi,h,he⟩)
  simp only [h₁.1,h₁.2.1,h₁.2.2,add_zero]
  exact ⟨fun he => ha (Or.inl he),fun he => ha (Or.inr he),fun h => (h hk).elim⟩

set_option maxHeartbeats 1000000 in
lemma main_choice (hp : 2 < p) (ho : p % 2=1) (hm : m+1<n) (hk : D.kind m=0)
    (hl : Last D G m Q) (he : (gaps Q).card + m ≤ n) :
    ∃ z, Usable D G m z ∧ Pass Q (some z) ∧ (gaps (Q.next (some z))).card + m < n := by
  by_cases ht : m+p<n
  · have h₁ := danger_size hp Q
    have h₂ := banned_card D G hm
    have hc : (danger Q ∪ banned D G m).card < p := by
      have := card_union_le (danger Q) (banned D G m)
      by_cases he : p=3
      · have := h₂.2 he;omega
      omega
    obtain ⟨z,hz⟩ := free_color _ hc
    obtain ⟨hz,hb⟩ := not_or.mp (mt mem_union.mpr hz)
    have hs : Pass Q (some z) := fun _ h => (Option.some.inj h) ▸ hz
    have := card_le_univ (gaps (Q.next (some z)))
    rw [ZMod.card] at this
    exact ⟨_,main_ok hm hk hl hb hs,hs,by omega⟩
  obtain ⟨z,hs,hg⟩ := closing_step ho Q he (by omega)
  have hb : z ∉ banned D G m := by
    intro hz
    obtain ⟨i,hi,_⟩ := mem_image.mp hz
    have impossible (x : ℕ) (hx : m ≤ x) (hi : i ∈ incoming D m x) : False := by
      obtain ⟨hi,hk,he⟩ := mem_filter.mp hi
      rw [mem_range] at hi
      have := D.early i (by omega) hk
      omega
    exact (mem_union.mp hi).elim (impossible _ le_rfl) (impossible _ (Nat.le_succ _))
  exact ⟨z,main_ok hm hk hl hb hs,hs,hg⟩

set_option maxHeartbeats 1000000 in
lemma prefix_colors (D : Tree p n) (s : ZMod p) (hp : 2 < p) (ho : p % 2=1) (hn : p ≤ n)
    (m : ℕ) (hm : m < n) :
    ∃ G Q, Legal D G m ∧ Last D G m Q ∧ Trace s (D.play G) m Q ∧ (gaps Q).card+m ≤ n := by
  induction m with
  | zero =>
    have ht := card_le_univ (gaps (initial s))
    rw [ZMod.card] at ht
    exact ⟨fun _ => 0,initial s,⟨by simp,by simp,by simp⟩,
      by simp [Last],Trace.start _ _,by omega⟩
  | succ m ih =>
    obtain ⟨G,Q,hg,hl,hr,he⟩ := ih (by omega)
    have hex : ∃ z, Usable D G m z ∧ Pass Q (D.play (update G m z) m) ∧
        (gaps (Q.next (D.play (update G m z) m))).card+m < n := by
      by_cases hk : D.kind m=0
      · simpa only [Tree.play,hk,ite_true,update_self] using main_choice hp ho hm hk hl he
      obtain ⟨z,hz⟩ := D.chord G hm hk
      have h₁ := D.early m hm hk
      have h₂ := (D.later m hm).1
      have := card_le_univ (gaps (Q.next none))
      rw [ZMod.card] at this
      simp only [Tree.play,ite_eq_right hk]
      exact ⟨z,hz,by simp [Pass],by omega⟩
    obtain ⟨z,hz,hs,ht⟩ := hex
    refine ⟨_,_,hg.push hz,?_,hr.step ?_ hs,ht⟩
    · intro i hi hk
      have he := Nat.succ.inj hi
      subst i
      rw [Tree.play,ite_eq_left hk]
      exact last_danger Q _
    intro i hi
    simp only [Tree.play,update_of_ne (ne_of_lt hi)]

def Resolves (D : Tree p n) (s : ZMod p) (G : ℕ → ZMod p) : Prop :=
  ∀ F : ℕ → Profile p, (∀ x, F 0 x = F (n-1) (x-s)) →
    (∀ i < n-1, Link (D.play G i) (F i) (F (i+1))) →
    ∀ i < n, ∀ z, F i z = F (n-1) 0

theorem colors (D : Tree p n) (s : ZMod p) (hp : 2 < p) (ho : p % 2=1) (hn : p ≤ n) :
    ∃ G, Legal D G (n-1) ∧ Resolves D s G := by
  obtain ⟨G,Q,hg,_,hr,he⟩ := prefix_colors D s hp ho hn (n-1) (by omega)
  refine ⟨G,hg,?_⟩
  intro F hf hat i hi z
  obtain ⟨h₁,h₂⟩ := hr F (F (n-1)) hf hat
  have ht (z) := terminal Q (by omega) h₁ z 0
  exact h₂ _ ht ht i (by omega) z

end
end LiftOdd

namespace LiftOdd
noncomputable section
open Finset Function CaySq
open scoped Classical
variable {p n m i j k l r : ℕ} [Fact p.Prime]
variable {z a b c s t u v : ZMod p}
variable {C : ℕ → Option (ZMod p)} {X : ℕ → Profile p}
variable {D : Tree p n} {G : ℕ → ZMod p}

lemma flat {f : Profile p} (hs : s ≠ 0) (z : ZMod p) (h : ∀ i, i ≠ z → f i = f (i+s))
    (i j : ZMod p) : f i = f j := by
  have ht := one_gap (L:=fun x => ((f x).val:ℤ)) hs z (fun x hx => by rw [h x hx]) i j
  exact (show ∀ x y : B, (x.val:ℤ)=y.val → x=y by decide) _ _ ht

lemma sole_change {F : ℕ → B} (hn : F n = F 0) (hi : i < n)
    (h : ∀ j < n, j ≠ i → F j = F (j+1)) : F i = F (i+1) := by
  have he (x y : ℕ) (ha : x ≤ y) (hb : y ≤ n) (hc : y ≤ i ∨ i < x) : F x = F y := by
    induction y, ha using Nat.le_induction with
    | base => rfl
    | succ y hy ih =>
      exact (ih (by omega) (by omega)).trans (h _ hb (by omega))
  exact (he 0 i (by omega) hi.le (Or.inl le_rfl)).symm.trans
    (hn.symm.trans (he _ _ hi le_rfl (Or.inr (Nat.lt_succ_self _))).symm)

structure Rainbow (p n : ℕ) [Fact p.Prime] (C : ℕ → Option (ZMod p)) : Prop where
  unique : ∀ i < n, ∀ j < n, ∀ z, C i=some z → C j=some z → i=j
  covers : ∃ z : ZMod p, ∀ x, (∃ i < n, C i=some x) ↔ x≠z

set_option maxHeartbeats 1000000 in
lemma Rainbow.closed (h : Rainbow p n C) (hl : ∀ i < n, Link (C i) (X i) (X (i+1)))
    (he : X n = X 0) : ∀ i < n, X i = X (i+1) := by
  let jump (z : ZMod p) := ∃ i < n, C i=some z ∧ X i ≠ X (i+1)
  have hk (i) (hi : i<n) (hn : X i ≠ X (i+1)) :
      ∃ z, C i = some z ∧ Pulse z (X i) (X (i+1)) := by
    have hh := hl i hi
    cases hz : C i with
    | none => rw [hz] at hh; exact (hn hh).elim
    | some z => rw [hz] at hh; exact ⟨z,rfl,hh⟩
  have move (z : ZMod p) (hz : jump z) : jump (z-1) := by
    obtain ⟨i,hi,hm,hne⟩ := hz
    by_contra hn
    have ht := hl i hi
    rw [hm] at ht
    change Pulse z (X i) (X (i+1)) at ht
    have ho : X i z = X (i+1) z := by
      apply sole_change (F:=fun k => X k z) (by rw [he]) hi
      intro j hj hji
      by_cases hh : X j = X (j+1)
      · rw [hh]
      obtain ⟨u,hu,hp⟩ := hk j hj hh
      refine hp.2.2 _ ?_ ?_
      · rintro rfl
        exact hji (h.unique j hj i hi _ hu hm)
      intro hu'
      exact hn ⟨j,hj,by rwa [hu',add_sub_cancel_right],hh⟩
    apply hne
    funext x
    by_cases hx : x=z
    · rwa [hx]
    by_cases hy : x=z+1
    · rw [hy,← ht.1,← ht.2.1,ho]
    exact ht.2.2 _ hx hy
  obtain ⟨a,ha⟩ := h.covers
  have no (m : ℕ) : ¬ jump (a+m) := by
    induction m with
    | zero =>
      rw [Nat.cast_zero,add_zero]
      rintro ⟨i,hi,ht,_⟩
      exact ((ha a).mp ⟨i,hi,ht⟩) rfl
    | succ m ih =>
      intro hh
      apply ih
      simpa only [Nat.cast_succ,← add_assoc,add_sub_cancel_right] using move _ hh
  intro i hi
  by_contra hn
  obtain ⟨z,hz,_⟩ := hk i hi hn
  have hh := no (z-a).val
  rw [ZMod.natCast_zmod_val,add_sub_cancel] at hh
  exact hh ⟨i,hi,hz,hn⟩

def Seals (n : ℕ) (s : ZMod p) (C : ℕ → Option (ZMod p)) : Prop :=
  ∀ X : ℕ → Profile p, (∀ x, X n x = X 0 (x+s)) →
    (∀ i < n, Link (C i) (X i) (X (i+1))) →
      ∀ i < n, ∀ z, X i z = X 0 0

set_option maxHeartbeats 1000000 in
lemma secondary (hs : s=0 → Rainbow p n C) (ht : s≠0 → ∀ i<n, C i=none) : Seals n s C := by
  intro X hw hl i hi z
  have he : ∀ j<n, X j = X (j+1) := by
    by_cases h : s=0
    · exact (hs h).closed hl (by funext k;rw [hw,h,add_zero])
    intro j hj
    have hh := hl j hj
    rw [ht h _ hj] at hh
    exact hh
  have h₀ (j) (hj : j ≤ n) : X j = X 0 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [← he _ hj,ih (by omega)]
  rw [h₀ _ hi.le]
  by_cases h : s=0
  · obtain ⟨a,ha⟩ := (hs h).covers
    apply flat (s:=1) one_ne_zero a _ z 0
    intro k hk
    obtain ⟨j,hj,ht⟩ := (ha k).mpr hk
    have hh := hl j hj
    rw [ht,h₀ _ hj.le] at hh
    exact (show Pulse k (X 0) _ from hh).1
  exact flat h 0 (fun k _ => by rw [← hw,h₀ _ le_rfl]) _ _

lemma main_seals (hn : 0 < n) (h : Resolves D s G)
    (ht : ∀ i < n-1, C i = D.play G i) (he : C (n-1) = none) :
    Seals n s C := by
  intro X hw hl i hi z
  have h₁ := hl (n-1) (by omega)
  rw [he,Nat.sub_add_cancel hn] at h₁
  have hf (x) : X 0 x = X (n-1) (x-s) := by
    rw [show X (n-1) = X n from h₁,hw,sub_add_cancel]
  have hh := h X hf (fun j hj => by rw [← ht j hj];exact hl _ (by omega))
  exact (hh _ hi _).trans (hh 0 hn 0).symm

def EndsAt (D : Tree p n) (G : ℕ → ZMod p) (e i : ℕ) (z : ZMod p) : Prop :=
  (e=i ∧ D.tint G e=z) ∨ (D.dst e=i ∧ D.color G e=z)

def Selected (D : Tree p n) (G : ℕ → ZMod p) (i : ℕ) (z : ZMod p) : Prop :=
  ∃ e < n-1, EndsAt D G e i z

lemma Legal.unique (h : Legal D G (n-1)) (hi : i < n-1) (hj : j < n-1)
    (ha : EndsAt D G i k z) (hb : EndsAt D G j k z) : i=j := by
  have aux (i j : ℕ) (hl : i<j) (hj : j<n-1) (ha : EndsAt D G i k z)
      (hb : EndsAt D G j k z) : False := by
    have ht := D.later j (by omega)
    rcases ha with ⟨he,h₁⟩|⟨he,h₁⟩ <;> rcases hb with ⟨he',h₂⟩|⟨he',h₂⟩
    · omega
    · omega
    · exact h.meet _ _ hl hj (by omega) (h₁.trans h₂.symm)
    exact h.same _ _ hl hj (by omega) (h₁.trans h₂.symm)
  exact le_antisymm (le_of_not_gt fun hl => aux j i hl hi hb ha)
    (le_of_not_gt fun hl => aux i j hl hj ha hb)

/- The vertical factor needs only the upward tree. In column i,
   all steps except the one directed to a later column are already
   forced equal, so the circle forces that one as well. -/
set_option maxHeartbeats 1000000 in
lemma climb (D : Tree p n) (G : ℕ → ZMod p) (X : ℕ → Profile p)
    (hu : ∀ i < n, ∀ z, ¬ Selected D G i z → X i z = X i (z+1))
    (he : ∀ e < n-1, X e (D.tint G e) = X (D.dst e) (D.color G e) ∧
      X e (D.tint G e+1) = X (D.dst e) (D.color G e+1)) :
    ∀ i < n, ∀ z, X i z = X (n-1) 0 := by
  have hflat (i : ℕ) (hi : i < n) : ∀ z u, X i z = X i u := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      apply flat (f:=X i) (s:=1) one_ne_zero (D.tint G i)
      intro z hz
      by_cases ht : Selected D G i z
      · obtain ⟨e,hm,ht⟩ := ht
        rcases ht with ⟨h,h'⟩|⟨h,h'⟩
        · exact (hz (by rw [← h,← h'])).elim
        have he' := (D.later e (by omega)).1
        rw [← h,← h',← (he e hm).1,← (he e hm).2]
        exact ih e (by omega) (by omega) _ _
      exact hu i hi z ht
  have htop (m i : ℕ) (hi : i < n) (hm : n-1 ≤ i+m) : X i 0 = X (n-1) 0 := by
    induction m generalizing i with
    | zero => rw [show i=n-1 by omega]
    | succ m ih =>
      by_cases hn : i=n-1
      · rw [hn]
      have hlt : i < n-1 := by omega
      have ht := D.later i (by omega)
      exact (hflat i hi 0 _).trans ((he i hlt).1.trans
        ((hflat _ ht.2 _ 0).trans (ih _ ht.2 (by omega))))
  exact fun i hi z => (hflat i hi z 0).trans (htop n i hi (by omega))

end
end LiftOdd

namespace LiftOdd
noncomputable section
open Finset Function CaySq
open scoped Classical
variable {p n m i j k l r : ℕ} [Fact p.Prime]
variable {z a b c s t u v : ZMod p}
variable {C : ℕ → Option (ZMod p)} {X : ℕ → Profile p}
variable {D : Tree p n} {G : ℕ → ZMod p}
variable {A ι : Type} [AddCommGroup A] [Fintype A] {x y : A}
variable {f g d : Net A} {F : A → ℤ} {U V : ZMod p → A} {P : ℕ → ZMod p → A}
variable {o : Option (ZMod p)}

/- Integral symmetric edge weights. -/
structure Good (f : Net A) : Prop where
  nn : ∀ x y, 0 ≤ f x y
  sym : ∀ x y, f x y = f y x

lemma Good.add (hf : Good f) (hg : Good g) : Good (f+g) :=
  ⟨fun x y => add_nonneg (hf.nn _ _) (hg.nn _ _),
    fun x y => congrArg₂ (· + ·) (hf.sym _ _) (hg.sym _ _)⟩

lemma good_zero : Good (0:Net A) := ⟨fun _ _ => le_rfl,fun _ _ => rfl⟩

lemma good_sum {S : Finset ι} {f : ι → Net A} (h : ∀ i ∈ S, Good (f i)) :
    Good (∑ i ∈ S, f i) := by
  constructor
  · intro x y
    rw [net_apply]
    exact sum_nonneg fun i hi => (h i hi).nn _ _
  intro x y
  rw [net_apply,net_apply]
  exact sum_congr rfl fun i hi => (h i hi).sym _ _

lemma left_still (hg : Good g) (h : Still (f+g) F) : Still f F :=
  fun x y hh => h (add_pos_of_pos_of_nonneg hh (hg.nn x y))

lemma right_still (hf : Good f) (h : Still (f+g) F) : Still g F :=
  fun x y hh => h (add_pos_of_nonneg_of_pos (hf.nn x y) hh)

lemma part_still {S : Finset ι} {f : ι → Net A} (h : ∀ i ∈ S, Good (f i))
    (hf : Still (∑ i ∈ S, f i) F) (i) (hi : i ∈ S) : Still (f i) F := by
  intro x y ht
  apply hf
  rw [net_apply]
  exact ht.trans_le (single_le_sum (f:=fun i => f i x y) (fun _ ha => (h _ ha).nn _ _) hi)

def edge (x y : A) : Net A := fun u v =>
  bit (u=x ∧ v=y) + bit (u=y ∧ v=x)

lemma good_edge (x y : A) : Good (edge x y) := by
  refine ⟨fun _ _ => add_nonneg (bit_nn _) (bit_nn _),?_⟩
  intro a b
  simp only [edge,and_comm]
  rw [add_comm]

lemma edge_swap (x y : A) : edge x y = edge y x := by
  funext a b
  exact add_comm _ _

lemma edge_still (h : Still (edge x y) F) : F x = F y :=
  h (add_pos_of_pos_of_nonneg (bit_pos.mpr ⟨rfl,rfl⟩) (bit_nn _))

lemma row_edge (x y a : A) : row (edge x y) a = bit (a=x) + bit (a=y) := by
  simp only [row,edge,sum_add_distrib]
  have ht (P : Prop) (b : A) : ∑ v, bit (P ∧ v=b) = bit P := by
    by_cases h : P <;> simp [bit,h]
  rw [ht,ht]

def vert (U : ZMod p → A) (z : ZMod p) := edge (U z) (U (z+1))
def rail (U V : ZMod p → A) (z : ZMod p) := edge (U z) (V z)
def sides (U V : ZMod p → A) (z : ZMod p) := rail U V z + rail U V (z+1)
def exchange (U V : ZMod p → A) (z : ZMod p) :=
  (vert U z + vert V z) - sides U V z

lemma exchange_swap (U V : ZMod p → A) (z : ZMod p) :
    exchange U V z = exchange V U z := by
  rw [exchange,exchange,add_comm (vert U z),sides,sides]
  simp only [rail]
  rw [edge_swap (U z),edge_swap (U (z+1))]

def sweep (U V : ZMod p → A) := ∑ z, rail U V z
def retained (U V : ZMod p → A) (z : ZMod p) :=
  ∑ x ∈ univ \ ({z,z+1} : Finset (ZMod p)), rail U V x

def lane (U V : ZMod p → A) (o : Option (ZMod p)) :=
  match o with
  | none => sweep U V
  | some z => retained U V z + (vert U z + vert V z)

lemma good_rail (U V : ZMod p → A) (z : ZMod p) : Good (rail U V z) := good_edge _ _
lemma good_vert (U : ZMod p → A) (z : ZMod p) : Good (vert U z) := good_edge _ _
lemma good_sides (U V : ZMod p → A) (z : ZMod p) : Good (sides U V z) :=
  (good_rail _ _ _).add (good_rail _ _ _)
lemma good_retained (U V : ZMod p → A) (z : ZMod p) : Good (retained U V z) :=
  good_sum fun _ _ => good_rail _ _ _
lemma good_lane (U V : ZMod p → A) (o : Option (ZMod p)) : Good (lane U V o) := by
  cases o with
  | none => exact good_sum fun _ _ => good_rail _ _ _
  | some z => exact (good_retained _ _ _).add ((good_vert _ _).add (good_vert _ _))

lemma lane_change (U V : ZMod p → A) (z : ZMod p) :
    lane U V (some z) = sweep U V + exchange U V z := by
  rw [lane,sweep,← sum_sdiff (subset_univ ({z,z+1} : Finset (ZMod p))),
    sum_pair (by simp : z ≠ z+1),exchange,sides,retained]
  abel

lemma row_sub (f g : Net A) (x : A) : row (f-g) x = row f x - row g x := by
  simp [row,sum_sub_distrib]

lemma exchange_zero (U V : ZMod p → A) (z : ZMod p) (x : A) :
    row (exchange U V z) x = 0 := by
  simp only [exchange,vert,sides,rail,row_sub,row_add,row_edge]
  abel

def tone (F : A → ℤ) (a : A) (x : A) : B := if F x = F a then 1 else 0

lemma tone_mono (h : ∀ x y a, tone F a x = tone F a y) : ∀ x y, F x = F y := by
  intro x y
  by_contra hn
  have ht := h x y y
  simp [tone,hn] at ht

set_option maxHeartbeats 1000000 in
lemma lane_link (hf : Still (lane U V o) F) (a : A) :
    Link o (fun z => tone F a (U z)) (fun z => tone F a (V z)) := by
  have mono (x y : A) (h : Still (edge x y) F) : tone F a x = tone F a y := by
    simp only [tone,edge_still h]
  cases o with
  | none =>
    funext x
    exact mono _ _ (part_still (fun i _ => good_rail U V i) hf x (mem_univ _))
  | some z =>
    rw [lane] at hf
    have hv := right_still (good_retained _ _ _) hf
    have hr := left_still ((good_vert _ _).add (good_vert _ _)) hf
    refine ⟨mono _ _ (left_still (good_vert _ _) hv),mono _ _ (right_still (good_vert _ _) hv),?_⟩
    intro x hx hx'
    exact mono _ _ (part_still (fun i _ => good_rail U V i) hr x
      (mem_sdiff.mpr ⟨mem_univ _,by simp [hx,hx']⟩))

structure Chart (n : ℕ) (P : ℕ → ZMod p → A) : Prop where
  all : ∀ x, ∃ i < n, ∃ z, P i z=x
  uniq : ∀ i < n, ∀ j < n, ∀ z u, P i z=P j u → i=j ∧ z=u

def lineWeight (U : ZMod p → A) (x : A) := ∑ z, bit (x = U z)

lemma Chart.mass (h : Chart n P) (x : A) :
    ∑ i ∈ Finset.range n, lineWeight (P i) x = 1 := by
  obtain ⟨i,hi,z,rfl⟩ := h.all x
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  · rw [lineWeight,sum_eq_single_of_mem z (mem_univ _)]
    · exact bit_yes rfl
    intro u _ hu
    exact bit_no fun he => hu (h.uniq _ hi _ hi _ _ he).2.symm
  intro j hj hj'
  exact sum_eq_zero fun u _ => bit_no fun he =>
    hj' (h.uniq _ hi _ (mem_range.mp hj) _ _ he).1.symm

lemma shift_weight (U : ZMod p → A) (s : ZMod p) (x : A) :
    lineWeight (fun z => U (z+s)) x = lineWeight U x :=
  Equiv.sum_comp (Equiv.addRight s) (fun z => bit (x=U z))

lemma lane_row (U V : ZMod p → A) (o : Option (ZMod p)) (x : A) :
    row (lane U V o) x = lineWeight U x + lineWeight V x := by
  have he : row (sweep U V) x = lineWeight U x + lineWeight V x := by
    rw [sweep,row_sum]
    simp only [rail,row_edge,sum_add_distrib,lineWeight]
  cases o with
  | none => exact he
  | some z => rw [lane_change,row_add,exchange_zero,add_zero,he]

def spanNet (n : ℕ) (P : ℕ → ZMod p → A) (C : ℕ → Option (ZMod p)) :=
  ∑ i ∈ Finset.range n, lane (P i) (P (i+1)) (C i)

set_option maxHeartbeats 1000000 in
lemma Chart.ring (h : Chart n P) (hw : ∀ z, P n z = P 0 (z+s)) (hc : Seals n s C) :
    Round (spanNet n P C) := by
  have hg : Good (spanNet n P C) := good_sum (fun _ _ => good_lane _ _ _)
  refine ⟨hg.nn,hg.sym,?_,?_⟩
  · intro x
    rw [spanNet,row_sum]
    simp only [lane_row,sum_add_distrib,h.mass]
    have hh : lineWeight (P n) x = lineWeight (P 0) x := by
      rw [show P n = (fun z => P 0 (z+s)) from funext hw,shift_weight]
    have ht := Finset.sum_range_succ' (fun i => lineWeight (P i) x) n
    rw [sum_range_succ,hh,h.mass] at ht
    omega
  intro F hf
  apply tone_mono
  intro x y a
  have hl := hc (fun i z => tone F a (P i z))
    (fun z => by rw [hw]) (fun i hi =>
      lane_link (part_still (fun j _ => good_lane (P j) (P (j+1)) (C j)) hf i (mem_range.mpr hi)) a)
  obtain ⟨i,hi,z,rfl⟩ := h.all x
  obtain ⟨j,hj,u,rfl⟩ := h.all y
  exact (hl i hi z).trans (hl j hj u).symm

def fromCol (D : Tree p n) (P : ℕ → ZMod p → A) (e : ℕ) (z : ZMod p) :=
  P e (z+D.left e)
def toCol (D : Tree p n) (P : ℕ → ZMod p → A) (e : ℕ) (z : ZMod p) :=
  P (D.dst e) (z+D.right e)
def swapEdge (D : Tree p n) (G : ℕ → ZMod p) (P : ℕ → ZMod p → A) (e : ℕ) :=
  exchange (fromCol D P e) (toCol D P e) (G e)

def pillar (n : ℕ) (P : ℕ → ZMod p → A) :=
  ∑ i ∈ Finset.range n, ∑ z, vert (P i) z
def remain (D : Tree p n) (G : ℕ → ZMod p) (P : ℕ → ZMod p → A) :=
  ∑ i ∈ Finset.range n, ∑ z, if Selected D G i z then (0 : Net A) else vert (P i) z
def jumpNet (D : Tree p n) (G : ℕ → ZMod p) (P : ℕ → ZMod p → A) :=
  ∑ e ∈ Finset.range (n-1), sides (fromCol D P e) (toCol D P e) (G e)

set_option maxHeartbeats 1000000 in
lemma sum_selected {M : Type} [AddCommMonoid M] (h : Legal D G (n-1)) (w : ℕ → ZMod p → M) :
    (∑ i ∈ Finset.range n, ∑ z, if Selected D G i z then w i z else 0) =
    ∑ e ∈ Finset.range (n-1), (w e (D.tint G e) + w (D.dst e) (D.color G e)) := by
  let q := fun (e i : ℕ) (z : ZMod p) => if EndsAt D G e i z then w i z else 0
  have he (i) (z) : (if Selected D G i z then w i z else 0) =
      ∑ e ∈ Finset.range (n-1), q e i z := by
    by_cases ha : Selected D G i z
    · rw [ite_eq_left ha]
      obtain ⟨e,he,hh⟩ := ha
      rw [sum_eq_single_of_mem e (mem_range.mpr he)]
      · simp [q,hh]
      intro j hj hne
      exact ite_eq_right (fun h' => hne (h.unique (mem_range.mp hj) he h' hh))
    rw [ite_eq_right ha]
    exact (sum_eq_zero fun e he => ite_eq_right (fun hh => ha ⟨e,mem_range.mp he,hh⟩)).symm
  simp only [he]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [mem_range] at he
  obtain ⟨h₁,h₂⟩ := D.later e (by omega)
  have ht (i z) : q e i z =
      (if e=i then (if D.tint G e=z then w i z else 0) else 0) +
      (if D.dst e=i then (if D.color G e=z then w i z else 0) else 0) := by
    unfold q EndsAt
    by_cases ha : e=i
    · subst i;simp [h₁.ne']
    by_cases hb : D.dst e=i
    · simp [ha,hb,h₁.ne]
    simp [ha,hb]
  simp only [ht,sum_add_distrib]
  rw [sum_eq_single_of_mem e (mem_range.mpr (by omega : e<n)),
    sum_eq_single_of_mem (D.dst e) (mem_range.mpr h₂)]
  · simp
  · intro i hi hn;simp [Ne.symm hn]
  intro i hi hn;simp [Ne.symm hn]

lemma pillar_balance (h : Legal D G (n-1)) (P : ℕ → ZMod p → A) :
    remain D G P + jumpNet D G P + ∑ e ∈ Finset.range (n-1), swapEdge D G P e = pillar n P := by
  have ht (e) :
      sides (fromCol D P e) (toCol D P e) (G e) + swapEdge D G P e =
      vert (P e) (D.tint G e) + vert (P (D.dst e)) (D.color G e) := by
    rw [swapEdge,exchange,add_sub_cancel]
    simp only [vert,fromCol,toCol,Tree.tint,Tree.color,add_right_comm (G e) 1]
  rw [add_assoc,jumpNet,← sum_add_distrib]
  simp only [ht]
  rw [← sum_selected h (fun i z => vert (P i) z),remain,pillar,← sum_add_distrib]
  refine sum_congr rfl (fun i hi => ?_)
  rw [← sum_add_distrib]
  exact sum_congr rfl fun z _ => by split <;> simp

lemma Chart.pillar_row (h : Chart n P) (x : A) : row (pillar n P) x = 2 := by
  have he (i : ℕ) : row (∑ z, vert (P i) z) x =
      lineWeight (P i) x + lineWeight (P i) x := by
    rw [row_sum]
    simp only [vert,row_edge,sum_add_distrib]
    exact congrArg (lineWeight (P i) x + ·) (shift_weight (P i) 1 x)
  rw [pillar,row_sum]
  simp only [he,sum_add_distrib,h.mass]
  decide

lemma good_remain (D : Tree p n) (G : ℕ → ZMod p) (P : ℕ → ZMod p → A) : Good (remain D G P) := by
  refine good_sum (fun i _ => good_sum fun z _ => ?_)
  split
  · exact good_zero
  exact good_vert _ _

lemma good_jump (D : Tree p n) (G : ℕ → ZMod p) (P : ℕ → ZMod p → A) : Good (jumpNet D G P) :=
  good_sum fun _ _ => good_sides _ _ _

lemma remain_still (h : Still (remain D G P) F) (hi : i < n) (hz : ¬ Selected D G i z) :
    F (P i z) = F (P i (z+1)) := by
  let q := fun i z => if Selected D G i z then (0:Net A) else vert (P i) z
  have hg (i z) : Good (q i z) := by
    unfold q
    split
    · exact good_zero
    exact good_vert _ _
  have hu := part_still (f:=fun i => ∑ z, q i z) (fun _ _ => good_sum (fun _ _ => hg _ _)) h i
    (mem_range.mpr hi)
  have ht := part_still (fun _ _ => hg i _) hu z (mem_univ _)
  unfold q at ht
  rw [ite_eq_right hz] at ht
  exact edge_still ht

set_option maxHeartbeats 1000000 in
lemma Chart.upright (h : Chart n P) (hl : Legal D G (n-1)) :
    Round (remain D G P + jumpNet D G P) := by
  have hg := (good_remain D G P).add (good_jump D G P)
  refine ⟨hg.nn,hg.sym,?_,?_⟩
  · intro x
    have hh := h.pillar_row x
    rw [← pillar_balance hl P,row_add,row_sum] at hh
    simpa only [swapEdge,exchange_zero,sum_const_zero,add_zero] using hh
  intro F hf
  have hr := left_still (good_jump _ _ _) hf
  have hj := right_still (good_remain _ _ _) hf
  apply tone_mono
  intro x y a
  have he (e) (hm : e < n-1) :
      F (P e (D.tint G e)) = F (P (D.dst e) (D.color G e)) ∧
      F (P e (D.tint G e+1)) = F (P (D.dst e) (D.color G e+1)) := by
    have hs := part_still (fun i _ => good_sides (fromCol D P i) (toCol D P i) (G i)) hj e
      (mem_range.mpr hm)
    have h₁ := edge_still (left_still (good_rail _ _ _) hs)
    have h₂ := edge_still (right_still (good_rail _ _ _) hs)
    simpa only [fromCol,toCol,Tree.tint,Tree.color,add_right_comm (G e) 1] using And.intro h₁ h₂
  have ht := climb D G (fun i z => tone F a (P i z))
    (fun i hi z hz => by simp only [tone,remain_still hr hi hz])
    (fun e hm => by simp [tone,(he e hm).1,(he e hm).2])
  obtain ⟨i,hi,z,rfl⟩ := h.all x
  obtain ⟨j,hj,u,rfl⟩ := h.all y
  exact (ht i hi z).trans (ht j hj u).symm

/- A dispatch specifies which seam of which cycle is to be switched
   at each upward tree edge. The index is in that cycle's own order. -/
structure Dispatch (D : Tree p n) (k : ℕ) (R : ℕ → ℕ → ZMod p → A)
    (twist : ℕ → ZMod p) where
  idx : ℕ → ℕ
  bound : ∀ e < n-1, D.kind e < k ∧ idx e < n
  unique : ∀ e < n-1, ∀ d < n-1, D.kind e=D.kind d → idx e=idx d → e=d
  same : ∀ e < n-1, D.kind e=0 → idx e=e
  quota : ∀ i < k, i≠0 → ((Finset.range (n-1)).filter fun e => D.kind e=i).card =
    if twist i=0 then p-1 else 0
  fits : ∀ e < n-1, ∀ z,
    exchange (R (D.kind e) (idx e)) (R (D.kind e) (idx e+1)) z =
      exchange (fromCol D (R 0) e) (toCol D (R 0) e) z

variable {R : ℕ → ℕ → ZMod p → A} {twist : ℕ → ZMod p}

def Dispatch.At (M : Dispatch D k R twist) (i j e : ℕ) : Prop :=
  e < n-1 ∧ D.kind e=i ∧ M.idx e=j

def Dispatch.program (M : Dispatch D k R twist) (G : ℕ → ZMod p) (i j : ℕ) :=
  if he : ∃ e, M.At i j e then some (G he.choose) else none

lemma Dispatch.only (M : Dispatch D k R twist) {d e : ℕ} (h : M.At i j e) (h' : M.At i j d) :
    e=d :=
  M.unique e h.1 d h'.1 (h.2.1.trans h'.2.1.symm) (h.2.2.trans h'.2.2.symm)

lemma Dispatch.hit (M : Dispatch D k R twist) (G : ℕ → ZMod p) {e : ℕ} (h : M.At i j e) :
    M.program G i j = some (G e) := by
  have ht : ∃ e, M.At i j e := ⟨e,h⟩
  rw [Dispatch.program,dite_eq_left ht, M.only ht.choose_spec h]

lemma Dispatch.get (M : Dispatch D k R twist) (h : M.program G i j = some z) :
    ∃ e, M.At i j e ∧ G e = z := by
  unfold program at h
  split at h
  · rename_i he
    exact ⟨_,he.choose_spec,Option.some.inj h⟩
  contradiction

lemma Dispatch.miss (M : Dispatch D k R twist) (G : ℕ → ZMod p)
    (h : ∀ e, ¬ M.At i j e) : M.program G i j = none := by
  rw [Dispatch.program,dite_eq_right (not_exists.mpr h)]

set_option maxHeartbeats 1000000 in
lemma Dispatch.primary (M : Dispatch D k R twist) (hn : 0 < n)
    (h : Resolves D (twist 0) G) : Seals n (twist 0) (M.program G 0) := by
  apply main_seals hn h
  · intro j hj
    by_cases ht : D.kind j=0
    · rw [Tree.play,ite_eq_left ht]
      exact M.hit G ⟨hj,ht,M.same j hj ht⟩
    rw [Tree.play,ite_eq_right ht]
    apply M.miss
    rintro e ⟨he,hk,hi⟩
    rw [M.same e he hk] at hi
    exact ht (hi ▸ hk)
  apply M.miss
  rintro e ⟨he,hk,hi⟩
  rw [M.same e he hk] at hi
  omega

set_option maxHeartbeats 1000000 in
lemma Dispatch.other (M : Dispatch D k R twist) (hi : i<k) (hi' : i≠0)
    (h : Legal D G (n-1)) : Seals n (twist i) (M.program G i) := by
  let S := (Finset.range (n-1)).filter fun e => D.kind e=i
  have inj : Set.InjOn G ↑S := by
    intro e he d hd hh
    obtain ⟨he,he'⟩ := mem_filter.mp he
    obtain ⟨hd,hd'⟩ := mem_filter.mp hd
    rcases lt_trichotomy e d with ht|ht|ht
    · exact (h.shades _ _ ht (mem_range.mp hd) (by rwa [hd']) (he'.trans hd'.symm) hh).elim
    · exact ht
    exact (h.shades _ _ ht (mem_range.mp he) (by rwa [he']) (hd'.trans he'.symm) hh.symm).elim
  apply secondary
  · intro ht
    constructor
    · intro j hj l hl z hz hz'
      obtain ⟨e,he,he'⟩ := M.get hz
      obtain ⟨d,hd,hd'⟩ := M.get hz'
      have eq : e=d := inj (mem_filter.mpr ⟨mem_range.mpr he.1,he.2.1⟩)
        (mem_filter.mpr ⟨mem_range.mpr hd.1,hd.2.1⟩) (he'.trans hd'.symm)
      exact he.2.2.symm.trans ((congrArg M.idx eq).trans hd.2.2)
    have hc : (S.image G).card = p-1 := by
      rw [card_image_of_injOn inj,show S.card = _ from M.quota _ hi hi',ite_eq_left ht]
    have he : (univ \ S.image G).card = 1 := by
      rw [card_sdiff_of_subset (subset_univ _),hc,card_univ,ZMod.card]
      have := (Fact.out : p.Prime).pos
      omega
    obtain ⟨z,hz⟩ := card_eq_one.mp he
    refine ⟨z,fun x => ?_⟩
    have ha : x ≠ z ↔ x ∈ S.image G := by
      rw [← not_iff_not]
      simp only [not_not,← mem_singleton,← hz,mem_sdiff,mem_univ,true_and]
    rw [ha]
    constructor
    · rintro ⟨j,_,hj⟩
      obtain ⟨e,he,he'⟩ := M.get hj
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_range.mpr he.1,he.2.1⟩,he'⟩
    intro hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨he,hk⟩ := mem_filter.mp he
    exact ⟨M.idx e,(M.bound _ (mem_range.mp he)).2,M.hit _ ⟨mem_range.mp he,hk,rfl⟩⟩
  intro ht j hj
  apply M.miss
  rintro e ⟨he,hk,_⟩
  have hc : S.card=0 := by rw [show S.card = _ from M.quota _ hi hi',ite_eq_right ht]
  exact (card_pos.mpr (show S.Nonempty from ⟨e,mem_filter.mpr ⟨mem_range.mpr he,hk⟩⟩)).ne' hc

def sweepNet (n : ℕ) (P : ℕ → ZMod p → A) := ∑ i ∈ Finset.range n, sweep (P i) (P (i+1))

def budget (D : Tree p n) (G : ℕ → ZMod p) (P : ℕ → ZMod p → A) (i : ℕ) :=
  ∑ e ∈ Finset.range (n-1), if D.kind e=i then swapEdge D G P e else 0

set_option maxHeartbeats 1000000 in
lemma Dispatch.invoice (M : Dispatch D k R twist) (G : ℕ → ZMod p) (i : ℕ) :
    spanNet n (R i) (M.program G i) = sweepNet n (R i) + budget D G (R 0) i := by
  let δ := fun e => swapEdge D G (R 0) e
  have hh (j : ℕ) : lane (R i j) (R i (j+1)) (M.program G i j) =
      sweep (R i j) (R i (j+1)) + ∑ e ∈ Finset.range (n-1),
        if D.kind e=i ∧ M.idx e=j then δ e else 0 := by
    by_cases hx : ∃ e, M.At i j e
    · obtain ⟨e,he⟩ := hx
      rw [M.hit G he,lane_change,sum_eq_single_of_mem e (mem_range.mpr he.1)]
      · rw [ite_eq_left he.2]
        have ht := M.fits e he.1 (G e)
        rw [he.2.1,he.2.2] at ht
        exact congrArg (_ + ·) ht
      intro d hd hn
      exact ite_eq_right (fun h => hn (M.only ⟨mem_range.mp hd,h⟩ he))
    rw [M.miss G (not_exists.mp hx),lane]
    symm
    rw [add_eq_left]
    exact sum_eq_zero (fun e he => ite_eq_right (fun ht => hx ⟨e,mem_range.mp he,ht⟩))
  rw [spanNet]
  simp only [hh,sum_add_distrib]
  refine congrArg (_ + ·) ?_
  rw [sum_comm,budget]
  apply sum_congr rfl
  intro e he
  have ht := (M.bound _ (mem_range.mp he)).2
  by_cases h : D.kind e = i
  · simp [h,ht,δ]
  simp [h]

lemma Dispatch.total (M : Dispatch D k R twist) (G : ℕ → ZMod p) :
    ∑ i ∈ Finset.range k, budget D G (R 0) i =
      ∑ e ∈ Finset.range (n-1), swapEdge D G (R 0) e := by
  simp only [budget]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  simp [(M.bound _ (mem_range.mp he)).1]

set_option maxHeartbeats 1000000 in
theorem Dispatch.pack (M : Dispatch D k R twist) (hp : 2<p) (ho : p % 2=1) (hn : p ≤ n)
    (hk : 0<k) (hc : ∀ i < k, Chart n (R i)) (hw : ∀ i < k, ∀ z, R i n z = R i 0 (z+twist i)) :
    Packed (pillar n (R 0) + ∑ i ∈ Finset.range k, sweepNet n (R i)) := by
  obtain ⟨G,hg,hr⟩ := colors D (twist 0) hp ho hn
  have hh (i) (hi : i ∈ Finset.range k) : Packed (spanNet n (R i) (M.program G i)) := by
    rw [mem_range] at hi
    apply Round.pack
    apply (hc _ hi).ring (hw _ hi)
    by_cases he : i=0
    · subst i; exact M.primary (by omega) hr
    exact M.other hi he hg
  have hu := ((hc 0 hk).upright hg).pack.add (pack_sum hh)
  simp only [M.invoice,sum_add_distrib,M.total] at hu
  rw [← pillar_balance hg (R 0)]
  convert hu using 1
  abel

end
end LiftOdd
