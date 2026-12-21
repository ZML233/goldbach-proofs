import Conjectures.AbelianCayleyHamilton.OddOrderMinimalGen.Layers

section


namespace HamOdd
open Finset Equiv
variable {Q I : Type}

structure Separate (x y z : I → Q) : Prop where
  distinct : ∀ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i
  apart : ∀ i j, i ≠ j → ∀ a, (a=x i ∨ a=y i ∨ a=z i) → a ≠ x j ∧ a ≠ y j ∧ a ≠ z j

namespace Thin

def Stable (P : Perm Q) (U : Finset Q) (R : Q → Q → Prop) : Prop :=
  ∀ (f : Q → ℤ), (∀ e ∈ U, f e = f (P e)) → (∀ a b, R a b → f a = f b) →
    ∀ a b, f a = f b

lemma drop [DecidableEq Q] {P : Perm Q} {U : Finset Q} {R : Q → Q → Prop}
    (hc : Stable P U R) {x y : Q} (hne : x ≠ y)
    (free : ∀ a b, R a b → a ≠ y ∧ b ≠ y) :
    ∃ e ∈ U, (e = y ∨ P e = y) ∧
      Stable P (U.erase e) (fun a b => R a b ∨ a = x ∧ b = y) := by
  classical
  let valid (f : Q → ℤ) :=
    (∀ e ∈ U, e ≠ y → P e ≠ y → f e = f (P e)) ∧ (∀ a b, R a b → f a = f b)
  let T (a : Q) := a ≠ y ∧ ∀ f, valid f → f a = f x
  have hx : T x := ⟨hne,fun _ _ => rfl⟩
  have hy : ¬ T y := fun h => h.1 rfl
  have ex : ∃ e ∈ U, ¬ (T e ↔ T (P e)) := by
    by_contra! hn
    let f (a : Q) : ℤ := if T a then 1 else 0
    have he (e : Q) (h : e ∈ U) : f e = f (P e) := by
      have h' : T e ↔ T (P e) := by simpa only [not_not] using hn e h
      simp [f,h']
    have hr (a b : Q) (h : R a b) : f a = f b := by
      obtain ⟨na,nb⟩ := free a b h
      have ht : T a ↔ T b :=
        ⟨fun ha => ⟨nb,fun g hg => (hg.2 _ _ h).symm.trans (ha.2 g hg)⟩,
         fun hb => ⟨na,fun g hg => (hg.2 _ _ h).trans (hb.2 g hg)⟩⟩
      simp [f,ht]
    have h := hc f he hr x y
    simp [f,hx,hy] at h
  obtain ⟨e,he,he'⟩ := ex
  have hy' : e = y ∨ P e = y := by
    by_contra! h
    exact he' ⟨fun ha => ⟨h.2,fun g hg => (hg.1 e he h.1 h.2).symm.trans (ha.2 g hg)⟩,
      fun hb => ⟨h.1,fun g hg => (hg.1 e he h.1 h.2).trans (hb.2 g hg)⟩⟩
  refine ⟨e,he,hy',?_⟩
  intro f hf hr
  have hf' : valid f := by
    refine ⟨?_,fun a b h => hr a b (Or.inl h)⟩
    intro u hu na nb
    exact hf u (mem_erase.mpr ⟨by rintro rfl; exact hy'.elim na nb,hu⟩)
  have hxy : f x = f y := hr x y (Or.inr ⟨rfl,rfl⟩)
  refine hc f ?_ hf'.2
  intro u hu
  by_cases h : u = e
  · subst u
    rcases hy' with h|h
    · have ht : T (P e) := by
        by_contra hn
        exact he' (iff_of_false (h ▸ hy) hn)
      exact (congrArg f h).trans (hxy.symm.trans (ht.2 f hf').symm)
    · have ht : T e := by
        by_contra hn
        exact he' (iff_of_false hn (h ▸ hy))
      exact (ht.2 f hf').trans (hxy.trans (congrArg f h).symm)
  exact hf u (mem_erase.mpr ⟨h,hu⟩)

lemma start [Fintype Q] [DecidableEq Q] (P : Perm Q) (hp : P.IsCycleOn Set.univ) (d : Q)
    (R : Q → Q → Prop) : Stable P (univ.erase d) R := by
  intro f hf _
  have he : ∀ e, f e = f (P e) := by
    have h : ∑ e : Q, (f e - f (P e)) = 0 := by
      rw [sum_sub_distrib,Equiv.sum_comp P f,sub_self]
    have hg : (∑ e ∈ univ.erase d, (f e - f (P e))) = 0 :=
      sum_eq_zero fun e he => sub_eq_zero.mpr (hf e he)
    rw [←add_sum_erase univ _ (mem_univ d),hg,add_zero] at h
    intro e
    by_cases e' : e = d
    · exact e' ▸ sub_eq_zero.mp h
    exact hf e (mem_erase.mpr ⟨e',mem_univ _⟩)
  intro a b
  have cp : P.IsCycleOn ((univ : Finset Q) : Set Q) := by simpa
  obtain ⟨i,hi,rfl⟩ := cp.exists_pow_eq (mem_univ a) (mem_univ b)
  clear hi
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',Perm.mul_apply]
    exact ih.trans (he _)

def links (x y z : I → Q) (S : Finset I) (a b : Q) :=
  ∃ i ∈ S, a=x i ∧ (b=y i ∨ b=z i)

def missing (P : Perm Q) (U : Finset Q) (v : Q) :=
  ∃ e ∉ U, e = v ∨ P e = v

lemma missing_mono {P : Perm Q} {U U' : Finset Q} (h : U' ⊆ U) {v}
    (he : missing P U v) : missing P U' v := by
  obtain ⟨e,ee,ev⟩ := he
  exact ⟨e,fun hh => ee (h hh),ev⟩

lemma build [Fintype Q] (P : Perm Q) (hp : P.IsCycleOn Set.univ)
    (x y z : I → Q) (hs : Separate x y z) (d : Q) (S : Finset I) :
    ∃ U : Finset Q, d ∉ U ∧ U.card+2*S.card+1=Fintype.card Q ∧
      (∀ i ∈ S, missing P U (y i) ∧ missing P U (z i)) ∧ Stable P U (links x y z S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨univ.erase d,notMem_erase _ _,?_,by simp,start P hp d _⟩
    have he := card_erase_add_one (mem_univ d)
    simpa using he
  | @insert i S hnot ih =>
    obtain ⟨U,hd,hu,hm,hc⟩ := ih
    have neq (a b : Q) (h : links x y z S a b) :
        (a ≠ y i ∧ b ≠ y i) ∧ (a ≠ z i ∧ b ≠ z i) := by
      obtain ⟨j,hj,rfl,hb⟩ := h
      have ji : j ≠ i := by rintro rfl; exact hnot hj
      have h1 := hs.apart j i ji (x j) (Or.inl rfl)
      have h2 := hs.apart j i ji b (Or.inr hb)
      exact ⟨⟨h1.2.1,h2.2.1⟩,⟨h1.2.2,h2.2.2⟩⟩
    obtain ⟨xy,xz,yz⟩ := hs.distinct i
    obtain ⟨e,he,ey,hc'⟩ := drop hc xy (fun a b h => (neq a b h).1)
    obtain ⟨u,hu',uz,hc''⟩ := drop hc' xz (by
      rintro a b (h|⟨rfl,rfl⟩)
      · exact (neq a b h).2
      · exact ⟨xz,yz⟩)
    have sub := (erase_subset u (U.erase e)).trans (erase_subset e U)
    refine ⟨_,fun h => hd (sub h),?_,?_,?_⟩
    · rw [card_insert_of_notMem hnot]
      have h1 := card_erase_add_one he
      have h2 := card_erase_add_one hu'
      omega
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact ⟨⟨e,fun h => notMem_erase e U (erase_subset _ _ h),ey⟩,⟨u,notMem_erase _ _,uz⟩⟩
      exact ⟨missing_mono sub (hm j hj).1,missing_mono sub (hm j hj).2⟩
    · intro f hf hr
      refine hc'' f hf ?_
      rintro a b ((⟨j,hj,ha,hb⟩|⟨ha,hb⟩)|⟨ha,hb⟩)
      · exact hr a b ⟨j,mem_insert_of_mem hj,ha,hb⟩
      · exact hr a b ⟨i,mem_insert_self _ _,ha,Or.inl hb⟩
      · exact hr a b ⟨i,mem_insert_self _ _,ha,Or.inr hb⟩

end Thin

theorem thin [Fintype Q] [Fintype I] (P : Equiv.Perm Q) (hp : P.IsCycleOn Set.univ)
    (x y z : I → Q) (hs : Separate x y z) (d : Q) :
    ∃ U : Finset Q, d ∉ U ∧ U.card + 2 * Fintype.card I + 1 = Fintype.card Q ∧
      (∀ i, ∃ e ∉ U, e=y i ∨ P e=y i) ∧ (∀ i, ∃ e ∉ U, e=z i ∨ P e=z i) ∧
      (∀ f : Q → ℤ, (∀ e ∈ U, f e = f (P e)) →
        (∀ i, f (x i) = f (y i) ∧ f (y i) = f (z i)) → ∀ a b, f a = f b) := by
  obtain ⟨U,hd,hu,hm,hc⟩ := Thin.build P hp x y z hs d univ
  rw [card_univ] at hu
  refine ⟨U,hd,hu,fun i => (hm i (mem_univ _)).1,fun i => (hm i (mem_univ _)).2,?_⟩
  intro f hf hr
  refine hc f hf ?_
  rintro a b ⟨i,_,rfl,rfl|rfl⟩
  · exact (hr i).1
  · exact (hr i).1.trans (hr i).2

end HamOdd

end

section


namespace HamOdd
open Equiv

variable {H I : Type}

/-- Index along the Hamilton circuit starting at r. -/
noncomputable def place (P : Perm H) (r v : H) :=
  sInf { n : ℕ | (P ^ n) r = v }

/-- The two end columns of a switch are used at all positive even levels
and all positive odd levels, with the latter rotated if the missing level is one. -/
def oddSlot (ℓ : ℕ) (skip : Bool) (j : ℕ) : Prop :=
  if skip then (j=0 ∨ 2 < j ∧ Odd j ∧ j < ℓ) else (Odd j ∧ j < ℓ)

def evenSlot (ℓ : ℕ) (j : ℕ) : Prop := 0 < j ∧ j < ℓ ∧ Even j

def rowChoice (ℓ : ℕ) [NeZero ℓ] (b : Bool) (j : ℕ) : Fin ℓ :=
  if b then (if Even j then 2 else -1) else (if Even j then 0 else 1)

structure FlatPlan [Fintype H] [Fintype I] (ℓ : ℕ) [NeZero ℓ] (P : Perm H)
    (p : I → Perm H) where
  r : H
  U : List H
  x : I → H
  y : I → H
  z : I → H
  skip : I → Bool
  color : H → Fin ℓ
  changed : H → Bool
  sep : Separate x y z
  order : ∀ i, (p i (x i)=y i ∧ p i (y i)=z i) ∨ (p i (z i)=y i ∧ p i (y i)=x i)
  spare : ∀ i, ∀ a, (a=x i ∨ a=y i ∨ a=z i) → a ≠ r ∧ a ≠ P r ∧ a ≠ P (P r)
  sorted : (r :: P r :: U).Pairwise (fun u v => place P r u < place P r v)
  len : U.length + 2*Fintype.card I + 3 = Fintype.card H
  connected : ∀ f : H → ℤ, (∀ e ∈ r :: P r :: U, f e = f (P e)) →
    (∀ i, f (x i) = f (y i) ∧ f (y i) = f (z i)) → ∀ a b, f a=f b
  cols : ∀ j (hj : j < U.length), color U[j] = rowChoice ℓ (changed U[j]) j
  isolated : ∀ j (hj : j < U.length), changed U[j] = true →
    0 < j ∧ j+1 < U.length ∧ ∀ h : j+1 < U.length, changed U[j+1] = false
  safe : ∀ e ∈ U, ∀ i, ((e=x i ∨ P e=x i ∨ e=y i ∨ P e=y i) → ¬evenSlot ℓ (color e).val) ∧
    ((e=z i ∨ P e=z i ∨ e=y i ∨ P e=y i) → ¬oddSlot ℓ (skip i) (color e).val)

end HamOdd

end

section

namespace HamOdd
open Equiv Finset
variable {Q : Type} [Fintype Q] {P : Perm Q} (hp : P.IsCycleOn Set.univ)
include hp

lemma pow_place (r v : Q) : (P ^ place P r v) r = v := by
  have cp : P.IsCycleOn ((univ : Finset Q) : Set Q) := by simpa
  obtain ⟨i,_,hi⟩ := cp.exists_pow_eq (mem_univ r) (mem_univ v)
  exact Nat.sInf_mem (s := { n : ℕ | (P ^ n) r = v }) ⟨i,hi⟩

lemma place_lt (r v : Q) : place P r v < Fintype.card Q := by
  have cp : P.IsCycleOn ((univ : Finset Q) : Set Q) := by simpa
  obtain ⟨i,h,hi⟩ := cp.exists_pow_eq (mem_univ r) (mem_univ v)
  rw [card_univ] at h
  exact lt_of_le_of_lt (Nat.sInf_le (s := { n : ℕ | (P ^ n) r = v }) hi) h

lemma place_pow (r : Q) {n : ℕ} (h : n < Fintype.card Q) : place P r ((P ^ n) r) = n := by
  have cp : P.IsCycleOn ((univ : Finset Q) : Set Q) := by simpa
  exact cp.injOn_pow_apply (mem_univ r)
    (show place P r ((P ^ n) r) ∈ Set.Iio (univ : Finset Q).card from by
      simpa using place_lt hp r ((P ^ n) r))
    (show n ∈ Set.Iio (univ : Finset Q).card from by simpa)
    (pow_place hp _ _)

lemma place_injective (r : Q) : Function.Injective (place P r) := by
  intro a b e
  exact (pow_place hp r a).symm.trans (by rw [e,pow_place hp])

lemma place_self (r : Q) : place P r r = 0 := by
  simpa using place_pow hp r (show 0 < Fintype.card Q from Fintype.card_pos_iff.mpr ⟨r⟩)

lemma place_next (r : Q) (h : 1 < Fintype.card Q) : place P r (P r) = 1 := by
  simpa using place_pow hp r h

lemma pow_size (r : Q) : (P ^ Fintype.card Q) r = r := by
  have cp : P.IsCycleOn ((univ : Finset Q) : Set Q) := by simpa
  simpa using cp.pow_card_apply (mem_univ r)

end HamOdd

end

section


namespace HamOdd

variable {H : Type} [AddCommGroup H] {ℓ k : ℕ} [NeZero ℓ]

def horH (p : Fin k → Equiv.Perm H) (i : Fin k) (x : Fin ℓ × H) : Fin ℓ × H :=
  (x.1, p i x.2)

def HorizConn (τ : H) (p : Fin k → Equiv.Perm H) (M : Fin k → (Fin ℓ × H) → Prop)
    (i : Fin k) : Prop :=
  ∀ f : (Fin ℓ × H) → ℤ,
    (∀ x, ¬ M i x → (∀ y, nextH τ y = x → ¬ M i y) → f x = f (horH p i x)) →
    (∀ x, M i x → f x = f (nextH τ x)) →
    (∀ x, M i x → f (horH p i x) = f (nextH τ (horH p i x))) →
    ∀ x y, f x = f y

def VertConn (τ : H) (p : Fin k → Equiv.Perm H) (M : Fin k → (Fin ℓ × H) → Prop) : Prop :=
  ∀ f : (Fin ℓ × H) → ℤ,
    (∀ x, (∀ i y, M i y → y ≠ x ∧ horH p i y ≠ x) → f x = f (nextH τ x)) →
    (∀ i x, M i x → f x = f (horH p i x)) →
    (∀ i x, M i x → f (nextH τ x) = f (horH p i (nextH τ x))) →
    ∀ x y, f x = f y

def Legal (τ : H) (p : Fin k → Equiv.Perm H) (M : Fin k → (Fin ℓ × H) → Prop) : Prop :=
  (∀ i x, M i x → nextH τ (horH p i x) = horH p i (nextH τ x)) ∧
  (∀ i x, M i x → (nextH τ x).2 = x.2) ∧
  (∀ i x, M i x → ¬ M i (nextH τ x)) ∧
  (∀ i j x y z, M i x → M j y → (x = z ∨ horH p i x = z) →
    (y = z ∨ horH p j y = z) → i = j ∧ x = y)

end HamOdd

end

section


namespace HamOdd
variable {ℓ : ℕ} [NeZero ℓ]

abbrev Vec (ℓ : ℕ) := Fin ℓ → ℤ

def Uniform (v : Vec ℓ) (a : ℤ) := ∀ j, v j = a

structure Cap (j : Fin ℓ) (u v : Vec ℓ) : Prop where
  left : u j = u (j+1)
  right : v j = v (j+1)
  straight : ∀ i, i ≠ j → i ≠ j+1 → u i = v i

lemma Cap.rev {j : Fin ℓ} {u v : Vec ℓ} (h : Cap j u v) : Cap j v u where
  left := h.right
  right := h.left
  straight i h₁ h₂ := (h.straight i h₁ h₂).symm

lemma Cap.turn {i j : Fin ℓ} {u v x y : Vec ℓ}
    (h : Cap i u v) (a : Cap j v x) (b : Cap i x y)
    {s t r : Fin ℓ} (hst : s ≠ t) (hsr : s ≠ r) (htr : t ≠ r)
    (g : ∀ k, (k=i ∨ k=i+1) ↔ k=s ∨ k=t)
    (d : ∀ k, (k=j ∨ k=j+1) ↔ k=t ∨ k=r) :
    Cap i u y ∧ ∀ c, Uniform u c → Uniform y c → Uniform v c ∧ Uniform x c := by
  have es : v s = x s :=
    a.straight _ (by have := d s; grind) (by have := d s; grind)
  have er : u r = v r :=
    h.straight _ (by have := g r; grind) (by have := g r; grind)
  have er' : x r = y r :=
    b.straight _ (by have := g r; grind) (by have := g r; grind)
  have vst : v s = v t := by
    rcases (g s).mpr (.inl rfl) with e|e <;> rcases (g t).mpr (.inr rfl) with f|f <;>
      rw [e,f] <;> first | exact h.right | exact h.right.symm
  have xst : x s = x t := by
    rcases (g s).mpr (.inl rfl) with e|e <;> rcases (g t).mpr (.inr rfl) with f|f <;>
      rw [e,f] <;> first | exact b.left | exact b.left.symm
  have vtr : v t = v r := by
    rcases (d t).mpr (.inl rfl) with e|e <;> rcases (d r).mpr (.inr rfl) with f|f <;>
      rw [e,f] <;> first | exact a.left | exact a.left.symm
  have xtr : x t = x r := by
    rcases (d t).mpr (.inl rfl) with e|e <;> rcases (d r).mpr (.inr rfl) with f|f <;>
      rw [e,f] <;> first | exact a.right | exact a.right.symm
  refine ⟨⟨h.left,b.right,?_⟩,?_⟩
  · intro k e f
    by_cases kr : k=r
    · rw [kr,er,←vtr,←vst,es,xst,xtr,er']
    have h₁ := g k
    have h₂ := d k
    rw [h.straight k e f,a.straight k (by grind) (by grind),b.straight k e f]
  · intro c hu hy
    constructor
    · intro k
      have eq := hu r
      by_cases k0 : k=s ∨ k=t
      · grind
      exact (h.straight k (by have := g k; grind) (by have := g k; grind)).symm.trans (hu k)
    · intro k
      have eq := hy r
      by_cases k0 : k=s ∨ k=t
      · grind
      exact (b.straight k (by have := g k; grind) (by have := g k; grind)).trans (hy k)

lemma three_ne (hl : 3 ≤ ℓ) (i : Fin ℓ) :
    i ≠ i+1 ∧ i+1 ≠ i+1+1 ∧ i ≠ i+1+1 := by
  have ne : (1 : Fin ℓ) ≠ 0 := by
    intro h
    have e := congrArg Fin.val h
    rw [Fin.val_one',Nat.mod_eq_of_lt (by omega),Fin.val_zero] at e
    omega
  have ne' : (1 : Fin ℓ)+1 ≠ 0 := by
    intro h
    have e := congrArg Fin.val h
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < ℓ by omega),Nat.mod_eq_of_lt (by omega),Fin.val_zero] at e
    omega
  refine ⟨by simpa using ne.symm, by simpa using ne.symm, ?_⟩
  rw [add_assoc]
  simpa using ne'

lemma Cap.slide {i j : Fin ℓ} {u v x y : Vec ℓ}
    (h : Cap i u v) (a : Cap j v x) (b : Cap i x y)
    (hl : 3 ≤ ℓ) (e : j=i+1 ∨ i=j+1) :
    Cap i u y ∧ ∀ c, Uniform u c → Uniform y c → Uniform v c ∧ Uniform x c := by
  rcases e with rfl|rfl
  · obtain ⟨x,y,z⟩ := three_ne hl i
    exact h.turn a b x z y (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  · obtain ⟨x,y,z⟩ := three_ne hl j
    exact h.turn a b y.symm z.symm x.symm (fun _ => or_comm) (fun _ => or_comm)

lemma has_turn {n : ℕ} (hp : 0 < n) (s : ℕ → ℤ) (he : s n = s 0)
    (step : ∀ i, i < n → s (i+1)=s i+1 ∨ s i=s (i+1)+1) :
    ∃ i, i+2 ≤ n ∧ s i=s (i+2) := by
  by_contra! h
  have same (i : ℕ) (hi : i < n) : s (i+1) - s i = s 1 - s 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hh : s i ≠ s (i+1+1) := h i (by omega)
      have a := step i (by omega)
      have b := step (i+1) hi
      have := ih (by omega)
      omega
  have lin (i : ℕ) (hi : i ≤ n) : s i = s 0 + i * (s 1 - s 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show s (i+1) = s 1 - s 0 + s i by linarith [same i hi],ih (by omega),Nat.cast_succ]
      ring
  have e := lin n le_rfl
  rcases (show s 1=s 0+1 ∨ s 0=s 1+1 from step 0 hp) with h|h
  · rw [show s 1 - s 0 = 1 by omega,mul_one] at e
    omega
  · rw [show s 1 - s 0 = -1 by omega,mul_neg_one] at e
    omega

end HamOdd

end

section

namespace HamOdd
open scoped Fin.CommRing

variable {ℓ : ℕ} [NeZero ℓ]

def shorten {α : Type} (i : ℕ) (s : ℕ → α) (k : ℕ) :=
  if k ≤ i then s k else s (k+2)

lemma short_le {α : Type} {i k : ℕ} (s : ℕ → α) (h : k ≤ i) :
    shorten i s k = s k := ite_eq_left h

lemma short_gt {α : Type} {i k : ℕ} (s : ℕ → α) (h : i < k) :
    shorten i s k = s (k+2) := ite_eq_right (not_le.mpr h)

lemma short_r {α : Type} {i k : ℕ} (s : ℕ → α) (eq : s i = s (i+2)) (h : i ≤ k) :
    shorten i s k = s (k+2) := by
  rcases h.eq_or_lt with rfl | lt
  · rw [short_le _ le_rfl,eq]
  exact short_gt _ lt

lemma trace_close (hl : 3 ≤ ℓ) (n : ℕ) (s : ℕ → ℤ) (v : ℕ → Vec ℓ)
    (he : s n = s 0) (step : ∀ j, j < n → s (j+1)=s j+1 ∨ s j=s (j+1)+1)
    (a : ∀ j, j ≤ n → Cap (s j : Fin ℓ) (v j) (v (j+1))) :
    Cap (s 0 : Fin ℓ) (v 0) (v (n+1)) ∧
    ∀ c, Uniform (v 0) c → Uniform (v (n+1)) c → ∀ i, i ≤ n+1 → Uniform (v i) c := by
  induction n using Nat.strong_induction_on generalizing s v with
  | ind n ih =>
    by_cases z : n = 0
    · subst n
      refine ⟨a _ le_rfl,fun c h₁ h₂ i hi => ?_⟩
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> assumption
    obtain ⟨i,hi,turn⟩ := has_turn (Nat.pos_of_ne_zero z) s he step
    have middle : Cap (s i : Fin ℓ) (v (i+2)) (v (i+3)) := by
      rw [turn]
      exact a (i+2) hi
    have near : (s (i+1) : Fin ℓ) = (s i : Fin ℓ)+1 ∨ (s i : Fin ℓ) = (s (i+1) : Fin ℓ)+1 := by
      rcases step i (by omega) with eq|eq
      · exact .inl (by rw [eq,Int.cast_add,Int.cast_one])
      · exact .inr (by rw [eq,Int.cast_add,Int.cast_one])
    obtain ⟨small,expand⟩ := (a i (by omega)).slide (a (i+1) (by omega)) middle hl near
    have h0 : shorten i s (n-2) = shorten i s 0 := by
      rw [short_r _ turn (by omega),short_le _ (Nat.zero_le _),Nat.sub_add_cancel (by omega),he]
    have st (j : ℕ) (hj : j<n-2) :
        shorten i s (j+1) = shorten i s j + 1 ∨ shorten i s j = shorten i s (j+1) + 1 := by
      by_cases hji : j < i
      · rw [short_le _ hji,short_le _ hji.le]
        exact step j (by omega)
      · rw [short_r _ turn (by omega),short_r _ turn (by omega)]
        exact step (j+2) (by omega)
    have path (j : ℕ) (hj : j≤n-2) :
        Cap ((shorten i s j : ℤ) : Fin ℓ) (shorten i v j) (shorten i v (j+1)) := by
      rcases lt_trichotomy j i with lt|eq|gt
      · rw [short_le _ lt.le,short_le _ lt.le,short_le _ lt]
        exact a j (by omega)
      · subst j
        rw [short_le _ le_rfl,short_le _ le_rfl,short_gt _ (by omega)]
        exact small
      · rw [short_gt _ gt,short_gt _ gt,short_gt _ (by omega)]
        exact a (j+2) (by omega)
    have res := ih (n-2) (by omega) (shorten i s) (shorten i v) h0 st path
    rw [short_le _ (Nat.zero_le _),short_le _ (Nat.zero_le _),
      short_gt _ (show i<n-2+1 by omega),show n-2+1+2=n+1 by omega] at res
    refine ⟨res.1,?_⟩
    intro c u w j hj
    have hu := res.2 c u w
    have hl (p : ℕ) (hp : p ≤ i) : Uniform (v p) c := by
      rw [←short_le v hp]
      exact hu p (by omega)
    have hr (p : ℕ) (hp : i<p) (ht : p≤n-2+1) : Uniform (v (p+2)) c := by
      rw [←short_gt v hp]
      exact hu p ht
    by_cases left : j ≤ i
    · exact hl j left
    have inner := expand c (hl _ le_rfl) (hr (i+1) (by omega) (by omega))
    rcases (show j=i+1 ∨ j=i+2 ∨ i+2<j by omega) with rfl|rfl|h
    · exact inner.1
    · exact inner.2
    · have hh := hr (j-2) (by omega) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at hh

end HamOdd

end

section


namespace HamOdd
open Equiv
open scoped Fin.CommRing
variable {ℓ k : ℕ} [NeZero ℓ] {H Q : Type}

def Active (base j : Fin ℓ) := (j-base).val+1 < ℓ
def EvenAt (base j : Fin ℓ) := Even (j-base).val

/-- At each of the two edges in a three-column strip, switch every other pair
of levels. Extra switches of the primary colour occur in its cyclic order. -/
structure Layout (ℓ : ℕ) [NeZero ℓ] (p : Fin k → Perm H) where
  main : Fin k
  x : Fin k → H
  base : Fin k → Fin ℓ
  first : Fin k → Bool
  U : List H
  color : H → Fin ℓ
  level : ℕ → ℤ

namespace Layout
variable {p : Fin k → Perm H} (D : Layout ℓ p)

abbrev y (i : Fin k) := p i (D.x i)
abbrev z (i : Fin k) := p i (D.y i)
abbrev R := D.x D.main
abbrev P := p D.main

def Left (i : Fin k) (j : Fin ℓ) : Prop :=
  Active (D.base i) j ∧ (EvenAt (D.base i) j ↔ D.first i = true)

def Right (i : Fin k) (j : Fin ℓ) : Prop :=
  Active (D.base i) j ∧ ¬(EvenAt (D.base i) j ↔ D.first i = true)

def core (i : Fin k) (a : H) (j : Fin ℓ) : Prop :=
  (a = D.x i ∧ D.Left i j) ∨ (a = D.y i ∧ D.Right i j)

def extra (i : Fin k) (a : H) (j : Fin ℓ) : Prop :=
  i = D.main ∧ a ∈ D.U ∧ j = D.color a

def mark (i : Fin k) (v : Fin ℓ × H) : Prop :=
  D.core i v.2 v.1 ∨ D.extra i v.2 v.1

def through (i : Fin k) (a : H) (j : Fin ℓ) : Prop :=
  (D.Left i j ∧ (a = D.x i ∨ a = D.y i)) ∨
  (D.Right i j ∧ (a = D.y i ∨ a = D.z i))

def block (i : Fin k) (a : H) : Prop := a = D.x i ∨ a = D.y i ∨ a = D.z i

structure Valid [AddCommGroup H] [Fintype Q] (τ : H) (π : H → Q) : Prop where
  firstBase : D.base D.main = 0
  firstEven : D.first D.main = true
  leave : τ ≠ 0 → (∀ i, D.base i = 0) ∧ (∀ e ∈ D.U, (D.color e).val + 1 < ℓ)
  sep : Separate D.x D.y D.z
  sorted : (D.R :: D.P D.R :: D.U).Pairwise (fun u v => place D.P D.R u < place D.P D.R v)
  count : D.U.length + 2*k + 1 = Fintype.card Q
  conn : ∀ f : Q → ℤ, (∀ e ∈ D.U, f (π e) = f (π (D.P e))) →
    (∀ i, f (π (D.x i)) = f (π (D.y i)) ∧ f (π (D.y i)) = f (π (D.z i))) →
    ∀ a b, f a=f b
  start : D.level 0 = 0
  stop : D.level D.U.length = 0
  step : ∀ j, j < D.U.length →
    D.level (j+1) = D.level j + 1 ∨ D.level j = D.level (j+1) + 1
  edge : ∀ j (hj : j < D.U.length), D.color D.U[j] = ((D.level j : ℤ) : Fin ℓ)
  spare : ∀ e ∈ D.U, ∀ i, i ≠ D.main →
    ¬D.through i e (D.color e) ∧ ¬D.through i (D.P e) (D.color e)

end Layout

end HamOdd

end

section


namespace HamOdd
open Equiv
open scoped Fin.CommRing

variable {H Q : Type} [Fintype H] {P : Perm H}

lemma rank_succ (hp : P.IsCycleOn Set.univ) (r v : H) :
    place P r (P v) = place P r v + 1 ∨
    (place P r v + 1 = Fintype.card H ∧ P v = r) := by
  have e : (P ^ (place P r v + 1)) r = P v := by
    rw [pow_succ',Perm.mul_apply,pow_place hp]
  rcases lt_or_eq_of_le (show place P r v + 1 ≤ Fintype.card H from place_lt hp r v) with h|h
  · exact .inl (by rw [←e];exact place_pow hp r h)
  · exact .inr ⟨h,by rw [←e,h,pow_size hp]⟩

lemma strict_next (hp : P.IsCycleOn Set.univ) (r v : H)
    (h : P v ≠ r) : place P r (P v) = place P r v + 1 :=
  (rank_succ hp r v).resolve_right (fun e => h e.2)

lemma at_end (hp : P.IsCycleOn Set.univ) (r v : H)
    (h : P v = r) : place P r v + 1 = Fintype.card H := by
  rcases rank_succ hp r v with he|he
  · rw [h,place_self hp] at he; omega
  exact he.1

variable {ℓ k : ℕ} [NeZero ℓ] {p : Fin k → Perm H} {D : Layout ℓ p}
  [AddCommGroup H] [Fintype Q] {τ : H} {π : H → Q}

namespace Layout.Valid
variable (d : D.Valid τ π)

include d

omit [Fintype H] in
lemma after (e : H) (he : e ∈ D.U) : e ≠ D.R ∧ e ≠ D.P D.R := by
  have a := (List.pairwise_cons.mp d.sorted).1 e (List.mem_cons_of_mem _ he)
  have b := (List.pairwise_cons.mp (List.pairwise_cons.mp d.sorted).2).1 e he
  exact ⟨fun e => (ne_of_lt a) (congrArg _ e.symm),fun e => (ne_of_lt b) (congrArg _ e.symm)⟩

omit [Fintype H] in
lemma ordered (i j : Fin D.U.length) (h : i < j) :
    place D.P D.R (D.U.get i) < place D.P D.R (D.U.get j) :=
  List.pairwise_iff_get.mp (List.pairwise_cons.mp (List.pairwise_cons.mp d.sorted).2).2 i j h

omit [Fintype H] in
lemma injU : Function.Injective D.U.get := by
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact ((d.ordered i j h).ne (congrArg _ e)).elim
  · exact h
  · exact ((d.ordered j i h).ne (congrArg _ e.symm)).elim

variable (hp : D.P.IsCycleOn Set.univ)

include hp

lemma adjacent (i j : Fin D.U.length) (h : D.P (D.U.get i) = D.U.get j) :
    i.val+1 = j.val := by
  have eq := strict_next hp D.R (D.U.get i) (by rw [h]; exact (d.after _ (List.get_mem _ _)).1)
  rw [h] at eq
  have hij : i < j := by
    by_contra! n
    rcases n.eq_or_lt with rfl|e
    · omega
    have := d.ordered j i e
    omega
  by_contra ne
  let w : Fin D.U.length := ⟨i.val+1,by omega⟩
  have l := d.ordered i w (by rw [Fin.lt_def]; simp only [w]; omega)
  have r := d.ordered w j (by rw [Fin.lt_def]; simp only [w]; omega)
  omega

lemma to_first (i : Fin D.U.length) (he : D.P (D.U.get i) = D.R) :
    i.val+1 = D.U.length := by
  have hi := at_end hp D.R _ he
  by_contra ne
  let w : Fin D.U.length := ⟨i.val+1,by omega⟩
  have := d.ordered i w (by rw [Fin.lt_def]; simp only [w]; omega)
  have := place_lt hp D.R (D.U.get w)
  omega

lemma from_second (i : Fin D.U.length) (he : D.P (D.P D.R) = D.U.get i) :
    i.val = 0 := by
  have l := strict_next hp D.R (D.P D.R) (by rw [he]; exact (d.after _ (List.get_mem _ _)).1)
  rw [he] at l
  by_contra ne
  let w : Fin D.U.length := ⟨0,by omega⟩
  have a := d.ordered w i (by rw [Fin.lt_def]; simp only [w]; omega)
  have b := (List.pairwise_cons.mp (List.pairwise_cons.mp d.sorted).2).1 (D.U.get w)
    (List.get_mem _ _)
  omega

end Layout.Valid
end HamOdd

end

section


namespace HamOdd
open Finset
noncomputable section

variable {Q E : Type} [Fintype Q] [Fintype E]

/-- On a tree the unsigned edge sums can be prescribed arbitrarily. -/
lemma unsigned (z : Q) (u v : E → Q) (hc : Fintype.card E + 1 = Fintype.card Q)
    (h : ∀ f : Q → ℤ, (∀ i, f (u i) = f (v i)) → ∀ a b, f a=f b) (g : E → ℚ) :
    ∃ f : Q → ℚ, ∀ i, f (u i) + f (v i) = g i := by
  let L : (Q → ℚ) →ₗ[ℚ] (Option E → ℚ) :=
    { toFun := fun f a => match a with
        | none => f z
        | some i => f (u i) + f (v i)
      map_add' := by intro f f'; funext i; cases i <;> simp <;> ring
      map_smul' := by intro c f; funext i; cases i <;> simp <;> ring }
  have hi : Function.Injective L := by
    intro f f' e
    let t (x : Q) : ℤ := if f x = f' x then 1 else 0
    have ez : f z = f' z := congrFun e none
    have ht (i : E) : t (u i) = t (v i) := by
      have ei : f (u i) + f (v i) = f' (u i) + f' (v i) := congrFun e (some i)
      have iff : f (u i) = f' (u i) ↔ f (v i) = f' (v i) := by constructor <;> intro <;> linarith
      simp [t,iff]
    funext x
    simpa [t,ez] using h t ht x z
  have hd : Module.finrank ℚ (Q → ℚ) = Module.finrank ℚ (Option E → ℚ) := by
    simp [← hc]
  obtain ⟨f,hf⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
    (fun i => Option.elim i 0 g)
  exact ⟨f,fun i => congrFun hf (some i)⟩

lemma tree_zero (z : Q) (u v : E → Q) (hc : Fintype.card E + 1 = Fintype.card Q)
    (h : ∀ f : Q → ℤ, (∀ i, f (u i) = f (v i)) → ∀ a b, f a=f b)
    (w : E → ℤ) (hw : ∀ f : Q → ℚ, ∑ i, (f (u i) + f (v i)) * (w i : ℚ) = 0) :
    ∀ i, w i = 0 := by
  classical
  intro i
  obtain ⟨f,hf⟩ := unsigned z u v hc h (fun j => if j=i then 1 else 0)
  have hz := hw f
  simp [hf] at hz
  exact hz
end
end HamOdd

end

section


namespace HamOdd
open Equiv Finset
open scoped Fin.CommRing

variable {H Q : Type} {ℓ k : ℕ} [NeZero ℓ] {p : Fin k → Perm H}

namespace Layout

variable (D : Layout ℓ p)
abbrev Bond := (Fin k × Bool) ⊕ Fin D.U.length
def hue : D.Bond → Fin k
| .inl (i,_) => i
| .inr _ => D.main

def src : D.Bond → H
| .inl (i,false) => D.x i
| .inl (i,true) => D.y i
| .inr j => D.U.get j

def dst (e : D.Bond) := p (D.hue e) (D.src e)

def used : D.Bond → Fin ℓ → Prop
| .inl (i,false) => D.Left i
| .inl (i,true) => D.Right i
| .inr j => fun r => r = D.color (D.U.get j)

def incident (e : D.Bond) (a : H) := a = D.src e ∨ a = D.dst e

lemma used_mark {e : D.Bond} {j : Fin ℓ} (h : D.used e j) :
    D.mark (D.hue e) (j,D.src e) := by
  rcases e with ⟨i,b⟩|m
  · cases b
    · exact .inl (.inl ⟨rfl,h⟩)
    · exact .inl (.inr ⟨rfl,h⟩)
  · exact .inr ⟨rfl,List.get_mem _ m,h⟩

lemma mark_used {i : Fin k} {v : Fin ℓ × H} (h : D.mark i v) :
    ∃ e : D.Bond, D.hue e = i ∧ D.src e = v.2 ∧ D.used e v.1 := by
  rcases h with (⟨a,b⟩|⟨a,b⟩)|⟨rfl,h,c⟩
  · exact ⟨.inl (i,false),rfl,a.symm,b⟩
  · exact ⟨.inl (i,true),rfl,a.symm,b⟩
  · obtain ⟨m,hm⟩ := List.mem_iff_get.mp h
    exact ⟨.inr m,rfl,hm,by change _ = D.color _; rwa [hm]⟩

lemma touch {i : Fin k} {a : H} {b : Bool} {j : Fin ℓ} (h : D.used (.inl (i,b)) j)
    (e : D.incident (.inl (i,b)) a) : D.through i a j := by
  cases b
  · exact .inl ⟨h,e⟩
  · exact .inr ⟨h,e⟩

lemma touch_mem {i : Fin k} {a : H} {j : Fin ℓ} (h : D.through i a j) : D.block i a := by
  unfold through at h
  unfold block
  tauto

variable {D} [AddCommGroup H] [Fintype Q] {τ : H} {π : H → Q}

namespace Valid
variable (d : D.Valid τ π)
include d

lemma noSelf (hp : ∀ i, (p i).IsCycleOn Set.univ) [Fintype H] (e : D.Bond) :
    D.src e ≠ D.dst e := by
  intro h
  have eq := (d.sep.distinct (D.hue e)).1
  have hg := hp (D.hue e)
  have e' : p (D.hue e) (D.src e) = D.src e := h.symm
  have all (n : ℕ) : ((p (D.hue e)) ^ n) (D.src e) = D.src e := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',Perm.mul_apply,ih,e']
  have co (x) := (pow_place hg (D.src e) x).symm.trans (all _)
  exact eq ((co _).trans (co _).symm)

omit d [AddCommGroup H] [Fintype Q] in
lemma leftNotRight {i : Fin k} {j : Fin ℓ} (x : D.Left i j) (y : D.Right i j) : False :=
  y.2 x.2

lemma source_unique {e e' : D.Bond} (a : D.hue e = D.hue e') (b : D.src e = D.src e') : e=e' := by
  rcases e with ⟨i,t⟩|i <;> rcases e' with ⟨j,u⟩|j
  · change i=j at a
    subst j
    have ne := (d.sep.distinct i).1
    cases t <;> cases u
    · rfl
    · exact (ne b).elim
    · exact (ne b.symm).elim
    · rfl
  · change i=D.main at a
    subst i
    have f := d.after _ (List.get_mem D.U j)
    cases t
    · exact (f.1 b.symm).elim
    · exact (f.2 b.symm).elim
  · change D.main=j at a
    subst j
    have f := d.after _ (List.get_mem D.U i)
    cases u
    · exact (f.1 b).elim
    · exact (f.2 b).elim
  · rw [d.injU b]

lemma disjoint_block {i t : Fin k} (hne : i ≠ t) {a : H}
    (hi : D.block i a) (ht : D.block t a) : False := by
  have hp := d.sep.apart i t hne a hi
  exact ht.elim hp.1 (fun h => h.elim hp.2.1 hp.2.2)

lemma color_ne [Fintype H] (hp : D.P.IsCycleOn Set.univ) (hl : 3 ≤ ℓ) {i j : Fin D.U.length}
    (e : D.P (D.U.get i) = D.U.get j) :
    D.color (D.U.get i) ≠ D.color (D.U.get j) := by
  have h := d.adjacent hp i j e
  have ne : ∀ a : Fin ℓ, a ≠ a+1 := fun a => (three_ne hl a).1
  change D.color D.U[i.val] ≠ D.color D.U[j.val]
  rw [d.edge i.val i.isLt,d.edge j.val j.isLt,←h]
  rcases d.step i.val i.isLt with E|E
  · rw [E,Int.cast_add,Int.cast_one]
    exact ne _
  · nth_rw 1 [E]
    rw [Int.cast_add,Int.cast_one]
    exact (ne _).symm

end Valid
end Layout
end HamOdd

end

section

namespace HamOdd
open Equiv
open scoped Fin.CommRing

variable {H Q : Type} {ℓ k : ℕ} [NeZero ℓ] {p : Fin k → Perm H}

lemma active_next {b j : Fin ℓ} (h : Active b j) :
    (j+1-b).val = (j-b).val + 1 := by
  rw [add_sub_right_comm,Fin.val_add,Fin.val_one',Nat.add_mod_mod,Nat.mod_eq_of_lt h]

lemma active_parity {b j : Fin ℓ} (h : Active b j) :
    EvenAt b (j+1) ↔ ¬ EvenAt b j := by
  unfold EvenAt
  rw [active_next h,Nat.even_iff,Nat.even_iff]
  omega

namespace Layout.Valid
variable {D : Layout ℓ p} [AddCommGroup H] [Fintype Q] {τ : H} {π : H → Q}
  (d : D.Valid τ π)

include d

lemma moving {i : Fin k} {v : Fin ℓ × H} (h : D.mark i v) :
    (nextH τ v).2 = v.2 := by
  change (if v.1.val+1=ℓ then v.2+τ else v.2) = v.2
  by_cases ht : τ = 0
  · simp [ht]
  apply ite_eq_right
  obtain ⟨b,u⟩ := d.leave ht
  have lt : v.1.val+1 < ℓ := by
    rcases h with (⟨_,a,_⟩|⟨_,a,_⟩)|⟨_,e,r⟩
    · simpa [Active,b] using a
    · simpa [Active,b] using a
    · rw [r]; exact u _ e
  exact lt.ne

lemma lifted {i : Fin k} {v : Fin ℓ × H} (h : D.mark i v) :
    nextH τ v = (v.1+1,v.2) := Prod.ext rfl (d.moving h)

lemma lifted_other {i : Fin k} {v : Fin ℓ × H} (h : D.mark i v) :
    nextH τ (horH p i v) = (v.1+1,p i v.2) := by
  have a := d.moving h
  simp only [nextH,horH] at *
  split at a <;> simp_all

lemma not_after (hl : 3 ≤ ℓ) {i : Fin k} {v : Fin ℓ × H} (h : D.mark i v) :
    ¬ D.mark i (nextH τ v) := by
  intro h'
  obtain ⟨e,he,hs,hu⟩ := D.mark_used h
  obtain ⟨e',he',hs',hu'⟩ := D.mark_used h'
  rw [d.moving h] at hs'
  have eq := d.source_unique (he.trans he'.symm) (hs.trans hs'.symm)
  subst e'
  change D.used e (v.1+1) at hu'
  rcases e with ⟨i,b⟩|j
  · cases b
    · change D.Left i v.1 at hu
      change D.Left i (v.1+1) at hu'
      have := active_parity hu.1
      exact iff_not_self ((hu'.2.trans hu.2.symm).symm.trans this)
    · change D.Right i v.1 at hu
      change D.Right i (v.1+1) at hu'
      exact hu'.2 (by rw [active_parity hu.1]; have := hu.2; tauto)
  · exact (three_ne hl v.1).1 (Eq.trans hu (Eq.symm hu'))

variable [Fintype H] (hp : ∀ i, (p i).IsCycleOn Set.univ)
include hp

lemma avoid_core (hl : 3 ≤ ℓ) (m : Fin D.U.length) (i : Fin k) :
    ¬ D.through i (D.U.get m) (D.color (D.U.get m)) ∧
    ¬ D.through i (D.P (D.U.get m)) (D.color (D.U.get m)) := by
  by_cases hi : i=D.main
  · subst i
    have hp' : D.P.IsCycleOn Set.univ := hp D.main
    have ⟨a,b⟩ := d.after _ (List.get_mem D.U m)
    have gr : ¬ D.Right D.main 0 := by
      rintro ⟨_,h⟩
      exact h (by simp [EvenAt,d.firstBase,d.firstEven])
    have gl : ¬D.Left D.main (D.color (D.U.get m)) ↔ ¬D.Left D.main (D.level m.val : Fin ℓ) := by
      rw [show D.color (D.U.get m) = (D.level m.val : Fin ℓ) from d.edge m.val m.isLt]
    constructor
    · rintro (⟨_,e|e⟩|⟨r,e|e⟩)
      · exact a e
      · exact b e
      · exact b e
      · have h0 := d.from_second hp' m e.symm
        have ce := d.edge m.val m.isLt
        change D.color (D.U.get m) = (D.level m.val : Fin ℓ) at ce
        rw [h0,d.start,Int.cast_zero] at ce
        exact gr (ce ▸ r)
    · rintro (⟨l,e|e⟩|⟨_,e|e⟩)
      · apply gl.mpr _ l
        have endeq := d.to_first hp' m e
        have adj := d.step m.val m.isLt
        rw [endeq,d.stop] at adj
        rintro ⟨act,ev⟩
        rw [d.firstBase] at act ev
        rcases adj with eq|eq
        · have xx : D.level m.val = -1 := by omega
          have ho : (1 : Fin ℓ) ≠ 0 := by
            intro e
            exact (three_ne hl (0 : Fin ℓ)).1 (by simp [e])
          unfold Active at act
          rw [xx,Int.cast_neg,Int.cast_one,sub_zero,Fin.val_neg,ite_eq_right ho,
            Fin.val_one',Nat.mod_eq_of_lt (by omega)] at act
          omega
        · have v := ev.mpr d.firstEven
          have xx : D.level m.val = 1 := by omega
          rw [EvenAt,xx,Int.cast_one,sub_zero,Fin.val_one',Nat.mod_eq_of_lt (by omega)] at v
          simp at v
      · exact a (D.P.injective e)
      · exact a (D.P.injective e)
      · exact b (D.P.injective e)
  · exact d.spare _ (List.get_mem D.U m) i hi

lemma unique (hl : 3 ≤ ℓ) {e u : D.Bond} {j : Fin ℓ} {a : H}
    (x : D.used e j) (y : D.used u j)
    (w : D.incident e a) (v : D.incident u a) : e=u := by
  rcases e with ⟨i,b⟩|m <;> rcases u with ⟨t,c⟩|n
  · by_cases eq : i=t
    · subst t
      by_cases eq : b=c
      · rw [eq]
      cases b <;> cases c
      · contradiction
      · exact (leftNotRight x y).elim
      · exact (leftNotRight y x).elim
      · contradiction
    · exact (d.disjoint_block eq (D.touch_mem (D.touch x w)) (D.touch_mem (D.touch y v))).elim
  · change j=D.color (D.U.get n) at y
    subst j
    have h := D.touch x w
    obtain ⟨a₁,a₂⟩ := d.avoid_core hp hl n i
    rcases v with rfl|rfl
    · exact (a₁ h).elim
    · exact (a₂ h).elim
  · change j=D.color (D.U.get m) at x
    subst j
    have h := D.touch y v
    obtain ⟨a₁,a₂⟩ := d.avoid_core hp hl m t
    rcases w with rfl|rfl
    · exact (a₁ h).elim
    · exact (a₂ h).elim
  · change j=D.color (D.U.get m) at x
    change j=D.color (D.U.get n) at y
    have hp' : D.P.IsCycleOn Set.univ := hp D.main
    have c := x.symm.trans y
    change a=D.U.get m ∨ a=D.P (D.U.get m) at w
    change a=D.U.get n ∨ a=D.P (D.U.get n) at v
    rcases w with rfl|rfl <;> rcases v with e|e
    · rw [d.injU e]
    · exact (d.color_ne hp' hl e.symm c.symm).elim
    · exact (d.color_ne hp' hl e c).elim
    · rw [d.injU (D.P.injective e)]

lemma legal (hl : 3 ≤ ℓ) : Legal τ p D.mark := by
  refine ⟨?_,fun _ _ => d.moving, fun _ _ => d.not_after hl,?_⟩
  · intro i v x
    rw [d.lifted x,d.lifted_other x]; rfl
  intro i j x y z mx my hx hy
  obtain ⟨e,rfl,a,b⟩ := D.mark_used mx
  obtain ⟨u,rfl,g,c⟩ := D.mark_used my
  have hit {e : D.Bond} {x : Fin ℓ × H} (a : D.src e=x.2)
      (h : x=z ∨ horH p (D.hue e) x=z) : x.1=z.1 ∧ D.incident e z.2 := by
    rcases h with rfl|rfl
    · exact ⟨rfl,.inl a.symm⟩
    · exact ⟨rfl,.inr (congrArg (p (D.hue e)) a.symm)⟩
  obtain ⟨e1,e2⟩ := hit a hx
  obtain ⟨e3,e4⟩ := hit g hy
  rw [e1] at b
  rw [e3] at c
  have eq := d.unique hp hl b c e2 e4
  subst u
  exact ⟨rfl,Prod.ext (e1.trans e3.symm) (a.symm.trans g)⟩

end Layout.Valid
end HamOdd

end

section

namespace HamOdd
open Equiv
variable {H W : Type} [Fintype H] {P : Perm H} {r : H} {L : List H}

def entry (L : List H) (r : H) (i : ℕ) := if h : i < L.length then L[i] else r

lemma entry_lt (L : List H) (r : H) {i : ℕ} (h : i < L.length) :
    entry L r i = L[i] := dite_eq_left h

lemma entry_end (L : List H) (r : H) : entry L r L.length = r :=
  dite_eq_right (lt_irrefl _)

lemma entry_tail (a : H) (L : List H) (r : H) (i : ℕ) :
    entry (a::L) r (i+1) = entry L r i := by
  by_cases h : i < L.length
  · rw [entry_lt _ _ (by simpa using h),entry_lt _ _ h]
    rfl
  simp [entry,h]

lemma gap (hp : P.IsCycleOn Set.univ)
    (h : L.Pairwise (fun a b => place P r a < place P r b))
    (f : H → W) (hf : ∀ x, x ∉ L → f x = f (P x))
    (i : ℕ) (hi : i<L.length) :
    f (P L[i]) = f (entry L r (i+1)) := by
  let a := place P r L[i]
  let t := if h : i+1 < L.length then place P r L[i+1] else Fintype.card H
  have lt : a < t := by
    unfold a t
    split
    next hj => exact List.pairwise_iff_getElem.mp h i (i+1) hi hj (by omega)
    exact place_lt hp _ _
  have edge : (P ^ t) r = entry L r (i+1) := by
    unfold t entry
    split
    · apply pow_place hp
    exact pow_size hp r
  have ht : t ≤ Fintype.card H := by
    unfold t
    split
    · exact (place_lt hp _ _).le
    exact le_rfl
  have none (z : ℕ) (lo : a < z) (up : z < t) : (P ^ z) r ∉ L := by
    intro mem
    obtain ⟨j,hj,e⟩ := List.getElem_of_mem mem
    have eq := place_pow hp r (up.trans_le ht)
    rw [←e] at eq
    by_cases hle : j ≤ i
    · rcases hle.eq_or_lt with rfl|hz
      · exact lo.ne eq
      have hh : place P r L[j] < a := List.pairwise_iff_getElem.mp h _ _ hj hi hz
      omega
    have nxt : i+1 < L.length := by omega
    have te : t = place P r L[i+1] := dite_eq_left nxt
    rcases (show i+1 ≤ j by omega).eq_or_lt with he|hs
    · subst j
      omega
    have hh := List.pairwise_iff_getElem.mp h _ _ nxt hj hs
    omega
  have inside (n : ℕ) (hn : a < n) (hu : n ≤ t) : f (P L[i]) = f ((P ^ n) r) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [pow_succ',Perm.mul_apply]
      rcases (show a ≤ n by omega).eq_or_lt with h|u
      · rw [←h]
        unfold a
        rw [pow_place hp]
      · exact (ih u (by omega)).trans (hf _ (none n u hu))
  rw [←edge]
  exact inside _ lt le_rfl

lemma all_of_gaps (hp : P.IsCycleOn Set.univ)
    (f : H → W) (hf : ∀ x, x ∉ L → f x = f (P x))
    (a : H) (c : W) (ha : f a = c) (hc : ∀ x ∈ L, f x = c) : ∀ x, f x = c := by
  intro x
  by_contra hx
  have bad (n : ℕ) : f ((P ^ n) x) ≠ c := by
    induction n with
    | zero => simpa
    | succ n ih =>
      have nmem : (P ^ n) x ∉ L := fun h => ih (hc _ h)
      rw [pow_succ',Perm.mul_apply,←hf _ nmem]
      exact ih
  have b := bad (place P x a)
  rw [pow_place hp] at b
  exact b ha

end HamOdd

end

section

namespace HamOdd
open Equiv
open scoped Fin.CommRing
variable {H Q : Type} [AddCommGroup H] {ℓ k : ℕ} [NeZero ℓ] {p : Fin k → Perm H}
namespace Layout

structure WalkRule (D : Layout ℓ p) (F : H → Vec ℓ) : Prop where
  keep : ∀ a j, ¬ D.mark D.main (j,a) → ¬ D.mark D.main (j-1,a) → F a j = F (D.P a) j
  both : ∀ a j, D.mark D.main (j,a) → F a j = F a (j+1) ∧ F (D.P a) j = F (D.P a) (j+1)

variable {D : Layout ℓ p} {F : H → Vec ℓ}

abbrev front (D : Layout ℓ p) := D.y D.main
abbrev lastCol (D : Layout ℓ p) := D.z D.main
abbrev allStarts (D : Layout ℓ p) := D.R :: D.front :: D.U

lemma WalkRule.between (h : D.WalkRule F) (a : H) (ha : a ∉ D.allStarts) :
    F a = F (D.P a) := by
  have hz (j : Fin ℓ) : ¬ D.mark D.main (j,a) := by
    simp only [allStarts,List.mem_cons,front,R] at ha
    simp only [mark,core,extra]
    tauto
  exact funext (fun j => h.keep a j (hz _) (hz _))

namespace Valid
variable [Fintype Q] {τ : H} {π : H → Q}
  (d : D.Valid τ π) (h : D.WalkRule F)
include d

lemma onlyExtra {a : H} (ha : a ∈ D.U) (j : Fin ℓ) :
    D.mark D.main (j,a) ↔ j=D.color a := by
  obtain ⟨u,v⟩ := d.after _ ha
  change a ≠ D.x D.main at u
  change a ≠ D.y D.main at v
  simp [mark,core,extra,u,v,ha]

lemma cap_zero (hl : 3 ≤ ℓ) : D.core D.main D.R 0 := by
  refine .inl ⟨rfl,?_,?_⟩
  · simp [Active,d.firstBase]; omega
  · simp [EvenAt,d.firstBase,d.firstEven]

include h
lemma extra_move {a : H} (ha : a ∈ D.U) :
    Cap (D.color a) (F a) (F (D.P a)) := by
  have eq := h.both a _ ((d.onlyExtra ha _).mpr rfl)
  refine ⟨eq.1,eq.2,?_⟩
  intro j e g
  apply h.keep
  · rwa [d.onlyExtra ha]
  · rwa [d.onlyExtra ha,sub_eq_iff_eq_add]

variable [Fintype H] (hp : D.P.IsCycleOn Set.univ)

include hp
lemma enter : F D.lastCol = F (entry D.U D.R 0) := by
  have b := gap hp (L:=D.allStarts) d.sorted F h.between 1 (by simp [allStarts])
  simp only [allStarts, entry_tail] at b
  exact b

lemma advance (i : ℕ) (hi : i < D.U.length) :
    F (D.P D.U[i]) = F (entry D.U D.R (i+1)) := by
  have b := gap hp (L:=D.allStarts) d.sorted F h.between (i+2) (by simp [allStarts,hi])
  simp only [allStarts, entry_tail] at b
  exact b

open Classical in
lemma contract (hl : 3 ≤ ℓ) :
    F D.lastCol 0 = F D.lastCol 1 ∧
    (∀ j, j ≠ 0 → j ≠ 1 → F D.lastCol j = F D.R j) ∧
    (∀ c, Uniform (F D.lastCol) c → ∀ a ∈ D.R :: D.U, Uniform (F a) c) := by
  let W : Vec ℓ := fun j => if j=0 ∨ j=1 then F D.lastCol 0 else F D.R j
  let n := D.U.length
  let V : ℕ → Vec ℓ := fun m => if m ≤ n then F (entry D.U D.R m) else W
  have v0 : V 0 = F D.lastCol := by
    simp only [V,ite_eq_left (Nat.zero_le _)]
    exact (d.enter h hp).symm
  have vn : V n = F D.R := by
    simp only [V,ite_eq_left le_rfl,n,entry_end]
  have ve : V (n+1) = W := ite_eq_right (by omega)
  have step (m : ℕ) (hm : m ≤ n) : Cap (D.level m : Fin ℓ) (V m) (V (m+1)) := by
    rcases hm.eq_or_lt with hmn|e
    · subst m
      rw [vn,ve,show D.level n = 0 from d.stop,Int.cast_zero]
      have hr := (h.both _ _ (.inl (d.cap_zero hl))).1
      refine ⟨hr,?_,?_⟩
      · simp [W]
      · intro i hi he
        rw [zero_add] at he
        simp [W,hi,he]
    · have gt := d.advance h hp m e
      change m < D.U.length at e
      rw [show V m = F D.U[m] by simp only [V,ite_eq_left hm,entry_lt _ _ e]]
      rw [show V (m+1) = F (D.P D.U[m]) by simp only [V,ite_eq_left (show m+1≤n from e),←gt]]
      rw [← d.edge m e]
      exact d.extra_move h (List.getElem_mem e)
  obtain ⟨cap,restore⟩ := trace_close hl n D.level V (d.stop.trans d.start.symm) d.step step
  rw [d.start,Int.cast_zero,v0,ve] at cap
  rw [v0,ve] at restore
  have eq (j : Fin ℓ) (h₁ : j ≠ 0) (h₂ : j ≠ 1) : F D.lastCol j = F D.R j := by
    rw [cap.straight j h₁ (by simpa using h₂)]
    simp [W,h₁,h₂]
  refine ⟨by simpa using cap.left,eq,?_⟩
  intro c hc a ha
  have hw : Uniform W c := by
    intro j
    unfold W
    split
    · exact hc _
    next hn => exact (eq _ (not_or.mp hn).1 (not_or.mp hn).2).symm.trans (hc j)
  have hh := restore c hc hw
  rcases List.mem_cons.mp ha with rfl|m
  · rw [←vn]
    exact hh n (by omega)
  · obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem m
    have hi' := hh i (by unfold n; omega)
    simpa only [V,ite_eq_left (show i≤n from hi.le),entry_lt _ _ hi] using hi'

end Valid
end Layout
end HamOdd

end

section


namespace HamOdd
open Equiv Finset
open scoped Fin.CommRing
variable {ℓ k : ℕ} [NeZero ℓ]

lemma level_induction {R : Fin ℓ → Prop} (start : R 0)
    (step : ∀ j, j.val + 1 < ℓ → R j → R (j+1)) : ∀ j, R j := by
  rintro ⟨n,hn⟩
  induction n with
  | zero => exact start
  | succ n ih =>
    let j : Fin ℓ := ⟨n,by omega⟩
    have e : j+1 = (⟨n+1,hn⟩ : Fin ℓ) := by
      ext
      rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod,Nat.mod_eq_of_lt hn]
    rw [← e]
    exact step j hn (ih j.isLt)

lemma same_levels {α : Sort*} (f : Fin ℓ → α)
    (h : ∀ j, j.val + 1 < ℓ → f j = f (j+1)) : ∀ i j, f i=f j := by
  have H : ∀ j, f 0 = f j := level_induction (R := fun j => f 0 = f j) rfl
    (fun j hj e => e.trans (h j hj))
  exact fun i j => (H i).symm.trans (H j)

lemma active_levels {α : Sort*} (f : Fin ℓ → α) (b : Fin ℓ)
    (h : ∀ j, Active b j → f j = f (j+1)) : ∀ i j, f i=f j := by
  have hs := same_levels (fun t => f (t+b)) (by
    intro t ht
    rw [add_right_comm]
    exact h _ (by simpa [Active] using ht))
  intro i j
  simpa using hs (i-b) (j-b)

namespace Layout.Valid
variable {H Q : Type} [AddCommGroup H] [Fintype H] [Fintype Q]
  {p : Fin k → Perm H} {D : Layout ℓ p} {τ : H} {π : H → Q}
  (d : D.Valid τ π) {i : Fin k}

omit [Fintype H] [AddCommGroup H] in
lemma core_active {v : Fin ℓ × H} (h : D.core i v.2 v.1) : Active (D.base i) v.1 := by
  rcases h with ⟨_,a,_⟩ | ⟨_,a,_⟩ <;> exact a

include d

lemma single_layer (hp : (p i).IsCycleOn Set.univ) (f : Fin ℓ × H → ℤ)
    (h : ∀ x : Fin ℓ × H, ¬ D.core i x.2 x.1 → (∀ y, nextH τ y = x → ¬ D.core i y.2 y.1) → f x = f (horH p i x))
    (left : ∀ x : Fin ℓ × H, D.core i x.2 x.1 → f x = f (nextH τ x))
    (right : ∀ x : Fin ℓ × H, D.core i x.2 x.1 → f (horH p i x) = f (nextH τ (horH p i x)))
    (j : Fin ℓ) (prev : ∀ y : Fin ℓ × H, y.1+1=j → D.core i y.2 y.1 → f y = f (horH p i y)) :
    ∀ a b, f (j,a) = f (j,b) := by
  classical
  let u := if D.Left i j then D.x i else D.y i
  refine Thin.start (p i) hp u (fun _ _ => False) (fun a => f (j,a)) ?_ (by simp)
  intro a ha
  have ne := (mem_erase.mp ha).1
  have nm : ¬ D.core i a j := by
    rintro (⟨e,b⟩ | ⟨e,b⟩)
    · exact ne (e.trans (ite_eq_left b).symm)
    · exact ne (e.trans (ite_eq_right (fun l => leftNotRight l b)).symm)
  by_cases pp : ∃ y, nextH τ y = (j,a) ∧ D.core i y.2 y.1
  · obtain ⟨y,ey,my⟩ := pp
    have eq : y.1+1=j := congrArg Prod.fst ey
    have xy : nextH τ (horH p i y)=horH p i (j,a) := by
      rw [d.lifted (i := i) (v := y) (Or.inl my)] at ey
      rw [d.lifted_other (i := i) (v := y) (Or.inl my),← ey]
      rfl
    have e := ((left y my).symm.trans (prev y eq my)).trans (right y my)
    rw [ey,xy] at e
    exact e
  exact h (j,a) nm (fun y e m => pp ⟨y,e,m⟩)

theorem core_conn (hp : ∀ i, (p i).IsCycleOn Set.univ) (i : Fin k) :
    HorizConn τ p (fun i v => D.core i v.2 v.1) i := by
  intro f h left right
  have step := d.single_layer (hp i) f h left right
  have rows : ∀ t : Fin ℓ, ∀ a b, f (t + D.base i,a) = f (t + D.base i,b) := by
    apply level_induction
    · rw [zero_add]
      apply step
      intro y e my
      have z := active_next (core_active (v := y) my)
      rw [e,sub_self,Fin.val_zero] at z
      omega
    · intro t _ ih
      rw [add_right_comm]
      apply step
      intro y e _
      have eq := add_right_cancel e
      change f y = f (y.1,p i y.2)
      conv => lhs; rw [← Prod.eta y]
      rw [eq]
      exact ih _ _
  have row (t : Fin ℓ) (a b : H) : f (t,a) = f (t,b) := by
    simpa using rows (t-D.base i) a b
  have levels := active_levels (fun j => f (j,D.y i)) (D.base i) (by
    intro j hj
    by_cases he : EvenAt (D.base i) j ↔ D.first i = true
    · have m : D.core i (D.x i) j := Or.inl ⟨rfl,hj,he⟩
      have e := right (j,D.x i) m
      rw [d.lifted_other (i := i) (Or.inl m)] at e
      exact e
    · have m : D.core i (D.y i) j := Or.inr ⟨rfl,hj,he⟩
      have e := left (j,D.y i) m
      rw [d.lifted (i := i) (Or.inl m)] at e
      exact e)
  rintro ⟨j,a⟩ ⟨l,b⟩
  exact (row _ _ _).trans ((levels j l).trans (row _ _ _))

theorem side_conn (hp : ∀ i, (p i).IsCycleOn Set.univ) (_hl : 3 ≤ ℓ) (_ho : Odd ℓ)
    {i : Fin k} (hi : i ≠ D.main) : HorizConn τ p D.mark i := by
  have eq (v : Fin ℓ × H) : D.mark i v ↔ D.core i v.2 v.1 := by simp [mark,extra,hi]
  unfold HorizConn
  simp only [eq]
  exact d.core_conn hp i

end Layout.Valid
end HamOdd

end

section


namespace HamOdd
open Equiv
variable {H Q : Type} [AddCommGroup H] {ℓ k : ℕ} [NeZero ℓ] {p : Fin k → Perm H}
namespace Layout
variable {D : Layout ℓ p} {F : H → Vec ℓ}
open Classical in
noncomputable def copyCol (D : Layout ℓ p) (F : H → Vec ℓ) (a : H) :=
  if a = D.front then F D.front else F D.lastCol

structure CoreRule (D : Layout ℓ p) (F : H → Vec ℓ) : Prop where
  keep : ∀ a j, ¬ D.core D.main a j → ¬ D.core D.main a (j-1) → F a j = F (D.P a) j
  both : ∀ a j, D.core D.main a j → F a j = F a (j+1) ∧ F (D.P a) j = F (D.P a) (j+1)

namespace Valid
variable [Fintype Q] {τ : H} {π : H → Q} (d : D.Valid τ π)
include d

lemma wrap_conn {F : H → Vec ℓ} (h : D.CoreRule F) [Fintype H] (hp : ∀ i, (p i).IsCycleOn Set.univ)
    (x y : H) (j r : Fin ℓ) : F x j = F y r := by
  refine d.core_conn hp D.main (fun v => F v.2 v.1) ?_ ?_ ?_ (j,x) (r,y)
  · rintro ⟨j,a⟩ hv hh
    apply h.keep _ _ hv
    intro h'
    have he := d.lifted (i:=D.main) (v:=(j-1,a)) (.inl h')
    rw [sub_add_cancel] at he
    exact hh _ he h'
  · rintro ⟨j,a⟩ hv
    rw [d.lifted (i:=D.main) (v:=(j,a)) (.inl hv)]
    exact (h.both _ _ hv).1
  · rintro ⟨j,a⟩ hv
    rw [d.lifted_other (i:=D.main) (v:=(j,a)) (.inl hv)]
    exact (h.both _ _ hv).2

lemma known {j : Fin ℓ} {a : H} (ha : a = D.R ∨ a = D.front) (hj : ¬ D.core D.main a j) :
    ¬D.mark D.main (j,a) := by
  rintro (h|⟨_,h,_⟩)
  · exact hj h
  · have ne := d.after _ h
    exact ha.elim ne.1 ne.2

lemma act_first {j : Fin ℓ} (ha : D.Left D.main j) (hl : 3 ≤ ℓ) :
    j=0 ∨ (j≠0 ∧ j≠1 ∧ j+1≠0 ∧ j+1≠1) := by
  have t := ha.1
  have v := ha.2.mpr d.firstEven
  rw [Active,d.firstBase,sub_zero] at t
  rw [EvenAt,d.firstBase,sub_zero,Nat.even_iff] at v
  simp only [Ne,Fin.ext_iff,Fin.val_zero,Fin.val_one',Fin.val_add,Nat.mod_eq_of_lt (show 1 < ℓ by omega),
    Nat.mod_eq_of_lt t]
  omega

variable (h : D.WalkRule F) [Fintype H] (hp : ∀ i, (p i).IsCycleOn Set.univ) (hl : 3 ≤ ℓ)
include h hp hl

lemma simulate : D.CoreRule (D.copyCol F) := by
  have ⟨fst,same,_⟩ := d.contract h (hp _) hl
  have ne : D.R ≠ D.front := (d.sep.distinct D.main).1
  have nz : D.lastCol ≠ D.front := (d.sep.distinct D.main).2.2.symm
  have x : D.copyCol F D.R = F D.lastCol := by simp [copyCol,ne]
  have y : D.copyCol F D.front = F D.front := by simp [copyCol]
  have z : D.copyCol F D.lastCol = F D.lastCol := by simp [copyCol,nz]
  constructor
  · intro a j l r
    by_cases hx : a=D.R
    · subst a
      have hj : j≠0 := fun e => l (e.symm ▸ d.cap_zero hl)
      have hj' : j≠1 := by
        intro e
        exact r (by rw [e,sub_self]; exact d.cap_zero hl)
      change D.copyCol _ _ j = D.copyCol _ D.front j
      rw [x,y,same _ hj hj']
      exact h.keep _ _ (d.known (.inl rfl) l) (d.known (.inl rfl) r)
    by_cases hy : a=D.front
    · subst a
      change D.copyCol _ _ j = D.copyCol _ D.lastCol j
      rw [y,z]
      exact h.keep _ _ (d.known (.inr rfl) l) (d.known (.inr rfl) r)
    have nt : D.P a ≠ D.front := fun e => hx (D.P.injective e)
    simp [copyCol,hy,nt]
  · intro a j e
    have eq := h.both a j (.inl e)
    rcases e with ⟨rfl,act⟩|⟨rfl,act⟩
    · change D.copyCol F D.R j = D.copyCol F D.R (j+1) ∧
        D.copyCol F D.front j = D.copyCol F D.front (j+1)
      rw [x,y]
      refine ⟨?_,eq.2⟩
      rcases d.act_first act hl with rfl|⟨a,b,c,g⟩
      · simpa using fst
      rw [same _ a b,same _ c g]
      exact eq.1
    · change D.copyCol F D.front j = D.copyCol F D.front (j+1) ∧
        D.copyCol F D.lastCol j = D.copyCol F D.lastCol (j+1)
      rw [y,z]
      exact eq

lemma uniform_main : ∀ a, Uniform (F a) (F D.front 0) := by
  have hc := d.wrap_conn (d.simulate h hp hl) hp
  have a : Uniform (F D.lastCol) (F D.front 0) := by
    intro j
    have := (d.sep.distinct D.main).2.2.symm
    simpa [copyCol,show D.lastCol ≠ D.front from this]
      using hc D.lastCol D.front j 0
  have b : Uniform (F D.front) (F D.front 0) := by
    intro j
    simpa [copyCol] using hc D.front D.front j 0
  have keep := (d.contract h (hp _) hl).2.2 _ a
  intro x j
  refine all_of_gaps (L:=D.allStarts) (hp D.main) (fun y => F y j) ?_ D.front _
    (b j) ?_ x
  · intro y hy
    rw [h.between y hy]
  · intro y hy
    rcases List.mem_cons.mp hy with rfl|t
    · exact keep _ (List.mem_cons_self) j
    rcases List.mem_cons.mp t with rfl|u
    · exact b j
    exact keep _ (List.mem_cons_of_mem _ u) j

end Valid
end Layout
end HamOdd

end

section


namespace HamOdd
open HamDecomp SimpleGraph

variable {V C : Type} {G : SimpleGraph V}

structure Paint (G : SimpleGraph V) (C : Type) where
  color : V → V → C
  symm : ∀ x y, color x y = color y x
  two : ∀ i x, ∃ a b : V, a ≠ b ∧ ∀ y, (G.Adj x y ∧ color x y = i) ↔ y = a ∨ y = b

def Paint.factor (F : Paint G C) (i : C) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ F.color x y = i
  symm := ⟨fun x y h => ⟨h.1.symm,(F.symm y x).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma int_connected [Nonempty V]
    (h : ∀ f : V → ℤ, (∀ x y, G.Adj x y → f x = f y) → ∀ x y, f x = f y) :
    G.Connected := by
  classical
  apply (connected_iff _).mpr
  refine ⟨?_,inferInstance⟩
  intro x y
  let f : V → ℤ := fun z => if G.Reachable x z then 1 else 0
  have he (u v) (huv : G.Adj u v) : f u = f v := by
    have iff : G.Reachable x u ↔ G.Reachable x v :=
      ⟨fun g => g.trans huv.reachable,fun g => g.trans huv.symm.reachable⟩
    simp [f,iff]
  have e := h f he x y
  by_contra hn
  simp [f,hn] at e

lemma Paint.perm [Fintype V] {n : ℕ} (F : Paint G C) (e : Fin n ≃ C)
    (pc : ∀ i, (F.factor i).Connected) : PermDecomp G n := by
  refine factorDecomp (fun i => F.factor (e i)) (fun i => pc _) (fun i => F.two _) ?_ ?_
  · intro x y
    exact ⟨fun h => ⟨e.symm (F.color x y),h,(e.apply_symm_apply _).symm⟩,fun ⟨_,h,_⟩ => h⟩
  · intro i j ij x y ai aj
    exact ij (e.injective (ai.2.symm.trans aj.2))

lemma paint_by_arcs [Nonempty C] (d : C → V → V)
    (sur : ∀ c, Function.Surjective (d c))
    (inj : ∀ c, Function.Injective (d c))
    (uniq : ∀ x c t, d c x = d t x → c = t)
    (noback : ∀ x c t, d c (d t x) ≠ x)
    (cover : ∀ x y, G.Adj x y ↔ ∃ c, d c x = y ∨ d c y = x) :
    ∃ F : Paint G C, ∀ c x, (F.factor c).Adj x (d c x) := by
  classical
  let rel (x y : V) (c : C) := d c x = y ∨ d c y = x
  have ex (x y) (h : G.Adj x y) : ∃ c, rel x y c := (cover x y).mp h
  let color (x y : V) : C := if h : G.Adj x y then (ex x y h).choose else Classical.arbitrary C
  have prop (x y) (h : G.Adj x y) : rel x y (color x y) := by
    simp only [color,dite_eq_left h]
    exact (ex x y h).choose_spec
  have unique (x y c) (m : rel x y c) : color x y = c := by
    have h := prop x y ((cover x y).mpr ⟨c,m⟩)
    rcases h with h|h <;> rcases m with m|m
    · exact uniq x _ _ (h.trans m.symm)
    · exact (noback x c _ (by rw [h,m])).elim
    · exact (noback x _ c (by rw [m,h])).elim
    · exact uniq y _ _ (h.trans m.symm)
  have sym (x y) : color x y = color y x := by
    by_cases h : G.Adj x y
    · exact unique x y _ (Or.symm (prop y x h.symm))
    · have h' : ¬ G.Adj y x := fun p => h p.symm
      simp [color,h,h']
  have two (c : C) (x : V) : ∃ a b, a ≠ b ∧ ∀ y, (G.Adj x y ∧ color x y = c) ↔ y = a ∨ y = b := by
    obtain ⟨z,hz⟩ := sur c x
    refine ⟨d c x,z,fun e => noback x c c (by rw [e,hz]),?_⟩
    intro y
    constructor
    · rintro ⟨h,rfl⟩
      exact (prop x y h).imp Eq.symm (fun e => inj _ (e.trans hz.symm))
    · intro ey
      have u : rel x y c := ey.imp Eq.symm (fun (e : y = z) => e.symm ▸ hz)
      exact ⟨(cover x y).mpr ⟨c,u⟩,unique _ _ _ u⟩
  exact ⟨⟨color,sym,two⟩,fun c x => ⟨(cover _ _).mpr ⟨c,Or.inl rfl⟩,
    unique _ _ c (Or.inl rfl)⟩⟩

end HamOdd

end

section


namespace HamOdd
open HamDecomp SimpleGraph

variable {V C : Type} {G : SimpleGraph V}

structure Tile (V C : Type) where
  a : V
  b : V
  c : V
  d : V
  h : C
  v : C

namespace Tile

variable (r : Tile V C)

def touch (x y : V) : Prop :=
  ((x = r.a ∨ x = r.d) ∧ (y = r.b ∨ y = r.c)) ∨
  ((y = r.a ∨ y = r.d) ∧ (x = r.b ∨ x = r.c))

lemma touch_iff {x y : V} : r.touch x y ↔
    s(x,y) = s(r.a,r.b) ∨ s(x,y) = s(r.c,r.d) ∨
    s(x,y) = s(r.a,r.c) ∨ s(x,y) = s(r.b,r.d) := by
  simp only [touch,Sym2.eq_iff]
  grind

lemma touch_symm (x y : V) : r.touch x y ↔ r.touch y x := or_comm

def painted (F : Paint G C) (i j : C) : Prop :=
  (F.factor i).Adj r.a r.b ∧ (F.factor i).Adj r.c r.d ∧
  (F.factor j).Adj r.a r.c ∧ (F.factor j).Adj r.b r.d

lemma congr {F E : Paint G C} {i j : C} (hp : r.painted F i j)
    (he : ∀ x y, r.touch x y → E.color x y = F.color x y) : r.painted E i j := by
  obtain ⟨ab,cd,ac,bd⟩ := hp
  exact ⟨⟨ab.1,(he _ _ (by simp [touch])).trans ab.2⟩,
    ⟨cd.1,(he _ _ (by simp [touch])).trans cd.2⟩,
    ⟨ac.1,(he _ _ (by simp [touch])).trans ac.2⟩,
    ⟨bd.1,(he _ _ (by simp [touch])).trans bd.2⟩⟩

lemma local_two (F : Paint G C) (g : V → V → C) (i : C) (x u v : V)
    (hu : G.Adj x u) (hv : G.Adj x v)
    (eu : g x u = F.color x v) (ev : g x v = F.color x u)
    (keep : ∀ y, y ≠ u → y ≠ v → g x y = F.color x y) :
    ∃ a b : V, a ≠ b ∧ ∀ y, (G.Adj x y ∧ g x y = i) ↔ y = a ∨ y = b := by
  classical
  obtain ⟨a,b,ne,he⟩ := F.two i x
  refine ⟨Equiv.swap u v a,Equiv.swap u v b,fun e => ne ((Equiv.swap u v).injective e),?_⟩
  intro y
  rw [← Equiv.swap_apply_eq_iff,← Equiv.swap_apply_eq_iff,← he]
  by_cases p : y = u
  · rw [p,Equiv.swap_apply_left,eu]
    simp [hu,hv]
  by_cases q : y = v
  · rw [q,Equiv.swap_apply_right,ev]
    simp [hu,hv]
  rw [Equiv.swap_apply_of_ne_of_ne p q,keep y p q]

lemma flip (F : Paint G C) (hp : r.painted F r.h r.v) :
    ∃ E : Paint G C, r.painted E r.v r.h ∧
      ∀ x y, ¬r.touch x y → E.color x y = F.color x y := by
  classical
  let g := fun x y => if r.touch x y then Equiv.swap r.h r.v (F.color x y) else F.color x y
  have keep (x y) (ht : ¬r.touch x y) : g x y = F.color x y := by simp [g,ht]
  have sym (x y) : g x y = g y x := by
    simp only [g,r.touch_symm x y,F.symm x y]
  obtain ⟨ab,cd,ac,bd⟩ := hp
  have gab : g r.a r.b = r.v := by simp [g,touch,ab.2]
  have gcd : g r.c r.d = r.v := by simp [g,touch,cd.2]
  have gac : g r.a r.c = r.h := by simp [g,touch,ac.2]
  have gbd : g r.b r.d = r.h := by simp [g,touch,bd.2]
  have two (i : C) (x : V) :
      ∃ a b : V, a ≠ b ∧ ∀ y, (G.Adj x y ∧ g x y = i) ↔ y = a ∨ y = b := by
    have nab := ab.ne
    have ncd := cd.ne
    have nac := ac.ne
    have nbd := bd.ne
    by_cases ha : x = r.a
    · subst x
      apply local_two F g i r.a r.b r.c ab.1 ac.1 (gab.trans ac.2.symm) (gac.trans ab.2.symm)
      intro y p q; exact keep _ _ (by unfold touch; grind)
    by_cases hb : x = r.b
    · subst x
      apply local_two F g i r.b r.a r.d ab.1.symm bd.1
        (by rw [sym,gab,bd.2]) (by rw [gbd,F.symm,ab.2])
      intro y p q; exact keep _ _ (by unfold touch; grind)
    by_cases hc : x = r.c
    · subst x
      apply local_two F g i r.c r.a r.d ac.1.symm cd.1
        (by rw [sym,gac,cd.2]) (by rw [gcd,F.symm,ac.2])
      intro y p q; exact keep _ _ (by unfold touch; grind)
    by_cases hd : x = r.d
    · subst x
      apply local_two F g i r.d r.b r.c bd.1.symm cd.1.symm
        (by rw [sym,gbd,F.symm,cd.2]) (by rw [sym,gcd,F.symm,bd.2])
      intro y p q; exact keep _ _ (by unfold touch; grind)
    have same (y) : g x y = F.color x y := keep x y (by unfold touch; grind)
    simp only [same]
    exact F.two i x
  exact ⟨⟨g,sym,two⟩,⟨⟨ab.1,gab⟩,⟨cd.1,gcd⟩,⟨ac.1,gac⟩,⟨bd.1,gbd⟩⟩,keep⟩

end Tile
end HamOdd

end

section


namespace HamOdd
open HamDecomp SimpleGraph

variable {V C I : Type} {G : SimpleGraph V}

lemma flip_set (F : Paint G C) (r : I → Tile V C)
    (hp : ∀ i, (r i).painted F (r i).h (r i).v)
    (dis : ∀ i j x y, (r i).touch x y → (r j).touch x y → i = j) (s : Finset I) :
    ∃ E : Paint G C, (∀ i ∈ s, (r i).painted E (r i).v (r i).h) ∧
      ∀ x y, (∀ i ∈ s, ¬ (r i).touch x y) → E.color x y = F.color x y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨F,by simp,fun _ _ _ => rfl⟩
  | @insert i s ni ih =>
    obtain ⟨E,done,stay⟩ := ih
    have ready : (r i).painted E (r i).h (r i).v := by
      apply (r i).congr (hp _)
      intro x y ht
      exact stay x y (fun j hj hjt => ni ((dis i j x y ht hjt).symm ▸ hj))
    obtain ⟨B,now,keep⟩ := (r i).flip E ready
    refine ⟨B,?_,?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|m
      · exact now
      apply (r j).congr (done j m)
      intro x y ht
      exact keep x y (fun hit => ni ((dis j i x y ht hit) ▸ m))
    · intro x y h
      exact (keep x y (h _ (Finset.mem_insert_self _ _))).trans
        (stay x y (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma flip_all [Finite I] (F : Paint G C) (r : I → Tile V C)
    (hp : ∀ i, (r i).painted F (r i).h (r i).v)
    (dis : ∀ i j x y, (r i).touch x y → (r j).touch x y → i = j) :
    ∃ E : Paint G C, (∀ i, (r i).painted E (r i).v (r i).h) ∧
      ∀ x y, (∀ i, ¬ (r i).touch x y) → E.color x y = F.color x y := by
  let _ := Fintype.ofFinite I
  simpa using flip_set F r hp dis Finset.univ

end HamOdd

end

section


namespace HamOdd
open HamDecomp SimpleGraph

variable {H : Type} [AddCommGroup H] [Fintype H]
  {ℓ k : ℕ} [NeZero ℓ] {τ : H} {p : Fin k → Equiv.Perm H}

def shiftH (τ : H) (p : Fin k → Equiv.Perm H) : Option (Fin k) → Fin ℓ × H → Fin ℓ × H
  | none => nextH τ
  | some i => horH p i

def ArcUnique (τ : H) (p : Fin k → Equiv.Perm H) (ℓ : ℕ) [NeZero ℓ] : Prop :=
  ∀ c d (x y : Fin ℓ × H), s(x,shiftH τ p c x) = s(y,shiftH τ p d y) → c = d ∧ x = y

omit [Fintype H] in
lemma nextH_inj (τ : H) : Function.Injective (nextH (ℓ:=ℓ) τ) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  simp only [nextH,Prod.mk.injEq,add_left_inj] at e
  obtain ⟨rfl,h⟩ := e
  by_cases hi : i.val + 1 = ℓ
  · simp [hi] at h
    rw [h]
  · simp [hi] at h
    rw [h]

omit [Fintype H] in
lemma shiftH_inj (τ : H) (p : Fin k → Equiv.Perm H) (c : Option (Fin k)) :
    Function.Injective (shiftH (ℓ:=ℓ) τ p c) := by
  cases c with
  | none => exact nextH_inj _
  | some i =>
    intro x y e
    exact Prod.ext (by have u := congrArg Prod.fst e; exact u) ((p i).injective (congrArg Prod.snd e))

lemma arc_setup (τ : H) (p : Fin k → Equiv.Perm H) (G : SimpleGraph (Fin ℓ × H))
    (hl : 3 ≤ ℓ) (hc : 3 ≤ Fintype.card H) (hp : ∀ i, (p i).IsCycleOn Set.univ)
    (hd : ∀ i j, i≠j → ∀ x, p j x ≠ p i x ∧ p j x ≠ (p i)⁻¹ x)
    (hg : ∀ x y, G.Adj x y ↔ (y = nextH τ x ∨ x = nextH τ y) ∨
      (x.1 = y.1 ∧ ∃ i, p i x.2 = y.2 ∨ p i y.2 = x.2)) :
    ArcUnique τ p ℓ ∧ ∃ F : Paint G (Option (Fin k)),
      ∀ c x, (F.factor c).Adj x (shiftH τ p c x) := by
  have one : (1:Fin ℓ) ≠ 0 := by
    intro e
    have h := congrArg Fin.val e
    rw [Fin.val_one',Nat.mod_eq_of_lt (by omega),Fin.val_zero] at h
    omega
  have two : (1:Fin ℓ) + 1 ≠ 0 := by
    intro e
    have h := congrArg Fin.val e
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < ℓ by omega),Nat.mod_eq_of_lt (by omega),
      Fin.val_zero] at h
    omega
  have step (i : Fin ℓ) : i + 1 ≠ i := fun e => one (add_left_cancel (e.trans (add_zero i).symm))
  have jump (i : Fin ℓ) : i + 1 + 1 ≠ i := by
    rw [add_assoc]
    exact fun e => two (add_left_cancel (e.trans (add_zero i).symm))
  have hit (x : Fin ℓ × H) (c d : Option (Fin k)) :
      shiftH τ p c x = shiftH τ p d x → c = d := by
    intro e
    cases c <;> cases d
    · rfl
    · exact (step x.1 (congrArg Prod.fst e)).elim
    · exact (step x.1 (congrArg Prod.fst e.symm)).elim
    · rename_i i j
      by_cases b : i = j
      · exact congrArg some b
      exact ((hd i j b x.2).1 (congrArg Prod.snd e.symm)).elim
  have back (x : Fin ℓ × H) (c d : Option (Fin k)) :
      shiftH τ p c (shiftH τ p d x) ≠ x := by
    intro e
    cases c <;> cases d
    · exact jump x.1 (congrArg Prod.fst e)
    · exact step x.1 (congrArg Prod.fst e)
    · exact step x.1 (congrArg Prod.fst e)
    · rename_i i j
      have b : p i (p j x.2) = x.2 := congrArg Prod.snd e
      by_cases hij : i = j
      · subst j
        have pp : (p i).IsCycleOn (↑(Finset.univ : Finset H) : Set H) := by simpa using hp i
        have eq : ((p i) ^ (2:ℕ)) x.2 = ((p i) ^ (0:ℕ)) x.2 := by
          rw [pow_two,Equiv.Perm.mul_apply,b]; simp
        have ne : (2:ℕ) = 0 := pp.injOn_pow_apply (Finset.mem_univ x.2)
          (show 2 < (Finset.univ : Finset H).card by rw [Finset.card_univ]; omega)
          (show 0 < (Finset.univ : Finset H).card by rw [Finset.card_univ]; omega) eq
        omega
      apply (hd i j hij x.2).2
      apply (p i).injective
      simpa using b
  constructor
  · intro c d x y e
    rcases Sym2.eq_iff.mp e with ⟨rfl,u⟩|⟨u,v⟩
    · exact ⟨hit _ _ _ u,rfl⟩
    · exact (back x d c (by rw [v,u.symm])).elim
  apply paint_by_arcs (shiftH τ p) (fun c => Finite.surjective_of_injective (shiftH_inj _ _ c))
    (shiftH_inj _ _) hit back
  intro x y
  rw [hg]
  constructor
  · rintro ((e|e)|⟨eq,i,e|e⟩)
    · exact ⟨none,Or.inl e.symm⟩
    · exact ⟨none,Or.inr e.symm⟩
    · exact ⟨some i,Or.inl (Prod.ext eq e)⟩
    · exact ⟨some i,Or.inr (Prod.ext eq.symm e)⟩
  · rintro ⟨_|i,e|e⟩
    · exact Or.inl (Or.inl e.symm)
    · exact Or.inl (Or.inr e.symm)
    · exact Or.inr ⟨by have u := congrArg Prod.fst e; exact u,i,Or.inl (congrArg Prod.snd e)⟩
    · exact Or.inr ⟨by have u := congrArg Prod.fst e; exact u.symm,i,Or.inr (congrArg Prod.snd e)⟩

end HamOdd

end

section


namespace HamOdd
open HamDecomp SimpleGraph

variable {H : Type} [AddCommGroup H]
  {ℓ k : ℕ} [NeZero ℓ] {τ : H} {p : Fin k → Equiv.Perm H}
  {M : Fin k → (Fin ℓ × H) → Prop}

def markTile (τ : H) (p : Fin k → Equiv.Perm H) (i : Fin k) (x : Fin ℓ × H) :
    Tile (Fin ℓ × H) (Option (Fin k)) :=
  ⟨x,horH p i x,nextH τ x,nextH τ (horH p i x),some i,none⟩

lemma ArcUnique.same_edge (hu : ArcUnique τ p ℓ) (c d : Option (Fin k)) (x y : Fin ℓ × H) :
    s(x,shiftH τ p c x) = s(y,shiftH τ p d y) ↔ c = d ∧ x = y := by
  exact ⟨hu _ _ _ _,fun ⟨h,e⟩ => by rw [h,e]⟩

lemma Legal.classify (leg : Legal τ p M) (hu : ArcUnique τ p ℓ) {i : Fin k} {x : Fin ℓ × H}
    (hm : M i x) (c : Option (Fin k)) (u : Fin ℓ × H) :
    (markTile τ p i x).touch u (shiftH τ p c u) ↔
      (c = some i ∧ (u = x ∨ u = nextH τ x)) ∨
      (c = none ∧ (u = x ∨ u = horH p i x)) := by
  rw [Tile.touch_iff]
  simp only [markTile]
  have ha := hu.same_edge c (some i) u x
  have hb := hu.same_edge c (some i) u (nextH τ x)
  have hc := hu.same_edge c none u x
  have hd := hu.same_edge c none u (horH p i x)
  simp only [shiftH] at ha hb hc hd ⊢
  rw [leg.1 _ _ hm,ha,hb,hc]
  rw [← leg.1 _ _ hm,hd]
  tauto

lemma Legal.same_mark (leg : Legal τ p M) (hu : ArcUnique τ p ℓ)
    {i j : Fin k} {x y : Fin ℓ × H} (hi : M i x) (hj : M j y)
    (c : Option (Fin k)) (u : Fin ℓ × H)
    (a : (markTile τ p i x).touch u (shiftH τ p c u))
    (b : (markTile τ p j y).touch u (shiftH τ p c u)) : i = j ∧ x = y := by
  rw [leg.classify hu hi] at a
  rw [leg.classify hu hj] at b
  cases c with
  | none =>
    simp only [reduceCtorEq,false_and,true_and,false_or] at a b
    exact leg.2.2.2 i j x y u hi hj (a.imp Eq.symm Eq.symm) (b.imp Eq.symm Eq.symm)
  | some t =>
    simp only [Option.some.injEq,reduceCtorEq,false_and,or_false] at a b
    obtain ⟨rfl,a⟩ := a
    obtain ⟨rfl,b⟩ := b
    refine ⟨rfl,?_⟩
    rcases a with a|a <;> rcases b with b|b
    · exact a.symm.trans b
    · exact (leg.2.2.1 _ _ hj ((a.symm.trans b) ▸ hi)).elim
    · exact (leg.2.2.1 _ _ hi ((b.symm.trans a) ▸ hj)).elim
    · exact nextH_inj τ (a.symm.trans b)

lemma Legal.unique (leg : Legal τ p M) (hu : ArcUnique τ p ℓ)
    {i j : Fin k} {x y : Fin ℓ × H} (hi : M i x) (hj : M j y)
    (u v : Fin ℓ × H) (a : (markTile τ p i x).touch u v)
    (b : (markTile τ p j y).touch u v) : i = j ∧ x = y := by
  have arc : ∃ c w, s(u,v) = s(w,shiftH τ p c w) := by
    rw [Tile.touch_iff] at a
    simp only [markTile] at a
    rcases a with a|a|a|a
    · exact ⟨some i,x,a⟩
    · exact ⟨some i,nextH τ x,by rw [leg.1 _ _ hi] at a; exact a⟩
    · exact ⟨none,x,a⟩
    · exact ⟨none,horH p i x,a⟩
  obtain ⟨c,w,e⟩ := arc
  apply leg.same_mark hu hi hj c w
  · rwa [Tile.touch_iff,e,← Tile.touch_iff] at a
  · rwa [Tile.touch_iff,e,← Tile.touch_iff] at b

end HamOdd

end

section


namespace HamOdd
open HamDecomp SimpleGraph

variable {H : Type} [AddCommGroup H] [Fintype H]
  {ℓ k : ℕ} [NeZero ℓ]

theorem switch (τ : H) (p : Fin k → Equiv.Perm H) (G : SimpleGraph (Fin ℓ × H))
    (M : Fin k → (Fin ℓ × H) → Prop)
    (hl : 3 ≤ ℓ) (hc : 3 ≤ Fintype.card H) (hp : ∀ i, (p i).IsCycleOn Set.univ)
    (hd : ∀ i j, i≠j → ∀ x, p j x ≠ p i x ∧ p j x ≠ (p i)⁻¹ x)
    (hg : ∀ x y, G.Adj x y ↔ (y = nextH τ x ∨ x = nextH τ y) ∨
      (x.1 = y.1 ∧ ∃ i, p i x.2 = y.2 ∨ p i y.2 = x.2))
    (legal : Legal τ p M) (hh : ∀ i, HorizConn τ p M i) (hv : VertConn τ p M) :
    PermDecomp G (k+1) := by
  classical
  obtain ⟨hu,F,ha⟩ := arc_setup τ p G hl hc hp hd hg
  let I := {u : Fin k × (Fin ℓ × H) // M u.1 u.2}
  let r : I → Tile (Fin ℓ × H) (Option (Fin k)) := fun u => markTile τ p u.val.1 u.val.2
  have ready : ∀ t, (r t).painted F (r t).h (r t).v := by
    rintro ⟨⟨i,x⟩,hx⟩
    refine ⟨ha (some i) x,?_,ha none x,ha none (horH p i x)⟩
    change (F.factor (some i)).Adj (nextH τ x) (nextH τ (horH p i x))
    rw [legal.1 _ _ hx]
    exact ha (some i) _
  have dis : ∀ i j x y, (r i).touch x y → (r j).touch x y → i = j := by
    rintro ⟨⟨i,z⟩,hz⟩ ⟨⟨j,w⟩,hw⟩ x y a b
    obtain ⟨e,u⟩ := legal.unique hu (i:=i) (j:=j) (x:=z) (y:=w) hz hw x y a b
    exact Subtype.ext (Prod.ext e u)
  obtain ⟨E,done,keep⟩ := flip_all F r ready dis
  have changed (i) (x) (m : M i x) :
      (markTile τ p i x).painted E none (some i) := done ⟨(i,x),m⟩
  have unchanged (c : Option (Fin k)) (x : Fin ℓ × H)
      (h : ∀ i y, M i y → ¬ ((c = some i ∧ (x = y ∨ x = nextH τ y)) ∨
        (c = none ∧ (x = y ∨ x = horH p i y)))) : (E.factor c).Adj x (shiftH τ p c x) := by
    refine ⟨(ha c x).1,(keep x (shiftH τ p c x) ?_).trans (ha c x).2⟩
    rintro ⟨⟨i,y⟩,m⟩ ht
    exact h i y m ((legal.classify hu (i:=i) (x:=y) m c x).mp ht)
  apply E.perm (finSuccEquiv k)
  intro c
  apply int_connected
  intro f hf
  cases c with
  | none =>
    apply hv f
    · intro x h
      apply hf
      apply unchanged none x
      intro i y m eq
      rcases eq with ⟨e,_⟩|⟨_,e|e⟩
      · cases e
      · exact (h i y m).1 e.symm
      · exact (h i y m).2 e.symm
    · exact fun i x m => hf _ _ (changed i x m).1
    · intro i x m
      rw [← legal.1 _ _ m]
      exact hf _ _ (changed i x m).2.1
  | some i =>
    apply hh i f
    · intro x n h
      apply hf
      apply unchanged (some i) x
      intro j y m eq
      rcases eq with ⟨e,u⟩|⟨e,_⟩
      · obtain rfl := Option.some.inj e
        rcases u with rfl|u
        · exact n m
        · exact h y u.symm m
      · cases e
    · exact fun x m => hf _ _ (changed i x m).2.2.1
    · exact fun x m => hf _ _ (changed i x m).2.2.2

end HamOdd

end

section

namespace HamOdd
open Equiv Finset
noncomputable section
open Classical
variable {H Q : Type} [AddCommGroup H] {ℓ k : ℕ} [NeZero ℓ] {p : Fin k → Perm H}

def jump (τ : H) (f : Fin ℓ × H → ℤ) (j : Fin ℓ) (a : H) : ℤ :=
  f (nextH τ (j,a)) - f (j,a)

namespace Layout
variable {D : Layout ℓ p} {τ : H} {f : Fin ℓ × H → ℤ}

structure VRule (D : Layout ℓ p) (τ : H) (f : Fin ℓ × H → ℤ) : Prop where
  free : ∀ j a, (∀ e, D.used e j → ¬ D.incident e a) → jump τ f j a = 0
  lo : ∀ e j, D.used e j → f (j,D.src e) = f (j,D.dst e)
  hi : ∀ e j, D.used e j → f (j+1,D.src e) = f (j+1,D.dst e)

def change (D : Layout ℓ p) (τ : H) (f : Fin ℓ × H → ℤ) (e : D.Bond) (j : Fin ℓ) :=
  if D.used e j then jump τ f j (D.src e) else 0

def total (D : Layout ℓ p) (τ : H) (f : Fin ℓ × H → ℤ) (e : D.Bond) :=
  ∑ j, D.change τ f e j

variable [Fintype Q] {π : H → Q}
namespace Valid
variable (d : D.Valid τ π) (h : D.VRule τ f)
include d h

lemma joint {e : D.Bond} {j : Fin ℓ} (s : D.used e j) :
    jump τ f j (D.src e) = jump τ f j (D.dst e) := by
  have y : nextH τ (j,D.dst e) = (j+1,D.dst e) := d.lifted_other (D.used_mark s)
  have x : nextH τ (j,D.src e) = (j+1,D.src e) := d.lifted (D.used_mark s)
  rw [jump,jump,x,y,h.lo e j s,h.hi e j s]

variable [Fintype H] (hp : ∀ i, (p i).IsCycleOn Set.univ) (hl : 3 ≤ ℓ)
include hp hl

lemma at_point (j : Fin ℓ) (a : H) :
    jump τ f j a =
      ∑ e : D.Bond, ((if a = D.src e then D.change τ f e j else 0) +
        (if a = D.dst e then D.change τ f e j else 0)) := by
  by_cases hx : ∃ e : D.Bond, D.used e j ∧ D.incident e a
  · obtain ⟨e,s,inc⟩ := hx
    rw [sum_eq_single e]
    · have ne := d.noSelf hp e
      rcases inc with rfl|rfl
      · simp [ne,change,s]
      · simp [ne.symm,change,s,d.joint h s]
    · intro i _ ne
      by_cases hi : D.used i j
      · have n : ¬ D.incident i a := fun it => ne (d.unique hp hl hi s it inc)
        unfold incident at n
        rw [not_or] at n
        simp [n.1,n.2]
      simp [change,hi]
    · simp
  push Not at hx
  rw [h.free j a hx]
  symm
  apply sum_eq_zero
  intro e _
  by_cases hu : D.used e j
  · have t := not_or.mp (hx e hu)
    simp [t.1,t.2]
  simp [change,hu]

lemma sum_row (g : Q → ℚ) (j : Fin ℓ) :
    ∑ a, g (π a) * (jump τ f j a : ℚ) =
      ∑ e, (g (π (D.src e))+g (π (D.dst e))) * (D.change τ f e j : ℚ) := by
  simp_rw [d.at_point h hp hl,Int.cast_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  simp [mul_add,sum_add_distrib,mul_ite,add_mul]

lemma balanced (ht : ∀ a, π (a+τ) = π a) : ∀ e, D.total τ f e = 0 := by
  have hcard : Fintype.card D.Bond + 1 = Fintype.card Q := by
    simp only [Bond,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    have := d.count
    omega
  apply tree_zero (π D.R) (fun e : D.Bond => π (D.src e)) (fun e => π (D.dst e)) hcard
  · intro r hr
    apply d.conn
    · intro e he
      obtain ⟨m,rfl⟩ := List.mem_iff_get.mp he
      exact hr (.inr m)
    · intro i
      exact ⟨hr (.inl (i,false)), hr (.inl (i,true))⟩
  intro g
  simp only [total,Int.cast_sum,mul_sum]
  rw [sum_comm]
  simp_rw [← d.sum_row h hp hl]
  let F (x : Fin ℓ × H) := g (π x.2) * (f x : ℚ)
  have hz : (∑ x, (F (nextH τ x) - F x)) = 0 := by
    rw [sum_sub_distrib,sub_eq_zero]
    let E := Equiv.ofBijective (nextH (ℓ:=ℓ) τ)
      ((Finite.injective_iff_bijective).mp (nextH_inj τ))
    exact Equiv.sum_comp E F
  rw [Fintype.sum_prod_type] at hz
  refine Eq.trans ?_ hz
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro a _
  have key : π (nextH τ (j,a)).2 = π a := by
    simp only [nextH]
    split
    · apply ht
    · rfl
  simp only [F,key,jump,Int.cast_sub,mul_sub]

end Valid
end Layout
end
end HamOdd

end

section

namespace HamOdd
open Equiv Finset
noncomputable section
open Classical
variable {H Q : Type} [AddCommGroup H] {ℓ k : ℕ} [NeZero ℓ] {p : Fin k → Perm H}

lemma active_prev {b j : Fin ℓ} (hp : 0 < (j-b).val) :
    Active b (j-1) := by
  have eq : (j-1-b).val = (j-b).val - 1 := by
    rw [sub_right_comm,Fin.val_sub,Fin.val_one',Nat.mod_eq_of_lt (show 1 < ℓ by omega)]
    rw [show ℓ - 1 + (j-b).val = (j-b).val-1+ℓ by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  unfold Active
  omega

namespace Layout

variable {D : Layout ℓ p} {τ : H} {f : Fin ℓ × H → ℤ}

omit [AddCommGroup H] in
lemma side {i : Fin k} {j : Fin ℓ} (a : Active (D.base i) j) :
    D.Left i j ∨ D.Right i j :=
  (Classical.em _).imp (fun h => ⟨a,h⟩) (fun h => ⟨a,h⟩)

lemma VRule.flat (h : D.VRule τ f) (i : Fin k) (j : Fin ℓ) (a : Active (D.base i) j)
    (b : 0 < (j-D.base i).val) :
    f (j,D.x i) = f (j,D.y i) ∧ f (j,D.y i) = f (j,D.z i) := by
  have act := active_prev b
  have par := active_parity act
  rw [sub_add_cancel] at par
  rcases side (D:=D) a with L|R
  · have R : D.Right i (j-1) := ⟨act,by have := L.2; tauto⟩
    refine ⟨h.lo (.inl (i,false)) j L,?_⟩
    have t := h.hi (.inl (i,true)) (j-1) R
    rw [sub_add_cancel] at t
    exact t
  · have L : D.Left i (j-1) := ⟨act,by have := R.2; tauto⟩
    refine ⟨?_,h.lo (.inl (i,true)) j R⟩
    have t := h.hi (.inl (i,false)) (j-1) L
    rw [sub_add_cancel] at t
    exact t

namespace Valid
variable [Fintype Q] {π : H → Q} (d : D.Valid τ π) (h : D.VRule τ f)
    [Fintype H] (hp : ∀ i, (p i).IsCycleOn Set.univ) (hl : 3 ≤ ℓ)
    (ht : ∀ a, π (a+τ) = π a)
include d h hp hl ht

lemma single_zero (m : Fin D.U.length) :
    jump τ f (D.color (D.U.get m)) (D.U.get m) = 0 := by
  have hz := d.balanced h hp hl ht (.inr m)
  unfold total at hz
  rw [sum_eq_single (D.color (D.U.get m))] at hz
  · simpa [change,used,src] using hz
  · intro b _ ne
    rw [change,ite_eq_right (show ¬ D.used (.inr m) b from ne)]
  · simp

lemma untouched (i : Fin k) {j : Fin ℓ} {a : H}
    (ha : D.block i a) (hs : ¬ D.through i a j) : jump τ f j a = 0 := by
  by_cases ex : ∃ e : D.Bond, D.used e j ∧ D.incident e a
  · obtain ⟨e,u,v⟩ := ex
    rcases e with ⟨t,b⟩|m
    · have hh := D.touch u v
      by_cases he : i=t
      · subst t; exact (hs hh).elim
      exact (d.disjoint_block he ha (D.touch_mem hh)).elim
    · have eq := d.joint h u
      change j = D.color (D.U.get m) at u
      subst j
      rcases v with rfl|rfl
      · exact d.single_zero h hp hl ht m
      · exact eq.symm.trans (d.single_zero h hp hl ht m)
  apply h.free
  push Not at ex
  exact ex

lemma middle_zero (i : Fin k) (j : Fin ℓ)
    (b : 0 < (j-D.base i).val) (r : (j-D.base i).val+2 < ℓ) :
    jump τ f j (D.x i) = 0 ∧ jump τ f j (D.y i) = 0 ∧ jump τ f j (D.z i) = 0 := by
  have a : Active (D.base i) j := by unfold Active; omega
  obtain ⟨u,v⟩ := h.flat i j a b
  have idx := active_next a
  obtain ⟨u',v'⟩ := h.flat i (j+1) (by unfold Active; omega) (by omega)
  have hel : ∀ a : H, nextH τ (j,a) = (j+1,a) := by
    intro x
    by_cases hz : τ=0
    · simp [nextH,hz]
    rw [(d.leave hz).1 i] at a
    simp only [Active,sub_zero] at a
    simp [nextH,a.ne]
  have x : jump τ f j (D.x i) = jump τ f j (D.y i) := by
    rw [jump,jump,hel,hel,u,u']
  have y : jump τ f j (D.y i) = jump τ f j (D.z i) := by
    rw [jump,jump,hel,hel,v,v']
  have hd := d.sep.distinct i
  rcases side (D:=D) a with l|s
  · have hz := d.untouched h hp hl ht i (j:=j) (a:=D.z i) (.inr (.inr rfl)) (by
      rintro (⟨_,e|e⟩|⟨r,_⟩)
      · exact hd.2.1 e.symm
      · exact hd.2.2 e.symm
      · exact r.2 l.2)
    rw [x,y,hz]; simp
  · have hz := d.untouched h hp hl ht i (j:=j) (a:=D.x i) (.inl rfl) (by
      rintro (⟨l,_⟩|⟨_,e|e⟩)
      · exact s.2 l.2
      · exact hd.1 e
      · exact hd.2.1 e)
    rw [← y,←x,hz]; simp

end Valid
end Layout
end
end HamOdd

end

section

namespace HamOdd
open Finset Equiv
noncomputable section
open Classical
variable {H Q : Type} [AddCommGroup H] {ℓ k : ℕ} [NeZero ℓ] {p : Fin k → Perm H}

namespace Layout
variable {D : Layout ℓ p} {τ : H} {f : Fin ℓ × H → ℤ}

omit [AddCommGroup H] in
lemma endpoint {i : Fin k} {b : Bool} {j r : Fin ℓ}
    (ho : Odd ℓ) (hu : D.used (.inl (i,b)) j) (hv : D.used (.inl (i,b)) r)
    (hj : ¬ (0 < (j-D.base i).val ∧ (j-D.base i).val+2 < ℓ))
    (hr : ¬ (0 < (r-D.base i).val ∧ (r-D.base i).val+2 < ℓ)) : j=r := by
  have aux {s : Fin ℓ} (h : D.used (.inl (i,b)) s) :
      Active (D.base i) s ∧ (EvenAt (D.base i) s ↔ (D.first i = true ↔ b=false)) := by
    cases b
    · change D.Left i s at h
      simpa [Left] using h
    · change D.Right i s at h
      exact ⟨h.1,by have := h.2; simp only [Bool.true_eq_false]; tauto⟩
  obtain ⟨a,u⟩ := aux hu
  obtain ⟨d,v⟩ := aux hv
  have eq := u.trans v.symm
  rw [EvenAt,EvenAt,Nat.even_iff,Nat.even_iff] at eq
  rw [Nat.odd_iff] at ho
  unfold Active at a d
  have ht : j-D.base i = r-D.base i := Fin.ext (by omega)
  exact sub_left_injective ht

namespace Valid
variable [Fintype Q] {π : H → Q} (d : D.Valid τ π) (h : D.VRule τ f)
    [Fintype H] (hp : ∀ i, (p i).IsCycleOn Set.univ) (hl : 3 ≤ ℓ)
    (ht : ∀ a, π (a+τ) = π a) (ho : Odd ℓ)
include d h hp hl ht ho

lemma vanish (e : D.Bond) (j : Fin ℓ) (hu : D.used e j) :
    jump τ f j (D.src e) = 0 := by
  rcases e with ⟨i,b⟩|m
  · have mid (j : Fin ℓ) (h₁ : 0 < (j-D.base i).val) (h₂ : (j-D.base i).val+2 < ℓ) :
        jump τ f j (D.src (.inl (i,b))) = 0 := by
      have q := d.middle_zero h hp hl ht i j h₁ h₂
      cases b
      · exact q.1
      · exact q.2.1
    by_cases h₀ : 0 < (j-D.base i).val ∧ (j-D.base i).val+2 < ℓ
    · exact mid _ h₀.1 h₀.2
    have eq := d.balanced h hp hl ht (.inl (i,b))
    unfold total at eq
    rw [sum_eq_single j] at eq
    · rwa [change,ite_eq_left hu] at eq
    · intro r _ nr
      rw [change]
      split
      next hr =>
        by_contra ne
        have hz : ¬(0 < (r-D.base i).val ∧ (r-D.base i).val+2 < ℓ) :=
          fun h => ne (mid _ h.1 h.2)
        exact nr (endpoint ho hr hu hz h₀)
      rfl
    · simp
  · change j=D.color (D.U.get m) at hu
    subst j
    exact d.single_zero h hp hl ht m

lemma jump_zero (j : Fin ℓ) (a : H) : jump τ f j a = 0 := by
  rw [d.at_point h hp hl]
  apply sum_eq_zero
  intro e _
  have hz : D.change τ f e j = 0 := by
    rw [change]
    split
    next h' => exact d.vanish h hp hl ht ho e j h'
    rfl
  simp [hz]

omit ht h ho hp hl [Fintype H] in
lemma vrule
    (hv : ∀ x, (∀ i y, D.mark i y → y ≠ x ∧ horH p i y ≠ x) → f x = f (nextH τ x))
    (hf : ∀ i x, D.mark i x → f x = f (horH p i x))
    (hg : ∀ i x, D.mark i x → f (nextH τ x) = f (horH p i (nextH τ x))) :
    D.VRule τ f := by
  constructor
  · intro j a he
    rw [jump,sub_eq_zero,eq_comm]
    apply hv
    rintro i ⟨r,b⟩ h
    obtain ⟨e,rfl,e',u⟩ := D.mark_used h
    change D.src e = b at e'
    subst b
    constructor
    · intro h'
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
      exact he e u (.inl rfl)
    · intro h'
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h'
      exact he e u (.inr rfl)
  · intro e j hu
    exact hf _ _ (D.used_mark hu)
  · intro e j hu
    have e' := hg _ _ (D.used_mark hu)
    rw [d.lifted (D.used_mark hu)] at e'
    exact e'

end Valid
end Layout
end
end HamOdd

end

section

namespace HamOdd
open Equiv
variable {H Q : Type} [AddCommGroup H] [AddCommGroup Q] {ℓ k : ℕ} [NeZero ℓ]
  {p : Fin k → Perm H} {τ : H} {π : H →+ Q} {f : Fin ℓ × H → ℤ}

lemma shift_layers (hz : ∀ j a, jump τ f j a = 0) (a : H) (j : Fin ℓ) :
    f (j,a) = f (0,a) := by
  obtain ⟨n,h⟩ := j
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq := sub_eq_zero.mp (hz ⟨n,by omega⟩ a)
    have e : (⟨n,by omega⟩ : Fin ℓ) + 1 = ⟨n+1,h⟩ := by
      ext
      rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod,Nat.mod_eq_of_lt h]
    simp only [nextH,e,ite_eq_right (Nat.ne_of_lt h)] at eq
    exact eq.trans (ih (by omega))

lemma same_orbit (hz : ∀ j a, jump τ f j a = 0) (hk : π.ker = AddSubgroup.zmultiples τ)
    (x y : H) (h : π x = π y) : f (0,x) = f (0,y) := by
  have step (x : H) : f (0,x+τ) = f (0,x) := by
    have hℓ := NeZero.pos ℓ
    let j : Fin ℓ := ⟨ℓ-1,by omega⟩
    have eq := sub_eq_zero.mp (hz j x)
    simp only [nextH,ite_eq_left (show j.val + 1 = ℓ by unfold j; dsimp; omega)] at eq
    rw [shift_layers hz (x+τ),shift_layers hz x j] at eq
    exact eq
  have all (i : ℤ) : f (0,x + i • τ) = f (0,x) := by
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [add_smul,one_zsmul,← add_assoc,step]; exact ih
    | pred i ih =>
      rw [sub_smul,one_zsmul,← add_sub_assoc]
      rw [←step (x + -(i : ℤ) • τ - τ),sub_add_cancel]
      exact ih
  have hm : y-x ∈ π.ker := by rw [AddMonoidHom.mem_ker,map_sub,h,sub_self]
  rw [hk,AddSubgroup.mem_zmultiples_iff] at hm
  obtain ⟨i,e⟩ := hm
  have eq := all i
  rw [e,add_sub_cancel] at eq
  exact eq.symm

namespace Layout.Valid
variable [Fintype Q] [Fintype H] {D : Layout ℓ p}

lemma vertical (d : D.Valid τ π) (hp : ∀ i, (p i).IsCycleOn Set.univ) (hl : 3 ≤ ℓ)
    (ho : Odd ℓ) (hs : Function.Surjective π) (hk : π.ker = AddSubgroup.zmultiples τ) :
    VertConn τ p D.mark := by
  intro f hv hf hg
  have ht : π τ = 0 := (AddMonoidHom.mem_ker).mp
    (show τ ∈ π.ker from hk.symm ▸ AddSubgroup.mem_zmultiples τ)
  have hr := d.vrule hv hf hg
  have hz := d.jump_zero hr hp hl (by intro a; rw [map_add,ht,add_zero]) ho
  choose s he using hs
  let g : Q → ℤ := fun y => f (0,s y)
  have eq (a : H) (j : Fin ℓ) : f (j,a) = g (π a) :=
    (shift_layers hz a j).trans (same_orbit hz hk _ _ (he _).symm)
  have edge (e : D.Bond) (j : Fin ℓ) (h : D.used e j) : g (π (D.src e)) = g (π (D.dst e)) := by
    rw [←eq _ j,←eq _ j]
    exact hr.lo e j h
  have ext (a) (ha : a ∈ D.U) : g (π a) = g (π (D.P a)) := by
    obtain ⟨m,rfl⟩ := List.mem_iff_get.mp ha
    exact edge (.inr m) _ rfl
  have core (i : Fin k) :
      g (π (D.x i)) = g (π (D.y i)) ∧ g (π (D.y i)) = g (π (D.z i)) := by
    let j := D.base i
    have act : Active (D.base i) j := by simp [j,Active]; omega
    have act' : Active (D.base i) (j+1) := by
      unfold Active
      rw [active_next act]
      simp [j]; omega
    have flip := active_parity act
    by_cases h : EvenAt (D.base i) j ↔ D.first i = true
    · exact ⟨edge (.inl (i,false)) j (show D.Left i j from ⟨act,h⟩),
        edge (.inl (i,true)) (j+1) (show D.Right i (j+1) from ⟨act',by tauto⟩)⟩
    · exact ⟨edge (.inl (i,false)) (j+1) (show D.Left i (j+1) from ⟨act',by tauto⟩),
        edge (.inl (i,true)) j (show D.Right i j from ⟨act,h⟩)⟩
  rintro ⟨j,a⟩ ⟨r,b⟩
  rw [eq,eq]
  exact d.conn _ ext core _ _

end Layout.Valid
end HamOdd

end
