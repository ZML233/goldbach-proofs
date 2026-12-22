import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.FinRange

/- A private block cycle meets a common clock at exactly the specified bits.
   The prime clock scans all residues on any short return. 郎海成. -/
namespace Orbit173

def block (k l t : ℕ) : Bool := decide (t % k < l)
def pulse (p t : ℕ) : Bool := decide (t % p = 0)
def tape (p k l t : ℕ) : Option Bool :=
  if t < k+k*k*p ∧ block k l t = pulse p t then some (block k l t) else none

def step {α : Type} (D : α → α) (q : α) (t : ℕ) : α :=
  Nat.rec (motive := fun _ => α) q (fun _ v => D v) t
def Good {α : Type} (p k l : ℕ) (D : α → α) (W : α → Bool) (q : α) :=
  ∀ t a, tape p k l t = some a → W (step D q t) = a
def Cap {α : Type} (D : α → α) (q : α) (r : ℕ) :=
  ∃ e : Fin r → α, ∀ t : ℕ, ∃ j, step D q t = e j

variable {p k l s : ℕ} {D : Fin s → Fin s} {W : Fin s → Bool} {q r : Fin s}

theorem advance {a b : ℕ} (h : step D q a = step D r b) (u : ℕ) :
    step D q (a+u) = step D r (b+u) := by
  induction u with
  | zero => exact h
  | succ u ih => exact congrArg D ih

theorem period {a d : ℕ} (h : step D q a = step D q (a+d))
    {t : ℕ} (ht : a ≤ t) (j : ℕ) : step D q t = step D q (t+d*j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e := advance h (t+d*j-a)
    rw [show a+(t+d*j-a) = t+d*j by omega,show a+d+(t+d*j-a) = t+d*(j+1) by
      rw [Nat.mul_succ]; omega] at e
    exact ih.trans e

theorem sample (hp : Nat.Prime p) (hk : k+1=p) (h4 : 4 ≤ k) {d : ℕ}
    (hd : 0<d) (hd' : d≤k) (t : ℕ) (b : Bool) :
    ∃ j : Fin p, pulse p (t+k*d*j.val) = b := by
  have cop : p.Coprime (k*d) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    rcases hp.dvd_mul.mp h with h|h
    · have := Nat.le_of_dvd (by omega : 0<k) h
      omega
    · have := Nat.le_of_dvd hd h
      omega
  let f : Fin p → Fin p := fun j => ⟨(t+k*d*j.val) % p,Nat.mod_lt _ hp.pos⟩
  have hi : Function.Injective f := by
    intro x y h
    have e : t+k*d*x.val ≡ t+k*d*y.val [MOD p] := congrArg Fin.val h
    have u : x.val % p = y.val % p :=
      Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_left_cancel' t e)
    rw [Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] at u
    exact Fin.ext u
  let a : Fin p := ⟨if b then 0 else 1,by split <;> omega⟩
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective hi a
  have e : (t+k*d*j.val) % p = (if b then 0 else 1) := congrArg Fin.val hj
  exact ⟨j,by cases b <;> simp [pulse,e]⟩

theorem read_block (hp : Nat.Prime p) (hk : k+1=p) (h4 : 4 ≤ k)
    (h : Good p k l D W q) {a d : ℕ} (hd : 0<d) (hd' : d≤k)
    (e : step D q a = step D q (a+d)) {t : ℕ} (ht : a≤t) (bound : t<3*k) :
    W (step D q t) = block k l t := by
  obtain ⟨j,hj⟩ := sample hp hk h4 hd hd' t (block k l t)
  have hb : block k l (t+k*d*j.val) = block k l t := by
    rw [block,block,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have time : t+k*d*j.val < k+k*k*p := by
    have v := Nat.mul_le_mul_right k h4
    have w := Nat.mul_le_mul (Nat.mul_le_mul_left k hd') (show j.val ≤ k by omega)
    have u : k*k*p = k*k*k+k*k := by rw [← hk,Nat.mul_succ]
    omega
  rw [period e ht (k*j.val),← Nat.mul_assoc,Nat.mul_comm d k]
  apply h
  unfold tape
  rw [ite_eq_left ⟨time,hb.trans hj.symm⟩,hb]

end Orbit173

namespace Orbit173
variable {p k l s m : ℕ} {D : Fin s → Fin s} {W : Fin s → Bool} {q r : Fin s}

def Short (D : Fin s → Fin s) (q : Fin s) (k : ℕ) : Prop := step D q 0 = step D q k

theorem rise {u : ℕ} (hk : 4≤k)
    (hf : block k l u = false) (ht : block k l (u+1) = true) : (u+1) % k = 0 := by
  simp only [block,decide_eq_true_eq,decide_eq_false_iff_not] at hf ht
  rw [Nat.add_mod,Nat.mod_eq_of_lt (by omega : 1<k)] at ht ⊢
  have hl := Nat.mod_lt u (by omega : 0<k)
  by_cases h : u % k+1 < k
  · rw [Nat.mod_eq_of_lt h] at ht
    omega
  rw [show u % k+1 = k by omega,Nat.mod_self]

theorem collision (hp : Nat.Prime p) (hk : k+1=p) (h4 : 4 ≤ k)
    (lo : 0<l) (hi : l<k) (h : Good p k l D W q)
    {a b : ℕ} (hab : a<b) (hb : b≤k)
    (e : step D q a = step D q b) : a=0 ∧ b=k := by
  let d := b-a
  have eq : a+d=b := by dsimp [d];omega
  have h0 : 0<d := by omega
  have hd : d≤k := by omega
  rw [← eq] at e
  have rep (t : ℕ) (ha : a≤t) (ht : t≤k) : block k l (t+d) = block k l t := by
    rw [← read_block hp hk h4 h h0 hd e (by omega : a≤t+d) (by omega),
        ← read_block hp hk h4 h h0 hd e ha (by omega)]
    exact congrArg W (by simpa using (period e ha 1).symm)
  have hf : block k l (k-1+d) = false := by
    rw [rep _ (by omega) (by omega)]
    simp only [block,decide_eq_false_iff_not,Nat.mod_eq_of_lt (by omega : k-1<k)]
    omega
  have ht : block k l (k-1+d+1) = true := by
    rw [show k-1+d+1=k+d by omega,rep _ (by omega) le_rfl]
    simp [block,lo]
  have hz := rise h4 hf ht
  rw [show k-1+d+1=d+k by omega,Nat.add_mod_right] at hz
  by_cases hh : d<k
  · rw [Nat.mod_eq_of_lt hh] at hz
    omega
  omega

theorem private_inj (hp : Nat.Prime p) (hk : k+1=p) (h4 : 4 ≤ k)
    (lo : 0<l) (hi : l<k) (h : Good p k l D W q) :
    Function.Injective (fun i : Fin k => step D q i.val) := by
  intro i j e
  rcases lt_trichotomy i.val j.val with f|f|f
  · have := collision hp hk h4 lo hi h f j.isLt.le e
    omega
  · exact Fin.ext f
  · have := collision hp hk h4 lo hi h f i.isLt.le e.symm
    omega

theorem long_inj (hp : Nat.Prime p) (hk : k+1=p) (h4 : 4 ≤ k)
    (lo : 0<l) (hi : l<k) (h : Good p k l D W q) (hs : ¬Short D q k) :
    Function.Injective (fun i : Fin (k+1) => step D q i.val) := by
  intro i j e
  change step D q i.val = step D q j.val at e
  rcases lt_trichotomy i.val j.val with f|f|f
  · obtain ⟨a,b⟩ := collision hp hk h4 lo hi h f (Nat.le_of_lt_succ j.isLt) e
    rw [a,b] at e
    exact (hs e).elim
  · exact Fin.ext f
  · obtain ⟨a,b⟩ := collision hp hk h4 lo hi h f (Nat.le_of_lt_succ i.isLt) e.symm
    rw [a,b] at e
    exact (hs e.symm).elim

theorem capped_short (hp : Nat.Prime p) (hk : k+1=p) (h4 : 4 ≤ k)
    (lo : 0<l) (hi : l<k) (h : Good p k l D W q)
    (hc : Cap D q k) : Short D q k := by
  by_contra hs
  obtain ⟨g,hg⟩ := hc
  choose f hf using hg
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (k+1) => f i.val) (by simp)
  apply ne
  apply long_inj hp hk h4 lo hi h hs
  exact (hf i.val).trans ((congrArg g eq).trans (hf j.val).symm)

theorem separate (hp : Nat.Prime p) (hk : k+1=p) (h4 : 4 ≤ k)
    (lo : 0<l) (hi : l<k) (hi' : m<k)
    (h : Good p k l D W q) (g : Good p k m D W r) (hs : Short D q k)
    {a b : ℕ} (ha : a<k) (hb : b≤k) (e : step D q a = step D r b) : l=m := by
  have pos : 0<k := by omega
  have hs' : step D q 0 = step D q (0+k) := by simpa [Short] using hs
  have hr : step D r b = step D r (b+k) := by
    rw [← e,← advance e k]
    simpa [Nat.add_comm] using advance hs' a
  have pair (u : ℕ) (hu : u<2*k) : block k l (a+u) = block k m (b+u) := by
    rw [← read_block hp hk h4 h pos le_rfl hs' (Nat.zero_le (a+u)) (by omega),
      ← read_block hp hk h4 g pos le_rfl hr (by omega : b≤b+u) (by omega),advance e]
  have left : block k m (b+(k-1-a)) = false := by
    rw [← pair _ (by omega),show a+(k-1-a)=k-1 by omega]
    simp only [block,decide_eq_false_iff_not,Nat.mod_eq_of_lt (by omega : k-1<k)]
    omega
  have right : block k m (b+(k-1-a)+1) = true := by
    rw [show b+(k-1-a)+1=b+(k-a) by omega,← pair _ (by omega),
      show a+(k-a)=k by omega]
    simp [block,lo]
  have hz := rise h4 left right
  rw [show b+(k-1-a)+1=b+(k-a) by omega] at hz
  have iff' (t : ℕ) (ht : t<k) : t<l ↔ t<m := by
    have ht' := pair (k-a+t) (by omega)
    rw [show a+(k-a+t)=k+t by omega,show b+(k-a+t)=b+(k-a)+t by omega] at ht'
    have rr : (b+(k-a)+t) % k = t := by
      rw [Nat.add_mod,hz,Nat.zero_add,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt ht]
    have hh := congrArg (fun u : Bool => u = true) ht'
    simpa only [block,rr,Nat.add_mod_left,Nat.mod_eq_of_lt ht,decide_eq_true_eq] using
      (Iff.of_eq hh)
  have := iff' l hi
  have := iff' m hi'
  omega

end Orbit173

namespace Orbit173
open Finset
variable {p k m s b : ℕ}

def Team (p k m s b : ℕ) : Prop :=
  ∃ (D : Fin s → Fin s) (W : Fin s → Bool) (q : Fin m → Fin s) (B : Fin m → Bool),
    ((List.finRange m).filter B).length ≤ b ∧
    ∀ i, Good p k (i.val+1) D W (q i) ∧ Cap D (q i) (if B i then k+1 else k)

theorem budget (B : Fin m → Bool) :
    ((List.finRange m).filter B).length + (univ.filter (fun i => B i ≠ true)).card = m := by
  have e : ((List.finRange m).filter B).toFinset = univ.filter (fun i => B i = true) := by
    ext
    simp
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter B),e,
      card_filter_add_card_filter_not]
  simp

theorem row_inj (hp : Nat.Prime p) (hk : k+1=p) (h4 : 4≤k) (hm : m+1=k)
    {D : Fin s → Fin s} {W : Fin s → Bool} {q : Fin m → Fin s}
    (h : ∀ i, Good p k (i.val+1) D W (q i)) (A : Finset (Fin m))
    (ha : ∀ i ∈ A, Short D (q i) k) :
    Function.Injective (fun x : ↥A × Fin k => step D (q x.1.val) x.2.val) := by
  rintro ⟨⟨i,hi⟩,a⟩ ⟨⟨j,hj⟩,b⟩ e
  change step D (q i) a.val = step D (q j) b.val at e
  have h' : i.val+1 = j.val+1 := separate hp hk h4 (by omega) (by omega) (by omega)
    (h i) (h j) (ha i hi) a.isLt b.isLt.le e
  have eq : i=j := Fin.ext (by omega)
  subst j
  have ab : a=b := private_inj hp hk h4 (by omega) (by omega) (h i) e
  subst b
  rfl

theorem lower (hp : Nat.Prime p) (hk : k+1=p) (h4 : 4≤k) (hm : m+1=k)
    (ht : Team p k m s b) : min (m*k) ((m-b)*k+k+1) ≤ s := by
  obtain ⟨D,W,q,B,hb,h⟩ := ht
  have g (i : Fin m) := (h i).1
  by_cases hs : ∀ i, Short D (q i) k
  · have c := Fintype.card_le_of_injective _
      (row_inj hp hk h4 hm g univ (fun i _ => hs i))
    apply (min_le_left ..).trans
    simpa [Fintype.card_prod] using c
  push Not at hs
  obtain ⟨j,hj⟩ := hs
  let A := univ.filter (fun i => B i ≠ true)
  have privateRow : ∀ i ∈ A, Short D (q i) k := by
    intro i hi
    have c := (h i).2
    rw [ite_eq_right (mem_filter.mp hi).2] at c
    exact capped_short hp hk h4 (by omega) (by omega) (g i) c
  let f : (↥A × Fin k) ⊕ Fin (k+1) → Fin s :=
    Sum.elim (fun x => step D (q x.1.val) x.2.val) (fun a => step D (q j) a.val)
  have ne (x : ↥A × Fin k) (y : Fin (k+1)) :
      step D (q x.1.val) x.2.val ≠ step D (q j) y.val := by
    intro e
    have h₁ := privateRow x.1.val x.1.property
    have h₂ : x.1.val.val+1 = j.val+1 := separate hp hk h4 (by omega) (by omega)
      (by omega) (g x.1.val) (g j) h₁ x.2.isLt (Nat.le_of_lt_succ y.isLt) e
    have h₃ : x.1.val = j := Fin.ext (by omega)
    exact hj (h₃ ▸ h₁)
  have inj : Function.Injective f := by
    rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (row_inj hp hk h4 hm g A privateRow e)
    · exact (ne x y e).elim
    · exact (ne y x e.symm).elim
    · exact congrArg Sum.inr (long_inj hp hk h4 (by omega) (by omega) (g j) hj e)
  have c : A.card*k+(k+1) ≤ s := by
    simpa [Fintype.card_sum,Fintype.card_prod] using Fintype.card_le_of_injective f inj
  have d : m-b ≤ A.card := by
    have h' := budget B
    unfold A
    omega
  have e := Nat.mul_le_mul_right k d
  exact (min_le_right ..).trans (by omega)

end Orbit173

namespace Orbit173
open Finset
variable {p k m l s b : ℕ} {D : Fin s → Fin s} {W : Fin s → Bool}

theorem build {α : Type} [Fintype α] (hs : Fintype.card α ≤ s)
    (f : α → α) (w : α → Bool) :
    ∃ (e : α → Fin s) (D : Fin s → Fin s) (W : Fin s → Bool),
      (∀ a, D (e a) = e (f a)) ∧ (∀ a, W (e a) = w a) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card α ≤ Fintype.card (Fin s) by simpa using hs)
  exact ⟨e,Function.extend e (fun a => e (f a)) id,Function.extend e w (fun _ => false),
    e.injective.extend_apply _ _ , e.injective.extend_apply _ _⟩

def tick (hk : 0<k) (i : Fin k) : Fin k := ⟨(i.val+1) % k,Nat.mod_lt _ hk⟩

theorem lap (hk : 0<k) (e : Fin k → Fin s)
    (hd : ∀ a, D (e a) = e (tick hk a)) (t : ℕ) :
    step D (e ⟨0,hk⟩) t = e ⟨t % k,Nat.mod_lt _ hk⟩ := by
  induction t with
  | zero => simp [step]
  | succ t ih =>
    change D (step D (e ⟨0,hk⟩) t) = _
    rw [ih,hd]
    exact congrArg e (Fin.ext (Nat.mod_add_mod _ _ _))

theorem private_cycle (p : ℕ) (hk : 0<k) (e : Fin k → Fin s)
    (hd : ∀ a, D (e a) = e (tick hk a))
    (hw : ∀ a, W (e a) = decide (a.val < l)) :
    Good p k l D W (e ⟨0,hk⟩) ∧ Cap D (e ⟨0,hk⟩) k := by
  refine ⟨?_,e,fun t => ⟨_, lap hk e hd t⟩⟩
  intro t a h
  rw [lap hk e hd,hw]
  unfold tape at h
  split at h
  · exact Option.some.inj h
  contradiction

theorem shared_cycle (k l : ℕ) (hp : 0<p) (e : Fin p → Fin s)
    (hd : ∀ a, D (e a) = e (tick hp a))
    (hw : ∀ a, W (e a) = decide (a.val = 0)) :
    Good p k l D W (e ⟨0,hp⟩) ∧ Cap D (e ⟨0,hp⟩) p := by
  refine ⟨?_,e,fun t => ⟨_,lap hp e hd t⟩⟩
  intro t a h
  rw [lap hp e hd,hw]
  unfold tape at h
  split at h
  · rename_i he
    exact he.2.symm.trans (Option.some.inj h)
  contradiction

theorem single (hp : Nat.Prime p) (hk : k+1=p) (h4 : 4≤k) (lo : 0<l) (hi : l<k) :
    (∃ (D : Fin s → Fin s) (W : Fin s → Bool) (q : Fin s), Good p k l D W q) ↔ k ≤ s := by
  constructor
  · rintro ⟨D,W,q,h⟩
    simpa using Fintype.card_le_of_injective _ (private_inj hp hk h4 lo hi h)
  intro h
  have h0 : 0<k := by omega
  obtain ⟨e,D,W,hd,hw⟩ := build (s:=s) (by simpa using h : Fintype.card (Fin k) ≤ s)
    (tick h0) (fun a => decide (a.val < l))
  exact ⟨D,W,_,(private_cycle p h0 e hd hw).1⟩

theorem all_private (p b : ℕ) (h0 : 0<k) (hs : m*k≤s) : Team p k m s b := by
  let f : Fin m × Fin k → Fin m × Fin k := fun a => (a.1,tick h0 a.2)
  let w : Fin m × Fin k → Bool := fun a => decide (a.2.val<a.1.val+1)
  obtain ⟨e,D,W,hd,hw⟩ := build (s:=s) (by simpa [Fintype.card_prod] using hs :
    Fintype.card (Fin m × Fin k) ≤ s) f w
  refine ⟨D,W,fun i => e (i,⟨0,h0⟩),fun _ => false,by simp,?_⟩
  intro i
  exact private_cycle (D:=D) (W:=W) (l:=i.val+1) p h0 (fun a => e (i,a))
    (fun a => hd (i,a)) (fun a => hw (i,a))

theorem some_shared (h0 : 0<k) (hk : k+1=p) (hb : b≤m)
    (hs : (m-b)*k+k+1≤s) : Team p k m s b := by
  have hp : 0<p := by omega
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq
    (show m-b ≤ (univ : Finset (Fin m)).card by simp)
  let B := fun i : Fin m => decide (i ∉ A)
  have budgetB : ((List.finRange m).filter B).length ≤ b := by
    have h := budget B
    have e : univ.filter (fun i => B i ≠ true) = A := by ext; simp [B]
    rw [e,ha] at h
    omega
  let T := (↥A × Fin k) ⊕ Fin p
  let f : T → T := Sum.elim (fun a => Sum.inl (a.1,tick h0 a.2)) (fun a => Sum.inr (tick hp a))
  let w : T → Bool := Sum.elim (fun a => decide (a.2.val<a.1.val.val+1)) (fun a => decide (a.val=0))
  have size : Fintype.card T ≤ s := by
    simp only [T,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,ha]
    omega
  obtain ⟨e,D,W,hd,hw⟩ := build size f w
  let q : Fin m → Fin s := fun i =>
    if h : i ∈ A then e (Sum.inl (⟨i,h⟩,⟨0,h0⟩)) else e (Sum.inr ⟨0,hp⟩)
  refine ⟨D,W,q,B,budgetB,?_⟩
  intro i
  by_cases h : i ∈ A
  · simp only [q,B,dite_eq_left h,decide_eq_true_eq,ite_eq_right (not_not.mpr h)]
    exact private_cycle (D:=D) (W:=W) (l:=i.val+1) p h0
      (fun a => e (Sum.inl (⟨i,h⟩,a))) (fun a => hd (Sum.inl (⟨i,h⟩,a)))
      (fun a => hw (Sum.inl (⟨i,h⟩,a)))
  · simp only [q,B,dite_eq_right h,decide_eq_true_eq,ite_eq_left h,hk]
    exact shared_cycle (D:=D) (W:=W) k (i.val+1) hp (fun a => e (Sum.inr a))
      (fun a => hd (Sum.inr a)) (fun a => hw (Sum.inr a))

theorem joint (hp : Nat.Prime p) (hk : k+1=p) (h4 : 4≤k) (hm : m+1=k) (hb : b≤m) :
    Team p k m s b ↔ min (m*k) ((m-b)*k+k+1) ≤ s := by
  refine ⟨lower hp hk h4 hm,fun h => ?_⟩
  rcases min_le_iff.mp h with u|u
  · exact all_private p b (by omega) u
  exact some_shared (by omega) hk hb u

end Orbit173

theorem Conjectures.Goldbach.TmOrbitBudgetRelaxationCurve : (by
  exact
    ∀ p : ℕ, 5 ≤ p → (∀ a : ℕ, a ∣ p → a = 1 ∨ a = p) →
      let k := p-1
      let m := k-1
      let run := fun {s : ℕ} (D : Fin s → Fin s) (q : Fin s) (t : ℕ) =>
        Nat.rec (motive := fun _ => Fin s) q (fun _ v => D v) t
      let cap := fun {s : ℕ} (D : Fin s → Fin s) (q : Fin s) (r : ℕ) =>
        ∃ e : Fin r → Fin s, ∀ t : ℕ, ∃ j, run D q t = e j
      ∃ X : Fin m → ℕ → Option Bool,
        (∀ i t, k+k*k*p ≤ t → X i t = none) ∧
        let good := fun {s : ℕ} (D : Fin s → Fin s) (W : Fin s → Bool)
            (q : Fin s) (i : Fin m) =>
          ∀ t a, X i t = some a → W (run D q t) = a
        (∀ i s, (∃ (D : Fin s → Fin s) (W : Fin s → Bool) (q : Fin s),
          good D W q i) ↔ k ≤ s) ∧
        (∀ b : ℕ, b ≤ m → (∀ s : ℕ,
          (∃ (D : Fin s → Fin s) (W : Fin s → Bool) (q : Fin m → Fin s)
            (B : Fin m → Bool),
            ((List.finRange m).filter B).length ≤ b ∧
            ∀ i, good D W (q i) i ∧ cap D (q i) (if B i then k+1 else k)) ↔
          min (m*k) ((m-b)*k + k+1) ≤ s))) := by
  intro p h f
  dsimp only
  have hp : Nat.Prime p := Nat.prime_def.mpr ⟨by omega,f⟩
  have hk : p-1+1=p := by omega
  have h4 : 4≤p-1 := by omega
  have hm : p-1-1+1=p-1 := by omega
  refine ⟨fun i => Orbit173.tape p (p-1) (i.val+1),?_,?_,?_⟩
  · intro i t ht
    unfold Orbit173.tape
    exact ite_eq_right (fun g => (Nat.not_lt.mpr ht) g.1)
  · intro i s
    exact Orbit173.single (l:=i.val+1) (s:=s) hp hk h4 (by omega) (by omega)
  · intro b hb s
    exact Orbit173.joint (s:=s) hp hk h4 hm hb
