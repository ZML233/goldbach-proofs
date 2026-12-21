import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Equiv Function Finset
namespace Kendall
noncomputable section

variable {n : ℕ}
abbrev G (n : ℕ) := Perm (Fin (n+1))

def s (i : Fin n) : G n := swap i.castSucc i.succ

def step : Option (Fin n) → G n
  | none => 1
  | some i => s i

def Cover (C : Finset (G n)) : Prop :=
  ∀ π, ∃! c, c ∈ C ∧ (π = c ∨ ∃ i j : Fin (n+1), i.val+1=j.val ∧ π=c*swap i j)

lemma step_inv (i : Option (Fin n)) : (step i)⁻¹ = step i := by
  cases i <;> simp [step,s,Equiv.swap_inv]

lemma step_inj : Injective (@step n) := by
  have hn (i : Fin n) : s i ≠ 1 := fun h => by
    have e := congrArg Fin.val (Equiv.swap_eq_one_iff.mp h)
    simp at e
  rintro (_|i) (_|j) h
  · rfl
  · exact (hn j h.symm).elim
  · exact (hn i h).elim
  ·   have E : s i = s j := h
      have f (a b : Fin n) (e : s a = s b) : b ≤ a := by
        by_contra! h'
        have g := DFunLike.congr_fun e a.castSucc
        have x : a.castSucc ≠ b.castSucc := by simpa using h'.ne
        have y : a.castSucc ≠ b.succ := by
          intro h
          have q : a.val=b.val+1 := congrArg Fin.val h
          omega
        rw [s,s,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne x y] at g
        have q : a.val+1=a.val := congrArg Fin.val g
        omega
      rw [le_antisymm (f j i E.symm) (f i j E)]

def flag (C : Finset (G n)) (σ : G n) : ℤ := if σ ∈ C then 1 else 0

lemma hit (π : G n) (i : Option (Fin n)) :
    π = π * step i ∨ ∃ a b : Fin (n+1), a.val + 1 = b.val ∧ π = π * step i * swap a b := by
  cases i with
  | none => simp [step]
  | some j => exact Or.inr ⟨j.castSucc,j.succ,rfl,by rw [mul_assoc]; simp [step,s,swap_mul_self]⟩

lemma equation {C : Finset (G n)} (cover : Cover C) (π : G n) :
    flag C π + ∑ i : Fin n, flag C (π * s i) = 1 := by
  obtain ⟨c,⟨hc,h⟩,hu⟩ := cover π
  have he : ∃ i : Option (Fin n), π * step i = c := by
    rcases h with rfl|⟨a,b,hab,e⟩
    · exact ⟨none,mul_one _⟩
    let j : Fin n := ⟨a.val,by omega⟩
    have ea : a = j.castSucc := rfl
    have eb : b = j.succ := Fin.ext hab.symm
    refine ⟨some j,?_⟩
    rw [e,ea,eb,mul_assoc]
    simp [step,s,swap_mul_self]
  obtain ⟨j,hj⟩ := he
  suffices ∑ i, flag C (π * step i) = 1 by simpa [Fintype.sum_option,step] using this
  rw [sum_eq_single j, hj,flag,ite_eq_left hc]
  · intro i _ hij
    apply ite_eq_right
    intro hi
    exact hij (step_inj (mul_left_cancel ((hu _ ⟨hi,hit _ _⟩).trans hj.symm)))
  · simp

abbrev Word (n : ℕ) := Fin (n+1) → Fin 3

def blocks (t : Word n) : Subgroup (G n) where
  carrier := {σ | ∀ x, t (σ x) = t x}
  one_mem' := fun x => rfl
  mul_mem' := fun {a b} ha hb x => (ha _).trans (hb _)
  inv_mem' := by
    intro a ha x
    simpa using (ha (a⁻¹ x)).symm

open scoped Classical in
def embed (t : Word n) : blocks t →* ((j : Fin 3) → Perm {x // t x = j}) where
  toFun := fun g j => g.val.subtypePerm (p:=fun i => t i = j) fun x => by
    rw [show t (g.val x) = t x from g.property x]
  map_one' := rfl
  map_mul' _ _ := rfl

lemma emb_inj (t : Word n) : Injective (embed t) := by
  intro g h e
  refine Subtype.ext (Equiv.ext fun i => ?_)
  exact congrArg Subtype.val (DFunLike.congr_fun (congrFun e (t i)) ⟨i,rfl⟩)

open scoped Classical in
def vol (t : Word n) := Fintype.card (blocks t)

lemma bound (t : Word n) :
    vol t ∣ ∏ j : Fin 3, (Fintype.card {x // t x = j}).factorial := by
  classical
  have e := Subgroup.card_dvd_of_injective (embed t) (emb_inj t)
  simpa [vol,Nat.card_eq_fintype_card,Fintype.card_pi,Fintype.card_perm] using e

open scoped Classical in
def centers (C : Finset (G n)) (t : Word n) (σ : G n) : ℤ :=
  ∑ g : blocks t, flag C (g.val * σ)

def err (C : Finset (G n)) (t : Word n) (σ : G n) : ℤ :=
  (vol t : ℤ) - ((n : ℤ)+1) * centers C t σ

lemma balance {C : Finset (G n)} (hc : Cover C) (t : Word n) (σ : G n) :
    err C t σ + ∑ i, err C t (σ * s i) = 0 := by
  classical
  have h : centers C t σ + ∑ i, centers C t (σ * s i) = vol t := by
    unfold centers
    rw [Finset.sum_comm (s:=univ (α:=Fin n)),←sum_add_distrib]
    simp_rw [←mul_assoc,equation hc]
    simp [vol]
  unfold err
  rw [sum_sub_distrib,←mul_sum,eq_sub_iff_add_eq.mpr h]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

lemma invariant (C : Finset (G n)) (t : Word n) (σ : G n) (i : Fin n)
    (he : t (σ i.castSucc) = t (σ i.succ)) :
    err C t (σ * s i) = err C t σ := by
  classical
  have h : σ * s i * σ⁻¹ ∈ blocks t := by
    change ∀ x, t ((σ * s i * σ⁻¹) x) = t x
    intro x
    obtain ⟨y,rfl⟩ := σ.surjective x
    simp [Perm.mul_apply]
    unfold s
    by_cases a : y = i.castSucc
    · rw [a,swap_apply_left,he]
    by_cases b : y = i.succ
    · rw [b,swap_apply_right,he]
    rw [swap_apply_of_ne_of_ne a b]
  let g : blocks t := ⟨_,h⟩
  have h1 : centers C t (σ * s i) = centers C t σ := by
    unfold centers
    rw [←Equiv.sum_comp (Equiv.mulRight g) (fun a : blocks t => flag C (a.val * σ))]
    apply sum_congr rfl
    intro a _
    change flag C _ = flag C (a.val * (σ * s i * σ⁻¹) * σ)
    simp only [mul_assoc,inv_mul_cancel,mul_one]
  rw [err,h1,err]

lemma nonzero {p : ℕ} (hn : n+1 = 2*p) (C : Finset (G n)) {t : Word n}
    (hd : ¬p ∣ vol t) (σ : G n) : err C t σ ≠ 0 := by
  intro h
  have he := sub_eq_zero.mp h
  apply hd
  have h' : (p:ℤ) ∣ (vol t : ℤ) := by
    rw [he,←Nat.cast_succ, Nat.succ_eq_add_one,hn]
    exact ⟨2 * centers C t σ,by push_cast; ring⟩
  exact_mod_cast h'

lemma maxerr (C : Finset (G n)) (t : Word n) (σ : G n) :
    |err C t σ| ≤ ((n:ℤ)+1) * vol t := by
  classical
  have h₀ : 0 ≤ centers C t σ := by
    apply sum_nonneg
    intro a _
    unfold flag
    split <;> simp
  have h₁ : centers C t σ ≤ (vol t:ℤ) := by
    unfold centers
    apply le_trans (b:=∑ _ : blocks t, (1:ℤ))
    · apply sum_le_sum
      intro g _
      unfold flag
      split <;> simp
    simp [vol]
  have hh : (0:ℤ) ≤ n := by omega
  unfold err
  rw [abs_le]
  constructor <;> nlinarith

def tag (p : ℕ) : Word n :=
  fun x => if x.val < p-1 then 0 else if x.val < 2*(p-1) then 1 else 2

def width (p : ℕ) (j : Fin 3) := if j = 2 then 2 else p-1

lemma tag_bound {p : ℕ} (hn : n+1=2*p) (hp : 3 ≤ p) (j : Fin 3) :
    Fintype.card {x : Fin (n+1) // tag p x = j} ≤ width p j := by
  let a := j.val * (p-1)
  have b (x : Fin (n+1)) (h : tag p x = j) : a ≤ x.val ∧ x.val < a + width p j := by
    dsimp [a,width]
    unfold tag at h
    split at h
    · subst j
      simp
      omega
    split at h
    · subst j
      simp
      omega
    subst j
    simp
    omega
  let f : {x : Fin (n+1) // tag p x = j} → Fin (width p j) :=
    fun x => ⟨x.val.val-a,by have := b _ x.property; omega⟩
  rw [←Fintype.card_fin (width p j)]
  apply Fintype.card_le_of_injective f
  intro x y e
  have h := congrArg Fin.val e
  dsimp [f] at h
  have hx := b _ x.property
  have hy := b _ y.property
  exact Subtype.ext (Fin.ext (by omega))

lemma tag_vol {p : ℕ} (hn : n+1=2*p) (hp : 3 ≤ p) (hpr : p.Prime) :
    ¬p ∣ vol (n:=n) (tag p) ∧ vol (n:=n) (tag p) ≤ (p-1).factorial ^ 2 * 2 := by
  let m (i : Fin 3) := Fintype.card {x : Fin (n+1) // tag p x = i}
  have h : vol (n:=n) (tag p) ∣ (m 0).factorial * (m 1).factorial * (m 2).factorial := by
    rw [←Fin.prod_univ_three (fun i => (m i).factorial)]
    exact bound _
  have h0 : m 0 ≤ p-1 := tag_bound hn hp 0
  have h1 : m 1 ≤ p-1 := tag_bound hn hp 1
  have h2 : m 2 ≤ 2 := tag_bound hn hp 2
  constructor
  · intro e
    have ht := dvd_trans e h
    simp only [hpr.dvd_mul,hpr.dvd_factorial] at ht
    omega
  apply (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    (Nat.factorial_pos _)) h).trans
  rw [sq]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.factorial_le h0) (Nat.factorial_le h1))
    (Nat.factorial_le h2)

abbrev W := List (Fin 3)
def exch : ℕ → W → W
  | 0,a::b::l => b::a::l
  | i+1,a::l => a::exch i l
  | _,l => l

lemma exch_perm (i : ℕ) (l : W) : (exch i l).Perm l := by
  induction i generalizing l with
  | zero =>
    rcases l with _|⟨a,_|⟨b,l⟩⟩
    · exact List.Perm.refl _
    · exact List.Perm.refl _
    exact List.Perm.swap a b l
  | succ i ih =>
    cases l with
    | nil => exact List.Perm.refl _
    | cons x l => exact List.Perm.cons x (ih l)

lemma exch_twice (i : ℕ) (l : W) : exch i (exch i l) = l := by
  induction i generalizing l with
  | zero =>
    rcases l with _|⟨a,_|⟨b,l⟩⟩ <;> rfl
  | succ i ih =>
    cases l <;> simp [exch,ih]

lemma exch_head (u : W) (a b : Fin 3) (l : W) :
    exch u.length (u ++ a::b::l) = u ++ b::a::l := by
  induction u <;> simp [exch, *]

lemma exch_fn (t : Word n) (i : Fin n) :
    List.ofFn (t ∘ s i) = exch i.val (List.ofFn t) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.ofFn_succ]
      simp only [Fin.val_zero,exch,Function.comp_apply,s,Fin.castSucc_zero,
        swap_apply_left,swap_apply_right,List.cons.injEq,true_and]
      apply congrArg List.ofFn
      funext x
      rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
        intro e
        have h : x.val+1+1=0+1 := congrArg (@Fin.val (n+2)) e
        omega)]
    | succ i =>
      have h (x : Fin (n+1)) : s i.succ x.succ = (s i x).succ := by
        simp [s,swap_apply_def,Fin.castSucc_succ]
        split_ifs <;> rfl
      rw [List.ofFn_succ,List.ofFn_succ (f:=t),Fin.val_succ,exch]
      simp only [Function.comp_apply,h]
      have g : s i.succ 0 = 0 := by
        rw [s,Fin.castSucc_succ,swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm
          (Fin.succ_ne_zero _).symm]
      rw [g]
      exact congrArg (List.cons _) (ih (fun x => t x.succ) i)

def encode (t : Word n) (σ : G n) : W := List.ofFn (t ∘ σ)

lemma encode_s (t : Word n) (σ : G n) (i : Fin n) :
    encode t (σ*s i) = exch i.val (encode t σ) := exch_fn (t ∘ σ) i

lemma perm_has {l r : W} (h : l.Perm r) (t : Word n) (u : W)
    (g : ∃ σ, encode t σ = u ++ l) : ∃ σ, encode t σ = u ++ r := by
  induction h generalizing u with
  | nil => exact g
  | cons a _ ih =>
    simpa using ih (u++[a]) (by simpa using g)
  | swap a b l =>
    obtain ⟨σ,hσ⟩ := g
    have e := congrArg List.length hσ
    simp [encode] at e
    let i : Fin n := ⟨u.length,by omega⟩
    exact ⟨σ*s i,by rw [encode_s,hσ]; exact exch_head _ _ _ _⟩
  | trans _ _ ih ij => exact ij u (ih u g)

def color (j : Fin 3) (b : ℕ) (l : List W) : List W :=
  if b = 0 then [] else l.map (List.cons j)

def rows : ℕ → ℕ → ℕ → ℕ → List W
  | 0,a,b,c => if a+b+c=0 then [[]] else []
  | n+1,a,b,c =>
    color 0 a (rows n (a-1) b c) ++ color 1 b (rows n a (b-1) c) ++
    color 2 c (rows n a b (c-1))

lemma rows_mem (n a b c : ℕ) (w : W) :
    w ∈ rows n a b c ↔ w.length = n ∧ w.count 0=a ∧ w.count 1=b ∧ w.count 2=c := by
  induction n generalizing a b c w with
  | zero =>
    rw [rows]
    split <;> cases w <;> simp <;> omega
  | succ n ih =>
    cases w with
    | nil => simp [rows,color]
    | cons x w =>
      fin_cases x <;>
        simp [rows,color,ih] <;> omega

lemma cdis (x y : Fin 3) (hne : x ≠ y) (a b : ℕ) (s t : List W) :
    (color x a s).Disjoint (color y b t) := by
  unfold color
  split_ifs <;> simp [List.disjoint_iff_ne,hne]

lemma cnd (x : Fin 3) (a : ℕ) (s : List W) (hs : s.Nodup) : (color x a s).Nodup := by
  unfold color
  split
  · simp
  exact hs.map (fun _ _ h => (List.cons.inj h).2)

lemma rows_nd (n a b c : ℕ) : (rows n a b c).Nodup := by
  induction n generalizing a b c with
  | zero => rw [rows];split <;> simp
  | succ n ih =>
    rw [rows]
    apply List.Nodup.append
    · exact (cnd _ _ _ (ih _ _ _)).append (cnd _ _ _ (ih _ _ _))
        (cdis _ _ (by decide) _ _ _ _)
    · exact cnd _ _ _ (ih _ _ _)
    · exact List.disjoint_append_left.mpr ⟨cdis _ _ (by decide) _ _ _ _,
        cdis _ _ (by decide) _ _ _ _⟩

def orbit (t : W) := rows t.length (t.count 0) (t.count 1) (t.count 2)

lemma orbit_iff (t w : W) : w ∈ orbit t ↔ w.Perm t := by
  rw [orbit,rows_mem]
  constructor
  · rintro ⟨-,e,f,g⟩
    apply List.perm_iff_count.mpr
    intro x
    fin_cases x
    · exact e
    · exact f
    · exact g
  intro h
  exact ⟨h.length_eq,h.count_eq _,h.count_eq _,h.count_eq _⟩

lemma same {t : Word n} {σ τ : G n} (h : encode t σ = encode t τ)
    (C : Finset (G n)) : centers C t σ = centers C t τ := by
  classical
  have g : σ * τ⁻¹ ∈ blocks t := by
    intro x
    obtain ⟨y,rfl⟩ := τ.surjective x
    simpa [Perm.mul_apply] using (congrFun (List.ofFn_injective h) y)
  let k : blocks t := ⟨_,g⟩
  unfold centers
  rw [←Equiv.sum_comp (Equiv.mulRight k) (fun a : blocks t => flag C (a.val * τ))]
  apply sum_congr rfl
  intro a _
  change flag C _ = flag C (a.val * (σ * τ⁻¹) * τ)
  simp only [mul_assoc,inv_mul_cancel,mul_one]

open scoped Classical in
def atWord (C : Finset (G n)) (t : Word n) (w : W) : ℤ :=
  if h : ∃ σ, encode t σ = w then centers C t h.choose else 0

lemma at_encode (C : Finset (G n)) (t : Word n) (σ : G n) :
    atWord C t (encode t σ) = centers C t σ := by
  have h : ∃ τ, encode t τ = encode t σ := ⟨σ,rfl⟩
  rw [atWord,dite_eq_left h]
  exact same h.choose_spec C

lemma row_value {C : Finset (G n)} (hc : Cover C) (t : Word n) (w : W)
    (hw : w ∈ orbit (List.ofFn t)) :
    atWord C t w + ∑ i : Fin n, atWord C t (exch i.val w) = (vol t : ℤ) := by
  classical
  obtain ⟨σ,hσ⟩ := perm_has ((orbit_iff _ _).mp hw).symm t [] ⟨1,rfl⟩
  change encode t σ = w at hσ
  rw [←hσ,at_encode]
  simp_rw [←encode_s,at_encode]
  unfold centers
  rw [Finset.sum_comm (s:=univ (α:=Fin n)),←sum_add_distrib]
  simp_rw [←mul_assoc,equation hc]
  simp [vol]

def action (n : ℕ) (w : W) (F : W → ℤ) := F w + ∑ i : Fin n, F (exch i.val w)

lemma transfer (t : W) (n : ℕ) (F X : W → ℤ) :
    ∑ w ∈ (orbit t).toFinset, F w * action n w X =
    ∑ w ∈ (orbit t).toFinset, action n w F * X w := by
  simp only [action,add_mul,mul_add,sum_add_distrib,sum_mul,mul_sum]
  congr 1
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have h (w : W) (hw : w ∈ (orbit t).toFinset) : exch i.val w ∈ (orbit t).toFinset := by
    rw [List.mem_toFinset,orbit_iff] at hw ⊢
    exact (exch_perm _ _).trans hw
  exact sum_nbij' (exch i.val) (exch i.val) h h (fun _ _ => exch_twice _ _)
    (fun _ _ => exch_twice _ _) (fun _ _ => by simp [exch_twice])

def points (F : W → ℕ) (w : W) (n : ℕ) :=
  F w + ((List.range n).map fun i => F (exch i w)).sum

lemma point_action (F : W → ℕ) (w : W) (n : ℕ) :
    (points F w n : ℤ) = action n w (fun a => F a) := by
  unfold points action
  rw [Fin.sum_univ_eq_sum_range (fun i => (↑(F (exch i w)):ℤ)),←List.toFinset_range,
      List.sum_toFinset _ List.nodup_range]
  simp [Function.comp_def]

def good (n m : ℕ) (F : W → ℕ) (t : W) : Bool :=
  ((orbit t).all fun w => points F w n % m == 0) &&
  ((orbit t).map F).sum % m != 0

theorem by_residue {p : ℕ} {C : Finset (G n)} (hc : Cover C)
    (hn : n+1=2*p) (hp : 3 ≤ p) (hpr : p.Prime) (F : W → ℕ) (e : ℕ)
    (h : good n (p^e) F (List.ofFn (tag (n:=n) p)) = true) : False := by
  let t := tag (n:=n) p
  let L := orbit (List.ofFn t)
  let A (w : W) : ℤ := F w
  unfold good at h
  simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq,bne_iff_ne] at h
  have he : (↑(p^e:ℕ) : ℤ) ∣ ((L.map F).sum:ℤ) * vol t := by
    have hh : ((L.map F).sum : ℤ) = ∑ w ∈ L.toFinset, A w := by
      rw [List.sum_toFinset _ (show L.Nodup from rows_nd _ _ _ _)]
      simp [A,L,orbit,Function.comp_def]
    rw [hh,sum_mul]
    have e' : (∑ w ∈ L.toFinset, A w * vol t) =
        ∑ w ∈ L.toFinset, A w * action n w (atWord C t) := by
      refine sum_congr rfl fun w hw => ?_
      rw [show action n w (atWord C t) = _ from row_value hc t w (List.mem_toFinset.mp hw)]
    rw [e',transfer (List.ofFn t) n A (atWord C t)]
    refine Finset.dvd_sum fun w hw => dvd_mul_of_dvd_left ?_ _
    rw [show action n w A = _ from (point_action F w n).symm,Int.natCast_dvd_natCast]
    exact Nat.dvd_of_mod_eq_zero (h.1 w (List.mem_toFinset.mp hw))
  have hcp : Nat.Coprime (p^e) (vol t) :=
    (hpr.coprime_iff_not_dvd.mpr (tag_vol hn hp hpr).1).pow_left e
  rw [←Nat.cast_mul,Int.natCast_dvd_natCast] at he
  exact h.2 (Nat.mod_eq_zero_of_dvd (hcp.dvd_of_dvd_mul_right he))

def stamp (n : ℕ) : W → ℕ × ℕ
  | [] => (0,0)
  | x :: w =>
    let v := stamp n w
    if x.val = 2 then (n*(n-w.length-1) + v.1/n + v.1 % n, v.2)
    else (v.1, 2*v.2 + x.val)

end
end Kendall
