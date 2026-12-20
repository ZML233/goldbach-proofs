import Mathlib.Data.Bool.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.LinearCombination



private abbrev Cls := Fin 13

private def redMask : Cls → ℕ :=
  ![4623,4599,3703,9,8166,8118,8150,4466,4850,3445,2676,5748,2547]

private def freeMask : Cls → ℕ :=
  ![0,0,0,32,0,72,32,512,0,128,4096,0,1024]

private def colors (a b : Cls) : List Bool :=
  if (redMask a).testBit b.val then [true]
  else if (freeMask a).testBit b.val then [false, true]
  else [false]

private def added (a b c : Cls) : Bool :=
  (a == 0) && (b == 1) && (c == 2)

private def edge3 (a b c : Cls) (ab ac bc : Bool) : Bool :=
  ((ab != ac) || (ac != bc)) || added a b c

private def check4 (a b c d : Cls) : Bool :=
  (colors a b).all fun ab =>
  (colors a c).all fun ac =>
  (colors a d).all fun ad =>
  (colors b c).all fun bc =>
  (colors b d).all fun bd =>
  (colors c d).all fun cd =>
    let S := (edge3 a b c ab ac bc).toNat + (edge3 a b d ab ad bd).toNat +
      (edge3 a c d ac ad cd).toNat + (edge3 b c d bc bd cd).toNat
    S != 1

private def check5 (a b c d e : Cls) : Bool :=
  (colors a b).all fun ab =>
  (colors a c).all fun ac =>
  (colors a d).all fun ad =>
  (colors a e).all fun ae =>
  (colors b c).all fun bc =>
  (colors b d).all fun bd =>
  (colors b e).all fun be =>
  (colors c d).all fun cd =>
  (colors c e).all fun ce =>
  (colors d e).all fun de =>
    !(edge3 a b c ab ac bc && edge3 a b d ab ad bd && edge3 a b e ab ae be &&
      edge3 a c d ac ad cd && edge3 a c e ac ae ce && edge3 a d e ad ae de &&
      edge3 b c d bc bd cd && edge3 b c e bc be ce && edge3 b d e bd be de &&
      edge3 c d e cd ce de)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem pattern4 (a : Cls) :
    ∀ b : Cls, a ≤ b → ∀ c : Cls, b ≤ c → ∀ d : Cls, c ≤ d → check4 a b c d = true := by
  fin_cases a <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem pattern5 (a : Cls) :
    ∀ b : Cls, a ≤ b → ∀ c : Cls, b ≤ c → ∀ d : Cls, c ≤ d →
    ∀ e : Cls, d ≤ e → check5 a b c d e = true := by
  fin_cases a <;> decide +kernel


section Local
variable {V : Type} [DecidableEq V] (cls : V → Cls) (r : V → V → Bool)
variable (sym : ∀ a b, r a b = r b a)

private def mixed (r : V → V → Bool) (s : Finset V) : Prop :=
  ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ r a b = true ∧ r a c = false

private def special (cls : V → Cls) (s : Finset V) : Prop :=
  s.image cls = {0,1,2}

include sym in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem mixed3 (a b c : V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    mixed r {a,b,c} ↔ ((r a b != r a c) || (r a c != r b c)) = true := by
  simp [mixed, ab, ac, bc, Ne.symm ab, Ne.symm ac, Ne.symm bc,
    show r b a = r a b from sym b a, show r c a = r a c from sym c a,
    show r c b = r b c from sym c b]
  cases r a b <;> cases r a c <;> cases r b c <;> decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem special3 (a b c : V) (ab : cls a ≤ cls b) (bc : cls b ≤ cls c) :
    special cls {a,b,c} ↔ added (cls a) (cls b) (cls c) = true := by
  unfold special added
  simp only [Bool.and_eq_true, beq_iff_eq, Finset.image_insert, Finset.image_singleton]
  constructor
  · intro h
    have h0 : (0 : Cls) ∈ ({cls a, cls b, cls c} : Finset Cls) := by rw [h]; simp
    have h1 : (1 : Cls) ∈ ({cls a, cls b, cls c} : Finset Cls) := by rw [h]; simp
    have h2 : (2 : Cls) ∈ ({cls a, cls b, cls c} : Finset Cls) := by rw [h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
    simp only [← Fin.val_inj] at h0 h1 h2 ⊢
    change (cls a).val ≤ (cls b).val at ab
    change (cls b).val ≤ (cls c).val at bc
    norm_num at h0 h1 h2 ⊢
    omega
  · rintro ⟨⟨ha,hb⟩,hc⟩
    rw [ha,hb,hc]

include sym in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem edge3_reflect (a b c : V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ob : cls a ≤ cls b) (oc : cls b ≤ cls c) :
    edge3 (cls a) (cls b) (cls c) (r a b) (r a c) (r b c) = true ↔
      mixed r {a,b,c} ∨ special cls {a,b,c} := by
  rw [edge3, Bool.or_eq_true, ← mixed3 r sym a b c hab hac hbc, ← special3 cls a b c ob oc]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem sorted_representative (S : Finset V) :
    ∃ L : List V, L.toFinset = S ∧ L.length = S.card ∧ L.Nodup ∧
      L.Pairwise (fun a b => cls a ≤ cls b) := by
  let cmp := fun a b : V => decide (cls a ≤ cls b)
  let L := S.toList.mergeSort cmp
  have perm : List.Perm L S.toList := List.mergeSort_perm _ _
  refine ⟨L, ?_, perm.length_eq.trans (Finset.length_toList _), perm.nodup_iff.mpr (Finset.nodup_toList _), ?_⟩
  · ext a
    exact (List.mem_toFinset.trans perm.mem_iff).trans Finset.mem_toList
  · have h := List.pairwise_mergeSort (le := cmp)
      (fun a b c => by simp only [cmp, decide_eq_true_eq]; exact le_trans)
      (fun a b => by simp [cmp, le_total]) S.toList
    simpa [L, cmp] using h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem literal5 (S : Finset V) (hS : S.card = 5) :
    ∃ a b c d e : V, S = {a,b,c,d,e} ∧ [a,b,c,d,e].Nodup ∧
      [a,b,c,d,e].Pairwise (fun x y => cls x ≤ cls y) := by
  obtain ⟨L,hL,len,hnod,hsort⟩ := sorted_representative cls S
  rcases L with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,L⟩⟩⟩⟩⟩⟩ <;>
    simp only [hS,List.length_nil,List.length_cons] at len <;> try omega
  exact ⟨a,b,c,d,e,by simpa using hL.symm,hnod,hsort⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem literal4 (S : Finset V) (hS : S.card = 4) :
    ∃ a b c d : V, S = {a,b,c,d} ∧ [a,b,c,d].Nodup ∧
      [a,b,c,d].Pairwise (fun x y => cls x ≤ cls y) := by
  obtain ⟨L,hL,len,hnod,hsort⟩ := sorted_representative cls S
  rcases L with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨f,L⟩⟩⟩⟩⟩ <;>
    simp only [hS,List.length_nil,List.length_cons] at len <;> try omega
  exact ⟨a,b,c,d,by simpa using hL.symm,hnod,hsort⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem powerset4 (a b c d : V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a,b,c,d} : Finset V).powersetCard 3 = {{a,b,c},{a,b,d},{a,c,d},{b,c,d}} := by
  have hbcd : ({b,c,d} : Finset V).card = 3 := by
    simp [Finset.card_insert_of_notMem, hbc,hbd,hcd]
  have hcd' : ({c,d} : Finset V).card = 2 := by simp [Finset.card_insert_of_notMem,hcd]
  have h₁ : ({b,c,d} : Finset V).powersetCard 3 = {{b,c,d}} := by
    simpa only [hbcd] using Finset.powersetCard_self ({b,c,d} : Finset V)
  have h₂ : ({c,d} : Finset V).powersetCard 2 = {{c,d}} := by
    simpa only [hcd'] using Finset.powersetCard_self ({c,d} : Finset V)
  rw [Finset.powersetCard_succ_insert (show a ∉ ({b,c,d} : Finset V) by simp [hab,hac,had]),
    h₁, Finset.powersetCard_succ_insert (show b ∉ ({c,d} : Finset V) by simp [hbc,hbd]), h₂,
    Finset.powersetCard_succ_insert (show c ∉ ({d} : Finset V) by simp [hcd])]
  simp [Finset.powersetCard_zero,show ({d} : Finset V).powersetCard 1 = {{d}} by
    simpa using Finset.powersetCard_self ({d} : Finset V)]
  ext T
  simp [or_comm,or_left_comm]


variable (col : ∀ a b, a ≠ b → r a b ∈ colors (cls a) (cls b))

private noncomputable def tCover [Fintype V] (cls : V → Cls) (r : V → V → Bool) :
    Finset (Finset V) := by
  classical
  exact (Finset.univ.powersetCard 3).filter (fun e => ¬ (mixed r e ∨ special cls e))

include sym col in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem local5 [Fintype V] (S : Finset V) (hS : S.card = 5) :
    ∃ e ∈ tCover cls r, e ⊆ S := by
  classical
  obtain ⟨a,b,c,d,e,rfl,hnod,hord⟩ := literal5 cls S hS
  simp at hnod hord
  by_contra hh
  push Not at hh
  have triple (x y z : V) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (o1 : cls x ≤ cls y) (o2 : cls y ≤ cls z)
      (hs : ({x,y,z} : Finset V) ⊆ {a,b,c,d,e}) :
      edge3 (cls x) (cls y) (cls z) (r x y) (r x z) (r y z) = true := by
    apply (edge3_reflect cls r sym x y z hxy hxz hyz o1 o2).2
    by_contra hn
    apply hh {x,y,z} _ hs
    unfold tCover
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      simp [Finset.card_insert_of_notMem,hxy,hxz,hyz]⟩, hn⟩
  have h := pattern5 (cls a) (cls b) (by grind) (cls c) (by grind) (cls d)
    (by grind) (cls e) (by grind)
  simp only [check5, List.all_eq_true] at h
  specialize h
    (r a b) (col a b (by grind))
    (r a c) (col a c (by grind))
    (r a d) (col a d (by grind))
    (r a e) (col a e (by grind))
    (r b c) (col b c (by grind))
    (r b d) (col b d (by grind))
    (r b e) (col b e (by grind))
    (r c d) (col c d (by grind))
    (r c e) (col c e (by grind))
    (r d e) (col d e (by grind))
  have habc := triple a b c (by grind) (by grind) (by grind) (by grind) (by grind)
    (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; grind)
  have habd := triple a b d (by grind) (by grind) (by grind) (by grind) (by grind)
    (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; grind)
  have habe := triple a b e (by grind) (by grind) (by grind) (by grind) (by grind)
    (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; grind)
  have hacd := triple a c d (by grind) (by grind) (by grind) (by grind) (by grind)
    (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; grind)
  have hace := triple a c e (by grind) (by grind) (by grind) (by grind) (by grind)
    (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; grind)
  have hade := triple a d e (by grind) (by grind) (by grind) (by grind) (by grind)
    (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; grind)
  have hbcd := triple b c d (by grind) (by grind) (by grind) (by grind) (by grind)
    (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; grind)
  have hbce := triple b c e (by grind) (by grind) (by grind) (by grind) (by grind)
    (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; grind)
  have hbde := triple b d e (by grind) (by grind) (by grind) (by grind) (by grind)
    (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; grind)
  have hcde := triple c d e (by grind) (by grind) (by grind) (by grind) (by grind)
    (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; grind)
  simp only [habc, habd, habe, hacd, hace, hade, hbcd, hbce, hbde, hcde, Bool.and_self, Bool.not_true, Bool.false_eq_true] at h

include sym col in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem local4 [Fintype V] (S : Finset V) (hS : S.card = 4) :
    (S.powersetCard 3 ∩ tCover cls r).card ≠ 3 := by
  classical
  obtain ⟨a,b,c,d,rfl,hnod,hord⟩ := literal4 cls S hS
  simp at hnod hord
  have hpat := pattern4 (cls a) (cls b) (by grind) (cls c) (by grind) (cls d) (by grind)
  simp only [check4, List.all_eq_true] at hpat
  specialize hpat
    (r a b) (col a b (by grind))
    (r a c) (col a c (by grind))
    (r a d) (col a d (by grind))
    (r b c) (col b c (by grind))
    (r b d) (col b d (by grind))
    (r c d) (col c d (by grind))

  have hf : ({a,b,c,d} : Finset V).powersetCard 3 ∩ tCover cls r =
      (({a,b,c,d} : Finset V).powersetCard 3).filter
        (fun e => ¬ (mixed r e ∨ special cls e)) := by
    ext e
    simp only [tCover, Finset.mem_inter, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    tauto
  rw [hf, powerset4 a b c d (by grind) (by grind) (by grind) (by grind) (by grind) (by grind),
    Finset.card_filter]
  have diff (x : V) (A B : Finset V) (hx : x ∈ A) (hB : x ∉ B) : A ≠ B :=
    fun h => hB (h ▸ hx)
  have habcabd : ({a,b,c} : Finset V) ≠ {a,b,d} :=
    diff c _ _ (by simp) (by simp only [Finset.mem_insert,Finset.mem_singleton]; grind)
  have habcacd : ({a,b,c} : Finset V) ≠ {a,c,d} :=
    diff b _ _ (by simp) (by simp only [Finset.mem_insert,Finset.mem_singleton]; grind)
  have habcbcd : ({a,b,c} : Finset V) ≠ {b,c,d} :=
    diff a _ _ (by simp) (by simp only [Finset.mem_insert,Finset.mem_singleton]; grind)
  have hnabc : ({a,b,c} : Finset V) ∉ ({{a,b,d},{a,c,d},{b,c,d}} : Finset (Finset V)) := by
    simp [habcabd,habcacd,habcbcd]
  have habdacd : ({a,b,d} : Finset V) ≠ {a,c,d} :=
    diff b _ _ (by simp) (by simp only [Finset.mem_insert,Finset.mem_singleton]; grind)
  have habdbcd : ({a,b,d} : Finset V) ≠ {b,c,d} :=
    diff a _ _ (by simp) (by simp only [Finset.mem_insert,Finset.mem_singleton]; grind)
  have hnabd : ({a,b,d} : Finset V) ∉ ({{a,c,d},{b,c,d}} : Finset (Finset V)) := by
    simp [habdacd,habdbcd]
  have hacdbcd : ({a,c,d} : Finset V) ≠ {b,c,d} :=
    diff a _ _ (by simp) (by simp only [Finset.mem_insert,Finset.mem_singleton]; grind)
  have hnacd : ({a,c,d} : Finset V) ∉ ({{b,c,d}} : Finset (Finset V)) := by
    simp [hacdbcd]
  rw [Finset.sum_insert hnabc,Finset.sum_insert hnabd,Finset.sum_insert hnacd,Finset.sum_singleton]
  have habc := edge3_reflect cls r sym a b c (by grind) (by grind) (by grind) (by grind) (by grind)
  have habd := edge3_reflect cls r sym a b d (by grind) (by grind) (by grind) (by grind) (by grind)
  have hacd := edge3_reflect cls r sym a c d (by grind) (by grind) (by grind) (by grind) (by grind)
  have hbcd := edge3_reflect cls r sym b c d (by grind) (by grind) (by grind) (by grind) (by grind)
  simp only [← habc, ← habd, ← hacd, ← hbcd]
  have arith : ∀ p q u v : Bool,
      ((p.toNat+q.toNat+u.toNat+v.toNat != 1) = true) →
      (if ¬ p = true then 1 else 0) +
        ((if ¬ q = true then 1 else 0) +
          ((if ¬ u = true then 1 else 0) + (if ¬ v = true then 1 else 0))) ≠ (3 : ℕ) := by
    decide +kernel
  exact arith _ _ _ _ hpat

end Local
open Finset
open scoped BigOperators

section Good
variable {V : Type} [Fintype V] [DecidableEq V]
variable (r : V → V → Bool)

private def gMixed (r : V → V → Bool) (s : Finset V) : Prop :=
  ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ r a b = true ∧ r a c = false

private def redNeigh (a : V) : Finset V := univ.filter (fun b => r a b = true)
private def blueNeigh (a : V) : Finset V := univ.filter (fun b => b ≠ a ∧ r a b = false)
private def mixedTri [DecidablePred (gMixed r)] : Finset (Finset V) :=
  (univ.powersetCard 3).filter (gMixed r)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem countNeigh (a : V) (hd : r a a = false) :
    (blueNeigh r a).card = Fintype.card V - 1 - (redNeigh r a).card := by
  have hpart : (redNeigh r a).card + (blueNeigh r a).card = Fintype.card V - 1 := by
    have hr : redNeigh r a = (univ.erase a).filter (fun b => r a b = true) := by
      ext b
      by_cases hb : b = a
      · subst b; simp [redNeigh, hd]
      · simp [redNeigh, hb]
    have hb : blueNeigh r a = (univ.erase a).filter (fun b => ¬ r a b = true) := by
      ext b
      simp [blueNeigh, Bool.not_eq_true]
    rw [hr, hb, card_filter_add_card_filter_not]
    simp
  omega

private def wedgeTag (key : V → ℕ) (r : V → V → Bool) (a b c : V) : Bool :=
  if r b c then decide (key a < key c) else decide (key a < key b)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem wedge_eq (key : V → ℕ) (hk : Function.Injective key)
    (sy : ∀ a b, r a b = r b a) (a b c a' b' c' : V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c')
    (hr : r a b = true) (hb : r a c = false)
    (hr' : r a' b' = true) (hb' : r a' c' = false)
    (he : ({a,b,c} : Finset V) = {a',b',c'})
    (ht : wedgeTag key r a b c = wedgeTag key r a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have H1 : a' ∈ ({a,b,c} : Finset V) := he ▸ (by simp : a' ∈ ({a',b',c'} : Finset V))
  have H2 : b' ∈ ({a,b,c} : Finset V) := he ▸ (by simp : b' ∈ ({a',b',c'} : Finset V))
  have H3 : c' ∈ ({a,b,c} : Finset V) := he ▸ (by simp : c' ∈ ({a',b',c'} : Finset V))
  simp only [mem_insert, mem_singleton] at H1 H2 H3
  rcases H1 with hh|hh|hh <;> subst a' <;>
    rcases H2 with hh|hh|hh <;> subst b' <;>
    rcases H3 with hh|hh|hh <;> subst c' <;>
    try { first | contradiction | exact ⟨rfl,rfl,rfl⟩ }
  all_goals
    have hka : key a ≠ key b := fun h => hab (hk h)
    have hkc : key a ≠ key c := fun h => hac (hk h)
    simp only [wedgeTag, sy b a, sy c a, sy c b, hr,hb,hr',hb',Bool.true_eq_false,Bool.false_eq_true] at ht
    grind

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem goodman (sy : ∀ a b, r a b = r b a) (diag : ∀ a, r a a = false) :
    (by classical exact
      let G := (univ.powersetCard 3 : Finset (Finset V)).filter (gMixed r)
      ∑ a : V, (redNeigh r a).card * (Fintype.card V - 1 - (redNeigh r a).card) ≤
        2*G.card) := by
  classical
  intro G
  let key : V → ℕ := fun a => (Fintype.equivFin V a).val
  have hk : Function.Injective key := fun a b h => (Fintype.equivFin V).injective (Fin.ext h)
  let W := (univ : Finset V).sigma (fun a => redNeigh r a ×ˢ blueNeigh r a)
  let Z := G ×ˢ (univ : Finset Bool)
  let f : ((_ : V) × (V × V)) → Finset V × Bool := fun ⟨a,b,c⟩ =>
    ({a,b,c}, wedgeTag key r a b c)
  have data (a b c : V) (h : ⟨a,b,c⟩ ∈ W) :
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ r a b = true ∧ r a c = false := by
    rcases mem_product.mp (mem_sigma.mp h).2 with ⟨hr,hb⟩
    have hR := (mem_filter.mp hr).2
    obtain ⟨hc,hB⟩ := (mem_filter.mp hb).2
    refine ⟨?_, hc.symm, ?_, hR,hB⟩
    · intro h; subst b; rw [diag] at hR; contradiction
    · intro h; subst c; rw [hB] at hR; contradiction
  have hinj : W.card ≤ Z.card := by
    apply Finset.card_le_card_of_injOn f
    · rintro ⟨a,b,c⟩ hw
      obtain ⟨hab,hac,hbc,hR,hB⟩ := data a b c hw
      apply mem_product.mpr
      refine ⟨?_, mem_univ _⟩
      change ({a,b,c} : Finset V) ∈ (univ.powersetCard 3).filter (gMixed r)
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
      · simp [card_insert_of_notMem,hab,hac,hbc]
      · exact ⟨a, by simp,b,by simp,c,by simp,hab,hac,hbc,hR,hB⟩
    · rintro ⟨a,b,c⟩ hw ⟨a',b',c'⟩ hw' he
      obtain ⟨hab,hac,hbc,hR,hB⟩ := data a b c hw
      obtain ⟨hab',hac',hbc',hR',hB'⟩ := data a' b' c' hw'
      obtain ⟨rfl,rfl,rfl⟩ := wedge_eq r key hk sy a b c a' b' c' hab hac hbc hab' hac' hbc'
        hR hB hR' hB' (congrArg Prod.fst he) (congrArg Prod.snd he)
      rfl
  simp only [W,Z,Finset.card_sigma,Finset.card_product,Finset.card_univ] at hinj
  simpa only [countNeigh r _ (diag _), Fintype.card_bool, Nat.mul_comm G.card] using hinj

end Good
open Finset
open scoped BigOperators Classical

private def slot (n d x y : ℕ) : Prop :=
  ∃ i : Fin d, (x*d+i.val) % n = y

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem slot_index_unique (n d x : ℕ) (h : d ≤ n) (i j : Fin d)
    (hh : (x*d+i.val) % n = (x*d+j.val) % n) : i = j := by
  apply Fin.ext
  have hm : x*d+i.val ≡ x*d+j.val [MOD n] := hh
  have hm' := Nat.ModEq.add_left_cancel' (x*d) hm
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt (i.isLt.trans_le h),
    Nat.mod_eq_of_lt (j.isLt.trans_le h)] using hm'

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem row_slots (n d x : ℕ) (hn : 0 < n) (hd : d ≤ n) :
    ((univ : Finset (Fin n)).filter (fun y => slot n d x y.val)).card = d := by
  classical
  suffices H : (univ : Finset (Fin d)).card =
      ((univ : Finset (Fin n)).filter (fun y => slot n d x y.val)).card by
    simpa using H.symm
  apply Finset.card_bij (fun i _ => ⟨(x*d+i.val) % n,Nat.mod_lt _ hn⟩)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,⟨i,rfl⟩⟩
  · intro i hi j hj he
    exact slot_index_unique n d x hd i j (congrArg Fin.val he)
  · intro y hy
    obtain ⟨j,hj⟩ := (mem_filter.mp hy).2
    exact ⟨j,mem_univ _,Fin.ext hj⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem slot_bound (n a b y j : ℕ) (hn : 0 < n) (hb : b < n) (hy : y < n) :
    n*j+y < n*a+b ↔ j < a + (if y < b then 1 else 0) := by
  rcases lt_trichotomy j a with h|h|h
  · have hm := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hm
    split <;> omega
  · subst j
    split <;> omega
  · have hm := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hm
    split <;> omega

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem column_slots (m n d a b : ℕ) (hn : 0 < n) (hd : 0 < d) (hdn : d ≤ n)
    (ha : m*d = n*a+b) (hb : b < n) (y : Fin n) :
    ((univ : Finset (Fin m)).filter (fun x => slot n d x.val y.val)).card =
      a + (if y.val < b then 1 else 0) := by
  classical
  let K := a + (if y.val < b then 1 else 0)
  have hB (j : ℕ) : n*j+y.val < m*d ↔ j < K := by
    rw [ha]; exact slot_bound n a b y.val j hn hb y.isLt
  let f (j : Fin K) : Fin m :=
    ⟨(n*j.val+y.val)/d, (Nat.div_lt_iff_lt_mul hd).mpr ((hB j.val).mpr j.isLt)⟩
  have hf (j : Fin K) : (f j).val*d+((n*j.val+y.val) % d) = n*j.val+y.val := by
    exact (by simpa [f, Nat.mul_comm] using Nat.div_add_mod (n*j.val+y.val) d)
  rw [show a + (if y.val < b then 1 else 0) = K from rfl, ← Fintype.card_fin K, ← Finset.card_univ]
  symm
  apply Finset.card_bij (fun j _ => f j)
  · intro j hj
    apply mem_filter.mpr
    refine ⟨mem_univ _,⟨⟨(n*j.val+y.val) % d,Nat.mod_lt _ hd⟩,?_⟩⟩
    rw [hf,Nat.mul_add_mod,Nat.mod_eq_of_lt y.isLt]
  · intro i hi j hj he
    have hu := hf i
    have hv := hf j
    have hm (k : Fin K) : ((f k).val*d+((n*k.val+y.val) % d)) % n = y.val := by
      rw [hf,Nat.mul_add_mod,Nat.mod_eq_of_lt y.isLt]
    let ei : Fin d := ⟨(n*i.val+y.val) % d,Nat.mod_lt _ hd⟩
    let ej : Fin d := ⟨(n*j.val+y.val) % d,Nat.mod_lt _ hd⟩
    have hs : ei = ej := by
      apply slot_index_unique n d (f i).val hdn
      change ((f i).val*d+((n*i.val+y.val) % d)) % n =
        ((f i).val*d+((n*j.val+y.val) % d)) % n
      nth_rw 2 [he]
      rw [hm,hm]
    have hsval : (n*i.val+y.val) % d = (n*j.val+y.val) % d := congrArg Fin.val hs
    rw [he, hsval] at hu
    have hmul : n*i.val = n*j.val := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hn hmul)
  · intro x hx
    obtain ⟨i, hi⟩ := (mem_filter.mp hx).2
    let X := x.val*d+i.val
    have hX : X < m*d := by
      have hle := Nat.mul_le_mul_right d (Nat.succ_le_of_lt x.isLt)
      rw [Nat.succ_mul] at hle
      have := i.isLt
      dsimp [X]
      omega
    have eq : n*(X/n)+y.val = X := by
      have h := Nat.div_add_mod X n
      change X % n = y.val at hi
      rwa [hi] at h
    let j : Fin K := ⟨X/n, (hB _).mp (by rwa [eq])⟩
    refine ⟨j,mem_univ _,Fin.ext ?_⟩
    change (n*(X/n)+y.val)/d = x.val
    rw [eq]
    change (x.val*d+i.val)/d = x.val
    rw [Nat.mul_comm x.val d, Nat.add_comm (d*x.val), Nat.add_mul_div_left _ _ hd,
      Nat.div_eq_of_lt i.isLt, Nat.zero_add]

private def size : Cls → ℕ :=
  ![3600,3600,3600,182399000000,91200,182399,182398715601,18000,34800,42000,18000,34800,42000]

private abbrev Tv := Σ i : Cls, Fin (size i)

private abbrev halfOrder : ℕ := 182399094800
private abbrev shortfall : ℕ := 42571977600

private def slotLow (i j : ℕ) (x y : ℕ) : Prop :=
  match i, j with
  | 3, 5 => slot 182399 91200 x y
  | 5, 6 => slot 182398715601 91198624401 x y
  | 7, 9 | 10, 12 => slot 42000 25200 x y
  | _, _ => False

private def freeR (i j : Cls) (x y : ℕ) : Prop :=
  if i = j then False else
  if i < j then slotLow i.val j.val x y else slotLow j.val i.val y x

private def blockR (i j : Cls) (x y : ℕ) : Prop :=
  if (redMask i).testBit j.val then True else
  if (freeMask i).testBit j.val then freeR i j x y else False

private noncomputable def colorR (a b : Tv) : Bool := by
  classical
  exact decide (a ≠ b ∧ blockR a.1 b.1 a.2.val b.2.val)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem red_mask_sym (i j : Cls) :
    (redMask i).testBit j.val = (redMask j).testBit i.val := by
  have hh : ∀ i j : Cls, (redMask i).testBit j.val = (redMask j).testBit i.val := by decide +kernel
  exact hh i j

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem free_mask_sym (i j : Cls) :
    (freeMask i).testBit j.val = (freeMask j).testBit i.val := by
  have hh : ∀ i j : Cls, (freeMask i).testBit j.val = (freeMask j).testBit i.val := by decide +kernel
  exact hh i j

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem free_color_sym (i j : Cls) (x y : ℕ) : freeR i j x y ↔ freeR j i y x := by
  obtain h|h|h := lt_trichotomy i j
  · simp [freeR,h,h.ne,h.ne.symm,h.not_gt]
  · simp [freeR,h]
  · simp [freeR,h,h.ne,h.ne.symm,h.not_gt]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem color_sym (a b : Tv) : colorR a b = colorR b a := by
  classical
  unfold colorR blockR
  rw [red_mask_sym a.1 b.1, free_mask_sym a.1 b.1]
  simp only [decide_eq_decide]
  rw [propext (show a ≠ b ↔ b ≠ a from ne_comm), propext (free_color_sym a.1 b.1 _ _)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem color_diag (a : Tv) : colorR a a = false := by
  classical
  simp [colorR]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem color_valid (a b : Tv) (hab : a ≠ b) :
    colorR a b ∈ colors a.1 b.1 := by
  classical
  by_cases h : (redMask a.1).testBit b.1.val = true
  · simp [colors, colorR, blockR, h, hab]
  have hr : (redMask a.1).testBit b.1.val = false := (Bool.not_eq_true _).mp h
  by_cases hh : (freeMask a.1).testBit b.1.val = true
  · cases colorR a b <;> simp [colors, hr, hh]
  have hf : (freeMask a.1).testBit b.1.val = false := (Bool.not_eq_true _).mp hh
  simp [colors, colorR, blockR, hr, hf]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem order_Tv : Fintype.card Tv = 2*halfOrder := by
  rw [Fintype.card_sigma]
  norm_num [halfOrder, size, Fin.sum_univ_succ]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem class_Tv (i : Cls) :
    ((univ : Finset Tv).filter (fun a => a.1 = i)).card = size i := by
  suffices H : (univ : Finset (Fin (size i))).card =
      ((univ : Finset Tv).filter (fun a => a.1 = i)).card by simpa using H.symm
  apply Finset.card_bij (fun z _ => ⟨i,z⟩)
  · simp
  · intro a ha b hb e
    exact eq_of_heq (Sigma.mk.inj_iff.mp e).2
  · rintro ⟨j,y⟩ hy
    have hji : j = i := (mem_filter.mp hy).2
    subst j
    exact ⟨y,mem_univ _,rfl⟩

private noncomputable def rawNbr (a : Tv) : Finset Tv := by
  classical
  exact univ.filter (fun b => blockR a.1 b.1 a.2.val b.2.val)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem nbr_eq (a : Tv) : redNeigh colorR a = (rawNbr a).erase a := by
  classical
  ext b
  simp [redNeigh, rawNbr, colorR, and_comm, ne_comm]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem raw_card (i : Cls) (x : Fin (size i)) :
    (rawNbr ⟨i,x⟩).card = ∑ j : Cls,
      ((univ : Finset (Fin (size j))).filter
        (fun (y : Fin (size j)) => blockR i j x.val y.val)).card := by
  classical
  simp only [rawNbr, Finset.card_filter]
  exact Fintype.sum_sigma _

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem YQrow (x : ℕ) :
    ((univ : Finset (Fin 182399)).filter (fun y => slot 182399 91200 x y.val)).card = 91200 :=
  row_slots _ _ _ (by decide) (by decide)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem YQcol (y : Fin 182399) :
    ((univ : Finset (Fin 182399000000)).filter (fun x => slot 182399 91200 x.val y.val)).card =
      91200000000 := by
  have h := column_slots 182399000000 182399 91200 91200000000 0
    (by decide) (by decide) (by decide) (by decide) (by decide) y
  simpa using h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem QSrow (x : ℕ) :
    ((univ : Finset (Fin 182398715601)).filter
      (fun y => slot 182398715601 91198624401 x y.val)).card = 91198624401 :=
  row_slots _ _ _ (by decide) (by decide)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem QScol (y : Fin 182398715601) :
    ((univ : Finset (Fin 182399)).filter
      (fun x => slot 182398715601 91198624401 x.val y.val)).card =
      91198 + (if y.val < 139826738001 then 1 else 0) :=
  column_slots 182399 182398715601 91198624401 91198 139826738001
    (by decide) (by decide) (by decide) (by decide) (by decide) y

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem UZrow (x : ℕ) :
    ((univ : Finset (Fin 42000)).filter (fun y => slot 42000 25200 x y.val)).card = 25200 :=
  row_slots _ _ _ (by decide) (by decide)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem UZcol (y : Fin 42000) :
    ((univ : Finset (Fin 18000)).filter (fun x => slot 42000 25200 x.val y.val)).card = 10800 := by
  have h := column_slots 18000 42000 25200 10800 0
    (by decide) (by decide) (by decide) (by decide) (by decide) y
  simpa using h

private def flaw (a : Tv) : Prop := a.1 = 6 ∧ 139826738001 ≤ a.2.val

private noncomputable def targetDeg (a : Tv) : ℕ :=
  if flaw a then halfOrder-2 else
  if a.1.val < 4 ∨ a.1 = 5 ∨ a.1 = 6 then halfOrder-1 else halfOrder






set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem sum13 (f : Cls → ℕ) :
    (∑ j, f j) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 +
      f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  simp [Fin.sum_univ_succ, Nat.add_assoc]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem raw_0 (x : Fin (size 0)) :
    (rawNbr ⟨(0 : Cls),x⟩).card = 182399094800 := by
  classical
  rw [raw_card, sum13]
  have c0 : ((univ : Finset (Fin (size 0))).filter
      (fun y => blockR 0 0 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 0)) : blockR 0 0 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c1 : ((univ : Finset (Fin (size 1))).filter
      (fun y => blockR 0 1 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 1)) : blockR 0 1 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c2 : ((univ : Finset (Fin (size 2))).filter
      (fun y => blockR 0 2 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 2)) : blockR 0 2 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c3 : ((univ : Finset (Fin (size 3))).filter
      (fun y => blockR 0 3 x.val y.val)).card = 182399000000 := by
    have hp (y : Fin (size 3)) : blockR 0 3 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c4 : ((univ : Finset (Fin (size 4))).filter
      (fun y => blockR 0 4 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 4)) : blockR 0 4 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c5 : ((univ : Finset (Fin (size 5))).filter
      (fun y => blockR 0 5 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 5)) : blockR 0 5 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c6 : ((univ : Finset (Fin (size 6))).filter
      (fun y => blockR 0 6 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 6)) : blockR 0 6 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c7 : ((univ : Finset (Fin (size 7))).filter
      (fun y => blockR 0 7 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 7)) : blockR 0 7 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c8 : ((univ : Finset (Fin (size 8))).filter
      (fun y => blockR 0 8 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 8)) : blockR 0 8 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c9 : ((univ : Finset (Fin (size 9))).filter
      (fun y => blockR 0 9 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 9)) : blockR 0 9 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c10 : ((univ : Finset (Fin (size 10))).filter
      (fun y => blockR 0 10 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 10)) : blockR 0 10 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c11 : ((univ : Finset (Fin (size 11))).filter
      (fun y => blockR 0 11 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 11)) : blockR 0 11 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c12 : ((univ : Finset (Fin (size 12))).filter
      (fun y => blockR 0 12 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 12)) : blockR 0 12 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem deg_0 (x : Fin (size 0)) :
    (redNeigh colorR ⟨(0 : Cls),x⟩).card = targetDeg ⟨(0 : Cls),x⟩ := by
  classical
  rw [nbr_eq]
  have hx : ⟨(0 : Cls),x⟩ ∈ rawNbr ⟨(0 : Cls),x⟩ := by
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    change blockR 0 0 x.val x.val
    norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
      Fin.ext_iff, Fin.lt_def]
  rw [card_erase_of_mem hx, raw_0]
  norm_num [targetDeg, flaw, halfOrder, Fin.ext_iff]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem raw_1 (x : Fin (size 1)) :
    (rawNbr ⟨(1 : Cls),x⟩).card = 182399094800 := by
  classical
  rw [raw_card, sum13]
  have c0 : ((univ : Finset (Fin (size 0))).filter
      (fun y => blockR 1 0 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 0)) : blockR 1 0 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c1 : ((univ : Finset (Fin (size 1))).filter
      (fun y => blockR 1 1 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 1)) : blockR 1 1 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c2 : ((univ : Finset (Fin (size 2))).filter
      (fun y => blockR 1 2 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 2)) : blockR 1 2 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c3 : ((univ : Finset (Fin (size 3))).filter
      (fun y => blockR 1 3 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 3)) : blockR 1 3 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c4 : ((univ : Finset (Fin (size 4))).filter
      (fun y => blockR 1 4 x.val y.val)).card = 91200 := by
    have hp (y : Fin (size 4)) : blockR 1 4 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c5 : ((univ : Finset (Fin (size 5))).filter
      (fun y => blockR 1 5 x.val y.val)).card = 182399 := by
    have hp (y : Fin (size 5)) : blockR 1 5 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c6 : ((univ : Finset (Fin (size 6))).filter
      (fun y => blockR 1 6 x.val y.val)).card = 182398715601 := by
    have hp (y : Fin (size 6)) : blockR 1 6 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c7 : ((univ : Finset (Fin (size 7))).filter
      (fun y => blockR 1 7 x.val y.val)).card = 18000 := by
    have hp (y : Fin (size 7)) : blockR 1 7 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c8 : ((univ : Finset (Fin (size 8))).filter
      (fun y => blockR 1 8 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 8)) : blockR 1 8 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c9 : ((univ : Finset (Fin (size 9))).filter
      (fun y => blockR 1 9 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 9)) : blockR 1 9 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c10 : ((univ : Finset (Fin (size 10))).filter
      (fun y => blockR 1 10 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 10)) : blockR 1 10 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c11 : ((univ : Finset (Fin (size 11))).filter
      (fun y => blockR 1 11 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 11)) : blockR 1 11 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c12 : ((univ : Finset (Fin (size 12))).filter
      (fun y => blockR 1 12 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 12)) : blockR 1 12 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem deg_1 (x : Fin (size 1)) :
    (redNeigh colorR ⟨(1 : Cls),x⟩).card = targetDeg ⟨(1 : Cls),x⟩ := by
  classical
  rw [nbr_eq]
  have hx : ⟨(1 : Cls),x⟩ ∈ rawNbr ⟨(1 : Cls),x⟩ := by
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    change blockR 1 1 x.val x.val
    norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
      Fin.ext_iff, Fin.lt_def]
  rw [card_erase_of_mem hx, raw_1]
  norm_num [targetDeg, flaw, halfOrder, Fin.ext_iff]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem raw_2 (x : Fin (size 2)) :
    (rawNbr ⟨(2 : Cls),x⟩).card = 182399094800 := by
  classical
  rw [raw_card, sum13]
  have c0 : ((univ : Finset (Fin (size 0))).filter
      (fun y => blockR 2 0 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 0)) : blockR 2 0 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c1 : ((univ : Finset (Fin (size 1))).filter
      (fun y => blockR 2 1 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 1)) : blockR 2 1 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c2 : ((univ : Finset (Fin (size 2))).filter
      (fun y => blockR 2 2 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 2)) : blockR 2 2 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c3 : ((univ : Finset (Fin (size 3))).filter
      (fun y => blockR 2 3 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 3)) : blockR 2 3 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c4 : ((univ : Finset (Fin (size 4))).filter
      (fun y => blockR 2 4 x.val y.val)).card = 91200 := by
    have hp (y : Fin (size 4)) : blockR 2 4 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c5 : ((univ : Finset (Fin (size 5))).filter
      (fun y => blockR 2 5 x.val y.val)).card = 182399 := by
    have hp (y : Fin (size 5)) : blockR 2 5 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c6 : ((univ : Finset (Fin (size 6))).filter
      (fun y => blockR 2 6 x.val y.val)).card = 182398715601 := by
    have hp (y : Fin (size 6)) : blockR 2 6 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c7 : ((univ : Finset (Fin (size 7))).filter
      (fun y => blockR 2 7 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 7)) : blockR 2 7 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c8 : ((univ : Finset (Fin (size 8))).filter
      (fun y => blockR 2 8 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 8)) : blockR 2 8 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c9 : ((univ : Finset (Fin (size 9))).filter
      (fun y => blockR 2 9 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 9)) : blockR 2 9 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c10 : ((univ : Finset (Fin (size 10))).filter
      (fun y => blockR 2 10 x.val y.val)).card = 18000 := by
    have hp (y : Fin (size 10)) : blockR 2 10 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c11 : ((univ : Finset (Fin (size 11))).filter
      (fun y => blockR 2 11 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 11)) : blockR 2 11 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c12 : ((univ : Finset (Fin (size 12))).filter
      (fun y => blockR 2 12 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 12)) : blockR 2 12 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem deg_2 (x : Fin (size 2)) :
    (redNeigh colorR ⟨(2 : Cls),x⟩).card = targetDeg ⟨(2 : Cls),x⟩ := by
  classical
  rw [nbr_eq]
  have hx : ⟨(2 : Cls),x⟩ ∈ rawNbr ⟨(2 : Cls),x⟩ := by
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    change blockR 2 2 x.val x.val
    norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
      Fin.ext_iff, Fin.lt_def]
  rw [card_erase_of_mem hx, raw_2]
  norm_num [targetDeg, flaw, halfOrder, Fin.ext_iff]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem raw_3 (x : Fin (size 3)) :
    (rawNbr ⟨(3 : Cls),x⟩).card = 182399094800 := by
  classical
  rw [raw_card, sum13]
  have c0 : ((univ : Finset (Fin (size 0))).filter
      (fun y => blockR 3 0 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 0)) : blockR 3 0 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c1 : ((univ : Finset (Fin (size 1))).filter
      (fun y => blockR 3 1 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 1)) : blockR 3 1 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c2 : ((univ : Finset (Fin (size 2))).filter
      (fun y => blockR 3 2 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 2)) : blockR 3 2 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c3 : ((univ : Finset (Fin (size 3))).filter
      (fun y => blockR 3 3 x.val y.val)).card = 182399000000 := by
    have hp (y : Fin (size 3)) : blockR 3 3 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c4 : ((univ : Finset (Fin (size 4))).filter
      (fun y => blockR 3 4 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 4)) : blockR 3 4 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c5 : ((univ : Finset (Fin (size 5))).filter
      (fun y => blockR 3 5 x.val y.val)).card = 91200 := by
    have hp (y : Fin (size 5)) : blockR 3 5 x.val y.val ↔ slot 182399 91200 x.val y.val := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    exact YQrow x.val
  have c6 : ((univ : Finset (Fin (size 6))).filter
      (fun y => blockR 3 6 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 6)) : blockR 3 6 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c7 : ((univ : Finset (Fin (size 7))).filter
      (fun y => blockR 3 7 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 7)) : blockR 3 7 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c8 : ((univ : Finset (Fin (size 8))).filter
      (fun y => blockR 3 8 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 8)) : blockR 3 8 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c9 : ((univ : Finset (Fin (size 9))).filter
      (fun y => blockR 3 9 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 9)) : blockR 3 9 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c10 : ((univ : Finset (Fin (size 10))).filter
      (fun y => blockR 3 10 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 10)) : blockR 3 10 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c11 : ((univ : Finset (Fin (size 11))).filter
      (fun y => blockR 3 11 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 11)) : blockR 3 11 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c12 : ((univ : Finset (Fin (size 12))).filter
      (fun y => blockR 3 12 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 12)) : blockR 3 12 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem deg_3 (x : Fin (size 3)) :
    (redNeigh colorR ⟨(3 : Cls),x⟩).card = targetDeg ⟨(3 : Cls),x⟩ := by
  classical
  rw [nbr_eq]
  have hx : ⟨(3 : Cls),x⟩ ∈ rawNbr ⟨(3 : Cls),x⟩ := by
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    change blockR 3 3 x.val x.val
    norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
      Fin.ext_iff, Fin.lt_def]
  rw [card_erase_of_mem hx, raw_3]
  norm_num [targetDeg, flaw, halfOrder, Fin.ext_iff]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem raw_4 (x : Fin (size 4)) :
    (rawNbr ⟨(4 : Cls),x⟩).card = 182399094800 := by
  classical
  rw [raw_card, sum13]
  have c0 : ((univ : Finset (Fin (size 0))).filter
      (fun y => blockR 4 0 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 0)) : blockR 4 0 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c1 : ((univ : Finset (Fin (size 1))).filter
      (fun y => blockR 4 1 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 1)) : blockR 4 1 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c2 : ((univ : Finset (Fin (size 2))).filter
      (fun y => blockR 4 2 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 2)) : blockR 4 2 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c3 : ((univ : Finset (Fin (size 3))).filter
      (fun y => blockR 4 3 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 3)) : blockR 4 3 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c4 : ((univ : Finset (Fin (size 4))).filter
      (fun y => blockR 4 4 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 4)) : blockR 4 4 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c5 : ((univ : Finset (Fin (size 5))).filter
      (fun y => blockR 4 5 x.val y.val)).card = 182399 := by
    have hp (y : Fin (size 5)) : blockR 4 5 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c6 : ((univ : Finset (Fin (size 6))).filter
      (fun y => blockR 4 6 x.val y.val)).card = 182398715601 := by
    have hp (y : Fin (size 6)) : blockR 4 6 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c7 : ((univ : Finset (Fin (size 7))).filter
      (fun y => blockR 4 7 x.val y.val)).card = 18000 := by
    have hp (y : Fin (size 7)) : blockR 4 7 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c8 : ((univ : Finset (Fin (size 8))).filter
      (fun y => blockR 4 8 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 8)) : blockR 4 8 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c9 : ((univ : Finset (Fin (size 9))).filter
      (fun y => blockR 4 9 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 9)) : blockR 4 9 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c10 : ((univ : Finset (Fin (size 10))).filter
      (fun y => blockR 4 10 x.val y.val)).card = 18000 := by
    have hp (y : Fin (size 10)) : blockR 4 10 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c11 : ((univ : Finset (Fin (size 11))).filter
      (fun y => blockR 4 11 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 11)) : blockR 4 11 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c12 : ((univ : Finset (Fin (size 12))).filter
      (fun y => blockR 4 12 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 12)) : blockR 4 12 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem deg_4 (x : Fin (size 4)) :
    (redNeigh colorR ⟨(4 : Cls),x⟩).card = targetDeg ⟨(4 : Cls),x⟩ := by
  classical
  rw [nbr_eq]
  have hx : ⟨(4 : Cls),x⟩ ∉ rawNbr ⟨(4 : Cls),x⟩ := by
    intro h; have hh := (mem_filter.mp h).2
    change blockR 4 4 x.val x.val at hh
    norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
      Fin.ext_iff, Fin.lt_def] at hh
  rw [Finset.erase_eq_self.mpr hx, raw_4]
  norm_num [targetDeg, flaw, halfOrder, Fin.ext_iff]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem raw_5 (x : Fin (size 5)) :
    (rawNbr ⟨(5 : Cls),x⟩).card = 182399094800 := by
  classical
  rw [raw_card, sum13]
  have c0 : ((univ : Finset (Fin (size 0))).filter
      (fun y => blockR 5 0 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 0)) : blockR 5 0 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c1 : ((univ : Finset (Fin (size 1))).filter
      (fun y => blockR 5 1 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 1)) : blockR 5 1 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c2 : ((univ : Finset (Fin (size 2))).filter
      (fun y => blockR 5 2 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 2)) : blockR 5 2 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c3 : ((univ : Finset (Fin (size 3))).filter
      (fun y => blockR 5 3 x.val y.val)).card = 91200000000 := by
    have hp (y : Fin (size 3)) : blockR 5 3 x.val y.val ↔ slot 182399 91200 y.val x.val := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    exact YQcol x
  have c4 : ((univ : Finset (Fin (size 4))).filter
      (fun y => blockR 5 4 x.val y.val)).card = 91200 := by
    have hp (y : Fin (size 4)) : blockR 5 4 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c5 : ((univ : Finset (Fin (size 5))).filter
      (fun y => blockR 5 5 x.val y.val)).card = 182399 := by
    have hp (y : Fin (size 5)) : blockR 5 5 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c6 : ((univ : Finset (Fin (size 6))).filter
      (fun y => blockR 5 6 x.val y.val)).card = 91198624401 := by
    have hp (y : Fin (size 6)) : blockR 5 6 x.val y.val ↔ slot 182398715601 91198624401 x.val y.val := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    exact QSrow x.val
  have c7 : ((univ : Finset (Fin (size 7))).filter
      (fun y => blockR 5 7 x.val y.val)).card = 18000 := by
    have hp (y : Fin (size 7)) : blockR 5 7 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c8 : ((univ : Finset (Fin (size 8))).filter
      (fun y => blockR 5 8 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 8)) : blockR 5 8 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c9 : ((univ : Finset (Fin (size 9))).filter
      (fun y => blockR 5 9 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 9)) : blockR 5 9 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c10 : ((univ : Finset (Fin (size 10))).filter
      (fun y => blockR 5 10 x.val y.val)).card = 18000 := by
    have hp (y : Fin (size 10)) : blockR 5 10 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c11 : ((univ : Finset (Fin (size 11))).filter
      (fun y => blockR 5 11 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 11)) : blockR 5 11 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c12 : ((univ : Finset (Fin (size 12))).filter
      (fun y => blockR 5 12 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 12)) : blockR 5 12 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem deg_5 (x : Fin (size 5)) :
    (redNeigh colorR ⟨(5 : Cls),x⟩).card = targetDeg ⟨(5 : Cls),x⟩ := by
  classical
  rw [nbr_eq]
  have hx : ⟨(5 : Cls),x⟩ ∈ rawNbr ⟨(5 : Cls),x⟩ := by
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    change blockR 5 5 x.val x.val
    norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
      Fin.ext_iff, Fin.lt_def]
  rw [card_erase_of_mem hx, raw_5]
  norm_num [targetDeg, flaw, halfOrder, Fin.ext_iff]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem raw_6 (x : Fin (size 6)) :
    (rawNbr ⟨(6 : Cls),x⟩).card = 182399094799 + (if x.val < 139826738001 then 1 else 0) := by
  classical
  rw [raw_card, sum13]
  have c0 : ((univ : Finset (Fin (size 0))).filter
      (fun y => blockR 6 0 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 0)) : blockR 6 0 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c1 : ((univ : Finset (Fin (size 1))).filter
      (fun y => blockR 6 1 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 1)) : blockR 6 1 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c2 : ((univ : Finset (Fin (size 2))).filter
      (fun y => blockR 6 2 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 2)) : blockR 6 2 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c3 : ((univ : Finset (Fin (size 3))).filter
      (fun y => blockR 6 3 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 3)) : blockR 6 3 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c4 : ((univ : Finset (Fin (size 4))).filter
      (fun y => blockR 6 4 x.val y.val)).card = 91200 := by
    have hp (y : Fin (size 4)) : blockR 6 4 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c5 : ((univ : Finset (Fin (size 5))).filter
      (fun y => blockR 6 5 x.val y.val)).card = 91198 + (if x.val < 139826738001 then 1 else 0) := by
    have hp (y : Fin (size 5)) : blockR 6 5 x.val y.val ↔ slot 182398715601 91198624401 y.val x.val := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    exact QScol x
  have c6 : ((univ : Finset (Fin (size 6))).filter
      (fun y => blockR 6 6 x.val y.val)).card = 182398715601 := by
    have hp (y : Fin (size 6)) : blockR 6 6 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c7 : ((univ : Finset (Fin (size 7))).filter
      (fun y => blockR 6 7 x.val y.val)).card = 18000 := by
    have hp (y : Fin (size 7)) : blockR 6 7 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c8 : ((univ : Finset (Fin (size 8))).filter
      (fun y => blockR 6 8 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 8)) : blockR 6 8 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c9 : ((univ : Finset (Fin (size 9))).filter
      (fun y => blockR 6 9 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 9)) : blockR 6 9 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c10 : ((univ : Finset (Fin (size 10))).filter
      (fun y => blockR 6 10 x.val y.val)).card = 18000 := by
    have hp (y : Fin (size 10)) : blockR 6 10 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c11 : ((univ : Finset (Fin (size 11))).filter
      (fun y => blockR 6 11 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 11)) : blockR 6 11 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c12 : ((univ : Finset (Fin (size 12))).filter
      (fun y => blockR 6 12 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 12)) : blockR 6 12 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12] <;> (split <;> rfl)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem deg_6 (x : Fin (size 6)) :
    (redNeigh colorR ⟨(6 : Cls),x⟩).card = targetDeg ⟨(6 : Cls),x⟩ := by
  classical
  rw [nbr_eq]
  have hx : ⟨(6 : Cls),x⟩ ∈ rawNbr ⟨(6 : Cls),x⟩ := by
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    change blockR 6 6 x.val x.val
    norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
      Fin.ext_iff, Fin.lt_def]
  rw [card_erase_of_mem hx, raw_6]
  by_cases h : x.val < 139826738001
  · have hn : ¬ 139826738001 ≤ x.val := by omega
    norm_num [targetDeg, flaw, halfOrder, h, hn]
  · have hn : 139826738001 ≤ x.val := by omega
    norm_num [targetDeg, flaw, halfOrder, h, hn]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem raw_7 (x : Fin (size 7)) :
    (rawNbr ⟨(7 : Cls),x⟩).card = 182399094800 := by
  classical
  rw [raw_card, sum13]
  have c0 : ((univ : Finset (Fin (size 0))).filter
      (fun y => blockR 7 0 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 0)) : blockR 7 0 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c1 : ((univ : Finset (Fin (size 1))).filter
      (fun y => blockR 7 1 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 1)) : blockR 7 1 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c2 : ((univ : Finset (Fin (size 2))).filter
      (fun y => blockR 7 2 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 2)) : blockR 7 2 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c3 : ((univ : Finset (Fin (size 3))).filter
      (fun y => blockR 7 3 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 3)) : blockR 7 3 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c4 : ((univ : Finset (Fin (size 4))).filter
      (fun y => blockR 7 4 x.val y.val)).card = 91200 := by
    have hp (y : Fin (size 4)) : blockR 7 4 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c5 : ((univ : Finset (Fin (size 5))).filter
      (fun y => blockR 7 5 x.val y.val)).card = 182399 := by
    have hp (y : Fin (size 5)) : blockR 7 5 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c6 : ((univ : Finset (Fin (size 6))).filter
      (fun y => blockR 7 6 x.val y.val)).card = 182398715601 := by
    have hp (y : Fin (size 6)) : blockR 7 6 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c7 : ((univ : Finset (Fin (size 7))).filter
      (fun y => blockR 7 7 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 7)) : blockR 7 7 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c8 : ((univ : Finset (Fin (size 8))).filter
      (fun y => blockR 7 8 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 8)) : blockR 7 8 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c9 : ((univ : Finset (Fin (size 9))).filter
      (fun y => blockR 7 9 x.val y.val)).card = 25200 := by
    have hp (y : Fin (size 9)) : blockR 7 9 x.val y.val ↔ slot 42000 25200 x.val y.val := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    exact UZrow x.val
  have c10 : ((univ : Finset (Fin (size 10))).filter
      (fun y => blockR 7 10 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 10)) : blockR 7 10 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c11 : ((univ : Finset (Fin (size 11))).filter
      (fun y => blockR 7 11 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 11)) : blockR 7 11 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c12 : ((univ : Finset (Fin (size 12))).filter
      (fun y => blockR 7 12 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 12)) : blockR 7 12 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem deg_7 (x : Fin (size 7)) :
    (redNeigh colorR ⟨(7 : Cls),x⟩).card = targetDeg ⟨(7 : Cls),x⟩ := by
  classical
  rw [nbr_eq]
  have hx : ⟨(7 : Cls),x⟩ ∉ rawNbr ⟨(7 : Cls),x⟩ := by
    intro h; have hh := (mem_filter.mp h).2
    change blockR 7 7 x.val x.val at hh
    norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
      Fin.ext_iff, Fin.lt_def] at hh
  rw [Finset.erase_eq_self.mpr hx, raw_7]
  norm_num [targetDeg, flaw, halfOrder, Fin.ext_iff]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem raw_8 (x : Fin (size 8)) :
    (rawNbr ⟨(8 : Cls),x⟩).card = 182399094800 := by
  classical
  rw [raw_card, sum13]
  have c0 : ((univ : Finset (Fin (size 0))).filter
      (fun y => blockR 8 0 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 0)) : blockR 8 0 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c1 : ((univ : Finset (Fin (size 1))).filter
      (fun y => blockR 8 1 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 1)) : blockR 8 1 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c2 : ((univ : Finset (Fin (size 2))).filter
      (fun y => blockR 8 2 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 2)) : blockR 8 2 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c3 : ((univ : Finset (Fin (size 3))).filter
      (fun y => blockR 8 3 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 3)) : blockR 8 3 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c4 : ((univ : Finset (Fin (size 4))).filter
      (fun y => blockR 8 4 x.val y.val)).card = 91200 := by
    have hp (y : Fin (size 4)) : blockR 8 4 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c5 : ((univ : Finset (Fin (size 5))).filter
      (fun y => blockR 8 5 x.val y.val)).card = 182399 := by
    have hp (y : Fin (size 5)) : blockR 8 5 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c6 : ((univ : Finset (Fin (size 6))).filter
      (fun y => blockR 8 6 x.val y.val)).card = 182398715601 := by
    have hp (y : Fin (size 6)) : blockR 8 6 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c7 : ((univ : Finset (Fin (size 7))).filter
      (fun y => blockR 8 7 x.val y.val)).card = 18000 := by
    have hp (y : Fin (size 7)) : blockR 8 7 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c8 : ((univ : Finset (Fin (size 8))).filter
      (fun y => blockR 8 8 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 8)) : blockR 8 8 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c9 : ((univ : Finset (Fin (size 9))).filter
      (fun y => blockR 8 9 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 9)) : blockR 8 9 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c10 : ((univ : Finset (Fin (size 10))).filter
      (fun y => blockR 8 10 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 10)) : blockR 8 10 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c11 : ((univ : Finset (Fin (size 11))).filter
      (fun y => blockR 8 11 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 11)) : blockR 8 11 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c12 : ((univ : Finset (Fin (size 12))).filter
      (fun y => blockR 8 12 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 12)) : blockR 8 12 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem deg_8 (x : Fin (size 8)) :
    (redNeigh colorR ⟨(8 : Cls),x⟩).card = targetDeg ⟨(8 : Cls),x⟩ := by
  classical
  rw [nbr_eq]
  have hx : ⟨(8 : Cls),x⟩ ∉ rawNbr ⟨(8 : Cls),x⟩ := by
    intro h; have hh := (mem_filter.mp h).2
    change blockR 8 8 x.val x.val at hh
    norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
      Fin.ext_iff, Fin.lt_def] at hh
  rw [Finset.erase_eq_self.mpr hx, raw_8]
  norm_num [targetDeg, flaw, halfOrder, Fin.ext_iff]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem raw_9 (x : Fin (size 9)) :
    (rawNbr ⟨(9 : Cls),x⟩).card = 182399094800 := by
  classical
  rw [raw_card, sum13]
  have c0 : ((univ : Finset (Fin (size 0))).filter
      (fun y => blockR 9 0 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 0)) : blockR 9 0 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c1 : ((univ : Finset (Fin (size 1))).filter
      (fun y => blockR 9 1 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 1)) : blockR 9 1 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c2 : ((univ : Finset (Fin (size 2))).filter
      (fun y => blockR 9 2 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 2)) : blockR 9 2 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c3 : ((univ : Finset (Fin (size 3))).filter
      (fun y => blockR 9 3 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 3)) : blockR 9 3 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c4 : ((univ : Finset (Fin (size 4))).filter
      (fun y => blockR 9 4 x.val y.val)).card = 91200 := by
    have hp (y : Fin (size 4)) : blockR 9 4 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c5 : ((univ : Finset (Fin (size 5))).filter
      (fun y => blockR 9 5 x.val y.val)).card = 182399 := by
    have hp (y : Fin (size 5)) : blockR 9 5 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c6 : ((univ : Finset (Fin (size 6))).filter
      (fun y => blockR 9 6 x.val y.val)).card = 182398715601 := by
    have hp (y : Fin (size 6)) : blockR 9 6 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c7 : ((univ : Finset (Fin (size 7))).filter
      (fun y => blockR 9 7 x.val y.val)).card = 10800 := by
    have hp (y : Fin (size 7)) : blockR 9 7 x.val y.val ↔ slot 42000 25200 y.val x.val := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    exact UZcol x
  have c8 : ((univ : Finset (Fin (size 8))).filter
      (fun y => blockR 9 8 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 8)) : blockR 9 8 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c9 : ((univ : Finset (Fin (size 9))).filter
      (fun y => blockR 9 9 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 9)) : blockR 9 9 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c10 : ((univ : Finset (Fin (size 10))).filter
      (fun y => blockR 9 10 x.val y.val)).card = 18000 := by
    have hp (y : Fin (size 10)) : blockR 9 10 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c11 : ((univ : Finset (Fin (size 11))).filter
      (fun y => blockR 9 11 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 11)) : blockR 9 11 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c12 : ((univ : Finset (Fin (size 12))).filter
      (fun y => blockR 9 12 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 12)) : blockR 9 12 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem deg_9 (x : Fin (size 9)) :
    (redNeigh colorR ⟨(9 : Cls),x⟩).card = targetDeg ⟨(9 : Cls),x⟩ := by
  classical
  rw [nbr_eq]
  have hx : ⟨(9 : Cls),x⟩ ∉ rawNbr ⟨(9 : Cls),x⟩ := by
    intro h; have hh := (mem_filter.mp h).2
    change blockR 9 9 x.val x.val at hh
    norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
      Fin.ext_iff, Fin.lt_def] at hh
  rw [Finset.erase_eq_self.mpr hx, raw_9]
  norm_num [targetDeg, flaw, halfOrder, Fin.ext_iff]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem raw_10 (x : Fin (size 10)) :
    (rawNbr ⟨(10 : Cls),x⟩).card = 182399094800 := by
  classical
  rw [raw_card, sum13]
  have c0 : ((univ : Finset (Fin (size 0))).filter
      (fun y => blockR 10 0 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 0)) : blockR 10 0 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c1 : ((univ : Finset (Fin (size 1))).filter
      (fun y => blockR 10 1 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 1)) : blockR 10 1 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c2 : ((univ : Finset (Fin (size 2))).filter
      (fun y => blockR 10 2 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 2)) : blockR 10 2 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c3 : ((univ : Finset (Fin (size 3))).filter
      (fun y => blockR 10 3 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 3)) : blockR 10 3 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c4 : ((univ : Finset (Fin (size 4))).filter
      (fun y => blockR 10 4 x.val y.val)).card = 91200 := by
    have hp (y : Fin (size 4)) : blockR 10 4 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c5 : ((univ : Finset (Fin (size 5))).filter
      (fun y => blockR 10 5 x.val y.val)).card = 182399 := by
    have hp (y : Fin (size 5)) : blockR 10 5 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c6 : ((univ : Finset (Fin (size 6))).filter
      (fun y => blockR 10 6 x.val y.val)).card = 182398715601 := by
    have hp (y : Fin (size 6)) : blockR 10 6 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c7 : ((univ : Finset (Fin (size 7))).filter
      (fun y => blockR 10 7 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 7)) : blockR 10 7 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c8 : ((univ : Finset (Fin (size 8))).filter
      (fun y => blockR 10 8 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 8)) : blockR 10 8 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c9 : ((univ : Finset (Fin (size 9))).filter
      (fun y => blockR 10 9 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 9)) : blockR 10 9 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c10 : ((univ : Finset (Fin (size 10))).filter
      (fun y => blockR 10 10 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 10)) : blockR 10 10 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c11 : ((univ : Finset (Fin (size 11))).filter
      (fun y => blockR 10 11 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 11)) : blockR 10 11 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c12 : ((univ : Finset (Fin (size 12))).filter
      (fun y => blockR 10 12 x.val y.val)).card = 25200 := by
    have hp (y : Fin (size 12)) : blockR 10 12 x.val y.val ↔ slot 42000 25200 x.val y.val := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    exact UZrow x.val
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem deg_10 (x : Fin (size 10)) :
    (redNeigh colorR ⟨(10 : Cls),x⟩).card = targetDeg ⟨(10 : Cls),x⟩ := by
  classical
  rw [nbr_eq]
  have hx : ⟨(10 : Cls),x⟩ ∉ rawNbr ⟨(10 : Cls),x⟩ := by
    intro h; have hh := (mem_filter.mp h).2
    change blockR 10 10 x.val x.val at hh
    norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
      Fin.ext_iff, Fin.lt_def] at hh
  rw [Finset.erase_eq_self.mpr hx, raw_10]
  norm_num [targetDeg, flaw, halfOrder, Fin.ext_iff]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem raw_11 (x : Fin (size 11)) :
    (rawNbr ⟨(11 : Cls),x⟩).card = 182399094800 := by
  classical
  rw [raw_card, sum13]
  have c0 : ((univ : Finset (Fin (size 0))).filter
      (fun y => blockR 11 0 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 0)) : blockR 11 0 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c1 : ((univ : Finset (Fin (size 1))).filter
      (fun y => blockR 11 1 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 1)) : blockR 11 1 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c2 : ((univ : Finset (Fin (size 2))).filter
      (fun y => blockR 11 2 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 2)) : blockR 11 2 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c3 : ((univ : Finset (Fin (size 3))).filter
      (fun y => blockR 11 3 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 3)) : blockR 11 3 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c4 : ((univ : Finset (Fin (size 4))).filter
      (fun y => blockR 11 4 x.val y.val)).card = 91200 := by
    have hp (y : Fin (size 4)) : blockR 11 4 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c5 : ((univ : Finset (Fin (size 5))).filter
      (fun y => blockR 11 5 x.val y.val)).card = 182399 := by
    have hp (y : Fin (size 5)) : blockR 11 5 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c6 : ((univ : Finset (Fin (size 6))).filter
      (fun y => blockR 11 6 x.val y.val)).card = 182398715601 := by
    have hp (y : Fin (size 6)) : blockR 11 6 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c7 : ((univ : Finset (Fin (size 7))).filter
      (fun y => blockR 11 7 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 7)) : blockR 11 7 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c8 : ((univ : Finset (Fin (size 8))).filter
      (fun y => blockR 11 8 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 8)) : blockR 11 8 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c9 : ((univ : Finset (Fin (size 9))).filter
      (fun y => blockR 11 9 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 9)) : blockR 11 9 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c10 : ((univ : Finset (Fin (size 10))).filter
      (fun y => blockR 11 10 x.val y.val)).card = 18000 := by
    have hp (y : Fin (size 10)) : blockR 11 10 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c11 : ((univ : Finset (Fin (size 11))).filter
      (fun y => blockR 11 11 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 11)) : blockR 11 11 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c12 : ((univ : Finset (Fin (size 12))).filter
      (fun y => blockR 11 12 x.val y.val)).card = 42000 := by
    have hp (y : Fin (size 12)) : blockR 11 12 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem deg_11 (x : Fin (size 11)) :
    (redNeigh colorR ⟨(11 : Cls),x⟩).card = targetDeg ⟨(11 : Cls),x⟩ := by
  classical
  rw [nbr_eq]
  have hx : ⟨(11 : Cls),x⟩ ∉ rawNbr ⟨(11 : Cls),x⟩ := by
    intro h; have hh := (mem_filter.mp h).2
    change blockR 11 11 x.val x.val at hh
    norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
      Fin.ext_iff, Fin.lt_def] at hh
  rw [Finset.erase_eq_self.mpr hx, raw_11]
  norm_num [targetDeg, flaw, halfOrder, Fin.ext_iff]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem raw_12 (x : Fin (size 12)) :
    (rawNbr ⟨(12 : Cls),x⟩).card = 182399094800 := by
  classical
  rw [raw_card, sum13]
  have c0 : ((univ : Finset (Fin (size 0))).filter
      (fun y => blockR 12 0 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 0)) : blockR 12 0 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c1 : ((univ : Finset (Fin (size 1))).filter
      (fun y => blockR 12 1 x.val y.val)).card = 3600 := by
    have hp (y : Fin (size 1)) : blockR 12 1 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c2 : ((univ : Finset (Fin (size 2))).filter
      (fun y => blockR 12 2 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 2)) : blockR 12 2 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c3 : ((univ : Finset (Fin (size 3))).filter
      (fun y => blockR 12 3 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 3)) : blockR 12 3 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c4 : ((univ : Finset (Fin (size 4))).filter
      (fun y => blockR 12 4 x.val y.val)).card = 91200 := by
    have hp (y : Fin (size 4)) : blockR 12 4 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c5 : ((univ : Finset (Fin (size 5))).filter
      (fun y => blockR 12 5 x.val y.val)).card = 182399 := by
    have hp (y : Fin (size 5)) : blockR 12 5 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c6 : ((univ : Finset (Fin (size 6))).filter
      (fun y => blockR 12 6 x.val y.val)).card = 182398715601 := by
    have hp (y : Fin (size 6)) : blockR 12 6 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c7 : ((univ : Finset (Fin (size 7))).filter
      (fun y => blockR 12 7 x.val y.val)).card = 18000 := by
    have hp (y : Fin (size 7)) : blockR 12 7 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c8 : ((univ : Finset (Fin (size 8))).filter
      (fun y => blockR 12 8 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 8)) : blockR 12 8 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c9 : ((univ : Finset (Fin (size 9))).filter
      (fun y => blockR 12 9 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 9)) : blockR 12 9 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  have c10 : ((univ : Finset (Fin (size 10))).filter
      (fun y => blockR 12 10 x.val y.val)).card = 10800 := by
    have hp (y : Fin (size 10)) : blockR 12 10 x.val y.val ↔ slot 42000 25200 y.val x.val := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    exact UZcol x
  have c11 : ((univ : Finset (Fin (size 11))).filter
      (fun y => blockR 12 11 x.val y.val)).card = 34800 := by
    have hp (y : Fin (size 11)) : blockR 12 11 x.val y.val ↔ True := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; rfl
  have c12 : ((univ : Finset (Fin (size 12))).filter
      (fun y => blockR 12 12 x.val y.val)).card = 0 := by
    have hp (y : Fin (size 12)) : blockR 12 12 x.val y.val ↔ False := by
      norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
        Fin.ext_iff, Fin.lt_def]
    rw [Finset.filter_congr (fun y _ => hp y)]
    simp only [Finset.filter_false, Finset.card_empty]
  rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem deg_12 (x : Fin (size 12)) :
    (redNeigh colorR ⟨(12 : Cls),x⟩).card = targetDeg ⟨(12 : Cls),x⟩ := by
  classical
  rw [nbr_eq]
  have hx : ⟨(12 : Cls),x⟩ ∉ rawNbr ⟨(12 : Cls),x⟩ := by
    intro h; have hh := (mem_filter.mp h).2
    change blockR 12 12 x.val x.val at hh
    norm_num [blockR, freeR, slotLow, redMask, freeMask, Nat.testBit_eq_decide_div_mod_eq,
      Fin.ext_iff, Fin.lt_def] at hh
  rw [Finset.erase_eq_self.mpr hx, raw_12]
  norm_num [targetDeg, flaw, halfOrder, Fin.ext_iff]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem cls_cases (i : Cls) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by
  have h : ∀ j : Cls, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨
      j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by decide +kernel
  exact h i

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem degree_Tv (a : Tv) : (redNeigh colorR a).card = targetDeg a := by
  obtain ⟨i,x⟩ := a
  rcases cls_cases i with h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst i; exact deg_0 x
  · subst i; exact deg_1 x
  · subst i; exact deg_2 x
  · subst i; exact deg_3 x
  · subst i; exact deg_4 x
  · subst i; exact deg_5 x
  · subst i; exact deg_6 x
  · subst i; exact deg_7 x
  · subst i; exact deg_8 x
  · subst i; exact deg_9 x
  · subst i; exact deg_10 x
  · subst i; exact deg_11 x
  · subst i; exact deg_12 x

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem flaw_count :
    ((univ : Finset Tv).filter flaw).card = shortfall := by
  suffices H : (univ : Finset (Fin shortfall)).card =
      ((univ : Finset Tv).filter flaw).card by simpa using H.symm
  have hs : size (6 : Cls) = 182398715601 := rfl
  let f (i : Fin shortfall) : Tv := ⟨6, ⟨139826738001 + i.val, by have hi := i.isLt; change i.val < 42571977600 at hi; change _ < 182398715601; omega⟩⟩
  apply Finset.card_bij (fun i _ => f i)
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _,rfl, by change 139826738001 ≤ 139826738001+a.val; omega⟩
  · intro a ha b hb h
    have hxy : 139826738001 + a.val = 139826738001 + b.val :=
      congrArg (fun z : Tv => z.2.val) h
    exact Fin.ext (by omega)
  · rintro ⟨j,x⟩ h
    have hh : flaw ⟨j,x⟩ := (mem_filter.mp h).2
    obtain ⟨(he : j = 6),hx⟩ := hh
    subst j
    let i : Fin shortfall := ⟨x.val-139826738001, by
      have hl := x.isLt
      change x.val < 182398715601 at hl
      change 139826738001 ≤ x.val at hx
      change _ < 42571977600
      omega⟩
    refine ⟨i,mem_univ _,congrArg (Sigma.mk (6 : Cls)) (Fin.ext ?_)⟩
    change 139826738001+(x.val-139826738001) = x.val
    change 139826738001 ≤ x.val at hx
    omega



set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem degree_goodman_loss {V : Type} [Fintype V]
    (n h : ℕ) (hn : 2 ≤ n) (hV : Fintype.card V = 2*n) (d : V → ℕ) (bad : V → Prop)
    (hloss : (Finset.univ.filter bad).card = h)
    (hb : ∀ a, bad a → d a = n-2) (hg : ∀ a, ¬ bad a → d a = n-1 ∨ d a = n) :
    2*(n*n*(n-1) - h) ≤ ∑ a : V, d a * (2*n-1-d a) := by
  classical
  let loss (a : V) : ℕ := if bad a then 2 else 0
  have term (a : V) : d a * (2*n-1-d a) + loss a = n*(n-1) := by
    by_cases hx : bad a
    · rw [hb a hx, show 2*n-1-(n-2) = n+1 by omega, show loss a = 2 by simp [loss,hx]]
      have hd1 : 1 ≤ n := by omega
      apply Int.ofNat_inj.mp
      push_cast [Nat.cast_sub hd1, Nat.cast_sub hn]
      ring
    · rw [show loss a = 0 by simp [loss,hx], Nat.add_zero]
      rcases hg a hx with hd | hd
      · rw [hd, show 2*n-1-(n-1) = n by omega, mul_comm (n-1)]
      · rw [hd, show 2*n-1-n = n-1 by omega]
  have hs : (∑ a : V, loss a) = 2*h := by
    dsimp [loss]
    rw [← Finset.sum_filter]
    simp [hloss, mul_comm]
  have hsum : (∑ a : V, d a * (2*n-1-d a)) + 2*h = 2*(n*n*(n-1)) := by
    calc
      _ = ∑ a : V, (d a * (2*n-1-d a) + loss a) := by rw [Finset.sum_add_distrib, hs]
      _ = ∑ _a : V, n*(n-1) := Finset.sum_congr rfl (fun a _ => term a)
      _ = _ := by simp [hV, mul_assoc]
  rw [Nat.mul_sub]
  omega

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem degree_total :
    2*(halfOrder*halfOrder*(halfOrder-1) - shortfall) ≤
      ∑ a : Tv, (redNeigh colorR a).card * (2*halfOrder - 1 - (redNeigh colorR a).card) := by
  classical
  refine degree_goodman_loss halfOrder shortfall (by decide) order_Tv
    (fun a => (redNeigh colorR a).card) flaw flaw_count ?_ ?_
  · intro a h
    rw [degree_Tv]
    simp only [targetDeg, ite_eq_left h]
  · intro a h
    rw [degree_Tv]
    simp only [targetDeg, ite_eq_right h]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl

section FinalBridge

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem chooseIdentity (n : ℕ) (hn : 2 ≤ n) :
    (2*n).choose 3 = n*n*(n-1) + 2*n.choose 3 := by
  have base (a : ℕ) (ha : 2 ≤ a) :
      6 * (a.choose 3 : ℤ) = (a : ℤ)*((a : ℤ)-1)*((a : ℤ)-2) := by
    have h2 := Nat.choose_succ_right_eq a 1
    have h3 := Nat.choose_succ_right_eq a 2
    simp only [Nat.reduceAdd, Nat.choose_one_right] at h2 h3
    have h2' : (a.choose 2 : ℤ) * 2 = (a : ℤ)*((a : ℤ)-1) := by
      have hh := congrArg (fun q : ℕ => (q : ℤ)) h2
      push_cast [Nat.cast_sub (show 1 ≤ a by omega)] at hh
      exact hh
    have h3' : (a.choose 3 : ℤ) * 3 = (a.choose 2 : ℤ)*((a : ℤ)-2) := by
      have hh := congrArg (fun q : ℕ => (q : ℤ)) h3
      push_cast [Nat.cast_sub ha] at hh
      exact hh
    calc
      _ = 2*((a.choose 3 : ℤ)*3) := by ring
      _ = (2*(a.choose 2 : ℤ))*((a : ℤ)-2) := by rw [h3']; ring
      _ = _ := by rw [mul_comm 2, h2']
  have h₁ := base n hn
  have h₂ := base (2*n) (by omega)
  push_cast at h₂
  have h : ((2*n).choose 3 : ℤ) = (n : ℤ)*n*((n : ℤ)-1) + 2*(n.choose 3 : ℤ) := by
    have hh : 6*((2*n).choose 3 : ℤ) =
        6*((n : ℤ)*n*((n : ℤ)-1) + 2*(n.choose 3 : ℤ)) := by
      linear_combination h₂ - 2*h₁
    omega
  apply Int.ofNat_inj.mp
  push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
  exact h

private def classFib {V : Type} [Fintype V] (cls : V → Cls) (i : Cls) : Finset V :=
  univ.filter fun v => cls v = i

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem class_card_le_special {V : Type} [Fintype V] [DecidableEq V]
    (cls : V → Cls) :
    let U : Finset (Finset V) := univ.powersetCard 3
    (classFib cls 0).card * ((classFib cls 1).card * (classFib cls 2).card) ≤
        (U.filter (special cls)).card := by
  classical
  intro U
  let A := classFib cls 0 ×ˢ (classFib cls 1 ×ˢ classFib cls 2)
  let f : V × V × V → Finset V := fun p => {p.1,p.2.1,p.2.2}
  have data (a b c : V) (h : (a,b,c) ∈ A) : cls a = 0 ∧ cls b = 1 ∧ cls c = 2 := by
    simpa [A,classFib] using h
  have h01 : (0 : Cls) ≠ 1 := by decide
  have h02 : (0 : Cls) ≠ 2 := by decide
  have h12 : (1 : Cls) ≠ 2 := by decide
  have h : A.card ≤ (U.filter (special cls)).card := by
    apply Finset.card_le_card_of_injOn f
    · rintro ⟨a,b,c⟩ hp
      obtain ⟨ha,hb,hc⟩ := data a b c hp
      have hab : a ≠ b := fun h => h01 (ha.symm.trans ((congrArg cls h).trans hb))
      have hac : a ≠ c := fun h => h02 (ha.symm.trans ((congrArg cls h).trans hc))
      have hbc : b ≠ c := fun h => h12 (hb.symm.trans ((congrArg cls h).trans hc))
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
      · simp [f, card_insert_of_notMem,hab,hac,hbc]
      · simp [f,special,ha,hb,hc]
    · rintro ⟨a,b,c⟩ hp ⟨a',b',c'⟩ hq he
      obtain ⟨ha,hb,hc⟩ := data a b c hp
      obtain ⟨ha',hb',hc'⟩ := data a' b' c' hq
      have hma : a ∈ f (a',b',c') := he ▸ (by simp [f] : a ∈ f (a,b,c))
      have hmb : b ∈ f (a',b',c') := he ▸ (by simp [f] : b ∈ f (a,b,c))
      have hmc : c ∈ f (a',b',c') := he ▸ (by simp [f] : c ∈ f (a,b,c))
      simp only [f, mem_insert, mem_singleton] at hma hmb hmc
      rcases hma with hma|hma|hma <;> rcases hmb with hmb|hmb|hmb <;>
        rcases hmc with hmc|hmc|hmc <;> grind
  simpa only [A, card_product] using h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem special_not_mixed {V : Type} [DecidableEq V]
    (cls : V → Cls) (r : V → V → Bool)
    (hred : ∀ a b, cls a ≠ cls b → cls a ∈ ({0,1,2} : Finset Cls) →
      cls b ∈ ({0,1,2} : Finset Cls) → r a b = true)
    (s : Finset V) (hc : s.card = 3) (hs : special cls s) : ¬ mixed r s := by
  have hcard : (s.image cls).card = s.card := by
    rw [hs, hc]
    decide
  have hinj : Set.InjOn cls ↑s := Finset.injOn_of_card_image_eq hcard
  rintro ⟨a,ha,b,hb,c,hc',hab,hac,hbc,hr,hbl⟩
  have hlab : ∀ x ∈ s, cls x ∈ ({0,1,2} : Finset Cls) := by
    intro x h
    rw [← hs]
    exact Finset.mem_image_of_mem _ h
  have hrc := hred a c (fun h => hac (hinj ha hc' h)) (hlab a ha) (hlab c hc')
  simp_all

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem bridge_small {V : Type} [Fintype V] [DecidableEq V]
    (n h w : ℕ) (hn : 2 ≤ n) (hV : Fintype.card V = 2*n)
    (cls : V → Cls) (r : V → V → Bool)
    (hred : ∀ a b, cls a ≠ cls b → cls a ∈ ({0,1,2} : Finset Cls) →
      cls b ∈ ({0,1,2} : Finset Cls) → r a b = true)
    (h0 : (classFib cls 0).card = w) (h1 : (classFib cls 1).card = w)
    (h2 : (classFib cls 2).card = w) (hh : h < w*(w*w))
    (hm : let U : Finset (Finset V) := univ.powersetCard 3
      n*n*(n-1) ≤ (U.filter (mixed r)).card + h) :
    let U : Finset (Finset V) := univ.powersetCard 3
    let C := U \ (U.filter (fun s => mixed r s ∨ special cls s))
    C.card < 2*n.choose 3 := by
  classical
  intro U C
  let M := U.filter (mixed r)
  let S := U.filter (special cls)
  have hs : w*(w*w) ≤ S.card := by
    simpa [S,U,h0,h1,h2] using class_card_le_special cls
  have hdisj : Disjoint M S := by
    rw [disjoint_left]
    intro s hsM hsS
    obtain ⟨hU,hmix⟩ := mem_filter.mp hsM
    obtain ⟨_,hspec⟩ := mem_filter.mp hsS
    exact special_not_mixed cls r hred s (mem_powersetCard.mp hU).2 hspec hmix
  have hset : U.filter (fun s => mixed r s ∨ special cls s) = M ∪ S := by
    ext s
    simp only [M,S,mem_filter,mem_union]
    tauto
  have hin : M ∪ S ⊆ U := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have count : C.card + (M.card + S.card) = (2*n).choose 3 := by
    rw [show C = U \ (M ∪ S) by simp only [C,hset], ← card_union_of_disjoint hdisj,
      card_sdiff_add_card_eq_card hin]
    simp [U,hV]
  have hc := chooseIdentity n hn
  change n*n*(n-1) ≤ M.card + h at hm
  omega

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem transfer_cover {V : Type} [Fintype V] [DecidableEq V]
    (n : ℕ) (hV : Fintype.card V = 2*n) (C : Finset (Finset V))
    (h3 : C ⊆ (univ : Finset V).powersetCard 3)
    (h5 : ∀ S ∈ (univ : Finset V).powersetCard 5, ∃ e ∈ C, e ⊆ S)
    (h4 : ∀ Q ∈ (univ : Finset V).powersetCard 4, (Q.powersetCard 3 ∩ C).card ≠ 3)
    (hsmall : C.card < 2*n.choose 3) :
    ∃ D : Finset (Finset (Fin (2*n))),
      D ⊆ (univ : Finset (Fin (2*n))).powersetCard 3 ∧
      (∀ S ∈ (univ : Finset (Fin (2*n))).powersetCard 5, ∃ e ∈ D, e ⊆ S) ∧
      (∀ Q ∈ (univ : Finset (Fin (2*n))).powersetCard 4, (Q.powersetCard 3 ∩ D).card ≠ 3) ∧
      D.card < 2*n.choose 3 := by
  let f : V ≃ Fin (2*n) := Fintype.equivOfCardEq (by simpa using hV)
  let g := f.toEmbedding
  let F := (Finset.mapEmbedding g).toEmbedding
  let D := C.map F
  have onto (S : Finset (Fin (2*n))) : ∃ S' : Finset V, S'.map g = S := by
    refine ⟨S.map f.symm.toEmbedding,?_⟩
    ext x
    constructor
    · intro hx
      rcases mem_map.mp hx with ⟨v,hv,hvx⟩
      rcases mem_map.mp hv with ⟨y,hy,hyv⟩
      have he : y = x := by simpa [g,← hyv] using hvx
      simpa only [he] using hy
    · intro hx
      exact mem_map.mpr ⟨f.symm x,mem_map.mpr ⟨x,hx,rfl⟩,f.apply_symm_apply x⟩
  refine ⟨D,?_,?_,?_,by simpa [D] using hsmall⟩
  · intro E hE
    rcases mem_map.mp hE with ⟨e,he,heq⟩
    rw [← heq]
    exact mem_powersetCard.mpr ⟨subset_univ _, by simpa [F] using (mem_powersetCard.mp (h3 he)).2⟩
  · intro S hS
    obtain ⟨S',rfl⟩ := onto S
    obtain ⟨e,he,hsub⟩ := h5 S' (mem_powersetCard.mpr ⟨subset_univ _,by simpa using (mem_powersetCard.mp hS).2⟩)
    exact ⟨e.map g,mem_map.mpr ⟨e,he,rfl⟩,map_subset_map.mpr hsub⟩
  · intro Q hQ
    obtain ⟨Q',rfl⟩ := onto Q
    have hq := h4 Q' (mem_powersetCard.mpr ⟨subset_univ _,by simpa using (mem_powersetCard.mp hQ).2⟩)
    rw [Finset.powersetCard_map, show (Finset.mapEmbedding g).toEmbedding = F from rfl,
      show D = C.map F from rfl, ← Finset.map_inter, Finset.card_map]
    exact hq

end FinalBridge

section FinishTuran

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem red_across_special {V : Type} (cls : V → Cls) (r : V → V → Bool)
    (col : ∀ a b, a ≠ b → r a b ∈ colors (cls a) (cls b)) :
    ∀ a b, cls a ≠ cls b → cls a ∈ ({0,1,2} : Finset Cls) →
      cls b ∈ ({0,1,2} : Finset Cls) → r a b = true := by
  have core : ∀ i j : Cls, i ≠ j → i ∈ ({0,1,2} : Finset Cls) →
      j ∈ ({0,1,2} : Finset Cls) → colors i j = [true] := by decide +kernel
  intro a b hd ha hb
  have h := col a b (fun h => hd (congrArg cls h))
  rw [core _ _ hd ha hb] at h
  simpa using h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
private theorem counter_from_degree_bound {V : Type} [Fintype V] [DecidableEq V]
    (n h w : ℕ) (hn : 2 ≤ n) (hV : Fintype.card V = 2*n)
    (cls : V → Cls) (r : V → V → Bool)
    (sym : ∀ a b, r a b = r b a) (diag : ∀ a, r a a = false)
    (col : ∀ a b, a ≠ b → r a b ∈ colors (cls a) (cls b))
    (h0 : (classFib cls 0).card = w) (h1 : (classFib cls 1).card = w)
    (h2 : (classFib cls 2).card = w) (hh : h < w*(w*w))
    (hgood : 2*(n*n*(n-1) - h) ≤
      ∑ a : V, (redNeigh r a).card * (2*n - 1 - (redNeigh r a).card)) :
    ∃ D : Finset (Finset (Fin (2*n))),
      D ⊆ (univ : Finset (Fin (2*n))).powersetCard 3 ∧
      (∀ S ∈ (univ : Finset (Fin (2*n))).powersetCard 5, ∃ e ∈ D, e ⊆ S) ∧
      (∀ Q ∈ (univ : Finset (Fin (2*n))).powersetCard 4, (Q.powersetCard 3 ∩ D).card ≠ 3) ∧
      D.card < 2*n.choose 3 := by
  classical
  let U : Finset (Finset V) := univ.powersetCard 3
  have hmix : n*n*(n-1) ≤ (U.filter (mixed r)).card + h := by
    have hle := goodman r sym diag
    dsimp at hle
    rw [hV] at hle
    change (∑ a : V, (redNeigh r a).card * (2*n - 1 - (redNeigh r a).card)) ≤
      2*(U.filter (mixed r)).card at hle
    omega
  have hsmall := bridge_small n h w hn hV cls r (red_across_special cls r col) h0 h1 h2 hh hmix
  dsimp at hsmall
  have he : tCover cls r = U \ (U.filter fun s => mixed r s ∨ special cls s) := by
    ext e
    simp only [U, tCover, mem_filter, mem_sdiff]
    tauto
  apply transfer_cover n hV (tCover cls r)
  · intro e he
    exact (mem_filter.mp he).1
  · intro S hS
    exact local5 cls r sym col S (mem_powersetCard.mp hS).2
  · intro Q hQ
    exact local4 cls r sym col Q (mem_powersetCard.mp hQ).2
  · rw [he]
    exact hsmall

end FinishTuran

/-
A finite counterexample from the 13-class construction of Jie Ma and Ziyuan Zhao,
Turán's conjecture for complete 3-uniform hypergraphs is false,
arXiv:2612.29241, Sect. 2.1. The free bipartite blocks are specialized here
deterministically, by cyclically distributing a constant number of slots from
each row. The resulting degree losses are counted exactly before adding the
complete 3-partite hypergraph on the first three classes.
-/
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem Conjectures.Cuts.Refute95d5d7f9e06a48230a28a516 : ¬ (by
  classical
  exact
    ∀ (n : ℕ) (C : Finset (Finset (Fin (2 * n)))),
      C ⊆ (Finset.univ : Finset (Fin (2 * n))).powersetCard 3 →
      (∀ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard 5, ∃ e ∈ C, e ⊆ S) →
      (∀ Q ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard 4, (Q.powersetCard 3 ∩ C).card ≠ 3) →
      2 * n.choose 3 ≤ C.card) := by
  classical
  intro h
  obtain ⟨C,h3,h5,h4,hs⟩ :=
    counter_from_degree_bound halfOrder shortfall 3600 (by decide) order_Tv
      (fun a : Tv => a.1) colorR color_sym color_diag color_valid
      (class_Tv 0) (class_Tv 1) (class_Tv 2) (by decide) degree_total
  exact (not_le_of_gt hs) (h halfOrder C h3 h5 h4)
