import Conjectures.Cuts.Refute1a1d1470d972e58b27792078.Colors

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from dango1997, Goldbach Conjectures.Cuts.Refute95d5d7f9e06a48230a28a516
-- (commit d4664dbc5488150a6a9c23c28d1ebe03d209e3f7), based on the construction
-- of Jie Ma and Ziyuan Zhao. The color on a loop is kept for cloning.
namespace ScarLift
def check5 (a b c d e : Cls) : Bool :=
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
theorem pattern5 (a : Cls) :
    ∀ b : Cls, a ≤ b → ∀ c : Cls, b ≤ c → ∀ d : Cls, c ≤ d →
    ∀ e : Cls, d ≤ e → check5 a b c d e = true := by
  fin_cases a <;> decide +kernel


section Local
variable {V : Type} [DecidableEq V] (cls : V → Cls) (r : V → V → Bool)
variable (sym : ∀ a b, r a b = r b a)

def mixed (r : V → V → Bool) (s : Finset V) : Prop :=
  ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ r a b = true ∧ r a c = false

def special (cls : V → Cls) (s : Finset V) : Prop :=
  s.image cls = {0,1,2}

include sym in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem mixed3 (a b c : V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    mixed r {a,b,c} ↔ ((r a b != r a c) || (r a c != r b c)) = true := by
  simp [mixed, ab, ac, bc, Ne.symm ab, Ne.symm ac, Ne.symm bc,
    show r b a = r a b from sym b a, show r c a = r a c from sym c a,
    show r c b = r b c from sym c b]
  cases r a b <;> cases r a c <;> cases r b c <;> decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem special3 (a b c : V) (ab : cls a ≤ cls b) (bc : cls b ≤ cls c) :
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
theorem edge3_reflect (a b c : V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ob : cls a ≤ cls b) (oc : cls b ≤ cls c) :
    edge3 (cls a) (cls b) (cls c) (r a b) (r a c) (r b c) = true ↔
      mixed r {a,b,c} ∨ special cls {a,b,c} := by
  rw [edge3, Bool.or_eq_true, ← mixed3 r sym a b c hab hac hbc, ← special3 cls a b c ob oc]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem sorted_representative (S : Finset V) :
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
theorem literal5 (S : Finset V) (hS : S.card = 5) :
    ∃ a b c d e : V, S = {a,b,c,d,e} ∧ [a,b,c,d,e].Nodup ∧
      [a,b,c,d,e].Pairwise (fun x y => cls x ≤ cls y) := by
  obtain ⟨L,hL,len,hnod,hsort⟩ := sorted_representative cls S
  rcases L with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,L⟩⟩⟩⟩⟩⟩ <;>
    simp only [hS,List.length_nil,List.length_cons] at len <;> try omega
  exact ⟨a,b,c,d,e,by simpa using hL.symm,hnod,hsort⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem powerset4 (a b c d : V)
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

noncomputable def tCover [Fintype V] (cls : V → Cls) (r : V → V → Bool) :
    Finset (Finset V) := by
  classical
  exact (Finset.univ.powersetCard 3).filter (fun e => ¬ (mixed r e ∨ special cls e))

include sym col in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem local5 [Fintype V] (S : Finset V) (hS : S.card = 5) :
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


end Local

end ScarLift
