import Conjectures.Erdos.Oai14OrderTriple.Arrangement
import Conjectures.Erdos.Oai14OrderTriple.Placement
import Conjectures.Erdos.Oai14OrderTriple.Sweep

/-
SPDX-License-Identifier: Apache-2.0
A common filler book remains separated and without repetitions under ordered concatenation.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}

lemma stamped_empty : Stamped Z a₀ a₁ L (0 : Book T K) := by
  constructor <;> simp

lemma Stamped.mono (h : Stamped Z a₁ a₂ L M) (ha : a₀ ≤ a₁) (hb : a₂ ≤ a₃) :
    Stamped Z a₀ a₃ L M :=
  ⟨fun i E hE => (h.puts i E hE).mono ha hb,h.length,h.once,h.apart⟩

lemma Stamped.add (h : Stamped Z a₀ a₁ L M) (h' : Stamped Z a₁ a₂ L N)
    (ha : a₀ ≤ a₁) (hb : a₁ ≤ a₂) :
    Stamped Z a₀ a₂ L (M+N) := by
  constructor
  · intro k E he
    exact (Multiset.mem_add.mp he).elim
      (fun e => (h.puts k E e).mono le_rfl hb) (fun e => (h'.puts k E e).mono ha le_rfl)
  · intro k E he
    exact (Multiset.mem_add.mp he).elim (h.length k E) (h'.length k E)
  · intro k
    exact Multiset.nodup_add.mpr ⟨h.once k,h'.once k,Multiset.disjoint_left.mpr fun {E} a b =>
      (h.puts k E a).before (h'.puts k E b) overlaps_self⟩
  · intro i j E F he hf ho
    rcases Multiset.mem_add.mp he with he|he <;> rcases Multiset.mem_add.mp hf with hf|hf
    · exact h.apart he hf ho
    · exact False.elim ((h.puts i E he).before (h'.puts j F hf) ho)
    · exact False.elim ((h.puts j F hf).before (h'.puts i E he) ho.symm)
    exact h'.apart he hf ho

lemma mem_single {k' : Key T K} : E ∈ singleton k m k' ↔ k'=k ∧ E ∈ m := by
  by_cases h : k'=k <;> simp [singleton,h]

lemma stamp_one (hk : Lands Z a₀ a₁ E) (hl : L ≤ E.w) :
    Stamped Z a₀ a₁ L (singleton k {E}) := by
  constructor
  · intro i D hi
    rw [mem_single,Multiset.mem_singleton] at hi
    exact hi.2.symm ▸ hk
  · intro i D hi
    rw [mem_single,Multiset.mem_singleton] at hi
    exact hi.2.symm ▸ hl
  · intro i
    unfold singleton
    split <;> simp
  · intro i j D D' hi hj _
    rw [mem_single,Multiset.mem_singleton] at hi hj
    exact ⟨hi.1.trans hj.1.symm,hi.2.trans hj.2.symm⟩

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Assemble certificates across projects occupying disjoint slots, with an exact count of the projects.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}

lemma sum_ordered {α : Type} [Fintype α] (Q : ℕ → ℕ → ℕ → Book T K → Prop)
    (h₀ : ∀ a b, a ≤ b → Q a b 0 0)
    (h₁ : ∀ a b c m P M, a ≤ b → b ≤ c → Q a b m P → Q b c 1 M → Q a c (m+1) (P+M))
    (f : α → ℕ) (hf : Function.Injective f) (hw : ∀ i, f i < a₃)
    (M : α → Book T K) (hM : ∀ i b, f i < b → Q (f i) b 1 (M i)) :
    Q 0 a₃ (Fintype.card α) (∑ i, M i) := by
  let _ := LinearOrder.lift' f hf
  have go (V : Finset α) (c : ℕ) (hu : ∀ i ∈ V, f i < c) :
      Q 0 c V.card (∑ i ∈ V, M i) := by
    induction V using Finset.induction_on_max generalizing c with
    | empty => simpa using h₀ 0 c (Nat.zero_le _)
    | insert i V hi ih =>
      have hn : i ∉ V := fun h => lt_irrefl _ (hi i h)
      have hh := hu i (mem_insert_self ..)
      rw [sum_insert hn,add_comm,card_insert_of_notMem hn]
      exact h₁ 0 (f i) c V.card _ _ (Nat.zero_le _) hh.le (ih _ hi) (hM i _ hh)
  simpa using go univ a₃ (fun i _ => hw i)

lemma stamped_sum {α : Type} [Fintype α] (f : α → ℕ) (hf : Function.Injective f)
    (hw : ∀ i, f i < a₃) (M : α → Book T K)
    (hM : ∀ i, Stamped Z (a₀+f i) (a₀+f i+1) L (M i)) :
    Stamped Z a₀ (a₀+a₃) L (∑ i, M i) := by
  simpa using sum_ordered (fun i j _ x => Stamped Z (a₀+i) (a₀+j) L x)
    (fun _ _ _ => stamped_empty)
    (fun _ _ _ _ _ _ h k g g' => g.add g' (by omega) (by omega)) f hf hw M
    (fun i j h => (hM i).mono le_rfl (by omega))

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
All pieces of one prime run occupy distinct slots, taken in decreasing order.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}

lemma reverse_inj (ι : Type) [Fintype ι] :
    Function.Injective (reverseIndex : ι → ℕ) := by
  let l := (univ : Finset ι).toList
  have hx (i : ι) : l.idxOf i < l.length := List.idxOf_lt_length_iff.mpr (by simp [l])
  intro i j hij
  have he : l.idxOf i = l.idxOf j := by
    change Fintype.card ι - (l.idxOf i + 1) = Fintype.card ι - (l.idxOf j + 1) at hij
    have hh : l.length = Fintype.card ι := by simp [l]
    have h₁ := hx i
    have h₂ := hx j
    omega
  exact (List.idxOf_get (hx i)).symm.trans ((congrArg l.get (Fin.ext he)).trans (List.idxOf_get (hx j)))

lemma sum_arcs {β : Type} [Fintype β] (k : Key T K) (f : β → Arc) :
    (∑ i, singleton k {f i}) = singleton k (univ.val.map f) := by
  funext j
  rw [Finset.sum_apply j Finset.univ (fun i t => singleton k {f i} t)]
  by_cases hj : j=k
  · subst j
    simp only [singleton]
    have he (s : Finset β) : (∑ i ∈ s, ({f i} : Multiset Arc)) = s.val.map f := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [sum_insert hi,insert_val_of_notMem hi,Multiset.map_cons,ih,Multiset.singleton_add]
    exact he _
  simp [singleton,hj]

namespace Spool
variable (V : Spool K D L A ξ w) (x : V.R.ι → ℝ)
def Marked (Z : Slots K P₀ p₀ n N₀ W B τ) (a : ℕ) :=
  ∀ i, Lands Z (a+reverseIndex i) (a+reverseIndex i+1) (V.arc x i)

lemma mark_all (h : V.Marked x Z a) (k : Key T K) :
    Stamped Z a (a+finrank ℚ K) L (singleton k (V.group x)) := by
  rw [group,← sum_arcs]
  exact stamped_sum reverseIndex (reverse_inj _) (fun i => (reverse_lt i).trans_le V.count_bound)
    (fun i => singleton k {V.arc x i}) (fun i => stamp_one (h i) (V.len_ge i))

end Spool

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Realize the schedule for one address in its prescribed logarithmic block.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}

namespace Spool
variable (V : Spool K D L F.A ξ w) (x : V.R.ι → ℝ)
lemma market [NeZero q] (h : V.Marked x Z a) (hs : |shade T k.1| ≤ W)
    (hg : Gap F W) (he : 0 ≤ ξ) :
    Ticket F (2*τ) (singleton k (V.group x)) (boundary B a)
      (boundary B (a+finrank ℚ K)) ξ (finrank ℚ K) := by
  have hn (i : V.R.ι) := (reverse_lt i).trans_le V.count_bound
  have hh i := ((h i).mono (Nat.le_add_right ..)
    (show a+reverseIndex i+1 ≤ a+finrank ℚ K by have := hn i; omega)).guard hs
  apply V.ticket k x (by linarith [Z.tiny]) he
  apply V.pass k x hg (boundary_mono Z.clock.pos (Nat.le_add_right ..))
  · exact fun i => (hh i).1
  · exact fun i => (hh i).2
  apply (reverse_sorted _).imp
  intro i j hij
  have ht := ((h i).guard hs).1
  have hu := (h j).guard hs
  have hd := boundary_mono Z.clock.pos
    (show a+reverseIndex j + 1 ≤ a+reverseIndex i by omega)
  change boundary B _ ≤ shade T k.1 + x i - |2*τ| at ht
  linarith only [ht,hu.2,hd]

end Spool

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Add adjacent sets of residue traversals by rank, keeping their cost and disjointness bounds synchronized.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}

structure Fair (F : Shop b U H) (Z : Slots K P₀ p₀ n N₀ W B τ) (L ξ : ℝ)
    (a j m : ℕ) (M : Book T K) : Prop where
  marked : Stamped Z a j L M
  price : Ticket F (2*τ) M (boundary B a) (boundary B j) (m*ξ) (m*finrank ℚ K)

lemma Fair.add {m : ℕ} (h : Fair F Z L ξ a₀ a₁ m M) (h' : Fair F Z L ξ a₁ a₂ 1 N)
    (ha : a₀ ≤ a₁) (hb : a₁ ≤ a₂) : Fair F Z L ξ a₀ a₂ (m+1) (M+N) := by
  refine ⟨h.marked.add h'.marked ha hb,?_⟩
  rw [add_comm M,Nat.cast_add,add_comm (m:ℝ),add_mul,add_comm m,Nat.add_mul]
  exact h'.price.add h.price

lemma Fair.extend {m : ℕ} (h : Fair F Z L ξ a₀ a₁ m M) (hb : a₁ ≤ a₂) :
    Fair F Z L ξ a₀ a₂ m M :=
  ⟨h.marked.mono le_rfl hb,h.price.mono le_rfl (boundary_mono Z.clock.pos hb) le_rfl le_rfl⟩

def number (i : ι) := (Fintype.equivFin ι i).val

lemma number_inj (ι : Type) [Fintype ι] : Function.Injective (number : ι → ℕ) :=
  fun _ _ h => (Fintype.equivFin ι).injective (Fin.ext h)

lemma number_lt (i : ι) : number i < Fintype.card ι := (Fintype.equivFin ι i).isLt

lemma fair_sum {d : ℕ} {Q : ι → Book T K}
    (hQ : ∀ i, Fair F Z L ξ (a+number i*d) (a+number i*d+d) 1 (Q i)) :
    Fair F Z L ξ a (a+Fintype.card ι*d) (Fintype.card ι) (∑ i, Q i) := by
  let q' (i : ℕ) := a+i*d
  have hmo : Monotone q' := by intro i j hij; unfold q'; gcongr
  have r : ∀ i j, i ≤ j → Fair F Z L ξ (q' i) (q' j) 0 (0 : Book T K) := by
    intros i j hij
    refine ⟨stamped_empty,?_⟩
    simpa using ticket_zero (F:=F) (τ:=2*τ) (boundary_mono Z.clock.pos (hmo hij))
  have he := sum_ordered (fun i j => Fair F Z L ξ (q' i) (q' j)) r
    (fun _ _ _ _ _ _ h k g g' => g.add g' (hmo h) (hmo k)) number (number_inj ι) number_lt Q
    (fun i j hj => (hQ i).extend (by simpa [q',Nat.add_mul,add_assoc] using hmo hj))
  simpa [q'] using he

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Explicit size requirements for a common arrangement of all patterns and their completion primes.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}
variable {G : Mesh α} {Y : ℕ → Pattern T K α} {ρ : ℝ}

structure Room (F : Shop b U H) (Z : Slots K P₀ p₀ n N₀ W B τ) (G : Mesh α)
    (Y : ℕ → Pattern T K α) (ρ L ξ : ℝ) : Prop where
  gap : Gap F W
  shade_le (i : T.Loc) : |shade T i| ≤ W/2
  prime : Supply K D L ξ
  price : 0 ≤ ξ
  length : 0 < ρ
  min : ρ ≤ L
  start : G.size+ρ ≤ log (P₀ 0).val
  cell (i : α) : ρ ≤ G.step i
  empty (k : Key T K) : Y 0 k = ∅
  clear (i : ℕ) : i ≤ n → Free K D (P₀ i)
  low (i : ℕ) : i ≤ n → G.size ≤ log (P₀ i).val
  high (i : ℕ) : i ≤ n → log (P₀ i).val ≤ W/2
  cheap (i : ℕ) : i ≤ n → log (P₀ i).val ≤ F.A
  small (i : ℕ) : i < n → ∀ k, finrank ℚ K * (L+ξ) ≤ quota G P₀ Y i k
  large (i : ℕ) : i < n → ∀ k, quota G P₀ Y i k ≤ finrank ℚ K * F.A

namespace Room
omit [LinearOrder α]
variable (hR : Room F Z G Y ρ L ξ)
include hR
lemma shaded (i : T.Loc) : |shade T i| ≤ W :=
  (hR.shade_le i).trans (half_le_self Z.pos.le)
lemma total : G.size ≤ W/2 := (hR.low _ (Nat.zero_le _)).trans (hR.high _ (Nat.zero_le _))
lemma slack : 2*G.size ≤ B := by linarith [hR.total,Z.pos,Z.big]
lemma zero : difference G P₀ Y 0 k = log (P₀ 0).val := by
  simp [difference,hR.empty,Mesh.width]

lemma nonneg (hj : j ≤ n) : 0 ≤ difference G P₀ Y j k :=
  sub_nonneg.mpr ((G.width_le _).trans (hR.low _ hj))

lemma compact (hj : j ≤ n) : difference G P₀ Y j k ≤ W/2 :=
  (sub_le_self _ (G.width_ge _)).trans (hR.high _ hj)

lemma quota_le (hj : j < n) : quota G P₀ Y j k ≤ W/2 :=
  (sub_le_self _ (hR.nonneg hj.le)).trans (hR.compact hj)

lemma ready (hj : j < n) (k : Key T K) :
    Nonempty (Spool K D L F.A (finrank ℚ K * ξ) (quota G P₀ Y j k)) :=
  spool_exists hR.prime (hR.small _ hj k) (hR.large _ hj k)

end Room

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
The permanent cells and the terminal interval for one input coordinate.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}
variable {G : Mesh α} {Y : ℕ → Pattern T K α} {ρ : ℝ}

lemma single_add (k : Key T K) (m m' : Multiset Arc) :
    singleton k (m+m') = singleton k m + singleton k m' := by
  funext j
  by_cases he : j=k <;> simp [singleton,he]

def BaseRow (G : Mesh α) (P : ℕ → Nat.Primes) (Y : ℕ → Pattern T K α)
    (n : ℕ) (τ : ℝ) (k : Key T K) (m : Multiset Arc) : Prop :=
  spanOf m = difference G P Y 0 k ∧ ∀ j ≤ n, ∀ u, Hits (2*τ) (ePeriod K (P j)) u 0 →
    Tiled (ePeriod K (P j)) (2*τ) (G.row (Y j k) u + m) 0
      (G.width (Y j k) + difference G P Y 0 k)

lemma Room.start_row (hR : Room F Z G Y ρ L ξ)
    (ha : a+(Fintype.card α+1) ≤ N₀) (k : Key T K) :
    ∃ m, Stamped Z a (a+(Fintype.card α+1)) ρ (singleton k m) ∧
      BaseRow G P₀ Y n τ k m := by
  let goal := fun i j => G.goal (Y j k) i
  have hg (i : α) : ∀ j ≤ n, 0 ≤ goal i j ∧ goal i j ≤ B := by
    intro j _
    exact ⟨(G.goal_bounds _ _).1,(G.goal_bounds _ _).2.trans hR.slack⟩
  let xi := fun i => Z.point (a+number i) (goal i)
  have hc (i : α) : a+number i < N₀ := by have := number_lt i; omega
  have hcell (i : α) : Stamped Z (a+number i) (a+number i+1) ρ
      (singleton k {G.part (xi i) i}) := by
    apply stamp_one _ (hR.cell i)
    refine ⟨_,le_rfl,Nat.lt_succ_self _,hc i,goal i,hg i,le_rfl,?_⟩
    change xi i + G.step i ≤ xi i + W
    linarith [G.first_ge i,G.ends i,hR.total,Z.pos]
  have hs := stamped_sum number (number_inj α) number_lt _ hcell
  rw [sum_arcs k (fun i => G.part (xi i) i)] at hs
  let z := fun j => G.size+G.width (Y j k)
  have hz : ∀ j ≤ n, 0 ≤ z j ∧ z j ≤ B := by
    intro j _
    exact ⟨add_nonneg G.size_ge (G.width_ge _),by
      dsimp [z]; linarith [hR.slack,G.width_le (Y j k)]⟩
  have hw : ρ ≤ log (P₀ 0).val-G.size := by linarith [hR.start]
  let E : Arc := ⟨Z.point (a+Fintype.card α) z,_,hR.length.trans_le hw⟩
  have ht : a+Fintype.card α < N₀ := by omega
  have hE : Lands Z (a+Fintype.card α) (a+(Fintype.card α+1)) E := by
    refine ⟨_,le_rfl,by omega,ht,z,hz,le_rfl,?_⟩
    exact add_le_add_right (by linarith [G.size_ge,hR.high 0 (Nat.zero_le _),Z.pos]) _
  refine ⟨G.back xi + {E},?_,?_,?_⟩
  · rw [single_add]
    exact hs.add (stamp_one hE hw) (by omega) (by omega)
  · rw [map_add,Mesh.back_width,hR.zero]
    have ee : spanOf {E} = E.w := by change (({E} : Multiset Arc).map Arc.w).sum = _; simp
    rw [ee]
    change G.size+(log (P₀ 0).val-G.size) = _
    ring
  · intro j hj u hu
    rw [hR.zero,add_comm (G.width _)]
    exact G.initial _ hu (fun i => Z.inner (hc i) (hg i) hj) (Z.inner ht hz hj) rfl

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Place the permanent cells in disjoint rank intervals indexed by the coordinates.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}
variable {G : Mesh α} {Y : ℕ → Pattern T K α} {ρ : ℝ}

lemma sum_singletons (M : Book T K) : (∑ k, singleton k (M k)) = M := by
  funext j
  rw [Finset.sum_apply j univ (fun k t => singleton k (M k) t),
    sum_eq_single_of_mem j (mem_univ _) (fun k _ hk => by simp [singleton,Ne.symm hk])]
  simp [singleton]

lemma key_le {d : ℕ} (ha : a+Fintype.card ι*d ≤ N₀) (i : ι) :
    a+number i*d+d ≤ N₀ := by
  rw [add_assoc,← Nat.succ_mul]
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (number_lt i)) _) ha

lemma stamp_sum_block {d : ℕ} {Q : ι → Book T K}
    (hQ : ∀ i, Stamped Z (a+number i*d) (a+number i*d+d) L (Q i)) :
    Stamped Z a (a+Fintype.card ι*d) L (∑ i, Q i) := by
  let g := fun i => a+i*d
  have hm : Monotone g := by intro i j hij; dsimp [g]; gcongr
  have he := sum_ordered (fun i j _ => Stamped Z (g i) (g j) L)
    (fun _ _ _ => stamped_empty)
    (fun _ _ _ _ _ _ h k u v => u.add v (hm h) (hm k)) number (number_inj ι) number_lt Q
    (fun i j hj => (hQ i).mono le_rfl (by simpa [g,Nat.add_mul,add_assoc] using hm hj))
  simpa [g] using he

lemma Room.start_book (hR : Room F Z G Y ρ L ξ)
    (ha : a+Fintype.card (Key T K)*(Fintype.card α+1) ≤ N₀) :
    ∃ M, Stamped Z a (a+Fintype.card (Key T K)*(Fintype.card α+1)) ρ M ∧
      ∀ k, BaseRow G P₀ Y n τ k (M k) := by
  choose M hm hr using fun k => hR.start_row (key_le ha k) k
  exact ⟨M,by simpa only [sum_singletons] using stamp_sum_block hm,hr⟩

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
A common filler group that works for every later period.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}
variable {G : Mesh α} {Y : ℕ → Pattern T K α} {ρ : ℝ}

lemma Stamped.weaken (h : Stamped Z a₀ a₁ L M) (hle : ρ ≤ L) : Stamped Z a₀ a₁ ρ M :=
  ⟨h.puts,fun k E he => hle.trans (h.length k E he),h.once,h.apart⟩

def RaiseRow (G : Mesh α) (P : ℕ → Nat.Primes) (Y : ℕ → Pattern T K α)
    (n : ℕ) (τ : ℝ) (i : ℕ) (k : Key T K) (m : Multiset Arc) : Prop :=
  spanOf m = quota G P Y i k ∧ ∀ j ≤ n, Tiled (ePeriod K (P j)) (2*τ) m
    (G.width (Y j k) + difference G P Y i k) (quota G P Y i k)

omit [LinearOrder α] in
lemma Room.raise_row [NeZero q] (hR : Room F Z G Y ρ L ξ)
    (ha : a+finrank ℚ K ≤ N₀) (hi : j < n) (k : Key T K) :
    ∃ m, Fair F Z ρ (finrank ℚ K * ξ) a (a+finrank ℚ K) 1 (singleton k m) ∧
      RaiseRow G P₀ Y n τ j k m := by
  obtain ⟨V⟩ := hR.ready hi k
  let z := fun i r => G.width (Y r k) + difference G P₀ Y j k + V.initial i
  have hz (i : V.R.ι) : ∀ r ≤ n, 0 ≤ z i r ∧ z i r ≤ B := by
    intro r _
    refine ⟨add_nonneg (add_nonneg (G.width_ge _) (hR.nonneg hi.le)) (V.offsets i).1,?_⟩
    dsimp [z]
    linarith only [(V.offsets i).2,V.positive i,G.width_le (Y r k),hR.total,
      hR.compact (k:=k) hi.le,hR.quota_le (k:=k) hi,Z.big,Z.pos]
  let x := fun i => Z.point (a+reverseIndex i) (z i)
  have hc (i : V.R.ι) : a+reverseIndex i < N₀ := by
    have := (reverse_lt i).trans_le V.count_bound
    omega
  have hx : V.Marked x Z a := by
    intro i
    refine ⟨_,le_rfl,Nat.lt_succ_self _,hc i,z i,hz i,le_rfl,?_⟩
    change x i + V.cuts i ≤ x i + W
    linarith only [(V.offsets i).1,(V.offsets i).2,hR.quota_le (k:=k) hi,Z.pos]
  refine ⟨V.group x,⟨(V.mark_all x hx k).weaken hR.min,?_⟩,V.group_span x,?_⟩
  · have he := hR.price
    simpa only [Nat.cast_one,one_mul] using V.market x hx (hR.shaded k.1) hR.gap
      (by positivity)
  · intro r hr
    exact V.tile x fun i => Z.inner (hc i) (hz i) hr

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Each additional symbol gets one group per coordinate.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}
variable {G : Mesh α} {Y : ℕ → Pattern T K α} {ρ : ℝ}

omit [LinearOrder α] in
lemma Room.raise_book [NeZero q] (hR : Room F Z G Y ρ L ξ)
    (ha : a+Fintype.card (Key T K)*finrank ℚ K ≤ N₀) (hi : j < n) :
    ∃ M, Fair F Z ρ (finrank ℚ K * ξ) a (a+Fintype.card (Key T K)*finrank ℚ K)
      (Fintype.card (Key T K)) M ∧ ∀ k, RaiseRow G P₀ Y n τ j k (M k) := by
  choose M hm hr using fun k => hR.raise_row (key_le ha k) hi k
  exact ⟨M,by simpa only [sum_singletons] using fair_sum hm,hr⟩

def scaffold (T : Layout) (K α : Type) [Field K] [NumberField K] [Fintype α]
    (a j : ℕ) : ℕ :=
  a + Fintype.card (Key T K)*(Fintype.card α+1) + j*(Fintype.card (Key T K)*finrank ℚ K)

omit [LinearOrder α] in
lemma scaffold_mono : Monotone (scaffold T K α a) := by
  intro i j h
  unfold scaffold
  gcongr

omit [LinearOrder α] in
lemma scaffold_le : a ≤ scaffold T K α a j := by unfold scaffold; omega

omit [LinearOrder α] in
lemma scaffold_succ : scaffold T K α a (j+1) = scaffold T K α a j +
    Fintype.card (Key T K)*finrank ℚ K := by simp [scaffold,add_mul,add_assoc]

structure Support (F : Shop b U H) (Z : Slots K P₀ p₀ n N₀ W B τ) (G : Mesh α)
    (Y : ℕ → Pattern T K α) (ρ ξ : ℝ) (a : ℕ) (M : Book T K)
    (R : ℕ → Book T K) : Prop where
  start : Stamped Z a (scaffold T K α a 0) ρ M
  row (k : Key T K) : BaseRow G P₀ Y n τ k (M k)
  raise (j : ℕ) : j < n → Fair F Z ρ (finrank ℚ K * ξ) (scaffold T K α a j)
    (scaffold T K α a (j+1)) (Fintype.card (Key T K)) (R j)
  piece (j : ℕ) : j < n → ∀ k, RaiseRow G P₀ Y n τ j k (R j k)

lemma Room.support [NeZero q] (hR : Room F Z G Y ρ L ξ)
    (ha : scaffold T K α a n ≤ N₀) :
    ∃ M R, Support F Z G Y ρ ξ a M R := by
  have hs : a+Fintype.card (Key T K)*(Fintype.card α+1) ≤ N₀ :=
    le_trans (Nat.le_add_right ..) ha
  obtain ⟨M,hm,hr⟩ := hR.start_book hs
  have step (j : ℕ) (hj : j < n) := hR.raise_book
    (by rw [← scaffold_succ]; exact le_trans (scaffold_mono hj) ha :
      scaffold T K α a j+Fintype.card (Key T K)*finrank ℚ K ≤ N₀) hj
  choose! R hm' hr' using step
  refine ⟨M,R,by simpa [scaffold] using hm,hr,?_,hr'⟩
  intro j hj
  rw [scaffold_succ]
  exact hm' j hj

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Rank intervals for complete collections and selected cells.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}
variable {G : Mesh α} {Y : ℕ → Pattern T K α} {ρ : ℝ}
variable {R : ℕ → Book T K}

lemma Support.stamp (s : Support F Z G Y ρ ξ a M R) (hj : j ≤ n) :
    Stamped Z a (scaffold T K α a j) ρ (collected M R j) := by
  induction j with
  | zero => rw [collected_zero]; exact s.start
  | succ j ih =>
    rw [collected_succ]
    exact (ih (by omega)).add (s.raise j hj).marked scaffold_le
      (scaffold_mono (Nat.le_succ _))

namespace Slots
variable (Z)
def anchor (r : ℕ) := Z.point r (fun _ => 0)
include Z
lemma zero_target : ∀ i ≤ n, 0 ≤ (fun _ : ℕ => (0:ℝ)) i ∧ (fun _ : ℕ => (0:ℝ)) i ≤ B :=
  fun _ _ => ⟨le_rfl,Z.clock.pos.le⟩
lemma aligns (ha : a < N₀) (hj : j ≤ n) :
    Hits (2*τ) (ePeriod K (P₀ j)) (Z.anchor a) 0 :=
  Z.inner ha Z.zero_target hj
end Slots

lemma Room.lands (hR : Room F Z G Y ρ L ξ) (ha : a < N₀)
    (he : E ∈ pattern G (Y j) (Z.anchor a) k) :
    Lands Z a (a+1) E ∧ ρ ≤ E.w := by
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp he
  refine ⟨⟨a,le_rfl,Nat.lt_succ_self _,ha,_,Z.zero_target,?_,?_⟩,hR.cell i⟩
  · exact le_add_of_nonneg_right (G.first_ge _)
  · change Z.anchor a + G.first i + G.step i ≤ Z.anchor a + W
    linarith [G.ends i,hR.total,Z.pos]

lemma Room.complete [IsGalois ℚ K] [NeZero q] (hR : Room F Z G Y ρ L ξ)
    (pr : Profiles) (lo : Jets.Lower K)
    (s : Support F Z G Y ρ ξ a M R) (ha : a ≤ N₀) (h₀ : a₀ ≤ a₁) (h₁ : a₁ < a)
    (hj : j ≤ n) :
    Ticket F (2*τ) (pattern G (Y j) (Z.anchor a₁)+collected M R j)
      (boundary B a₀) (boundary B (scaffold T K α a j)) 0 1 := by
  have hu := h₁.trans_le ha
  have haa := h₀.trans h₁.le
  apply completion_ticket pr lo (hR.clear _ hj) (hR.cheap _ hj) hR.gap
    (boundary_mono Z.clock.pos (haa.trans scaffold_le))
    _ _ (fun k => (s.row k).1) (fun k i hi => (s.piece _ (hi.trans_le hj) k).1)
    (fun k => (s.row k).2 _ hj _ (Z.aligns hu hj))
    (fun k i hi => (s.piece i (hi.trans_le hj) k).2 _ hj)
  · intro i
    linarith only [(le_abs_self _).trans (hR.shade_le i),hR.high _ hj,
      Z.boundary_high (scaffold T K α a j)]
  · intro k E he
    rcases Multiset.mem_add.mp he with h|h
    · exact ((hR.lands hu h).1.mono h₀ (Nat.le_trans h₁ scaffold_le)).guard (hR.shaded k.1)
    · exact (((s.stamp hj).puts k E h).mono haa le_rfl).guard (hR.shaded k.1)

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Joint ticket for any symbol with invariant fillers and exact blank pattern.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}
variable {G : Mesh α} {Y : ℕ → Pattern T K α} {ρ : ℝ}
variable {R : ℕ → Book T K}

def levelExpense (T : Layout) (K : Type) [Field K] [NumberField K] (n : ℕ) (ξ : ℝ) :=
  n*((Fintype.card (Key T K):ℝ)*(finrank ℚ K * ξ))

def levelCount (T : Layout) (K : Type) [Field K] [NumberField K] (n : ℕ) :=
  1+n*(Fintype.card (Key T K)*finrank ℚ K)

lemma Room.finish [IsGalois ℚ K] [NeZero q] (hR : Room F Z G Y ρ L ξ)
    (pr : Profiles) (lo : Jets.Lower K)
    (s : Support F Z G Y ρ ξ a M R) (ha : a ≤ N₀) (h₀ : a₀ ≤ a₁) (h₁ : a₁ < a)
    (hj : j ≤ n) :
    Ticket F (2*τ) (pattern G (Y j) (Z.anchor a₁)+collected M R n)
      (boundary B a₀) (boundary B (scaffold T K α a n))
      (levelExpense T K n ξ) (levelCount T K n) := by
  have he := hR.price
  exact extend_level (wall:=fun i => boundary B (scaffold T K α a i)) hj (by positivity)
    (hR.complete pr lo s ha h₀ h₁ hj) (fun i hi => (s.raise i hi).price)

lemma Room.permanent [IsGalois ℚ K] [NeZero q] (hR : Room F Z G Y ρ L ξ)
    (pr : Profiles) (lo : Jets.Lower K)
    (h₀ : a₀ < a) (ha : scaffold T K α a n ≤ N₀) :
    ∃ M : Book T K, Stamped Z a (scaffold T K α a n) ρ M ∧
    (∀ k, spanOf (M k) = difference G P₀ Y n k) ∧
    Ticket F (2*τ) M (boundary B a₀) (boundary B (scaffold T K α a n))
      (levelExpense T K n ξ) (levelCount T K n) ∧
    ∀ c, a₀ ≤ c → c < a → ∀ j ≤ n,
      Ticket F (2*τ) (pattern G (Y j) (Z.anchor c)+M)
        (boundary B a₀) (boundary B (scaffold T K α a n))
        (levelExpense T K n ξ) (levelCount T K n) := by
  obtain ⟨M,R,s⟩ := hR.support ha
  have hh (c : ℕ) (hc : a₀ ≤ c) (hc' : c < a) (j : ℕ) (hj : j ≤ n) :=
    hR.finish pr lo s (scaffold_le.trans ha) hc hc' hj
  refine ⟨_,s.stamp le_rfl,fun k => collected_span (s.row k).1
    (fun i hi => (s.piece i hi k).1),?_,hh⟩
  simpa only [pattern_blank G _ hR.empty,zero_add] using hh a₀ le_rfl h₀ 0 (Nat.zero_le _)

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Aggregate log lengths with explicit enlargement cost.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}
variable {G : Mesh α} {Y : ℕ → Pattern T K α} {ρ : ℝ}

lemma extent_sum (f : ι → Multiset (Slot K)) :
    extent (∑ j, f j) = ∑ j, extent (f j) := by
  let e : Multiset (Slot K) →+ ℝ := ⟨⟨extent,extent_zero⟩,extent_add⟩
  exact map_sum e _ _

lemma span_cons (E : Arc) : spanOf (E ::ₘ m) = E.w+spanOf m := by
  change ((E ::ₘ m).map Arc.w).sum = _
  rw [Multiset.map_cons,Multiset.sum_cons]
  rfl

lemma span_empty : spanOf 0 = 0 := map_zero _

lemma span_low (hm : ∀ E ∈ m, ρ ≤ E.w) : m.card*ρ ≤ spanOf m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons E m ih =>
    rw [span_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact add_le_add (hm E (by simp)) (ih fun i hi => hm i (Multiset.mem_cons_of_mem hi))

lemma span_pos (m : Multiset Arc) : 0 ≤ spanOf m := by
  simpa using span_low (m:=m) (ρ:=0) fun i _ => i.pos.le

lemma amount_pos (M : Book T K) (i : T.Loc) : 0 ≤ amount M i :=
  sum_nonneg fun _ _ => span_pos _

lemma span_print (hd : 0 ≤ d) (M : Book T K) (i : T.Loc) :
    extent (printAt d M i) = amount M i + pieces M i*(2*d) := by
  rw [print_apply,extent_sum,amount,pieces,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  generalize M (i,σ) = m
  induction m using Multiset.induction_on with
  | empty => simp [extent_zero]
  | cons E m ih =>
    rw [Multiset.map_cons,show ∀ s : Slot K, ∀ m, extent (s ::ₘ m) = s.band.len + extent m
      from fun s m => by simp [extent],ih,stamp,Arc.pad_len _ _ hd,span_cons,
      Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    ring

structure Slim (ρ C : ℝ) (M : Book T K) : Prop where
  size (k : Key T K) : spanOf (M k) ≤ C
  low (k : Key T K) : ∀ E ∈ M k, ρ ≤ E.w

lemma Slim.add {C C' : ℝ} (h : Slim ρ C M) (h' : Slim ρ C' N) :
    Slim ρ (C+C') (M+N) :=
  ⟨fun k => by rw [Pi.add_apply,map_add]; exact add_le_add (h.size k) (h'.size k),
   fun k E he => (Multiset.mem_add.mp he).elim (h.low k E) (h'.low k E)⟩

lemma Slim.pieces_le {C : ℝ} (h : Slim ρ C M) (i : T.Loc) :
    pieces M i * ρ ≤ amount M i := by
  rw [pieces,sum_mul]
  exact sum_le_sum fun _ _ => span_low (h.low _)

lemma Slim.limit {C : ℝ} (h : Slim ρ C M) (i : T.Loc) :
    amount M i ≤ (Fintype.card Gal(K/ℚ):ℝ) * C := by
  simpa [amount] using sum_le_card_nsmul univ (fun σ => spanOf (M (i,σ))) C (fun σ _ => h.size _)

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Cost bounds for a table of markers. The monotonicity proof adapts Oai14Beal.CalibrationPart03.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}
variable {G : Mesh α} {Y : ℕ → Pattern T K α} {ρ : ℝ}

private theorem decreasing_fee : MonotoneOn psi (Set.Ioo 0 1) := by
  have h (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
      HasDerivAt psi (-log x / (1-x)^2 / 2) x := by
    have hx0 := hx.1
    have h1 : 0 < 1 - x := sub_pos.mpr hx.2
    have X := hasDerivAt_id' x
    have Y := X.const_sub 1
    convert! (((Y.log h1.ne').const_sub (1 - eulerMascheroniConstant)).sub
      ((X.mul (X.log hx0.ne')).div Y h1.ne')).div_const 2 using 1
    simp only [Pi.mul_apply]
    field_simp
    ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
    (f' := fun x => -log x / (1-x)^2 / 2)
  · exact fun x hx => (h x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (h x (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    obtain ⟨a,b⟩ := interior_subset hx
    exact div_nonneg (div_nonneg (neg_nonneg.mpr (log_nonpos a.le b.le))
      (sq_nonneg _)) (by norm_num)


lemma fee_le (hρ : 0 < ρ) (D : Band) (h : ρ ≤ D.len) :
    psi (D.lo / D.hi) ≤ psi (exp (-ρ)) := by
  apply decreasing_fee
    ⟨div_pos D.pos D.hi_pos,(div_lt_one D.hi_pos).mpr D.lt⟩
    ⟨exp_pos _, exp_lt_one_iff.mpr (by linarith)⟩
  rw [exp_neg]
  simpa only [Band.exp_len,one_div,inv_div] using
    one_div_le_one_div_of_le (exp_pos _) (exp_le_exp.mpr h)

variable {C : ℝ}
lemma Slim.rated (h : Slim ρ C M) (hρ : 0 < ρ) (hd : 0 ≤ d) (hb : 0 ≤ B)
    (he : psi (exp (-ρ)) + z ≤ B*ρ) :
    Rated (printAt d M) z B := by
  intro i s hs
  obtain ⟨σ,E,hE,rfl⟩ := mem_print.mp hs
  have hx : ρ ≤ (stamp i σ d E).band.len := by
    rw [stamp,Arc.pad_len _ _ hd]
    exact (h.low _ _ hE).trans (le_add_of_nonneg_right (by positivity))
  exact (add_le_add (fee_le hρ _ hx) le_rfl).trans (he.trans (mul_le_mul_of_nonneg_left hx hb))

lemma Slim.padded (h : Slim ρ C M) (hρ : 0 < ρ) (hd : 0 ≤ d) (i : T.Loc) :
    |extent (printAt d M i) - amount M i| ≤
      (Fintype.card Gal(K/ℚ):ℝ)*C/ρ*(2*d) := by
  rw [span_print hd,add_sub_cancel_left,abs_of_nonneg (mul_nonneg
    (show 0 ≤ pieces M i from sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity))]
  exact mul_le_mul_of_nonneg_right
    ((le_div_iff₀ hρ).mpr ((h.pieces_le i).trans (h.limit i))) (by positivity)

lemma Slim.length (h : Slim ρ C M) (hd : 0 ≤ d) (hs : 2*d ≤ ρ) :
    runLength (printAt d M) ≤ Fintype.card T.Loc *
      (2*((Fintype.card Gal(K/ℚ):ℝ)*C)) := by
  suffices hh : ∀ i, extent (printAt d M i) ≤ 2*((Fintype.card Gal(K/ℚ):ℝ)*C) by
    simpa [runLength] using sum_le_card_nsmul univ (fun i => extent (printAt d M i))
      _ (fun i _ => hh i)
  intro i
  rw [span_print hd,two_mul ((Fintype.card Gal(K/ℚ):ℝ)*C)]
  apply add_le_add (h.limit i)
  exact (mul_le_mul_of_nonneg_left hs (show 0 ≤ pieces M i from
    sum_nonneg fun _ _ => Nat.cast_nonneg _)).trans ((h.pieces_le i).trans (h.limit i))

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform estimates on the inputs and prices carried through successive levels.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}
variable {G : Mesh α} {Y : ℕ → Pattern T K α} {ρ : ℝ}
variable {C ε : ℝ} {l : List (Drop K T q)} {c : Load K T q}

def original (b : Batch S T q) (a : ℕ) : Load K T q := ⟨b.inputs a,0⟩

structure Record (F : Shop b U H) (d ρ C w ε : ℝ) (M : Book T K) (c : Load K T q) : Prop where
  fresh : Fresh F c.X
  marks : c.M = printAt d M
  slim : Slim ρ C M
  widths (i : T.Loc) :
    |finrank ℚ K*((c.X i).width - T.share i*w) - amount M i| ≤ ε

lemma beginning [NeZero q] (ha : 2^T.height ∣ a) :
    Record F d ρ 0 (S.baseWidth a) 0 0 (original b a) := by
  refine ⟨fresh_inputs ha,by simp [original],⟨fun k => by simp,fun k E h => by simp at h⟩,?_⟩
  intro i
  simp [original,b.size ha,amount]

namespace Record
variable (hc : Record F d ρ C w ε M c)
include hc
lemma advance {C' : ℝ} (hl : Course F l) (he : listMarks l = printAt d N)
    (hN : Slim ρ C' N) (hw : ∀ i, |finrank ℚ K*increases l i - amount N i| ≤ ξ) :
    Record F d ρ (C+C') w (ε+ξ) (M+N) (applyAll c l) := by
  refine ⟨(hl _ hc.fresh).2,by rw [marks_apply,hc.marks,he,map_add],hc.slim.add hN,?_⟩
  intro i
  rw [Drop.widths,amount_add,add_sub_right_comm,mul_add,add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add (hc.widths i) (hw i))

lemma size (i : T.Loc) (hC : 0 ≤ C) (hε : 0 ≤ ε) :
    (c.X i).width ≤ T.share i*w + ((Fintype.card Gal(K/ℚ):ℝ)*C+ε) := by
  have hf : 1 ≤ (finrank ℚ K : ℝ) := by exact_mod_cast (show 0 < finrank ℚ K from finrank_pos)
  have hp : 0 ≤ (Fintype.card Gal(K/ℚ):ℝ)*C+ε := by positivity
  exact sub_le_iff_le_add'.mp (le_of_mul_le_mul_left
    (show (finrank ℚ K:ℝ)*((c.X i).width-T.share i*w) ≤
      finrank ℚ K * ((Fintype.card Gal(K/ℚ):ℝ)*C+ε) by
      refine le_trans ?_ (le_mul_of_one_le_left hp hf)
      linarith only [(le_abs_self _).trans (hc.widths i),hc.slim.limit i]) (by linarith))
end Record

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Dominating the size, price and residual width of a growing packet.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}
variable {G : Mesh α} {Y : ℕ → Pattern T K α} {ρ : ℝ}
variable {C ε : ℝ} {l : List (Drop K T q)} {c : Load K T q}

structure Fits (F : Shop b U H) (d ρ C w ε : ℝ) : Prop where
  pos : 0 < ρ
  pad : 0 ≤ d
  tolerance : 2*d ≤ ρ
  small : 0 ≤ C
  near : 0 ≤ ε
  size : w + Fintype.card T.Loc * ((Fintype.card Gal(K/ℚ):ℝ)*C+ε) +
    (3*Fintype.card T.Loc+7*T.joins)*F.d ≤ F.J₀
  length : Fintype.card T.Loc * (2*((Fintype.card Gal(K/ℚ):ℝ)*C)) ≤ F.L
  rate : psi (exp (-ρ)) + F.z ≤ F.B*ρ

def widthError (T : Layout) (K : Type) [Field K] [NumberField K] (d ρ C ε : ℝ) :=
  Fintype.card T.Loc * (ε + (Fintype.card Gal(K/ℚ):ℝ)*C/ρ*(2*d))

namespace Record
variable (hc : Record F d ρ C w ε M c)
include hc
lemma slack {C' ε' : ℝ} (hC : C ≤ C') (he : ε ≤ ε') : Record F d ρ C' w ε' M c :=
  ⟨hc.fresh,hc.marks,⟨fun k => (hc.slim.size k).trans hC,hc.slim.low⟩,
    fun i => (hc.widths i).trans he⟩

lemma suited (ht : Fits F d ρ C w ε) : Suited c F := by
  refine ⟨⟨?_,?_,?_⟩,hc.fresh.mild⟩
  · rw [logBound_eq]
    apply le_trans _ ht.size
    refine add_le_add ?_ le_rfl
    have h := sum_le_sum (s:=univ) fun i _ => hc.size i ht.small ht.near
    simpa only [sum_add_distrib,← sum_mul,Layout.sum_share,one_mul,sum_const,card_univ,
      nsmul_eq_mul,mul_add,mul_assoc] using h
  · rw [hc.marks]
    exact (hc.slim.length ht.pad ht.tolerance).trans ht.length
  · rw [hc.marks]
    exact hc.slim.rated ht.pos ht.pad F.b_pos ht.rate

lemma deviation (hρ : 0 < ρ) (hd : 0 ≤ d) :
    |remaining c.X c.M - finrank ℚ K*w| ≤ widthError T K d ρ C ε := by
  let f (i : T.Loc) := finrank ℚ K*((c.X i).width - T.share i*w) - extent (c.M i)
  have hi (i) : |f i| ≤ ε + (Fintype.card Gal(K/ℚ):ℝ)*C/ρ*(2*d) := by
    apply le_trans (abs_sub_le _ (amount M i) _)
    refine add_le_add (hc.widths i) ?_
    rw [abs_sub_comm,hc.marks]
    exact hc.slim.padded hρ hd i
  have h := (abs_sum_le_sum_abs f univ).trans (sum_le_sum fun i _ => hi i)
  simpa only [remaining,runLength,f,sum_sub_distrib,← mul_sum,← sum_mul,Layout.sum_share,
    one_mul,mul_sub,sum_const,card_univ,nsmul_eq_mul,widthError,sub_right_comm] using h
end Record

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Successive disjoint blocks of ranks and a canonical candidate for the blank symbol.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}
variable {G : Mesh α} {Y : ℕ → Pattern T K α} {ρ : ℝ}
variable {C ε : ℝ} {l : List (Drop K T q)} {c : Load K T q}

def blocks (T : Layout) (K α : Type) [Field K] [NumberField K] [Fintype α]
    (n s g : ℕ) := g*scaffold T K α s n

variable {ν m₀ : ℕ}
omit [LinearOrder α] in
lemma blocks_mono : Monotone (blocks T K α n ν) := by
  intro i j hij
  exact Nat.mul_le_mul_right _ hij

omit [LinearOrder α] in
lemma blocks_step : blocks T K α n ν (a+1) =
    scaffold T K α (blocks T K α n ν a+ν) n := by
  simp [blocks,scaffold,add_mul,add_assoc]

abbrev Pick (ν n : ℕ) := Fin ν × Fin (n+1)

structure Terrace (F : Shop b U H) (Z : Slots K P₀ p₀ n N₀ W B τ) (G : Mesh α)
    (Y : ℕ → Pattern T K α) (ρ L ξ : ℝ) (ν m : ℕ) where
  room : Room F Z G Y ρ L ξ
  enough : blocks T K α n ν m ≤ N₀
  nonempty : 0 < ν
  old : ℕ → Book T K
  stamped (a : ℕ) : a < m → Stamped Z (blocks T K α n ν a+ν)
    (blocks T K α n ν (a+1)) ρ (old a)
  span (a : ℕ) : a < m → ∀ k, spanOf (old a k) = difference G P₀ Y n k
  ready (a : ℕ) : a < m → ∀ u : Pick ν n, Ticket F (2*τ)
    (pattern G (Y u.2.val) (Z.anchor (blocks T K α n ν a+u.1.val))+old a)
    (boundary B (blocks T K α n ν a)) (boundary B (blocks T K α n ν (a+1)))
    (levelExpense T K n ξ) (levelCount T K n)

lemma Room.terrace [IsGalois ℚ K] [NeZero q] (hR : Room F Z G Y ρ L ξ)
    (pr : Profiles) (lo : Jets.Lower K) (hν : 0 < ν)
    (hn : blocks T K α n ν m₀ ≤ N₀) :
    Nonempty (Terrace F Z G Y ρ L ξ ν m₀) := by
  have step (a : ℕ) (ha : a < m₀) := hR.permanent pr lo
    (lt_add_of_pos_right (blocks T K α n ν a) hν) (by
      rw [← blocks_step]; exact (blocks_mono ha).trans hn)
  choose! M hm he _hx hu using step
  refine ⟨⟨hR,hn,hν,M,?_,he,?_⟩⟩
  · intro a ha
    rw [blocks_step]
    exact hm a ha
  · intro a ha u
    rw [blocks_step]
    exact hu a ha _ (Nat.le_add_right ..) (Nat.add_lt_add_left u.1.isLt _) _
      (Nat.le_of_lt_succ u.2.isLt)

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Canonical step instructions with bounds independent of the candidate.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}
variable {G : Mesh α} {Y : ℕ → Pattern T K α} {ρ : ℝ}
variable {C ε : ℝ} {l : List (Drop K T q)} {c : Load K T q}
variable {ν m₀ : ℕ}
namespace Terrace
variable (V : Terrace F Z G Y ρ L ξ ν m₀)

def lane (a : ℕ) (u : Pick ν n) := blocks T K α n ν a + u.1.val
def wall (a : ℕ) := boundary B (blocks T K α n ν a)
def current (a : ℕ) (u : Pick ν n) := pattern G (Y u.2.val)
  (Z.anchor (lane (T:=T) (K:=K) (α:=α) a u))
def slab (a : ℕ) (u : Pick ν n) :=
  current (Z:=Z) (G:=G) (Y:=Y) a u + V.old a

omit [LinearOrder α] in
lemma lane_range (a : ℕ) (u : Pick ν n) :
    blocks T K α n ν a ≤ lane (T:=T) (K:=K) (α:=α) a u ∧
      lane (T:=T) (K:=K) (α:=α) a u < blocks T K α n ν a+ν :=
  ⟨Nat.le_add_right .., Nat.add_lt_add_left u.1.isLt _⟩

include V in
lemma lane_bound (ha : a < m₀) (u : Pick ν n) :
    lane (T:=T) (K:=K) (α:=α) a u < N₀ := by
  have hh := (blocks_mono ha).trans V.enough
  rw [blocks_step] at hh
  exact (lane_range a u).2.trans_le (scaffold_le.trans hh)

lemma slim (ha : a < m₀) (u : Pick ν n) : Slim ρ (2*F.A) (V.slab a u) := by
  constructor
  · intro k
    rw [slab,current,Pi.add_apply,map_add,pattern_span,V.span _ ha,difference]
    linarith only [G.width_le (Y u.2.val k),G.width_ge (Y n k),
      V.room.low _ le_rfl, V.room.cheap _ le_rfl]
  · intro k E he
    rcases Multiset.mem_add.mp he with he|he
    · exact (V.room.lands (V.lane_bound ha u) he).2
    · exact (V.stamped _ ha).length k E he

def normalize (u : Pick ν n) : Pick ν n :=
  if u.2.val = 0 then (⟨0,V.nonempty⟩,u.2) else u

lemma normalize_id (a : ℕ) (u : Pick ν n) :
    V.slab a (V.normalize u) = V.slab a u := by
  by_cases hu : u.2.val = 0
  · unfold slab current
    simp only [normalize,hu,ite_true,pattern_blank G _ V.room.empty]
  · simp [normalize,hu]

def moves (a : ℕ) (u : Pick ν n) : List (Drop K T q) :=
  if ha : a < m₀ then (V.ready a ha (V.normalize u)).choose else []

lemma fixed (a : ℕ) {u v : Pick ν n} (hu : u.2.val = 0) (hv : v.2.val = 0) :
    V.moves a u = V.moves a v := by
  have he : V.normalize u = V.normalize v := by
    simp only [normalize,ite_eq_left hv,Fin.ext (hu.trans hv.symm)]
  simp only [moves,he]

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Step by step installation of a common history of markers.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}
variable {G : Mesh α} {Y : ℕ → Pattern T K α} {ρ : ℝ}
variable {C ε : ℝ} {l : List (Drop K T q)} {c : Load K T q}
variable {ν m₀ : ℕ}
namespace Terrace
variable (V : Terrace F Z G Y ρ L ξ ν m₀)

lemma service (ha : a < m₀) (u : Pick ν n) :
    Course F (V.moves a u) ∧
    Passes F (V.moves a u) (boundary B (blocks T K α n ν a))
      (boundary B (blocks T K α n ν (a+1))) ∧
    listMarks (V.moves a u) = printAt (2*τ) (V.slab a u) ∧
    (∀ i, |finrank ℚ K*increases (V.moves a u) i - amount (V.slab a u) i| ≤
      levelExpense T K n ξ) ∧ (V.moves a u).length ≤ levelCount T K n := by
  have he := (V.ready a ha (V.normalize u)).choose_spec
  rw [moves,dite_eq_left ha]
  rw [← V.normalize_id a u]
  exact he

def level (_V : Terrace F Z G Y ρ L ξ ν m₀) (a : ℕ) := m₀-(a+1)
def run (x : ℕ → Pick ν n) : ℕ → List (Drop K T q)
  | 0 => []
  | a+1 => run x a ++ V.moves (V.level a) (x a)
def bands (x : ℕ → Pick ν n) : ℕ → Book T K
  | 0 => 0
  | a+1 => bands x a + V.slab (V.level a) (x a)
def cut (_V : Terrace F Z G Y ρ L ξ ν m₀) (a : ℕ) :=
  boundary B (blocks T K α n ν (m₀-a))

lemma flow (x : ℕ → Pick ν n) (ha : a ≤ m₀) :
    Course F (V.run x a) ∧ Passes F (V.run x a) (V.cut a) (V.cut 0) ∧
    (V.run x a).length ≤ a*levelCount T K n := by
  induction a with
  | zero => exact ⟨course_nil,pass_empty le_rfl,Nat.zero_le _⟩
  | succ a ih =>
    obtain ⟨hc,hp,hl⟩ := ih (by omega)
    obtain ⟨hm,hs,_,_,he⟩ := V.service (a:=V.level a) (by unfold level; omega) (x a)
    have hu : V.level a + 1 = m₀-a := by unfold level; omega
    rw [hu] at hs
    rw [run,List.length_append,Nat.succ_mul]
    exact ⟨hc.append hm,hp.append hs,Nat.add_le_add hl he⟩

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Accumulated width estimates after any initial segment of levels.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}
variable {G : Mesh α} {Y : ℕ → Pattern T K α} {ρ : ℝ}
variable {C ε : ℝ} {l : List (Drop K T q)} {c : Load K T q}
variable {ν m₀ : ℕ}
namespace Terrace
variable (V : Terrace F Z G Y ρ L ξ ν m₀)

variable {u₀ : ℕ}
def product (x : ℕ → Pick ν n) (u a : ℕ) := applyAll (original b u) (V.run x a)

lemma recursive (x : ℕ → Pick ν n) (u a : ℕ) :
    V.product x u (a+1) = applyAll (V.product x u a) (V.moves (V.level a) (x a)) := by
  rw [product,run,apply_append,product]

lemma record [NeZero q] (x : ℕ → Pick ν n) (hu : 2^T.height ∣ u₀) (ha : a ≤ m₀) :
    Record F (2*τ) ρ (a*(2*F.A)) (S.baseWidth u₀) (a*levelExpense T K n ξ)
      (V.bands x a) (V.product x u₀ a) := by
  induction a with
  | zero =>
    rw [Nat.cast_zero,zero_mul,zero_mul,bands]
    exact beginning hu
  | succ a ih =>
    have h : V.level a < m₀ := by unfold level; omega
    obtain ⟨hm,_,he,hw,_⟩ := V.service h (x a)
    rw [recursive,bands,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact (ih (by omega)).advance hm he (V.slim h _) hw

lemma max_record [NeZero q] (x : ℕ → Pick ν n) (hu : 2^T.height ∣ u₀) (ha : a ≤ m₀) :
    Record F (2*τ) ρ (m₀*(2*F.A)) (S.baseWidth u₀) (m₀*levelExpense T K n ξ)
      (V.bands x a) (V.product x u₀ a) := by
  have := V.room.price
  have := F.a_pos
  apply (V.record x hu ha).slack
  · gcongr
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (by unfold levelExpense; positivity)

lemma above (x : ℕ → Pick ν n) (u₀ : ℕ) (ha : a ≤ m₀) :
    Above (V.product x u₀ a).M (exp (V.cut a)) := by
  rw [product,marks_apply]
  exact ((V.flow x ha).2.1 _ (fun _ _ he => False.elim (by simp [original] at he))).2

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Packets available at every initial segment of a word and the bound on their residual widths.
-/
noncomputable section
namespace OrderTriple.Placement
open Real Finset Filter NumberField Module
open scoped Classical BigOperators
variable {ι : Type} [Fintype ι] {m : ι → ℕ} {τ u ξ r s t x : ℝ} {a b n : ℕ}
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D : ℕ} {p : Nat.Primes} {B L : ℝ}
open OrderTriple.Tree OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Shaping OrderTriple.Shaping.Batch
variable {T : Layout} {I : Sector} {η z y d g h w v : ℝ} {q : ℕ}

variable {M N : Book T K} {k : Key T K} {i : T.Loc} {s : Slot K}
variable {m m' : Multiset Arc} {E : Arc} {P : ℝ}
open BlockPrime
variable {A : ℝ}
open Drop
variable {η H s r' s' ξ' : ℝ} {n' : ℕ}
variable {S : Sites K D} {b : Batch S T q} {U : Fan η T I} {F : Shop b U H}
variable {α : Type} [LinearOrder α] [Fintype α] {j : ℕ}
variable {P₀ : ℕ → Nat.Primes} {p₀ : Nat.Primes} {W : ℝ} {N₀ : ℕ}
variable {Z : Slots K P₀ p₀ n N₀ W B τ} {a₀ a₁ a₂ a₃ : ℕ} {E' : Arc}
variable {G : Mesh α} {Y : ℕ → Pattern T K α} {ρ : ℝ}
variable {C ε : ℝ} {l : List (Drop K T q)} {c : Load K T q}
variable {ν m₀ : ℕ}
namespace Terrace
variable (V : Terrace F Z G Y ρ L ξ ν m₀)

structure Rich (_V : Terrace F Z G Y ρ L ξ ν m₀) (u : ℕ) : Prop where
  divides : 2^T.height ∣ u
  space : Fits F (2*τ) ρ (m₀*(2*F.A)) (S.baseWidth u) (m₀*levelExpense T K n ξ)

def drift (_V : Terrace F Z G Y ρ L ξ ν m₀) :=
  widthError T K (2*τ) ρ (m₀*(2*F.A)) (m₀*levelExpense T K n ξ)

variable {u₀ : ℕ} [NeZero q] (x : ℕ → Pick ν n) (hu : V.Rich u₀) (ha : a ≤ m₀)

include hu ha in
lemma room_for : Suited (V.product x u₀ a) F :=
  (V.max_record x hu.divides ha).suited hu.space

def packet (hu : V.Rich u₀) (ha : a ≤ m₀) := (V.room_for x hu ha).build

lemma close_width :
    |(V.packet x hu ha).width - finrank ℚ K*S.baseWidth u₀| ≤ V.drift :=
  (V.max_record x hu.divides ha).deviation hu.space.pos hu.space.pad

lemma close_spread : (V.packet x hu ha).e ≤ q*I.mass*F.t := F.limit

lemma packet_marks : (V.packet x hu ha).M = printAt (2*τ) (V.bands x a) :=
  (V.record x hu.divides ha).marks

lemma packet_input (i : T.Loc) :
    |finrank ℚ K*(((V.packet x hu ha).X i).width - T.share i*S.baseWidth u₀) -
      amount (V.bands x a) i| ≤ a*levelExpense T K n ξ :=
  (V.record x hu.divides ha).widths i

end Terrace

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
The full output price in crate normalization and the comparison from above.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
open OrderTriple.Hall
namespace Batch
variable {S : Sites K D} {b : Batch S T q}

namespace Crate
variable {m : ℕ}
def each (P : TestPrice K) (p : Crate b U H) (m : ℕ) (u t : ℝ) :=
  P.cost (p.panel.inspect m u t) - p.rent

def nominal (I : Sector) (q m : ℕ) (e x u t : ℝ) :=
  q*I.mass*(u*x+(t-u)*(e*log m))

lemma diagonal (pr : Profiles) (P : PriceSystem K) {J : Type} [Fintype J]
    (R : J → Crate b U H) (d : J → ℝ) :
    cost P R m t 1 d = ∑ i, each P.C (R i) m (d i) t := by
  rw [cost,split_price pr P.C_transfer]
  simp only [each,Finset.sum_sub_distrib]

lemma fixed_price (p : Crate b U H) (Z : ScaledModel v κ) [Z.WindowLaws] :
    p.F.lo ≤ Z.testPrice.cost p.F.background ∧
    Z.testPrice.cost p.F.background ≤ p.F.hi := by
  have hs := p.ok.attach.steady Z zero_le_one
  rw [Test.scale_one,one_mul,one_mul] at hs
  rw [← Asymptotic.const_le (u:=Z.U),← Asymptotic.const_le (u:=Z.U)
    (a:=Z.testPrice.cost p.F.background),Z.const_testPrice]
  exact hs.cost

lemma ceiling_model [NeZero q] [NeZero m] (p : Crate b U H)
    (Z : ScaledModel v κ) [Z.WindowLaws] (hh : 0 ≤ h) (ht : h ≤ t) (he : h ≤ H) :
    each Z.testPrice p m h t ≤ nominal I q m (finrank ℚ K) p.width h t + 2*p.e := by
  have hb := b.upper_prefix U p.X p.ok (M:=p.M) (L:=Z) m hh he he ht
  unfold net at hb
  change Z.testPrice.cost (p.panel.inspect m h t) - Z.testPrice.cost p.F.background -
    q*I.mass*runLength p.M*H ≤ nominal I q m (finrank ℚ K) p.width h t + p.e at hb
  rw [each,rent]
  linarith only [hb,p.ok.spread,(p.fixed_price Z).2]

lemma ceiling [NeZero q] [NeZero m] (pr : Profiles) (P : PriceSystem K)
    (p : Crate b U H) (hh : 0 ≤ h) (ht : h ≤ t) (he : h ≤ H) :
    each P.C p m h t ≤ nominal I q m (finrank ℚ K) p.width h t + 2*p.e := by
  refine TestPrice.transferLE P.C_transfer (fun C => each C p m h t)
    (fun _ => nominal I q m (finrank ℚ K) p.width h t + 2*p.e)
    ((TestPrice.Aff.cost (p.panel.inspect m h t)).sub (.const _)) (.const _) ?_
  intro Z
  let _ := pr.laws Z
  exact p.ceiling_model Z hh ht he
end Crate

end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Full output calibration from below for the canonical initial packet.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
open OrderTriple.Hall
namespace Batch
variable {S : Sites K D} {b : Batch S T q}
open Degree
variable {F : Shop b U H} {a₀ m : ℕ} [NeZero q]
variable (hc : Suited (⟨b.inputs a₀,0⟩ : Load K T q) F)

def allowance (b : Batch S T q) (a : ℕ) (η h ε : ℝ) :=
  3*T.height*ε*(q*finrank ℚ K*S.baseWidth a) + 4*h*Readout.deficit S.union T (b.N a) η

lemma first_model (Z : ScaledModel v κ) [Z.WindowLaws] (sat : Segre.Saturated Z.series)
    (ha : 2^T.height ∣ a₀)
    (hr : Readout.RangeOK S.union T (b.N a₀) η H H t z ε)
    (hm : m ≤ a₀) (hh : h ≤ t) :
    Crate.nominal I q (D^m) (finrank ℚ K) (finrank ℚ K*S.baseWidth a₀) h t -
      (I.mass*b.allowance a₀ η t ε + 2*hc.build.e) ≤
      Crate.each Z.testPrice hc.build (D^m) h t := by
  have hp := b.raw_prefix U hc.exists_build.choose_spec Z sat ha hr hm hh
  have ht : Z.testPrice.cost (lowerBy H hc.exists_build.choose.background +
      inspectAt hc.exists_build.choose_spec.typed (D^m) h t) ≤
      Z.testPrice.cost (hc.build.panel.inspect (D^m) h t) := by
    apply Z.testPrice_le
    change (hc.build.F.background + inspectAt hc.build.ok.typed (D^m) h t).read Z ≤
      (b.exhibit U _ hc.build.ok hc.build.M H + inspectAt hc.build.ok.typed (D^m) h t).read Z
    rw [exhibit,Test.read_add,Test.read_add,Test.read_add]
    exact sup_le_sup_right le_sup_left _
  have hn : runLength hc.build.M = 0 := by
    change runLength (0 : T.Loc → Multiset (Slot K)) = 0
    simp [runLength]
  have hb := (hc.build.fixed_price Z).1
  change hc.build.F.lo ≤ Z.testPrice.cost (lowerBy H hc.exists_build.choose.background) at hb
  rw [Readout.earned,N,S.total _ b.twice] at hp
  rw [Crate.each,Crate.rent,hn,Crate.nominal,allowance,N,Nat.cast_pow]
  rw [show hc.build.e = T.joins * vertexFee K q (H+H) F.J₀ F.d from rfl]
  linarith only [hp,ht,hb]

lemma first_price (pr : Profiles) (bo : Bose) (se : SegreTheory) (P : PriceSystem K)
    (ha : 2^T.height ∣ a₀) (hr : Readout.RangeOK S.union T (b.N a₀) η H H t z ε)
    (hm : m ≤ a₀) (hh : h ≤ t) :
    Crate.nominal I q (D^m) (finrank ℚ K) (finrank ℚ K*S.baseWidth a₀) h t -
      (I.mass*b.allowance a₀ η t ε + 2*hc.build.e) ≤
      Crate.each P.C hc.build (D^m) h t := by
  refine TestPrice.transferLE P.C_transfer' (fun _ =>
    Crate.nominal I q (D^m) (finrank ℚ K) (finrank ℚ K*S.baseWidth a₀) h t -
      (I.mass*b.allowance a₀ η t ε + 2*hc.build.e))
    (fun C => Crate.each C hc.build (D^m) h t) (.const _)
    ((TestPrice.Aff.cost (hc.build.panel.inspect (D^m) h t)).sub (.const _)) ?_
  intro Z
  let _ := pr.laws Z.val
  let _ := pr
  let _ := bo
  let _ := se
  exact first_model hc Z.val (Segre.saturated P Z.val Z.property) ha hr hm hh

end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Carry the single-packet lower bound through a shared list of instructions.
-/
noncomputable section
namespace OrderTriple.Shaping
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width OrderTriple.Tree
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {T : Layout}
variable {v : FinPlace K} {B L C ε : ℝ}
open ProbeCalculus Cone WindowPrice
variable {η h H t z r r' s δ e e' : ℝ} {I : Sector} {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {W : World Z.series} {a : T.Loc → ℕ}
variable {U : Fan η T I} {X Y : T.Loc → Leaf K q} {M N : T.Loc → Multiset (Slot K)}
open OrderTriple.Hall
namespace Batch
variable {S : Sites K D} {b : Batch S T q}

open Drop Degree
variable {F : Shop b U H} {a₀ m : ℕ} [NeZero q] {l : List (Drop K T q)}
variable {c : Load K T q}

omit [NeZero q] in
lemma transfer_one (pr : Profiles) (P : PriceSystem K) {J : Type} [Fintype J] [Unique J]
    (hc hf : Crate b U H) (hh : h ≤ t) {x : ℝ}
    (hx : Crate.Moves P m t (fun _ : J => hc) (fun _ => hf) x) :
    Crate.each P.C hc m h t - q*I.mass*H*hc.width ≤
    Crate.each P.C hf m h t - q*I.mass*H*hf.width + q*I.mass*x := by
  have hy := hx (1 : Matrix J J (𝓞 K)) (fun _ => h) (fun _ => hh)
  rw [Crate.diagonal pr,Crate.diagonal pr] at hy
  simpa only [Crate.credit,Fintype.sum_unique] using hy

lemma carry (pr : Profiles) (P : PriceSystem K) (ht : 0 ≤ t) (he : 3^T.height*t ≤ H)
    (hc : Suited c F) (hf : Suited (applyAll c l) F) (hh : h ≤ t)
    (hl : FitRun F l c.X) (hs : Spaced H F.A F.δ l c.M) :
    Crate.each P.C hc.build (D^m) h t - q*I.mass*H*hc.build.width ≤
    Crate.each P.C hf.build (D^m) h t - q*I.mass*H*hf.build.width +
      q*I.mass*(l.length*F.error) := by
  apply transfer_one (J:=Unit) pr P _ _ hh
  exact drive (m:=m) (R:=fun _ : Unit => c) pr P ht he
    (fun _ => hc) (fun _ => hf) (fun _ => hl) (fun _ => hs)

lemma initial_width (ha : 2^T.height ∣ a₀)
    (hc : Suited (⟨b.inputs a₀,0⟩ : Load K T q) F) :
    hc.build.width = finrank ℚ K*S.baseWidth a₀ := by
  change remaining (b.inputs a₀) 0 = _
  simp [remaining,b.size ha,← Finset.sum_mul,runLength,Layout.sum_share]

lemma history_lower (pr : Profiles) (bo : Bose) (se : SegreTheory) (P : PriceSystem K)
    (ha : 2^T.height ∣ a₀)
    (hr : Readout.RangeOK S.union T (b.N a₀) η H H t z ε)
    (hm : m ≤ a₀) (hh : h ≤ t)
    (hc : Suited (⟨b.inputs a₀,0⟩ : Load K T q) F)
    (hf : Suited (applyAll ⟨b.inputs a₀,0⟩ l) F)
    (hl : Course F l) (hs : Passes F l r s) :
    Crate.nominal I q (D^m) (finrank ℚ K) (finrank ℚ K*S.baseWidth a₀) h t -
      (I.mass*b.allowance a₀ η t ε + 2*hc.build.e + q*I.mass*(l.length*F.error)) -
      q*I.mass*H*(finrank ℚ K*S.baseWidth a₀) ≤
      Crate.each P.C hf.build (D^m) h t - q*I.mass*H*hf.build.width := by
  have hp := first_price hc pr bo se P ha hr hm hh
  have hv := carry (m:=m) pr P hr.pos hr.height hc hf hh
    (hl ⟨b.inputs a₀,0⟩ (fresh_inputs ha)).1 (hs 0 (by simp [Above])).1
  rw [initial_width ha hc] at hv
  linarith only [hp,hv]

end Batch

end OrderTriple.Shaping
end
