import Conjectures.Erdos.Oai14OrderTriple.DigitRuns

/-
SPDX-License-Identifier: Apache-2.0
The uniform comparison through a full finite schedule of drops, for any collection of old packet histories.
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
open BlockPrime
variable {A D₀ J₀ u w : ℝ}
open Drop
variable {c : Load K T q} {F : Shop b U H} {f : Drop K T q} {l : List (Drop K T q)}

variable {J : Type} [Fintype J] [Nonempty J] [NeZero q] {R : J → Load K T q} {m : ℕ}

lemma drive_one (pr : Profiles) (P : PriceSystem K) (hh : 0 ≤ h) (he : 3^T.height*h ≤ H)
    (hc : ∀ j, Suited (R j) F) (hf : ∀ j, Suited (f.nextLoad (R j)) F)
    (hl : ∀ j, f.Legal U (R j).X H F.A D)
    (hs : ∀ j, f.Apart (R j).M H F.A F.δ) :
    Crate.Moves P (D^m) h (fun j => (hc j).build) (fun j => (hf j).build) F.error := by
  obtain ⟨i⟩ := ‹Nonempty J›
  refine Crate.transit (a:=f.a) (v:=f.v) pr P (hl i).pos ?_ F.step hh he (hl i).unit ?_
  · intro Z _ j
    exact ⟨f.Y,f.N,⟨rfl,rfl⟩,(hl j).read F.step (hs j)⟩
  · intro j
    obtain ⟨r,hr,ha,hδ⟩ := hs j
    exact (hc j).spend (hl j).pos hr ha
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right F.a_pos) (hl j).pos.le).trans hδ)

lemma drive (pr : Profiles) (P : PriceSystem K) (hh : 0 ≤ h) (he : 3^T.height*h ≤ H)
    (hc : ∀ j, Suited (R j) F) (hf : ∀ j, Suited (applyAll (R j) l) F)
    (hl : ∀ j, FitRun F l (R j).X) (hs : ∀ j, Spaced H F.A F.δ l (R j).M) :
    Crate.Moves P (D^m) h (fun j => (hc j).build) (fun j => (hf j).build) (l.length*F.error) := by
  induction l generalizing R with
  | nil =>
    rw [List.length_nil,Nat.cast_zero,zero_mul]
    exact Crate.Moves.refl _
  | cons f l ih =>
    have hn (j) := Suited.next (f:=f) (l:=l) (c:=R j) (hf j).toEnough (hl j)
    simp only [FitRun,Spaced] at hl hs
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    apply Crate.Moves.trans (J:=J) (R':=fun j => (hn j).build)
    · exact drive_one (m:=m) (R:=R) (f:=f) pr P hh he hc hn (fun j => (hl j).1) (fun j => (hs j).1)
    · exact ih (R:=fun j => f.nextLoad (R j)) hn hf (fun j => (hl j).2.2) (fun j => (hs j).2)
end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
A decreasing sequence of separated bands realizes an ordered traversal of the residue places.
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
open BlockPrime
variable {A D₀ J₀ u w : ℝ}
open Drop
variable {c : Load K T q} {F : Shop b U H} {f : Drop K T q} {l : List (Drop K T q)}
variable {p : ℕ} {R : Low K p}

namespace Run
variable {a : Run T R} {m : ℕ} {j : R.ι} {V : Finset R.ι}

lemma pass_piece (hg : Gap F u) (hr : r ≤ s) (he : exp r ≤ (a.E j).lo)
    (hs : (a.E j).hi ≤ exp (s-u)) : Passes F [a.piece m j q] r s := by
  refine pass_one hg (a.E j).hi_pos hs hr ?_
  intro i d hd
  by_cases hi : i=a.i
  · simp [piece,insertSlot,hi] at hd
    subst d
    exact he
  simp [piece,insertSlot,hi] at hd

lemma pass_stack {L : List R.ι} (hg : Gap F u) (hr : r ≤ s)
    (he : ∀ j ∈ L, exp r ≤ (a.E j).lo)
    (hs : ∀ j ∈ L, (a.E j).hi ≤ exp (s-u))
    (hh : L.Pairwise (fun i j => (a.E j).hi ≤ exp (log (a.E i).lo - u))) :
    Passes F (a.stack q m L) r s := by
  induction L generalizing m s with
  | nil => exact pass_empty hr
  | cons j L ih =>
    obtain ⟨hw,hl⟩ := List.pairwise_cons.mp hh
    let t := min s (log (a.E j).lo)
    have hu : r ≤ t := le_min hr ((le_log_iff_exp_le (a.E j).pos).mpr (he j List.mem_cons_self))
    apply Passes.append (l:=[a.piece m j q]) (l':=a.stack q 1 L) (t:=t)
    · exact pass_piece hg (min_le_left ..)
        ((le_log_iff_exp_le (a.E j).pos).mp (min_le_right ..)) (hs j List.mem_cons_self)
    apply ih hu (fun i hi => he i (List.mem_cons_of_mem _ hi)) _ hl
    intro i hi
    unfold t
    rcases le_total s (log (a.E j).lo) with h|h
    · rw [min_eq_left h]
      exact hs i (List.mem_cons_of_mem _ hi)
    · rw [min_eq_right h]
      exact hw i hi
end Run
end Batch

end OrderTriple.Shaping
end

/-
SPDX-License-Identifier: Apache-2.0
Use the same interval subdivision for the shape of every symbol at every address.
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
variable {α : Type} [LinearOrder α] [Fintype α]

structure Mesh (α : Type) where
  step : α → ℝ
  pos (i : α) : 0 < step i

namespace Mesh
variable (G : Mesh α) (S : Finset α) (a : α)

def width := ∑ i ∈ S, G.step i
def size := G.width univ
def first (a : α) := frontSum univ G.step a
def part (x : ℝ) (a : α) : Arc := ⟨x,G.step a,G.pos a⟩
def row (u : ℝ) := S.val.map fun a => G.part (u+G.first a) a
def back (xi : α → ℝ) := univ.val.map fun a => G.part (xi a) a

def goal (a : α) :=
  if a ∈ S then G.size + frontSum S G.step a else G.first a

omit [LinearOrder α] [Fintype α] in
lemma width_ge : 0 ≤ G.width S := sum_nonneg (fun i _ => (G.pos i).le)

omit [LinearOrder α] in
lemma width_le : G.width S ≤ G.size :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (G.pos i).le)

omit [LinearOrder α] in
lemma size_ge : 0 ≤ G.size := G.width_ge _
lemma first_ge : 0 ≤ G.first a := prefix_nonneg (fun j => (G.pos j).le) _
lemma ends : G.first a + G.step a ≤ G.size :=
  prefix_end (fun j => (G.pos j).le) (mem_univ a)
lemma first_le : G.first a ≤ G.size :=
  (le_add_of_nonneg_right (G.pos a).le).trans (G.ends a)

lemma goal_bounds : 0 ≤ G.goal S a ∧ G.goal S a ≤ 2*G.size := by
  rw [goal]
  split
  · next ha =>
    have h := prefix_end (fun j => (G.pos j).le) ha
    have he : frontSum S G.step a ≤ G.width S := (le_add_of_nonneg_right (G.pos a).le).trans h
    exact ⟨add_nonneg G.size_ge (prefix_nonneg (fun j => (G.pos j).le) _),
      by linarith [G.width_le S]⟩
  exact ⟨G.first_ge a,by linarith [G.first_le a,G.size_ge]⟩

lemma row_width : spanOf (G.row S u) = G.width S := by
  change ((G.row S u).map Arc.w).sum = _
  rw [row,Multiset.map_map]
  rfl

omit [LinearOrder α] in
lemma back_width (xi : α → ℝ) : spanOf (G.back xi) = G.size := by
  change ((G.back xi).map Arc.w).sum = _
  rw [back,Multiset.map_map]
  rfl

end Mesh

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Every selected cell displaces its own filler into a single adjacent interval.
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
variable {α : Type} [LinearOrder α] [Fintype α]

namespace Mesh
variable (G : Mesh α) (S : Finset α) {xi : α → ℝ}

lemma member {a : α} (h : a ∈ S) : G.part (u+G.first a) a ∈ G.row S u :=
  Multiset.mem_map.mpr ⟨a,h,rfl⟩

omit [LinearOrder α] in
lemma filled (a : α) : G.part (xi a) a ∈ G.back xi :=
  Multiset.mem_map.mpr ⟨a,mem_univ _,rfl⟩

lemma packed (hu : Hits τ P u 0) (he : ∀ a, Hits τ P (xi a) (G.goal S a)) :
    Tiled P τ (G.row S u + G.back xi) 0 (G.size+G.width S) := by
  apply Tiled.splice
  · apply ordered_tiles (V:=univ) (f:=G.step)
    intro i _
    by_cases hi : i ∈ S
    · exact tiled_one (E:=G.part (u+G.first i) i)
        (Multiset.mem_add.mpr (.inl (G.member S hi))) (hu.shift (y:=G.first i))
    · have h := he i
      rw [goal,ite_eq_right hi] at h
      rw [zero_add]
      exact tiled_one (E:=G.part (xi i) i)
        (Multiset.mem_add.mpr (.inr (G.filled i))) h
  · rw [zero_add]
    apply ordered_tiles (V:=S) (f:=G.step)
    intro i hi
    have h := he i
    rw [goal,ite_eq_left hi] at h
    exact tiled_one (E:=G.part (xi i) i)
      (Multiset.mem_add.mpr (.inr (G.filled i))) h

lemma initial (hu : Hits τ P u 0) (he : ∀ a, Hits τ P (xi a) (G.goal S a))
    (hE : Hits τ P E.x (G.size+G.width S)) (hw : E.w = L-G.size) :
    Tiled P τ (G.row S u + (G.back xi + {E})) 0 (L+G.width S) := by
  have hh := (G.packed S hu he).join
    (tiled_one (m:={E}) (E:=E) (by simp) (by simpa using hE))
  rw [add_assoc,hw,show G.size+G.width S+(L-G.size)=L+G.width S by ring] at hh
  exact hh
end Mesh

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Realize the very same group either inside the completion tiling or by traversing its residue factors.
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
namespace Spool
variable (V : Spool K D L A ξ w) (k : Key T K)

variable (d : ℝ) (x : V.R.ι → ℝ)
def series : Run T V.R :=
  ⟨k.1,k.2,fun i => (V.arc x i).pad (shade T k.1) d⟩

lemma legal (hd : 0 ≤ d) : (V.series k d x).OK D A := by
  refine ⟨V.p.prop,V.free.2,V.free.1,V.hi,fun i => ?_⟩
  change _ ≤ ((V.arc x i).pad _ d).len
  rw [Arc.pad_len _ _ hd]
  exact (V.covers i).trans (le_add_of_nonneg_right (by positivity))

lemma print_group :
    printAt d (singleton k (V.group x)) = (V.series k d x).stripes := by
  funext i
  rw [print_singleton,Run.stripes,Finset.sum_apply,group,Multiset.map_map]
  simp only [series,Run.insertSlot]
  by_cases hi : i=k.1
  · subst i
    simp only
    change (univ : Finset V.R.ι).val.map (fun j => stamp k.1 k.2 d (V.arc x j)) =
      ∑ j, ({stamp k.1 k.2 d (V.arc x j)} : Multiset (Slot K))
    have he (s : Finset V.R.ι) : s.val.map (fun j => stamp k.1 k.2 d (V.arc x j)) =
        ∑ j ∈ s, ({stamp k.1 k.2 d (V.arc x j)} : Multiset (Slot K)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.sum_insert hj,Finset.insert_val_of_notMem hj,Multiset.map_cons,ih,
          Multiset.singleton_add]
    exact he _
  · simp [hi]

lemma gain [NeZero q] (hd : 0 ≤ d) :
    Drop.increases ((V.series k d x).drops q) i = if i=k.1 then log V.p.val else 0 :=
  Run.gain (V.legal k d x hd) _
end Spool

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Assembling a ticket for a separated residue run, with the field degree as a uniform bound on its length.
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

namespace Spool
variable (V : Spool K D L F.A ξ w) (k : Key T K) (x : V.R.ι → ℝ)
lemma ticket [NeZero q] (ht : 0 ≤ τ) (he : 0 ≤ ξ)
    (hp : Passes F ((V.series k τ x).drops q) r s) :
    Ticket F τ (singleton k (V.group x)) r s ξ (finrank ℚ K) := by
  have h := V.legal k τ x ht
  refine ⟨_,Run.course h,hp,?_,fun i => ?_,Run.count_drops h⟩
  · rw [Run.list_eq,V.print_group]
  · rw [V.gain k τ x ht,single_amount,V.group_span]
    by_cases hi : i = k.1
    · rw [ite_eq_left hi,ite_eq_left hi,abs_of_nonpos (sub_nonpos.mpr V.budget),neg_sub]
      exact V.near
    simpa [hi] using he

lemma pass (hg : Gap F u) (hrs : r ≤ s)
    (hl : ∀ i, r ≤ shade T k.1 + x i - |τ|)
    (hu : ∀ i, shade T k.1 + (V.arc x i).endPt + |τ| ≤ s-u)
    (ho : univ.toList.Pairwise fun i j => (V.arc x j).endPt + 2*|τ| + u ≤ x i) :
    Passes F ((V.series k τ x).drops q) r s := by
  apply Run.pass_stack hg hrs
  · exact fun i _ => exp_le_exp.mpr (hl i)
  · exact fun i _ => exp_le_exp.mpr (hu i)
  apply ho.imp
  intro i j h
  change exp (shade T k.1 + (V.arc x j).endPt + |τ|) ≤
    exp (log (exp (shade T k.1 + x i - |τ|))-u)
  rw [log_exp,exp_le_exp]
  linarith

end Spool

def reverseIndex (i : ι) := Fintype.card ι - ((univ : Finset ι).toList.idxOf i + 1)

lemma reverse_lt (i : ι) : reverseIndex i < Fintype.card ι := by
  have hi := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨i⟩)
  unfold reverseIndex
  omega

lemma reverse_sorted (ι : Type) [Fintype ι] :
    (univ : Finset ι).toList.Pairwise fun i j => reverseIndex j < reverseIndex i := by
  rw [List.pairwise_iff_get]
  intro i j hi
  rw [reverseIndex,reverseIndex,List.get_idxOf (nodup_toList _),List.get_idxOf (nodup_toList _)]
  have hj := j.isLt.trans_eq (show (univ : Finset ι).toList.length = Fintype.card ι by simp)
  change i.val < j.val at hi
  omega

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Complete simultaneous tilings at all automorphisms with one common prime.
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

lemma Free.witness (h : Free K D p) : ∃ v : FinPlace K, v.resPrime = p ∧ v.abv (discr K) = 1 := by
  obtain ⟨R⟩ := Width.low_exists (K:=K) p.prop.one_lt
  obtain ⟨i⟩ := occurs R p.prop
  exact ⟨R.v i,Subtype.ext (above R p.prop i),does_not_divide R h.2 p.prop i⟩

lemma ticket_close [IsGalois ℚ K] [NeZero q] (pr : Profiles) (lo : Jets.Lower K)
    (hp : Free K D p) (hl : log p.val ≤ F.A)
    (h : ∀ j, Tiled (ePeriod K p) τ (M j) 0 (log p.val))
    (hw : ∀ j, spanOf (M j) = log p.val)
    (hg : Gap F u) (hrs : r ≤ s) (hb : ∀ i, shade T i + log p.val ≤ s-u)
    (he : ∀ j, ∀ E ∈ M j,
      r ≤ shade T j.1 + E.x - |τ| ∧ shade T j.1 + E.endPt + |τ| ≤ s-u) :
    Ticket F τ M r s 0 1 := by
  have hf := tiled_turns h hb (fun j E hE => (he j E hE).2)
  obtain ⟨v,rfl,hu⟩ := hp.witness
  have ht := closing pr lo hu hp.1 hl hf
  refine ⟨_,ht,pass_one hg hf.pos le_rfl hrs ?_,?_,fun i => ?_,le_rfl⟩
  · intro i t hmem
    change t ∈ printAt τ M i at hmem
    obtain ⟨σ,E,hE,rfl⟩ := mem_print.mp hmem
    exact exp_le_exp.mpr (he (i,σ) E hE).1
  · simp [listMarks,Batch.close]
  · have hc : Fintype.card Gal(K/ℚ) = finrank ℚ K :=
      (Nat.card_eq_fintype_card.symm).trans (IsGalois.card_aut_eq_finrank ℚ K)
    rw [close_increase]
    simp [amount,hw,hc]

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
The lengths of current marker bands and the common filler lengths at a single address.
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

abbrev Pattern (T : Layout) (K : Type) [Field K] [NumberField K] (α : Type) :=
  Key T K → Finset α

def pattern (G : Mesh α) (Y : Pattern T K α) (u : ℝ) : Book T K :=
  fun a => G.row (Y a) u

def difference (G : Mesh α) (P : ℕ → Nat.Primes) (Y : ℕ → Pattern T K α)
    (j : ℕ) (k : Key T K) :=
  log (P j).val - G.width (Y j k)

def quota (G : Mesh α) (P : ℕ → Nat.Primes) (Y : ℕ → Pattern T K α)
    (j : ℕ) (k : Key T K) :=
  difference G P Y (j+1) k - difference G P Y j k

variable {G : Mesh α} {P₀ : ℕ → Nat.Primes} {Y : ℕ → Pattern T K α}
  {R : ℕ → Book T K}

def collected (M : Book T K) (R : ℕ → Book T K) (j : ℕ) : Book T K :=
  M + ∑ i ∈ range j, R i

lemma collected_zero : collected M R 0 = M := by simp [collected]
lemma collected_succ : collected M R (j+1) = collected M R j + R j := by
  rw [collected,sum_range_succ,collected,add_assoc]

lemma pattern_span : spanOf (pattern G (Y j) u k) = G.width (Y j k) :=
  G.row_width _

lemma pattern_blank (G : Mesh α) (Y : Pattern T K α) (h : ∀ k, Y k = ∅) (u : ℝ) :
    pattern G Y u = 0 := by funext i; simp [pattern,Mesh.row,h]

omit [Fintype α] [LinearOrder α] in
lemma collected_span (hb : spanOf (M k) = difference G P₀ Y 0 k)
    (he : ∀ i < j, spanOf (R i k) = quota G P₀ Y i k) :
    spanOf (collected M R j k) = difference G P₀ Y j k := by
  induction j with
  | zero => rwa [collected_zero]
  | succ j ih =>
    rw [collected_succ,Pi.add_apply,map_add,ih (fun _ h => he _ (by omega)),he _ (by omega),quota]
    ring

lemma collected_tiles
    (hb : Tiled (ePeriod K (P₀ j)) τ (pattern G (Y j) u k + M k) 0
      (G.width (Y j k) + difference G P₀ Y 0 k))
    (he : ∀ i < j, Tiled (ePeriod K (P₀ j)) τ (R i k)
      (G.width (Y j k) + difference G P₀ Y i k) (quota G P₀ Y i k)) :
    Tiled (ePeriod K (P₀ j)) τ ((pattern G (Y j) u + collected M R j) k) 0
      (log (P₀ j).val) := by
  suffices H : ∀ i ≤ j, Tiled (ePeriod K (P₀ j)) τ ((pattern G (Y j) u + collected M R i) k) 0
      (G.width (Y j k) + difference G P₀ Y i k) by
    simpa [difference] using H j le_rfl
  intro i hi
  induction i with
  | zero => rw [collected_zero]; exact hb
  | succ i ih =>
    have h₁ := ih (by omega)
    have h₂ := he i (by omega)
    rw [collected_succ,← add_assoc,Pi.add_apply,show G.width (Y j k) + difference G P₀ Y (i+1) k =
      G.width (Y j k) + difference G P₀ Y i k + quota G P₀ Y i k by unfold quota; ring]
    exact h₁.join (by simpa using h₂)

end OrderTriple.Placement
end

/-
SPDX-License-Identifier: Apache-2.0
Carry a ticket for the initial completion through every remaining group in decreasing order.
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
variable {G : Mesh α} {P₀ : ℕ → Nat.Primes} {Y : ℕ → Pattern T K α}
  {R : ℕ → Book T K} {wall : ℕ → ℝ}

lemma extend_level (hj : j ≤ n) (he : 0 ≤ ξ)
    (ht : Ticket F τ (N+collected M R j) r (wall j) 0 1)
    (hr : ∀ i < n, Ticket F τ (R i) (wall i) (wall (i+1)) ξ n') :
    Ticket F τ (N+collected M R n) r (wall n) (n*ξ) (1+n*n') := by
  induction n,hj using Nat.le_induction with
  | base =>
    exact ht.mono le_rfl le_rfl (by positivity) (Nat.le_add_right ..)
  | succ n hn ih =>
    have hp := (hr n (by omega)).add (ih (fun i hi => hr i (by omega)))
    rw [collected_succ,← add_assoc,add_comm _ (R n),Nat.cast_add,Nat.cast_one,add_mul,one_mul, add_comm _ ξ,Nat.add_mul,one_mul,← add_assoc 1,add_comm _ n']
    exact hp

lemma completion_ticket [IsGalois ℚ K] [NeZero q] (pr : Profiles) (lo : Jets.Lower K)
    (hp : Free K D (P₀ j)) (hl : log (P₀ j).val ≤ F.A) (hg : Gap F h) (hrs : r ≤ s)
    (hb : ∀ i, shade T i + log (P₀ j).val ≤ s-h)
    (he : ∀ k, ∀ E ∈ (pattern G (Y j) u + collected M R j) k,
      r ≤ shade T k.1 + E.x - |τ| ∧ shade T k.1 + E.endPt + |τ| ≤ s-h)
    (hd : ∀ k, spanOf (M k) = difference G P₀ Y 0 k)
    (hd' : ∀ k, ∀ i < j, spanOf (R i k) = quota G P₀ Y i k)
    (ha : ∀ k, Tiled (ePeriod K (P₀ j)) τ (pattern G (Y j) u k + M k) 0
      (G.width (Y j k) + difference G P₀ Y 0 k))
    (ha' : ∀ k, ∀ i < j, Tiled (ePeriod K (P₀ j)) τ (R i k)
      (G.width (Y j k) + difference G P₀ Y i k) (quota G P₀ Y i k)) :
    Ticket F τ (pattern G (Y j) u + collected M R j) r s 0 1 := by
  apply ticket_close pr lo hp hl (fun k => collected_tiles (ha k) (ha' k)) _ hg hrs hb he
  intro k
  rw [Pi.add_apply,map_add,pattern_span,collected_span (hd k) (hd' k),difference]
  ring

end OrderTriple.Placement
end
