import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M001
import Conjectures.Erdos.MerelAllDimensions.M020

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Combinatorics.SurfaceMap.EdgeBound
section
open Finset commutatorElement
namespace PlaneNet
variable {E V C : Type} {M : V → List (Dart E)} {out : List (Dart E)} {γ : ℕ}
structure IsQuasimorphism {G : Type} [Group G] (φ : G → ℤ) (D : ℤ) : Prop where
  /-- The product defect is bounded above. -/ add_le : ∀ g h, φ g + φ h ≤ φ (g * h) + D
  inv : ∀ g, φ g⁻¹ = -φ g
theorem IsQuasimorphism.sum_le {G ι : Type} [Group G] {φ : G → ℤ} {D : ℤ}
    (hφ : IsQuasimorphism φ D) {s : Finset ι} {r : ι → G} {g : G}
    (hg : g ∈ ((∏ i ∈ s, conjClass (r i)) * commutators G ^ γ).1) :
    ∑ i ∈ s, φ (r i) ≤ φ g + (3 * #s + 4 * γ) * D := by
  have conj (a b) : φ b ≤ φ (a * b * a⁻¹) + 2 * D := by
    linear_combination hφ.add_le a b + hφ.add_le (a * b) a⁻¹ - hφ.inv a
  have commutator (a b : G) : 0 ≤ φ ⁅a, b⁆ + 3 * D := by
    rw [commutatorElement_def]
    linear_combination conj a b + hφ.add_le (a * b * a⁻¹) b⁻¹ - hφ.inv b
  have handles (n : ℕ) : ∀ c ∈ (commutators G ^ n).1, 0 ≤ φ c + 4 * n * D := by
    induction n with
    | zero =>
      rintro _ rfl
      grind [hφ.inv 1, inv_one]
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      rintro _ ⟨c, hc, _, ⟨a, b, rfl⟩, rfl⟩
      linear_combination ih c hc + commutator a b + hφ.add_le c ⁅a, b⁆
  induction s using cons_induction generalizing g with
  | empty => simpa using handles γ g (by simpa using hg)
  | cons i s hi ih =>
    rw [prod_cons, mul_assoc] at hg
    obtain ⟨x, hx, y, hy, rfl⟩ := hg
    obtain ⟨a, rfl⟩ := isConj_iff.1 hx
    rw [sum_cons, card_cons, Nat.cast_succ]
    linear_combination conj a (r i) + ih hy + hφ.add_le (a * r i * a⁻¹) y
section Changes
open FreeGroup
variable [DecidableEq C]
def changes : List C → ℕ
  | a :: b :: l => (if a = b then 0 else 1) + changes (b :: l)
  | _ => 0
theorem changes_append (l m : List C) :
    changes l + changes m ≤ changes (l ++ m) ∧ changes (l ++ m) ≤ changes l + changes m + 1 := by
  fun_induction changes l with
  | case1 a b l ih => grind [changes]
  | case2 l => rcases l with _ | ⟨_, _ | _⟩ <;> cases m <;> grind [changes]
theorem card_toFinset_le_changes (l : List C) : #l.toFinset ≤ changes l + 1 := by
  fun_induction changes l with
  | case1 a b l ih => grind [List.toFinset_cons, card_insert_le a (b :: l).toFinset]
  | case2 l => rcases l with _ | ⟨_, _ | _⟩ <;> simp_all
theorem changes_eq_zero {l : List C} {a} (same : ∀ b ∈ l, b = a) : changes l = 0 := by
  fun_induction changes l <;> simp_all
theorem exists_cancel {l m : List (Dart E)} (hl : IsReduced (invRev l)) (hm : IsReduced m) :
    ∃ x y z, l = y ++ x ∧ m = y ++ z ∧ IsReduced (invRev x ++ z) := by
  induction l generalizing m with
  | nil => exact ⟨[], [], m, rfl, rfl, hm⟩
  | cons a l ih =>
    by_cases same : a ∈ m.head?
    ·
      obtain ⟨m, rfl⟩ := List.head?_eq_some_iff.1 same
      obtain ⟨x, y, z, rfl, rfl, reduced⟩ :=
        ih (by rw [invRev_cons] at hl; exact (List.isChain_append.mp hl).1) (List.isChain_cons.mp hm).2
      exact ⟨x, a :: y, z, rfl, rfl, reduced⟩
    ·
      exact ⟨_, [], m, rfl, rfl, List.isChain_append.2 ⟨hl, hm, by simp [invRev]; grind⟩⟩
variable (colour : Dart E → C)
def countingQuasimorphism (l : List (Dart E)) : ℤ :=
  changes ((invRev l).map colour) - changes (l.map colour)
theorem isQuasimorphism_countingQuasimorphism [DecidableEq E] :
    IsQuasimorphism (fun g : FreeGroup E => countingQuasimorphism colour g.toWord) 3 := by
  let ψ := countingQuasimorphism colour
  have odd (l) : ψ (invRev l) = -ψ l := by simp [ψ, countingQuasimorphism]
  have junction (l m) : ψ l + ψ m ≤ ψ (l ++ m) + 1 ∧ ψ (l ++ m) ≤ ψ l + ψ m + 1 := by
    have forwards := changes_append (l.map colour) (m.map colour)
    have backwards := changes_append ((invRev m).map colour) ((invRev l).map colour)
    simp only [ψ, countingQuasimorphism, invRev_append, List.map_append]
    lia
  refine ⟨inv_surjective.forall.2 fun g h => ?_, fun g => by simpa only [toWord_inv] using odd _⟩
  obtain ⟨x, y, z, hg, hh, reduced⟩ :=
    exists_cancel (l := g.toWord) (by simp [← toWord_inv, isReduced_toWord]) h.isReduced_toWord
  have product : (g⁻¹ * h).toWord = invRev x ++ z := by
    rw [← reduced.reduce_eq, ← toWord_mk, ← g.mk_toWord, ← h.mk_toWord, hg, hh]
    simp [← mul_mk, ← inv_mk, mul_assoc]
  rw [toWord_inv, hg, hh, product, invRev_append]
  linear_combination
    (junction (invRev x) (invRev y)).2 + (junction y z).2 + (junction (invRev x) z).1 + odd y
theorem card_colours_le_countingQuasimorphism {l : List (Dart E)} {own : C}
    (same : ∀ d ∈ l, colour d = own) :
    #(l.map (colour ·.flip)).toFinset ≤ countingQuasimorphism colour l + 1 := by
  have partners := card_toFinset_le_changes ((invRev l).map colour)
  rw [countingQuasimorphism, changes_eq_zero (l := l.map colour) (List.forall_mem_map.2 same)]
  simpa [invRev, Function.comp_def, Dart.flip, ← Nat.cast_le (α := ℤ)] using partners
end Changes
open Classical FreeGroup in
theorem IsMapOfGenus.card_le [Fintype V] [Nonempty V] (hγ : IsMapOfGenus (univ.1.map M) out γ)
    (U : Finset V) :
    #{p ∈ U ×ˢ U | p.1 ≠ p.2 ∧ IsAdjacent M p.1 p.2} ≤ 12 * (#U + γ) := by
  have once := hγ.nodup
  have apart := eq_of_nodup_dartsOf once
  let Kept (d : Dart E) := ∃ v ∈ U, ∃ u ∈ U, v ≠ u ∧ d ∈ M v ∧ d.flip ∈ M u
  have closed (d) : Kept d → Kept d.flip := by grind [d.flip_flip]
  let W (v) := (M v).filter Kept
  have legs : out.filter Kept = [] := List.filter_eq_nil_iff.2 fun d leg kept => by
    obtain ⟨v, hv, u, hu, ne, here, there⟩ := of_decide_eq_true kept
    exact hγ.flip_notMem leg (by simpa using ⟨u, there⟩)
  have empty (v) (hv : v ∉ U) : W v = [] := List.filter_eq_nil_iff.2 (by grind)
  have null : 1 ≤ (∏ v ∈ U, conjClass (FreeGroup.mk (W v))) * commutators _ ^ γ := by
    rw [prod_subset U.subset_univ (by simp +contextual [empty, ← one_eq_mk])]
    simpa only [Multiset.map_map, Function.comp, legs, ← one_eq_mk, conjClass_one] using!
      (hγ.filter closed).genusLE.conjClass_mk_le
  let φ := countingQuasimorphism (vertexOf M)
  let near (v) := {u ∈ U | v ≠ u ∧ IsAdjacent M v u}
  have seen (v) (hv : v ∈ U) : near v ⊆ ((W v).map (vertexOf M ·.flip)).toFinset := fun u hu => by
    obtain ⟨hu, ne, d, here, there⟩ := mem_filter.1 hu
    have kept : Kept d := ⟨v, hv, u, hu, ne, here, there⟩
    simpa [W, -Prod.exists] using ⟨d, ⟨here, kept⟩, vertexOf_eq once there⟩
  have few (v) (hv : v ∈ U) : #(near v) ≤ φ (W v) + 1 := by
    grw [seen v hv]
    exact card_colours_le_countingQuasimorphism _ fun _ hd => vertexOf_eq once
      (List.mem_of_mem_filter hd)
  have loopless (v) : ∀ d ∈ W v, d.flip ∉ W v := by grind
  have reduced (v) : reduce (W v) = W v := (isReduced_of_flip_notMem (loopless v)).reduce_eq
  have total : ∑ v ∈ U, φ (W v) ≤ (3 * #U + 4 * γ) * 3 := by
    simpa [reduced, φ, countingQuasimorphism] using
      (isQuasimorphism_countingQuasimorphism (vertexOf M)).sum_le (null rfl)
  zify
  calc _ = ∑ v ∈ U, (#(near v) : ℤ) := by simp only [near, card_filter, sum_product, Nat.cast_sum]
    _ ≤ ∑ v ∈ U, φ (W v) + #U := by simpa [sum_add_distrib] using sum_le_sum few
    _ ≤ _ := by linarith [total]
theorem sum_eq_sum_card_lt {α : Type} {S : Finset α} {f : α → ℕ} {B : ℕ} (le : ∀ x, f x ≤ B) :
    ∑ x ∈ S, f x = ∑ t ∈ range B, #{x ∈ S | t < f x} := by
  have below (x) : {t ∈ range B | t < f x} = range (f x) := by grind
  simpa [bipartiteAbove, below] using!
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := range B) (f · > ·)
open Classical in
theorem IsMapOfGenus.sum_min_le [Fintype V] [Nonempty V] {w : V → ℕ} {B : ℕ}
    (hγ : IsMapOfGenus (univ.1.map M) out γ) (hB : ∀ v, w v ≤ B) :
    ∑ p : V × V with p.1 ≠ p.2 ∧ IsAdjacent M p.1 p.2, min (w p.1) (w p.2) ≤
      12 * (∑ v, w v + γ * B) := by
  rw [sum_eq_sum_card_lt hB, sum_eq_sum_card_lt fun _ => inf_le_of_left_le (hB _)]
  calc _ ≤ ∑ t ∈ range B, 12 * (#{v | t < w v} + γ) :=
        sum_le_sum fun t _ => (card_le_card (by grind)).trans (hγ.card_le _)
    _ = _ := by simp [sum_add_distrib, ← mul_sum, mul_comm B]
end PlaneNet
end

-- Lib.Combinatorics.SurfaceMap.Division
section
open Finset Classical
open Fintype (card)
namespace PlaneNet
variable {E V N : Type} [Fintype V] [Nonempty V] [LinearOrder N] {G k s : ℕ}
variable (s) in
def Precedes (x y : N) : Prop := if Even s then x < y else y < x
theorem wellFounded_precedes [Finite N] : WellFounded fun y x : N => Precedes s x y := by
  unfold Precedes
  split_ifs
  · exact wellFounded_gt
  · exact wellFounded_lt
section Rule
variable {Ok Ok' : N → Prop} {x n n' : N}
variable (s Ok x n) in
structure IsNextName : Prop where
  mem : n = x ∨ Ok n
  last (m) : m = x ∨ Ok m → ¬Precedes s n m
variable (s Ok x n) in
theorem isNextName_iff :
    IsNextName s Ok x n ↔
    (n = x ∨ Ok n) ∧
    (∀ m, m = x ∨ Ok m → ¬Precedes s n m) := by
  constructor
  · rintro ⟨hf0, hf1⟩
    exact ⟨hf0, hf1⟩
  · rintro ⟨hf0, hf1⟩
    exact ⟨hf0, hf1⟩
theorem IsNextName.iff_eq (h : IsNextName s Ok x n)
    (later : ∀ m, Precedes s x m → (Ok' m ↔ Ok m)) : IsNextName s Ok' x n' ↔ n' = n := by
  simp only [isNextName_iff, forall_eq_or_imp] at h ⊢
  grind [Precedes]
variable (s Ok x) in
theorem exists_isNextName [Finite N] : ∃ n, IsNextName s Ok x n := by
  obtain ⟨n, mem, last⟩ := (wellFounded_precedes (s := s)).has_min {m | m = x ∨ Ok m} ⟨x, .inl rfl⟩
  exact ⟨n, mem, last⟩
end Rule
noncomputable def innerDarts (M : V → List (Dart E)) : Finset (Dart E) :=
  {d ∈ (dartsOf (univ.1.map M)).toFinset | d.flip ∈ dartsOf (univ.1.map M)}
theorem mem_innerDarts {M : V → List (Dart E)} {d} :
    d ∈ innerDarts M ↔ d ∈ M (vertexOf M d) ∧ d.flip ∈ M (vertexOf M d.flip) := by
  have occurs (d) : (∃ v, d ∈ M v) ↔ d ∈ M (vertexOf M d) := ⟨epsilon_spec, fun h => ⟨_, h⟩⟩
  simp [innerDarts, occurs]
section Stage
open Function
variable (G s) (M : V → List (Dart E)) (a : V → N)
noncomputable def dartCount (R : N → N → Prop) [DecidableRel R] : ℕ :=
  #{d ∈ innerDarts M | R (a ((vertexOf M) d)) (a ((vertexOf M) d.flip))}
noncomputable abbrev edgeCount (m n : N) : ℕ := (dartCount M a) (· = m ∧ · = n)
noncomputable abbrev cutCount : ℕ := (dartCount M a) (· ≠ ·)
noncomputable def clusterMass (n : N) : ℕ := 4 * #{v | a v = n} + G * (dartCount M a) (· = n ∧ · ≠ n)
def IsHeavy (m n : N) : Prop := (clusterMass G M a) m < 48 * G * edgeCount M a m n
section
variable {G M a}
theorem IsHeavy.exists_dart {m n} (heavy : IsHeavy G M a m n) :
    ∃ d ∈ innerDarts M, a ((vertexOf M) d) = m ∧ a ((vertexOf M) d.flip) = n :=
  filter_nonempty_iff.1 (card_ne_zero.1 (right_ne_zero_of_mul heavy.ne_zero))
theorem IsHeavy.dartCount_lt {m n} (heavy : IsHeavy G M a m n) :
    (dartCount M a) (· = m ∧ · ≠ m) < 48 * edgeCount M a m n :=
  Nat.lt_of_mul_lt_mul_left (a := G) (by grind [IsHeavy, clusterMass])
theorem sum_dartCount (K : Finset N) (R : N → N → Prop) [DecidableRel R] :
    ∑ m ∈ K, (dartCount M a) (· = m ∧ R m ·) = (dartCount M a) fun m n => m ∈ K ∧ R m n := by
  simp only [dartCount, card_filter, ite_and, sum_comm (s := K), sum_ite_eq]
theorem sum_clusterMass (K : Finset N) :
    ∑ n ∈ K, (clusterMass G M a) n = 4 * #{v | a v ∈ K} + G * (dartCount M a) fun m n => m ∈ K ∧ n ≠ m := by
  simp only [clusterMass, sum_add_distrib, ← mul_sum, sum_dartCount K fun m n => n ≠ m,
    sum_card_fiberwise_eq_card_filter]
omit [LinearOrder N] in
theorem dartCount_swap (R) [DecidableRel R] : (dartCount M a) (swap R) = (dartCount M a) R :=
  card_bijective _ (Involutive.bijective Dart.flip_flip) fun d => by
    simp [mem_innerDarts, d.flip_flip, and_comm]
theorem edgeCount_comm (m n) : edgeCount M a m n = edgeCount M a n m := by
  simpa only [dartCount, swap, and_comm] using dartCount_swap (· = n ∧ · = m)
omit [LinearOrder N] in
theorem dartCount_le (deg : ∀ v, (M v).length ≤ 4) (P) [DecidablePred P] {R} [DecidableRel R]
    (near : ∀ m n, R m n → P m) : (dartCount M a) R ≤ 4 * #{v | P (a v)} := by
  refine card_le_mul_card_image_of_maps_to (f := (vertexOf M)) (by grind) 4 fun v _ =>
    (card_le_card ?_).trans ((M v).toFinset_card_le.trans (deg v))
  grind [mem_innerDarts, List.mem_toFinset]
theorem IsMapOfGenus.mul_dartCount_le [Fintype N] {out} {γ B r : ℕ}
    (hγ : IsMapOfGenus (univ.1.map M) out γ) (connected : HasConnectedClusters M a)
    {w : N → ℕ} (hB : ∀ n, w n ≤ B) {P : N → Prop} [DecidablePred P]
    (light : ∀ m n, m ≠ n → P m → P n → r * edgeCount M a m n ≤ w m) :
    r * (dartCount M a) (fun m n => m ≠ n ∧ P m ∧ P n) ≤ 12 * (∑ n, w n + γ * B) := by
  have : Nonempty N := .map a ‹_›
  choose o darts merges using connected.exists_merged
  have parts : univ.1.map M = univ.1.bind fun n => (univ.filter (a · = n)).1.map M := by
    simp only [← Multiset.bind_singleton]
    exact (sum_fiberwise univ a _).symm
  have genus : IsMapOfGenus (univ.1.map o) out γ := .contract merges (parts ▸ hγ)
  have mem {d} (hd : d ∈ M ((vertexOf M) d)) : d ∈ Multiset.ofList (o (a ((vertexOf M) d))) := by
    simpa [darts] using ⟨_, rfl, hd⟩
  have joined {d} (hd : d ∈ innerDarts M) : IsAdjacent o (a ((vertexOf M) d)) (a ((vertexOf M) d.flip)) :=
    ⟨d, (mem_innerDarts.1 hd).imp mem mem⟩
  let T : Finset (N × N) := {q | (q.1 ≠ q.2 ∧ IsAdjacent o q.1 q.2) ∧ P q.1 ∧ P q.2}
  have le (q) (hq : q ∈ T) : r * edgeCount M a q.1 q.2 ≤ min (w q.1) (w q.2) := by
    obtain ⟨-, ⟨ne, -⟩, hm, hn⟩ := mem_filter.1 hq
    refine le_min (light _ _ ne hm hn) ?_
    simpa only [edgeCount_comm q.1] using light _ _ ne.symm hn hm
  calc _ = ∑ q ∈ T, r * edgeCount M a q.1 q.2 := by
        simp only [← mul_sum, dartCount, ← Prod.mk_inj, Prod.mk.eta,
          sum_card_fiberwise_eq_card_filter]
        refine congrArg (fun Z : Finset (Dart E) => r * Z.card) ?_
        exact filter_congr fun d hd => by simp [T, joined hd]
    _ ≤ ∑ q ∈ T, min (w q.1) (w q.2) := sum_le_sum le
    _ ≤ _ := (sum_le_sum_of_subset (by grind)).trans (genus.sum_min_le hB)
end
variable [Fintype N]
noncomputable def nextName : N → N := (wellFounded_precedes (s := s)).fix fun n next =>
  (exists_isNextName s (fun m => ∃ later, next m later = m ∧ IsHeavy G M a n m) n).choose
variable {G s M a}
theorem isNextName_nextName (n) :
    IsNextName s (fun m => (nextName G s M a) m = m ∧ IsHeavy G M a n m) n ((nextName G s M a) n) := by
  let Later (m) := ∃ _ : Precedes s n m, (nextName G s M a) m = m ∧ IsHeavy G M a n m
  have unfolded : (nextName G s M a) n = (exists_isNextName s Later n).choose := WellFounded.fix_eq ..
  have rule : IsNextName s Later n ((nextName G s M a) n) := unfolded ▸ (exists_isNextName s Later n).choose_spec
  refine (rule.iff_eq fun m later => ?_).2 rfl
  simp only [Later, later, exists_const]
theorem isHeavy_nextName {n} (moves : (nextName G s M a) n ≠ n) :
    (nextName G s M a) ((nextName G s M a) n) = (nextName G s M a) n ∧ IsHeavy G M a n ((nextName G s M a) n) :=
  (isNextName_nextName n).mem.resolve_left moves
theorem mul_dartCount_le_clusterMass {m n} (later : Precedes s m n) (stay : (nextName G s M a) m = m)
    (stay' : (nextName G s M a) n = n) : 48 * G * edgeCount M a m n ≤ (clusterMass G M a) m :=
  not_lt.1 fun heavy => (isNextName_nextName m).last n (.inr ⟨stay', heavy⟩) (by rwa [stay])
theorem clusterMass_next_le (n : N) : clusterMass G M ((nextName G s M a) ∘ a) n ≤ 49 * (clusterMass G M a) n := by
  let K : Finset N := {m | m ≠ n ∧ (nextName G s M a) m = n}
  have joining := calc ∑ m ∈ K, (clusterMass G M a) m
    _ ≤ ∑ m ∈ K, 48 * G * edgeCount M a m n := sum_le_sum fun m hm => by
        obtain ⟨-, ne, rfl⟩ := mem_filter.1 hm
        exact (isHeavy_nextName ne.symm).2.le
    _ = 48 * G * (dartCount M a) (· ∈ K ∧ · = n) := by rw [← mul_sum, sum_dartCount K fun _ m => m = n]
    _ ≤ 48 * G * (dartCount M a) (swap (· = n ∧ · ≠ n)) := Nat.mul_le_mul_left _ (card_le_card (by grind))
    _ = 48 * G * (dartCount M a) (· = n ∧ · ≠ n) := by rw [dartCount_swap]
  calc clusterMass G M ((nextName G s M a) ∘ a) n
      ≤ 4 * #{v | a v ∈ insert n K} + G * (dartCount M a) fun m m' => m ∈ insert n K ∧ m' ≠ m := by
        unfold clusterMass
        gcongr 4 * ?_ + G * ?_ <;> exact card_le_card (by grind)
    _ = (clusterMass G M a) n + ∑ m ∈ K, (clusterMass G M a) m := by rw [← sum_clusterMass, sum_insert (by simp [K])]
    _ ≤ 49 * (clusterMass G M a) n := by
        grw [joining, clusterMass]
        lia
theorem card_cut_next_le : 48 * cutCount M ((nextName G s M a) ∘ a) +
    (dartCount M a) (fun m n => m ≠ n ∧ ((nextName G s M a) m ≠ m ∨ (nextName G s M a) n ≠ n)) ≤ 48 * cutCount M a := by
  let K : Finset N := {m | (nextName G s M a) m ≠ m}
  let Moves (m n) := m ∈ K ∧ n ≠ m
  let Joins (m n) := m ∈ K ∧ n = (nextName G s M a) m
  have cover : (dartCount M a) (fun m n => m ≠ n ∧ ((nextName G s M a) m ≠ m ∨ (nextName G s M a) n ≠ n)) ≤
      (dartCount M a) Moves + (dartCount M a) (swap Moves) :=
    (card_le_card (by grind)).trans (card_union_le ..)
  have stays (n) : (nextName G s M a) n ≠ n → (nextName G s M a) ((nextName G s M a) n) = (nextName G s M a) n := (isHeavy_nextName · |>.1)
  have merged : cutCount M ((nextName G s M a) ∘ a) + ((dartCount M a) Joins + (dartCount M a) (swap Joins)) ≤ cutCount M a := by
    simp only [dartCount, card_filter, ← sum_add_distrib]
    exact sum_le_sum fun p _ => by grind
  have moving : (dartCount M a) Moves ≤ 48 * (dartCount M a) Joins := by
    rw [← sum_dartCount, ← sum_dartCount, mul_sum]
    exact sum_le_sum fun m hm => (isHeavy_nextName (mem_filter.1 hm).2).2.dartCount_lt.le
  rw [dartCount_swap Moves] at cover
  rw [dartCount_swap Joins] at merged
  linear_combination cover + 48 * merged + 2 * moving
end Stage
section Map
variable [Fintype N] {M : V → List (Dart E)} {name : V → N}
  (named : name.Injective) (deg : ∀ v, (M v).length ≤ 4)
variable (G M name) in
noncomputable def cluster : ℕ → V → N
  | 0 => name
  | s + 1 => nextName G s M (cluster s) ∘ cluster s
theorem cluster_eq_of_le {t u v} (le : s ≤ t) (same : (cluster G M name) s u = (cluster G M name) s v) : (cluster G M name) t u = (cluster G M name) t v := by
  induction t, le using Nat.le_induction with
  | base => exact same
  | succ t _ ih => exact congrArg (nextName G t M _) ih
include named
theorem hasConnectedClusters_cluster : HasConnectedClusters M ((cluster G M name) s) := by
  induction s with
  | zero => exact fun u v same => named same ▸ .refl
  | succ s ih =>
    let next := nextName G s M ((cluster G M name) s)
    let Inner x y := (cluster G M name) (s + 1) x = (cluster G M name) (s + 1) y ∧ IsAdjacent M x y
    have : Std.Symm Inner := ⟨fun _ _ => .imp .symm .symm⟩
    have old {u v} (same : (cluster G M name) s u = (cluster G M name) s v) : Relation.ReflTransGen Inner u v :=
      .mono (fun _ _ => .imp_left (congrArg next)) u v (ih u v same)
    have reach (u) : ∃ w, (cluster G M name) s w = (cluster G M name) (s + 1) u ∧ Relation.ReflTransGen Inner u w := by
      obtain stays | moves := eq_or_ne (next ((cluster G M name) s u)) ((cluster G M name) s u)
      · exact ⟨u, stays.symm, .refl⟩
      obtain ⟨stays, heavy⟩ := isHeavy_nextName moves
      obtain ⟨d, mem, near, far⟩ := heavy.exists_dart
      have inner : (cluster G M name) (s + 1) ((vertexOf M) d) = (cluster G M name) (s + 1) ((vertexOf M) d.flip) := by simp [cluster, near, far, stays]
      exact ⟨(vertexOf M) d.flip, far, (old near.symm).tail ⟨inner, d, mem_innerDarts.1 mem⟩⟩
    intro u v same
    obtain ⟨w, hw, there⟩ := reach u
    obtain ⟨w', hw', back⟩ := reach v
    exact (there.trans (old (by rw [hw, hw', same]))).trans (symm back)
theorem card_cut_add_two_le {out} {γ B : ℕ} (hγ : IsMapOfGenus (univ.1.map M) out γ)
    (hB : ∀ t ≤ s + 1, ∀ n, clusterMass G M ((cluster G M name) t) n ≤ B) :
    96 * (G * cutCount M ((cluster G M name) (s + 2))) ≤
      95 * (G * cutCount M ((cluster G M name) s)) + (4 * card V + γ * B) := by
  let cut (t) := cutCount M ((cluster G M name) t)
  let mass (t) := clusterMass G M ((cluster G M name) t)
  let next (t) := nextName G t M ((cluster G M name) t)
  let moved (t) := dartCount M ((cluster G M name) t) fun m n => m ≠ n ∧ (next t m ≠ m ∨ next t n ≠ n)
  have shrinks (t) : 48 * cut (t + 1) + moved t ≤ 48 * cut t := card_cut_next_le
  let Stays (n) := next s n = n ∧ next (s + 1) n = n
  let kept := dartCount M ((cluster G M name) s) fun m n => m ≠ n ∧ Stays m ∧ Stays n
  have step (v) : (cluster G M name) (s + 1) v = next s ((cluster G M name) s v) := rfl
  have cover : cut s ≤ moved s + moved (s + 1) + kept := by
    simp only [cut, moved, kept, dartCount, card_filter, ← sum_add_distrib]
    exact sum_le_sum fun d _ => by grind only
  have light (m n) (ne : m ≠ n) (hm : Stays m) (hn : Stays n) :
      48 * G * edgeCount M ((cluster G M name) s) m n ≤ mass s m + mass (s + 1) m := by
    obtain first | second : Precedes s m n ∨ Precedes (s + 1) m n := by
      grind [Precedes, Nat.even_add_one]
    · exact le_add_right (mul_dartCount_le_clusterMass first hm.1 hn.1)
    · have more : edgeCount M ((cluster G M name) s) m n ≤ edgeCount M ((cluster G M name) (s + 1)) m n :=
        card_le_card (by grind)
      grw [more]
      exact le_add_left (mul_dartCount_le_clusterMass second hm.2 hn.2)
  have sparse : 48 * G * kept ≤ 12 * (∑ n, (mass s n + mass (s + 1) n) + γ * (B + B)) :=
    hγ.mul_dartCount_le (hasConnectedClusters_cluster named)
      (fun n => add_le_add (hB s s.le_succ n) (hB _ le_rfl n)) light
  have total (t) : ∑ n, mass t n = 4 * card V + G * cut t := by
    simp [mass, cut, sum_clusterMass, dartCount, eq_comm]
  have smaller : cut (s + 1) ≤ cut s := by grind only [shrinks s]
  have masses : ∑ n, (mass s n + mass (s + 1) n) ≤ 2 * (4 * card V + G * cut s) := by
    grw [sum_add_distrib, total, total, smaller, two_mul]
  have few : 2 * (G * kept) ≤ 4 * card V + G * cut s + γ * B := by lia
  calc 96 * (G * cut (s + 2))
      ≤ 94 * (G * cut s) + 2 * (G * kept) := by
        linear_combination 2 * G * (shrinks s + shrinks (s + 1) + cover)
    _ ≤ 95 * (G * cut s) + (4 * card V + γ * B) := by linear_combination few
include deg
theorem clusterMass_le (s n) : clusterMass G M ((cluster G M name) s) n ≤ 4 * (G + 1) * 49 ^ s := by
  induction s with
  | zero =>
    have single : #{v | name v = n} ≤ 1 := card_le_one.2 (by grind [named.eq_iff])
    have cut : dartCount M name (· = n ∧ · ≠ n) ≤ 4 * #{v | name v = n} :=
      dartCount_le deg (· = n) fun _ _ => And.left
    grw [cluster, clusterMass, cut, single]
    lia
  | succ s ih =>
    apply (clusterMass_next_le n).trans
    linear_combination 49 * ih
theorem card_cut_le {out} {γ g : ℕ} (hγ : IsMapOfGenus (univ.1.map M) out γ) (hG : G = 2 ^ g) :
    G * cutCount M ((cluster G M name) (192 * g)) ≤ 8 * card V + γ * (4 * (G + 1) * 49 ^ (192 * g)) := by
  set B := 4 * (G + 1) * 49 ^ (192 * g)
  let cut (i) := cutCount M ((cluster G M name) (2 * i))
  let x (i) : ℝ := G * cut i - (4 * card V + γ * B)
  let q : ℝ := 1 - 1 / (96 : ℕ)
  have nonneg : 0 ≤ q := by norm_num [q]
  have gain : q ^ (96 * g) ≤ (1 / 2) ^ g := by
    have half : q ^ 96 ≤ 1 / 2 :=
      (Real.one_sub_div_pow_le_exp_neg (by simp)).trans Real.exp_neg_one_lt_half.le
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg nonneg _) half g
  have decay (i) (hi : i < 96 * g) : x (i + 1) ≤ q * x i := by
    have step : 96 * (G * cut (i + 1)) ≤ 95 * (G * cut i) + (4 * card V + γ * B) :=
      card_cut_add_two_le named hγ fun t ht n => by
        grw [clusterMass_le named deg, show t ≤ 192 * g by lia]
    rify at step
    linear_combination step / 96
  have start : x 0 ≤ 2 ^ g * (4 * card V) := by
    have darts : cut 0 ≤ 4 * card V := by
      simpa using dartCount_le deg (fun _ => True) (by simp)
    calc x 0 ≤ G * cut 0 := sub_le_self _ (by positivity)
      _ ≤ _ := mod_cast Nat.mul_le_mul hG.le darts
  have last : x (96 * g) ≤ 4 * card V :=
    calc _ ≤ q ^ (96 * g) * x 0 := le_geom nonneg _ decay
      _ ≤ (1 / 2) ^ g * (2 ^ g * (4 * card V)) := by grw [start, gain]
      _ = _ := by simp
  rw [show 192 * g = 2 * (96 * g) by ring]
  rify
  linear_combination last
end Map
abbrev ClusterLabel (N : Type) (k : ℕ) := Fin (k + 1) → N
section
variable (G) (Λ : Multiset (ClusterLabel N k)) (Q : Multiset (ClusterLabel N k × ClusterLabel N k))
def MayJoin (s : Fin k) (x m : N) : Prop :=
  let F := (Q.filter (·.1 s.castSucc = x)).map Prod.snd
  (∃ q ∈ Q.filter fun q => q.2 s.succ = q.2 s.castSucc, q.2 s.castSucc = m) ∧
    4 * (Λ.filter (· s.castSucc = x)).card + G * (F.filter (· s.castSucc ≠ x)).card <
      48 * G * (F.filter (· s.castSucc = m)).card
structure ObeysClusterRules : Prop where
  closed : ∀ q ∈ Q, ∀ s, q.2 s = q.1 s → q.2 ∈ Λ
  isNextName : ∀ x ∈ Λ, ∀ s : Fin k,
    IsNextName s (MayJoin G Λ Q s (x s.castSucc)) (x s.castSucc) (x s.succ)
  last_eq : ∀ x ∈ Λ, ∀ y ∈ Λ, x (.last k) = y (.last k)
theorem obeysClusterRules_iff :
    ObeysClusterRules G Λ Q ↔
    (∀ q ∈ Q, ∀ s, q.2 s = q.1 s → q.2 ∈ Λ) ∧
    (∀ x ∈ Λ, ∀ s : Fin k, IsNextName s (MayJoin G Λ Q s (x s.castSucc)) (x s.castSucc) (x s.succ)) ∧
    (∀ x ∈ Λ, ∀ y ∈ Λ, x (.last k) = y (.last k)) := by
  constructor
  · rintro ⟨hf0, hf1, hf2⟩
    exact ⟨hf0, hf1, hf2⟩
  · rintro ⟨hf0, hf1, hf2⟩
    exact ⟨hf0, hf1, hf2⟩
end
variable {M : V → List (Dart E)} {name : V → N} {lab : V → ClusterLabel N k} {S : Finset V}
variable (M S lab) in
noncomputable def dartLabels :=
  {d ∈ innerDarts M | (vertexOf M) d ∈ S}.1.map fun d => (lab ((vertexOf M) d), lab ((vertexOf M) d.flip))
variable (G M S lab) in
abbrev ObeysClusterRulesOn : Prop := ObeysClusterRules G (S.1.map lab) (dartLabels M lab S)
variable [Fintype N]
theorem isNextName_mayJoin_iff {s : Fin k} {a : V → N} (names : ∀ v, lab v s.castSucc = a v) {n n'}
    (whole : ∀ u, a u = n → u ∈ S)
    (later : ∀ u, Precedes s n (a u) → lab u s.succ = nextName G s M a (a u)) :
    IsNextName s (MayJoin G (S.1.map lab) (dartLabels M lab S) s n) n n' ↔
      n' = nextName G s M a n := by
  have size : ((S.1.map lab).filter (· s.castSucc = n)).card = #{v | a v = n} := by
    rw [← show S.filter (a · = n) = univ.filter (a · = n) by grind]
    simp [Multiset.filter_map, card_def, names]
  have counts (P : N → Prop) [DecidablePred P] :
      ((((dartLabels M lab S).filter (·.1 s.castSucc = n)).map Prod.snd).filter
        (P <| · s.castSucc)).card = dartCount M a (· = n ∧ P ·) := by
    simp only [dartLabels, Multiset.filter_map, Multiset.card_map, ← filter_val, ← card_def,
      Function.comp_def, names]
    exact congrArg _ (by grind)
  refine (isNextName_nextName n).iff_eq fun m after => ?_
  rw [MayJoin, size, counts (· ≠ n), counts (· = m)]
  refine and_congr_left fun heavy : IsHeavy G M a n m => ?_
  have keeps (u) (own : a u = m) : lab u s.succ = lab u s.castSucc ↔ nextName G s M a m = m := by
    rw [later u (by rwa [own]), names, own]
  simp only [dartLabels, Multiset.mem_filter, Multiset.mem_map]
  constructor
  · rintro ⟨_, ⟨⟨d, -, rfl⟩, same⟩, own⟩
    exact (keeps _ ((names _).symm.trans own)).1 same
  ·
    intro stays
    obtain ⟨d, inner, near, far⟩ := heavy.exists_dart
    have seen : d ∈ {d ∈ innerDarts M | (vertexOf M) d ∈ S} := mem_filter.2 ⟨inner, whole _ near⟩
    exact ⟨_, ⟨⟨d, seen, rfl⟩, (keeps _ far).2 stays⟩, (names _).trans far⟩
omit [Fintype N] in
theorem ObeysClusterRulesOn.mem_of_eq (h : ObeysClusterRulesOn G M lab S)
    (once : (dartsOf (univ.1.map M)).Nodup) (different : lab.Injective) {s}
    (connected : HasConnectedClusters M (lab · s)) {v} (hv : v ∈ S) (u) (same : lab u s = lab v s) :
    u ∈ S := by
  induction connected v u same.symm with
  | refl => exact hv
  | @tail u w _ edge ih =>
    obtain ⟨inner, d, near, far⟩ := edge
    obtain rfl : (vertexOf M) d = u := vertexOf_eq once near
    obtain rfl : (vertexOf M) d.flip = w := vertexOf_eq once far
    have seen : d ∈ {d ∈ innerDarts M | (vertexOf M) d ∈ S} :=
      mem_filter.2 ⟨mem_innerDarts.2 ⟨near, far⟩, ih (inner.trans same)⟩
    have member : lab ((vertexOf M) d.flip) ∈ S.1.map lab :=
      h.closed _ (Multiset.mem_map_of_mem _ seen) s inner.symm
    exact (Multiset.mem_map_of_injective different).1 member
variable (G k M name) in
noncomputable def clusterLabel (v : V) : ClusterLabel N k := fun s => (cluster G M name) s v
variable (once : (dartsOf (univ.1.map M)).Nodup) (named : name.Injective)
include once named
theorem obeysClusterRules_clusterLabel_iff {v} (hv : v ∈ S) :
    ObeysClusterRulesOn G M (clusterLabel G k M name) S ↔ ∀ u, u ∈ S ↔ (cluster G M name) k u = (cluster G M name) k v := by
  constructor
  ·
    intro h u
    have same (hu : u ∈ S) : (cluster G M name) k u = (cluster G M name) k v :=
      h.last_eq _ (Multiset.mem_map_of_mem _ hu) _ (Multiset.mem_map_of_mem _ hv)
    have whole : (cluster G M name) k u = (cluster G M name) k v → u ∈ S :=
      h.mem_of_eq once (fun _ _ eq => named (congrFun eq 0)) (s := .last k)
        (hasConnectedClusters_cluster named) hv u
    exact ⟨same, whole⟩
  intro mem
  have earlier {w} (hw : w ∈ S) (s : Fin (k + 1)) : ∀ u, (cluster G M name) s u = (cluster G M name) s w → u ∈ S :=
    fun u same => (mem u).2 ((cluster_eq_of_le s.is_le same).trans ((mem w).1 hw))
  exact
    { closed := Multiset.forall_mem_map_iff.2 fun d hd s same =>
        Multiset.mem_map_of_mem _ (earlier (mem_filter.1 hd).2 s _ same)
      isNextName := Multiset.forall_mem_map_iff.2 fun w hw s =>
        (isNextName_mayJoin_iff (a := (cluster G M name) s) (names := fun _ => rfl)
          (whole := earlier hw s.castSucc) (later := fun _ _ => rfl)).2 rfl
      last_eq := Multiset.forall_mem_map_iff.2 fun u hu => Multiset.forall_mem_map_iff.2
        fun w hw => ((mem u).1 hu).trans ((mem w).1 hw).symm }
theorem eq_clusterLabel (first : ∀ v, lab v 0 = name v)
    (h : ∀ v, ∃ S : Finset V, v ∈ S ∧ ObeysClusterRulesOn G M lab S) :
    lab = clusterLabel G k M name := by
  have different : lab.Injective := fun u v same => named (by rw [← first, same, first])
  suffices ∀ s v, lab v s = (cluster G M name) s v from funext₂ fun v s => this s v
  intro s
  induction s using Fin.induction with
  | zero => exact first
  | succ s names =>
    have connected : HasConnectedClusters M (lab · s.castSucc) := by
      simpa only [names] using hasConnectedClusters_cluster named
    intro v
    induction v using (InvImage.wf ((cluster G M name) s) (wellFounded_precedes (s := s))).induction with | _ v later
    obtain ⟨S, hv, obeys⟩ := h v
    have whole := obeys.mem_of_eq once different connected hv
    have stated := obeys.isNextName _ (Multiset.mem_map_of_mem _ hv) s
    simp only [names] at whole stated
    exact (isNextName_mayJoin_iff names whole later).1 stated
end PlaneNet
end

-- Lib.AsymptoticSpectrum.Tensor.Image
section
open Finset
namespace Tensor
abbrev Partitions (V Ω : Type) : Type := V → Setoid Ω
namespace Partitions
variable {V W Ω Θ ι : Type} {Ξ : ι → Type} (κ : Partitions V Ω) (κ' : Partitions V Θ)
abbrev push (g : V → W) : Partitions W Ω := fun w => ⨅ (v) (_ : g v = w), κ v
abbrev prod : Partitions V (Ω × Θ) := fun v => (κ v).prod (κ' v)
abbrev pi (κ : ∀ i, Partitions V (Ξ i)) : Partitions V (∀ i, Ξ i) := fun v => @piSetoid _ _ (κ · v)
abbrev single (Ω : Type) (v : V) : Partitions V Ω := push ⊥ fun _ : Unit => v
abbrev restrict (Q : Finset V) : Partitions V Ω := push (fun v : Q => κ v) (↑)
def boxHull (E : Set Ω) : Set Ω := {s | ∀ v, ∃ t ∈ E, κ v s t}
def IsBox (E : Set Ω) : Prop := ∀ s ∈ κ.boxHull E, s ∈ E
class HasFiniteSupport : Prop where
  eventually_rel : ∀ᶠ v in .cofinite, ∀ s t, κ v s t
variable {κ κ'}
@[simp] theorem mem_boxHull {E s} : s ∈ κ.boxHull E ↔ ∀ v, ∃ t ∈ E, κ v s t := .rfl
@[simp] theorem push_apply {g : V → W} {w s t} : κ.push g w s t ↔ ∀ v, g v = w → κ v s t :=
  Setoid.iInf_iff.trans (forall_congr' fun _ => Setoid.iInf_iff)
theorem le_push_iff {g : V → W} {κ' : Partitions W Ω} : κ' ≤ κ.push g ↔ ∀ v, κ' (g v) ≤ κ v :=
  ⟨fun le v _ _ known => push_apply.1 (le _ known) v rfl, fun h _ => le_iInf₂ fun | v, rfl => h v⟩
theorem le_restrict {Q : Finset V} : κ ≤ κ.restrict Q := le_push_iff.2 fun _ => le_rfl
theorem push_val_apply {S : V → Prop} {κ : Partitions (Subtype S) Ω} {v s t} :
    κ.push Subtype.val v s t ↔ ∀ h : S v, κ ⟨v, h⟩ s t :=
  push_apply.trans ⟨fun known mem => known ⟨v, mem⟩ rfl, fun | known, ⟨_, mem⟩, rfl => known mem⟩
@[simp] theorem restrict_apply {Q : Finset V} {v s t} :
    κ.restrict Q v s t ↔ (v ∈ Q → κ v s t) := push_val_apply
@[simp] theorem prod_apply {v s t} : κ.prod κ' v s t ↔ κ v s.1 t.1 ∧ κ' v s.2 t.2 := .rfl
@[simp] theorem pi_apply {κ : ∀ i, Partitions V (Ξ i)} {v s t} :
    pi κ v s t ↔ ∀ i, κ i v (s i) (t i) := .rfl
theorem ext {κ' : Partitions V Ω} (h : ∀ v s t, κ v s t ↔ κ' v s t) : κ = κ' :=
  funext fun v => Setoid.ext (h v)
theorem eq_push_val {S : V → Prop} {κ' : Partitions (Subtype S) Ω}
    (outside : ∀ v, ¬S v → ∀ s t, κ v s t)
    (inside : ∀ v (h : S v) s t, κ v s t ↔ κ' ⟨v, h⟩ s t) : κ = κ'.push Subtype.val := by
  ext v s t
  rw [push_val_apply]
  by_cases h : S v
  · simp [h, inside]
  · simp [h, outside]
@[simp] theorem push_id : κ.push id = κ := ext (by simp)
@[simp] theorem push_push {W' : Type} (f : V → W) (g : W → W') :
    (κ.push f).push g = κ.push (g ∘ f) :=
  eq_of_forall_le_iff fun κ' => by
    rw [le_push_iff, le_push_iff, ← Pi.le_def, le_push_iff]
    rfl
theorem subset_boxHull {E} : E ⊆ κ.boxHull E := fun s mem _ => ⟨s, mem, Setoid.refl' ..⟩
theorem isBox_boxHull {E} : κ.IsBox (κ.boxHull E) := fun _ near v =>
  have ⟨_, mem, rel⟩ := near v
  (mem v).imp fun _ => .imp_right ((κ v).trans' rel)
theorem IsBox.preimage {E} (hE : κ.IsBox E) {κ' : Partitions W Θ} (g : V → W) (e : Θ → Ω)
    (known : ∀ v s t, κ' (g v) s t → κ v (e s) (e t)) : κ'.IsBox (e ⁻¹' E) :=
  fun _ near => hE _ fun v => (near (g v)).elim fun t ht => ⟨e t, ht.1, known _ _ _ ht.2⟩
variable (κ) in
theorem exists_restrict_eq [h : κ.HasFiniteSupport] : ∃ Q, κ.restrict Q = κ := by
  obtain ⟨Q, hQ⟩ := (Filter.eventually_cofinite.1 h.1).exists_finset
  have outside (v) (hv : v ∉ Q) : ∀ s t, κ v s t := not_not.1 ((hQ v).not.1 hv)
  exact ⟨Q, (eq_push_val outside fun _ _ _ _ => .rfl).symm⟩
instance [Finite V] : κ.HasFiniteSupport := ⟨Set.toFinite _⟩
instance [Subsingleton Ω] : κ.HasFiniteSupport :=
  ⟨.of_forall fun v s t => Subsingleton.elim s t ▸ (κ v).refl' s⟩
instance [h : κ.HasFiniteSupport] (g : V → W) : (κ.push g).HasFiniteSupport := by
  have fibres : ∀ᶠ w in .cofinite, ∀ v, g v = w → ∀ s t, κ v s t :=
    Filter.eventually_comap.1 (h.1.filter_mono (Filter.comap_cofinite_le g))
  exact ⟨fibres.mono (by simp +contextual)⟩
instance [h : κ.HasFiniteSupport] [h' : κ'.HasFiniteSupport] : (κ.prod κ').HasFiniteSupport :=
  ⟨(h.1.and h'.1).mono fun _ h _ _ => ⟨h.1 .., h.2 ..⟩⟩
instance [Finite ι] {κ : ∀ i, Partitions V (Ξ i)} [h : ∀ i, (κ i).HasFiniteSupport] :
    (pi κ).HasFiniteSupport :=
  ⟨(Filter.eventually_all.2 (h · |>.1)).mono fun _ h _ _ _ => h ..⟩
end Partitions
open Partitions
variable {K : Type} [CommRing K] {V W A Ω Θ : Type} [Fintype Ω] [Fintype Θ]
  {κ : Partitions V Ω} {κ' : Partitions V Θ} {τ : Partitions V A} {μ : Ω → K} {ν : Θ → K}
@[simp] def kron (μ : Ω → K) (ν : Θ → K) (s : Ω × Θ) : K := μ s.1 * ν s.2
omit [Fintype Ω] [Fintype Θ] in
theorem kron_one (μ : Ω → K) : (Tensor.kron μ (1 : Θ → K)) = (μ ·.1) := funext fun _ => mul_one _
open Classical in
noncomputable def fibreSum (E : Set (A × Ω)) : (Ω → K) →ₗ[K] A → K where
  toFun μ a := ∑ s with (a, s) ∈ E, μ s
  map_add' := by simp [funext_iff, sum_add_distrib]
  map_smul' := by simp [funext_iff, mul_sum]
open Classical in
@[simp] theorem fibreSum_apply (E : Set (A × Ω)) (μ : Ω → K) (a : A) :
    fibreSum E μ a = ∑ s with (a, s) ∈ E, μ s := rfl
noncomputable def images (κ : Partitions V Ω) (μ : Ω → K) (τ : Partitions V A) : Set (A → K) :=
  (fibreSum · μ) '' {E | (τ.prod κ).IsBox E}
def IsSimulatedBy (κ : Partitions V Ω) (μ : Ω → K) (κ' : Partitions V Θ) (ν : Θ → K) : Prop :=
  ∀ ⦃W A⦄ (g : V → W) (τ : Partitions W A), images (κ.push g) μ τ ⊆ images (κ'.push g) ν τ
namespace IsSimulatedBy
theorem of_injective {h : Ω → Θ} (injective : h.Injective)
    (eq : ∀ s, h s ∈ κ'.boxHull (h '' μ.support) → μ s = ν (h s))
    (onto : ∀ t ∈ ν.support, t ∈ κ'.boxHull (h '' μ.support) → t ∈ Set.range h)
    (known : ∀ v, ∀ s ∈ μ.support, ∀ s' ∈ μ.support, κ' v (h s) (h s') → κ v s s') :
    IsSimulatedBy κ μ κ' ν := by
  classical
  rintro W A g τ _ ⟨E, box, rfl⟩
  let E' := (τ.prod (κ'.push g)).boxHull (Prod.map id h '' {y ∈ E | μ y.2 ≠ 0})
  have hull {a t} (mem : (a, t) ∈ E') (w) :
      ∃ y ∈ E, μ y.2 ≠ 0 ∧ τ w a y.1 ∧ ∀ v, g v = w → κ' v t (h y.2) := by
    simpa [and_assoc, -Prod.exists] using mem w
  have mem_iff {a s} (ne : μ s ≠ 0) : (a, h s) ∈ E' ↔ (a, s) ∈ E := by
    refine ⟨fun mem => box _ fun w => ?_, fun mem => subset_boxHull ⟨_, ⟨mem, ne⟩, rfl⟩⟩
    obtain ⟨y, hy, ne', row, part⟩ := hull mem w
    exact ⟨y, hy, row, push_apply.2 fun v eq => known v s ne _ ne' (part v eq)⟩
  have near {a t} (mem : (a, t) ∈ E') : t ∈ κ'.boxHull (h '' μ.support) := fun v => by
    obtain ⟨y, -, ne, -, part⟩ := hull mem (g v)
    exact ⟨h y.2, ⟨y.2, ne, rfl⟩, part v rfl⟩
  refine ⟨E', isBox_boxHull, funext fun a => ?_⟩
  calc ∑ t with (a, t) ∈ E', ν t
    _ = ∑ s with (a, h s) ∈ E', ν (h s) := by
      simp only [sum_filter]
      refine (Fintype.sum_of_injective h injective _ _ (fun t outside => ?_) fun _ => rfl).symm
      exact ite_eq_right_iff.2 fun mem => of_not_not fun ne => outside (onto t ne (near mem))
    _ = ∑ s with (a, h s) ∈ E', μ s :=
      sum_congr rfl fun s mem => (eq s (near (mem_filter.1 mem).2)).symm
    _ = ∑ s with (a, s) ∈ E, μ s := sum_congr_of_eq_on_inter (by grind) (by grind) (by simp)
theorem of_eq {ν : Ω → K} (eq : ∀ t ∈ κ.boxHull μ.support, ν t = μ t) : IsSimulatedBy κ μ κ ν :=
  of_injective Function.injective_id (by simpa [eq_comm] using eq) (by simp) fun _ _ _ _ _ => id
theorem of_le_on_support {κ' : Partitions V Ω}
    (known : ∀ v, ∀ s ∈ μ.support, ∀ s' ∈ μ.support, κ' v s s' → κ v s s') :
    IsSimulatedBy κ μ κ' μ :=
  of_injective Function.injective_id (fun _ _ => rfl) (by simp) known
theorem of_le {κ' : Partitions V Ω} (finer : κ' ≤ κ) : IsSimulatedBy κ μ κ' μ :=
  of_le_on_support fun v _ _ _ _ known => finer v known
theorem of_sum_fiber [DecidableEq Ω] (f : Θ → Ω) (eq : ∀ s, μ s = ∑ t with f t = s, ν t)
    (known : ∀ v, ∀ t ∈ ν.support, ∀ t' ∈ ν.support, κ' v t t' → κ v (f t) (f t')) :
    IsSimulatedBy κ μ κ' ν := by
  classical
  have refined : IsSimulatedBy (fun v => (κ v).comap f) ν κ' ν := of_le_on_support known
  rintro W A g τ _ ⟨E, box, rfl⟩
  refine refined g τ ⟨Prod.map id f ⁻¹' E, box.preimage id _ ?_, funext fun a => ?_⟩
  · simp +contextual [Setoid.comap_rel]
  · simp [eq, sum_fiberwise_eq_sum_filter]
protected theorem sum (μ : Θ → Ω → K) (κ' : Partitions V Θ) :
    IsSimulatedBy κ (∑ i, μ i) (κ.prod κ') fun s => μ s.2 s.1 := by
  classical
  exact of_sum_fiber Prod.fst (by simp [sum_filter, Fintype.sum_prod_type_right])
    fun _ _ _ _ _ => And.left
protected theorem ite {E : Ω → Prop} [DecidablePred E] {v : V} (knows : κ v ≤ .ker E) :
    IsSimulatedBy κ (fun s => if E s then μ s else 0) κ μ := by
  refine of_eq fun t near => ?_
  obtain ⟨s, support, same⟩ := near v
  have kept : E t := (knows same).mpr (ite_ne_right_iff.1 support).1
  simp [kept]
theorem single [DecidableEq Ω] (s : Ω) (γ : K) :
    IsSimulatedBy κ (Pi.single s γ) ⊤ fun _ : Unit => γ :=
  of_sum_fiber (fun _ => s)
    (by simp +contextual [Pi.single_apply, filter_const, apply_ite, eq_comm]) (by simp)
theorem and_of_injective {f : Ω → Θ} (hf : f.Injective) (support : ∀ t, ν t ≠ 0 → t ∈ Set.range f)
    (eq : ∀ s, μ s = ν (f s)) (iff : ∀ v s t, μ s ≠ 0 → μ t ≠ 0 → (κ' v (f s) (f t) ↔ κ v s t)) :
    IsSimulatedBy κ μ κ' ν ∧ IsSimulatedBy κ' ν κ μ := by
  classical
  have extended (t) : ν t = ∑ s with f s = t, μ s := by
    obtain ⟨s, rfl⟩ | outside := em (t ∈ Set.range f)
    · simp [hf.eq_iff, sum_filter, eq]
    · rw [not_not.1 (mt (support t) outside), sum_eq_zero (by grind)]
  exact ⟨of_injective hf (fun s _ => eq s) (fun t ne _ => support t ne)
      fun v s hs t ht => (iff v s t hs ht).1,
    of_sum_fiber f extended fun v s hs t ht => (iff v s t hs ht).2⟩
theorem of_equiv (e : Ω ≃ Θ) (eq : ∀ s, μ s = ν (e s))
    (known : ∀ v s s', κ' v (e s) (e s') → κ v s s') : IsSimulatedBy κ μ κ' ν :=
  of_injective e.injective (fun s _ => eq s) (by simp) fun v s _ s' _ => known v s s'
theorem of_forall_exists_sum_eq {κ : Partitions Unit Ω}
    (h : ∀ F : Finset Ω, ∃ G : Finset Θ, ∑ t ∈ G, ν t = ∑ s ∈ F, μ s) : IsSimulatedBy κ μ ⊥ ν := by
  classical
  choose G sum_eq using h
  rintro W A g τ _ ⟨E, box, rfl⟩
  let H := τ.boxHull (Prod.fst '' E)
  let F (c : Quotient (τ (g ()))) : Finset Ω := {s | ∃ b : A, ⟦b⟧ = c ∧ (b, s) ∈ E}
  have slice {a s} : (a, s) ∈ E ↔ a ∈ H ∧ s ∈ F ⟦a⟧ := by
    refine ⟨fun mem => ⟨subset_boxHull ⟨_, mem, rfl⟩, mem_filter.2 ⟨mem_univ s, a, rfl, mem⟩⟩,
      fun ⟨ha, hs⟩ => box (a, s) fun w => ?_⟩
    change ∃ z ∈ E, τ w a z.1 ∧ κ.push g w s z.2
    obtain rfl | ne := eq_or_ne (g ()) w
    · obtain ⟨-, b, same, mem⟩ := mem_filter.1 hs
      exact ⟨(b, s), mem, Quotient.exact same.symm, Setoid.refl' ..⟩
    · obtain ⟨_, ⟨z, mem, rfl⟩, same⟩ := ha w
      exact ⟨z, mem, same, by simp [ne]⟩
  let E' := {z : A × Θ | z.1 ∈ H ∧ z.2 ∈ G (F ⟦z.1⟧)}
  refine ⟨E', fun (a, t) near => ⟨?row, ?entry⟩, funext fun a => ?sum⟩
  case row =>
    refine isBox_boxHull a fun w => ?_
    obtain ⟨⟨b, _⟩, ⟨hb, -⟩, same, -⟩ := near w
    exact ⟨b, hb, same⟩
  case entry =>
    obtain ⟨⟨b, t'⟩, ⟨-, mem : t' ∈ G (F ⟦b⟧)⟩, same, known⟩ := near (g ())
    have part : (⟦a⟧ : Quotient (τ (g ()))) = ⟦b⟧ := Quotient.sound same
    have sample : t = t' := push_apply.1 known () rfl
    exact show t ∈ G (F ⟦a⟧) by rwa [part, sample]
  case sum =>
    by_cases ha : a ∈ H
    ·
      simpa [E', slice, ha] using sum_eq (F ⟦a⟧)
    ·
      simp [E', slice, ha]
theorem trans {Ξ : Type} [Fintype Ξ] {κ'' : Partitions V Ξ} {ξ : Ξ → K}
    (h : IsSimulatedBy κ μ κ' ν) (h' : IsSimulatedBy κ' ν κ'' ξ) : IsSimulatedBy κ μ κ'' ξ :=
  fun _ _ g τ => (h g τ).trans (h' g τ)
protected theorem push (h : IsSimulatedBy κ μ κ' ν) (f : V → W) :
    IsSimulatedBy (κ.push f) μ (κ'.push f) ν :=
  fun _ _ g τ => by simpa only [push_push] using h (g ∘ f) τ
end IsSimulatedBy
end Tensor
end
