import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M052
import Conjectures.Erdos.MerelAllDimensions.M064

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.Model.Gaussian.Spreading.CutTightSet
section
open Finset Tensor Real TopologicalSpace NumberField
open Fintype (card)
noncomputable section
namespace Gaussian.PointedSpread
open Layout Message Classical
variable {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)} {𝒩 : PointedSpread F}
variable {M I : Type} {n : ℕ}
def eqOffIndex : Setoid ((I → M) × I) :=
  ⟨fun x y => x.2 = y.2 ∧ ∀ j ≠ x.2, x.1 j = y.1 j, by simp, by grind, by grind⟩
@[simp] theorem eqOffIndex_r (x y : (I → M) × I) :
    eqOffIndex x y ↔ x.2 = y.2 ∧ ∀ j ≠ x.2, x.1 j = y.1 j := Iff.rfl
abbrev tableLayout (R B : NonemptyCompacts Plane) : Layout ((I → M) × I) :=
  (on B fun _ => eqOffIndex).refineByFibres Prod.fst R
def insertRow (α : Fin (n + 1)) (u : I → M) (w : Fin n × I → M) : Fin (n + 1) × I → M :=
  Function.uncurry (α.insertNth u w.curry)
section
variable {R B : NonemptyCompacts Plane} {p : Plane} {α α' : Fin (n + 1)} {u u' : I → M}
  {w w' : Fin n × I → M} {i i' : I}
theorem partitionAt_of_insertRow (same : (tableLayout R B).partitionAt p
    (insertRow α u w, α, i) (insertRow α u' w', α, i')) :
    (tableLayout R B).partitionAt p (u, i) (u', i') ∧ (p ∈ R ⊔ B → w = w') := by
  simp [insertRow, funext_iff, Fin.forall_iff_succAbove α] at same ⊢
  tauto
theorem partitionAt_insertRow {γ γ'} (row : p ∈ R ⊔ B → (α, u) = (α', u'))
    (others : (tableLayout R B).partitionAt p (w, γ, i) (w', γ', i')) :
    (tableLayout R B).partitionAt p
      (insertRow α u w, α.succAbove γ, i) (insertRow α' u' w', α'.succAbove γ', i') := by
  refine partitionAt_of_mem_imp fun hp : p ∈ B ⊔ R => ?_
  cases row hp.symm
  simpa [insertRow, funext_iff, Fin.forall_iff_succAbove α] using others
end
variable [Fintype M] [Fintype I]
theorem size_tableLayout_le [F.IsHomogeneous] [DecidableEq I] [Nonempty M]
    {R B : NonemptyCompacts Plane} (convex : Convex ℝ (R ∪ B : Set Plane)) :
    (tableLayout R B).size F (1 : (I → M) × I → 𝓞 K) ≤
      exp (F.ghzRateOn (R ⊔ B) * log (card (I → M)) + F.ghzRateOn B * log (card I) -
        (F.ghzRateOn (R ⊔ B) - F.ghzRateOn R) * log (card M)) := by
  obtain ⟨C, left, right, sum_le⟩ := NonemptyCompacts.exists_add_le_sup_add convex
  have rates : F.ghzRateOn B - F.ghzRateOn C ≤ F.ghzRateOn (R ⊔ B) - F.ghzRateOn R := by
    linarith [F.ghzRateOn_mono sum_le, F.ghzRateOn_add R B, F.ghzRateOn_add (R ⊔ B) C]
  cases isEmpty_or_nonempty I
  ·
    grw [Subsingleton.elim 1 ((0 : 𝓞 K) • 0), size_smul_le]
    simp [exp_nonneg]
  inhabit I
  let N := (discreteOn R (I → M)).prod (discreteOn B I)
  let J := {j : I // j ≠ default}
  let c : (I → M) × I → J → M := fun (u, i) j => u (Equiv.swap default i j.1)
  have finer (p) : (N.refineByFibres c B).partitionAt p ≤ (tableLayout R B).partitionAt p := by
    rintro ⟨u, i⟩ ⟨u', i'⟩ ⟨⟨table, index : _ → i = i'⟩, others : _ → c (u, i) = c (u', i')⟩
    refine ⟨fun hp => ⟨index hp, fun j (ne : j ≠ i) => show u j = u' j from ?_⟩, table⟩
    simpa [c, ← index hp] using congrFun (others hp) ⟨Equiv.swap default i j, by grind⟩
  calc _ ≤ (N.refineByFibres c B).size F 1 := size_le_of_partitionAt F finer
    _ ≤ N.size F 1 * exp ((F.ghzRateOn B - F.ghzRateOn C) * log (card (J → M))) :=
        size_refineByFibres_le_mul_exp_sub F (le := right) fun _ hp _ _ ⟨table, index⟩ =>
          congrArg c (Prod.ext (table (left hp)) (index (right hp)))
    _ ≤ _ := by
        grw [show N.size F 1 = _ from size_prod_discreteOn F _ 1 B, size_discreteOn, rates]
        simp [J, ← exp_add, Fintype.card_pos]
        linarith
namespace Message
variable (σ : 𝒩.Message (I → M)) (a : 𝒩.Message (Fin (n + 1)))
  (R B : NonemptyCompacts Plane)
abbrev withheld : Layout (σ.Ω × I) :=
  (σ.partitions.spread 𝒩.Q 𝒩.k).twistedProd σ.value (tableLayout R B)
def baseline : ℝ := σ.P + (F.ghzRateOn (R ⊔ B) - 𝒩.𝒱.massCoeff) * log (card (I → M)) +
  F.ghzRateOn B * log (card I) - (F.ghzRateOn (R ⊔ B) - F.ghzRateOn R) * log (card M)
abbrev ExcessLE (x : ℝ) : Prop := (σ.withheld R B).size F (σ.weight ·.1) ≤ exp (σ.baseline R B + x)
variable [Nonempty M]
abbrev hide : 𝒩.Message (Fin (n + 1) × I → M) :=
  ((a.prod σ).prod (bareIndex 𝒩 (Fin n × I → M))).map fun ((α, u), w) => insertRow α u w
variable {R B}
theorem excessLE_of_isTight [Nonempty I] (tight : 𝒩.IsTight (R ⊔ B)) :
    σ.ExcessLE R B ((F.ghzRateOn (R ⊔ B) - F.ghzRateOn R) * log (card M)) :=
  calc
    _ ≤ ((σ.told (R ⊔ B)).prod (discreteOn B I)).size F (σ.weight ·.1) :=
        size_le_of_partitionAt F (by simp +contextual [or_imp])
    _ ≤ _ := by grw [size_prod_discreteOn, tight _ σ, ← exp_add, baseline, sub_add_cancel]
variable [F.IsHomogeneous]
theorem mul_le_size_ownRow : (a.told B).size F a.weight * ((σ.withheld R B).size F (σ.weight ·.1) *
    exp (F.ghzRateOn (R ⊔ B) * log (card (Fin n × I → M)))) ≤
      ((σ.hide a).withheld R B).size F fun (s, β, _) =>
        if β = a.value s.1.1 then (σ.hide a).weight s else 0 := by
  let X := (σ.withheld R B).prod (discreteOn (R ⊔ B) (Fin n × I → M))
  let Y := ((σ.partitions.spread 𝒩.Q 𝒩.k).comap fun (_, (ω, _), _) => ω).commonRefinement <|
    (tableLayout R B).comap fun (α, (ω, i), w) => (insertRow (n := n) α (σ.value ω) w, α, i)
  have slice (p α x y) : Y.partitionAt p (α, x) (α, y) → X.partitionAt p x y :=
    fun ⟨old, seen⟩ => (partitionAt_of_insertRow seen).imp_left (⟨old, ·⟩)
  let N := (a.told B).twistedProd a.value Y
  let f : a.Ω × (σ.Ω × I) × (Fin n × I → M) → (σ.hide a).Ω × Fin (n + 1) × I :=
    fun (ω₀, (ω, i), w) => (((ω₀, ω), w), a.value ω₀, i)
  calc _ = (a.told B).size F a.weight * X.size F ((Tensor.kron (σ.weight ·.1) 1)) := by
        rw [← size_discreteOn, size_prod]
    _ ≤ N.size F ((Tensor.kron a.weight ((Tensor.kron (σ.weight ·.1) 1)))) :=
        size_mul_size_le_twisted F (refineByFibres_le_ker B.nonempty.some_mem) slice ..
    _ ≤ (((σ.hide a).withheld R B).comap f).size F ((Tensor.kron a.weight ((Tensor.kron (σ.weight ·.1) 1)))) := by
        refine size_le_of_partitionAt F fun p (ω₀, (ω, _), _) (ω₀', (ω', _), _) ⟨old, seen⟩ => ?_
        have legs_a : (a.partitions.spread 𝒩.Q 𝒩.k).partitionAt p ω₀ ω₀' :=
          fun q hq => (old q hq).1.1
        have legs_σ : (σ.partitions.spread 𝒩.Q 𝒩.k).partitionAt p ω ω' :=
          fun q hq => (old q hq).1.2
        have row : p ∈ B → a.value ω₀ = a.value ω₀' := fun hp => congrArg Prod.fst (seen.1 hp).1
        exact ⟨⟨legs_a, row⟩, legs_σ, seen⟩
    _ = _ := by
        refine (size_eq_of_injective F (f := f) ?inj ?onto ?weight fun _ _ _ _ _ => .rfl).symm
        case inj => exact fun (_, (_, _), _) => by simp +contextual [f]
        case onto => exact fun (((_, _), _), _, _) => by simp +contextual [f, and_assoc]
        case weight => simp [f]
variable [Nonempty I] (tight : 𝒩.IsTight (R ⊔ B))
  (convex : Convex ℝ (R ∪ B : Set Plane)) (hR : 𝒩.copies ≤ R)
include tight convex hR
theorem size_otherRow_le :
    (((σ.hide a).withheld R B).size F fun (s, β, _) =>
      if β = a.value s.1.1 then 0 else (σ.hide a).weight s) ≤
      exp ((σ.hide a).baseline R B + (F.ghzRateOn (R ⊔ B) - 𝒩.𝒱.massCoeff) * log (n + 1)) := by
  let g : (a.Ω × σ.Ω) × (Fin n × I → M) × Fin n × I → (σ.hide a).Ω × Fin (n + 1) × I :=
    fun (z, w, γ, i) => ((z, w), (a.value z.1).succAbove γ, i)
  set V := F.ghzRateOn
  set s := V (R ⊔ B) - 𝒩.𝒱.massCoeff
  have rows : log (card (Fin n × I)) ≤ log (card (Fin (n + 1) × I)) :=
    log_natCast_le_log_natCast (by simp [add_mul])
  calc _ = (((σ.hide a).withheld R B).comap g).size F ((Tensor.kron ((a.prod σ).weight) 1)) := by
        refine size_eq_of_injective F (f := g) ?inj ?onto ?weight fun _ _ _ _ _ => .rfl
        case inj => exact fun (_, _, _, _) => by simp +contextual [g]
        case onto =>
          exact fun ((_, _), _, _) => by simp +contextual [g, Fin.exists_succAbove_eq_iff]
        case weight => simp [g]
    _ ≤ ((a.prod σ).told (R ⊔ B)).size F (a.prod σ).weight * (tableLayout R B).size F 1 := by
        refine (size_le_of_partitionAt F ?_).trans_eq (size_prod ..)
        rintro p _ _ ⟨⟨old, value⟩, others⟩
        have copied := partitionAt_spread_bareIndex (others.2 <| hR ·)
        exact ⟨fun q hq => ⟨old q hq, copied q hq⟩, partitionAt_insertRow value others⟩
    _ ≤ exp (a.P + σ.P + s * log (card (Fin (n + 1) × (I → M)))) *
          exp (V (R ⊔ B) * log (card (Fin n × I → M)) + V B * log (card (Fin (n + 1) × I)) -
            (V (R ⊔ B) - V R) * log (card M)) := by
        grw [tight _ (a.prod σ), size_tableLayout_le convex, rows] <;>
          first | exact F.ghzRateOn_nonneg _ | exact size_nonneg ..
    _ = _ := by
        simp [s, baseline, log_mul, Nat.cast_add_one_ne_zero, ← exp_add]
        ring
variable (costly : exp (a.P + F.ghzRateOn B * log (n + 1) +
  (F.ghzRateOn (spreadSupport 𝒩.Q 𝒩.k ⊔ (B ⊔ R)) * log 2 + 1)) ≤ (a.told B).size F a.weight)
include costly
theorem excessLE_of_hide {x : ℝ} (large : (F.ghzRateOn (R ⊔ B) - 𝒩.𝒱.massCoeff) * log (n + 1) ≤ x)
    (all : (σ.hide a).ExcessLE R B (x + 1)) : σ.ExcessLE R B x := by
  set E := spreadSupport 𝒩.Q 𝒩.k ⊔ (B ⊔ R)
  set z := a.P + F.ghzRateOn B * log (n + 1) + (F.ghzRateOn E * log 2 + 1)
  set τ := σ.hide a
  let w := F.ghzRateOn (R ⊔ B) * log (card (Fin n × I → M))
  rw [ExcessLE, ← mul_le_mul_iff_left₀ (exp_pos w), ← mul_le_mul_iff_right₀ (exp_pos z)]
  calc exp z * ((σ.withheld R B).size F (σ.weight ·.1) * exp w)
    _ ≤ (a.told B).size F a.weight * ((σ.withheld R B).size F (σ.weight ·.1) * exp w) :=
        mul_le_mul_of_nonneg_right costly (mul_nonneg (size_nonneg ..) (exp_pos w).le)
    _ ≤ (τ.withheld R B).size F fun (s, β, _) => if β = a.value s.1.1 then τ.weight s else 0 :=
        σ.mul_le_size_ownRow a
    _ ≤ exp (τ.baseline R B + (x + 1)) * exp (F.ghzRateOn E * log 2) :=
        size_ite_le_of_compl F all <| (σ.size_otherRow_le a tight convex hR).trans <|
          exp_le_exp.2 (by linarith)
    _ = _ := by
        simp [τ, w, z, baseline, log_mul, Nat.cast_add_one_ne_zero, ← exp_add]
        ring
theorem excessLE_of_costly :
    σ.ExcessLE R B ((F.ghzRateOn (R ⊔ B) - 𝒩.𝒱.massCoeff) * log (n + 1)) := by
  set y := (F.ghzRateOn (R ⊔ B) - 𝒩.𝒱.massCoeff) * log (n + 1)
  have lower (j : ℕ) (bound : ∀ (J : Type) [Fintype J] [Nonempty J] (τ : 𝒩.Message (J → M)),
      τ.ExcessLE R B (y + j)) : σ.ExcessLE R B y := by
    induction j with
    | zero => simpa using bound I σ
    | succ j ih =>
      refine ih fun J _ _ τ => τ.excessLE_of_hide a tight convex hR costly (by simp [y]) ?_
      simpa [add_assoc] using bound _ (τ.hide a)
  obtain ⟨j, large⟩ := exists_nat_ge ((F.ghzRateOn (R ⊔ B) - F.ghzRateOn R) * log (card M) - y)
  exact lower j fun _ _ _ τ => (τ.excessLE_of_isTight tight).trans (exp_le_exp.2 (by linarith))
end Message
theorem IsTight.hasPrice_of_not_isTight [F.IsHomogeneous] {R B : NonemptyCompacts Plane}
    (tight : 𝒩.IsTight (R ⊔ B)) (convex : Convex ℝ (R ∪ B : Set Plane)) (hR : 𝒩.copies ≤ R)
    (loose : ¬𝒩.IsTight R) : 𝒩.HasPrice B (F.ghzRateOn B) := by
  refine .of_le_add (F.ghzRateOn (spreadSupport 𝒩.Q 𝒩.k ⊔ (B ⊔ R)) * log 2 + 1)
    fun A _ _ a => le_of_not_ge fun costly => loose ?_
  obtain ⟨n, values⟩ := Nat.exists_eq_add_one_of_ne_zero (Fintype.card_ne_zero (α := A))
  let a' := a.map (Fintype.equivFinOfCardEq values)
  have finer : (a.told B).size F a.weight ≤ (a'.told B).size F a.weight :=
    size_le_of_partitionAt F (by simp +contextual [a'])
  refine .of_le_add ((F.ghzRateOn (R ⊔ B) - 𝒩.𝒱.massCoeff) * log (n + 1)) fun M _ _ c => ?_
  let σ := c.map (Function.const Unit)
  calc (c.told R).size F c.weight
    _ ≤ (σ.withheld R B).size F (σ.weight ·.1) := size_le_of_isSimulatedBy F <|
        .of_equiv (Equiv.prodPUnit _).symm (fun _ => rfl) (by simp +contextual [σ])
    _ ≤ _ := σ.excessLE_of_costly a' tight convex hR (by simpa [values] using costly.trans finer)
    _ = _ := by
        simp [σ, Message.baseline]
        ring
end Gaussian.PointedSpread
end
end

-- New.Model.Gaussian.Spreading.Contraction
section
open Tensor Real Classical Metric TopologicalSpace NonemptyCompacts NumberField
open Function (update)
noncomputable section
namespace Gaussian
variable {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)} [F.IsHomogeneous]
namespace PointedSpread
variable {𝒩 : PointedSpread F}
theorem exists_notMem_hasPrice_zero (narrow : F.ghzRateOn 𝒩.copies < 𝒩.𝒱.massCoeff) :
    ∃ v ∉ 𝒩.copies, 𝒩.HasPrice {v} 0 := by
  let E₀ := spreadSupport 𝒩.Q 𝒩.k
  obtain ⟨d, small⟩ := F.exists_forall_diam_le 𝒩.𝒱.massCoeff
  obtain ⟨ρ, large, contains⟩ := (𝒩.copies ⊔ E₀).isCompact.isBounded.subset_closedBall_lt d 0
  have radius : 0 ≤ ρ := nonempty_closedBall.1 ((𝒩.copies ⊔ E₀).nonempty.mono contains)
  let E : NonemptyCompacts Plane := ⟨⟨_, isCompact_closedBall 0 ρ⟩, nonempty_closedBall.2 radius⟩
  obtain ⟨left, right⟩ : 𝒩.copies ≤ E ∧ E₀ ≤ E := sup_le_iff.1 contains
  have wide : 𝒩.𝒱.massCoeff < F.ghzRateOn E := lt_of_not_ge fun le => by
    linarith [(diam_closedBall_eq 0 radius).symm.trans_le (small E le)]
  have pos : 0 < 𝒩.𝒱.massCoeff := (F.ghzRateOn_nonneg _).trans_lt narrow
  have compact : IsCompact {S ∈ Set.Icc 𝒩.copies E | Convex ℝ (S : Set Plane) ∧ 𝒩.IsTight S} :=
    isCompact_Icc.inter_right (isClosed_setOf_convex.inter (isClosed_hasPrice (F.continuous_ghzRateOn.sub continuous_const)))
  obtain ⟨S, inside, ⟨⟨holds, -⟩, convex, tight⟩, minimal⟩ := compact.exists_le_minimal
    ⟨⟨left, le_rfl⟩, convex_closedBall .., isTight_of_support_le pos wide.le right⟩
  have larger : F.ghzRateOn 𝒩.copies < F.ghzRateOn S := narrow.trans_le (sub_nonneg.1 tight.nonneg)
  obtain ⟨v, new, limit⟩ := exists_small_cap
    (mt F.ghzRateOn_le_of_subset_convexHull larger.not_ge) convex holds
  suffices 𝒩.HasPrice {v} (F.ghzRateOn {v}) from ⟨v, new, by simpa⟩
  refine closure_minimal ?_ (isClosed_hasPrice F.continuous_ghzRateOn) limit
  rintro B ⟨R, ⟨rest, proper⟩, convex', rfl⟩
  have loose : ¬𝒩.IsTight R := fun tight' =>
    proper.not_ge (minimal ⟨⟨rest, proper.le.trans inside⟩, convex', tight'⟩ proper.le)
  exact tight.hasPrice_of_not_isTight convex rest loose
end PointedSpread
namespace Layout
variable {𝒱 : WeightedValuedPoints K} {Q : Finset Plane} {k : Plane → NonemptyCompacts Plane}
  {q : Plane}
theorem SpreadSizeLE.exists_update (keeps : SpreadSizeLE F 𝒱 Q k)
    (narrow : F.ghzRateOn (k q) < 𝒱.massCoeff) :
    ∃ a ∉ k q, SpreadSizeLE F 𝒱 Q (update k q (k q ⊔ {a})) := by
  let 𝒩 : PointedSpread F := ⟨keeps, q⟩
  obtain ⟨v, new, free⟩ := 𝒩.exists_notMem_hasPrice_zero (by simpa [𝒩])
  refine ⟨v - q, mt mem_singleton_add.2 new, fun T P price => ?_⟩
  let σ : 𝒩.Message (Option (Quotient (T.partitions q))) :=
    { T with
      hasLogBound := price
      value s := some ⟦s⟧
      knows _ _ same := congrArg some (Quotient.sound same) }
  have told : (σ.told {v}).size F σ.weight ≤ exp P := by simpa using free _ σ
  refine (size_le_of_partitionAt F ?_).trans told
  rintro p s t ⟨old, same⟩ q' copied
  obtain rfl | ne := eq_or_ne q'.1 q
  · obtain now | before : p = v ∨ p ∈ 𝒩.copies := by simpa [𝒩, or_comm] using copied
    · exact Quotient.exact (Option.some.inj (same now))
    · exact old q' before
  · exact old q' (by simpa [ne] using copied)
end Layout
end Gaussian
end
end

-- New.Model.Gaussian.Spreading.Main
section
open Tensor Partitions Real Classical Metric Filter TopologicalSpace NonemptyCompacts NumberField
open Function (update)
noncomputable section
namespace Gaussian.Layout
variable {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)}
  {𝒱 : WeightedValuedPoints K}
variable (F 𝒱) in
def spreadsOfFullRate : Set (Plane → NonemptyCompacts Plane) :=
  {k | (∀ q, 0 ∈ k q ∧ F.ghzRateOn (k q) = 𝒱.massCoeff) ∧ ∀ Q, SpreadSizeLE F 𝒱 Q k}
variable (F) in
theorem isCompact_forall_ghzRateOn_mem {s : Set ℝ} (hs : IsClosed s) (bounded : BddAbove s) :
    IsCompact {k : Plane → NonemptyCompacts Plane | ∀ q, 0 ∈ k q ∧ F.ghzRateOn (k q) ∈ s} := by
  let C := {S : NonemptyCompacts Plane | 0 ∈ S ∧ F.ghzRateOn S ∈ s}
  have closed : IsClosed C := (isClosed_setOfPred_mem.preimage (.prodMk_right 0)).inter
    (hs.preimage F.continuous_ghzRateOn)
  obtain ⟨l, le⟩ := bounded
  obtain ⟨d, diam_le⟩ := F.exists_forall_diam_le l
  have inside : C ⊆ {S | ↑S ⊆ closedBall (0 : Plane) d} := fun S ⟨zero, rate⟩ p hp =>
    (dist_le_diam_of_mem S.isCompact.isBounded hp zero).trans (diam_le S (le rate))
  have blaschke : IsCompact {S : NonemptyCompacts Plane | ↑S ⊆ closedBall (0 : Plane) d} :=
    isCompact_subsets_of_isCompact (isCompact_closedBall 0 d)
  exact isCompact_pi_infinite fun _ => blaschke.of_isClosed_subset closed inside
theorem isCompact_spreadsOfFullRate : IsCompact (spreadsOfFullRate F 𝒱) := by
  have keeps : IsClosed {k | ∀ Q, SpreadSizeLE F 𝒱 Q k} :=
    Set.ofPred_forall _ ▸ isClosed_iInter fun _ => isClosed_spreadSizeLE
  exact (isCompact_forall_ghzRateOn_mem F isClosed_singleton bddAbove_singleton).inter_right keeps
variable [F.IsHomogeneous] (hF : F.ObeysLiouville)
include hF
theorem exists_forall_mem_ghzRateOn_eq (Q : Finset Plane) :
    ∃ k, (∀ q, 0 ∈ k q ∧ F.ghzRateOn (k q) ≤ 𝒱.massCoeff) ∧ SpreadSizeLE F 𝒱 Q k ∧
      ∀ q ∈ Q, F.ghzRateOn (k q) = 𝒱.massCoeff := by
  let C := {k : Plane → NonemptyCompacts Plane |
    (∀ q, 0 ∈ k q ∧ F.ghzRateOn (k q) ≤ 𝒱.massCoeff) ∧ SpreadSizeLE F 𝒱 Q k}
  have compact : IsCompact C :=
    (isCompact_forall_ghzRateOn_mem F isClosed_Iic bddAbove_Iic).inter_right isClosed_spreadSizeLE
  have zero_mem : 0 ∈ C := ⟨fun q => ⟨rfl,
    (spreadSizeLE_zero hF).ghzRateOn_le (Finset.mem_singleton_self q)⟩, spreadSizeLE_zero hF⟩
  obtain ⟨k, -, maximal⟩ : ∃ k, 0 ≤ k ∧ Maximal (· ∈ C) k :=
    compact.exists_le_minimal (α := (Plane → _)ᵒᵈ) zero_mem
  obtain ⟨bounded, keeps⟩ := maximal.prop
  refine ⟨k, bounded, keeps, fun q hq => (bounded q).2.eq_of_not_lt fun narrow => ?_⟩
  obtain ⟨a, new, keeps'⟩ := SpreadSizeLE.exists_update keeps narrow
  set k' := update k q (k q ⊔ {a})
  have lt : k < k' := by simpa [k']
  have rate (q') : F.ghzRateOn (k' q') ≤ 𝒱.massCoeff := by
    obtain rfl | ne := eq_or_ne q' q
    · exact keeps'.ghzRateOn_le hq
    · simpa [k', ne] using (bounded q').2
  have mem : k' ∈ C := ⟨fun q' => ⟨lt.le q' (bounded q').1, rate q'⟩, keeps'⟩
  exact maximal.not_prop_of_gt lt mem
theorem spreadsOfFullRate_nonempty : (spreadsOfFullRate F 𝒱).Nonempty := by
  choose k bounded keeps full using exists_forall_mem_ghzRateOn_eq (𝒱 := 𝒱) hF
  obtain ⟨k', bounded', limit⟩ :=
    (isCompact_forall_ghzRateOn_mem F isClosed_Iic bddAbove_Iic).exists_mapClusterPt
      (f := atTop) (tendsto_principal.2 (.of_forall bounded))
  refine ⟨k', fun q => ⟨(bounded' q).1, ?rate⟩, fun Q => ?keeps⟩
  case rate =>
    have cq : Continuous (fun k : Plane → NonemptyCompacts Plane => k q) := continuous_apply q
    have hc := F.continuous_ghzRateOn.comp cq
    refine (isClosed_eq hc (continuous_const (y := 𝒱.massCoeff))).mem_of_mapClusterPt limit ?_
    exact (eventually_finset_mem_atTop q).mono fun Q => full Q q
  case keeps =>
    refine isClosed_spreadSizeLE.mem_of_mapClusterPt limit ?_
    filter_upwards [eventually_ge_atTop Q] with Q' le T P price
    exact (size_spread_mono le fun _ _ => le_rfl).trans (keeps Q' T P price)
variable (𝒱) in
theorem exists_spreadSizeLE : ∃ Λ : NonemptyCompacts Plane,
    F.ghzRateOn Λ = 𝒱.massCoeff ∧ ∀ Q, SpreadSizeLE F 𝒱 Q fun _ => Λ := by
  let C := spreadsOfFullRate F 𝒱
  have convex : Convex ℝ C := by
    intro k ⟨full, keeps⟩ k' ⟨full', keeps'⟩ θ θ' hθ hθ' sum
    refine ⟨fun q => ⟨?zero, ?rate⟩, fun Q T P price => ?keeps⟩
    case zero => exact mem_smul_add_smul.2 ⟨0, (full q).1, 0, (full' q).1, by simp⟩
    case rate => simp [F.ghzRateOn_add, F.ghzRateOn_smul, hθ, hθ', full, full', ← add_mul, sum]
    case keeps =>
      exact ((convexOn_size_spread ..).convex_le _ ⟨trivial, keeps Q T P price⟩
        ⟨trivial, keeps' Q T P price⟩ hθ hθ' sum).2
  have invariant (b) : ∀ k ∈ C, k ∘ (· + b) ∈ C := by
    refine fun k ⟨full, keeps⟩ => ⟨fun q => full _, fun Q T P price => ?_⟩
    calc _ ≤ ((T.partitions.push (· + b)).spread (Q.image (· + b)) k).size F T.weight :=
          size_le_of_add F b fun p s t known (q : Q) hq => push_apply.1 (known ⟨q + b, by simp⟩
            (by simpa using hq)) q rfl
      _ ≤ exp P := keeps _ ⟨T.partitions.push (· + b), T.weight⟩ P
          (F.push_add_mem_adelicLogBounds _ price b)
  obtain ⟨k, ⟨full, keeps⟩, fixed⟩ := isCompact_spreadsOfFullRate.exists_forall_comp_eq convex
    (spreadsOfFullRate_nonempty hF) (fun _ _ _ => add_right_comm ..) invariant
  have constant : k = fun _ => k 0 := funext fun q => by simpa using congrFun (fixed q) 0
  exact ⟨k 0, (full 0).2, by rwa [← constant]⟩
end Gaussian.Layout
end
end

-- New.Model.Gaussian.Spreading.Triangle
section
open Finset Tensor Real Topology Filter TopologicalSpace Discrete NumberField
open Fintype (card)
open scoped Pointwise Classical
noncomputable section
theorem TopologicalSpace.NonemptyCompacts.exists_eventually_mem_convexHull
    (k : NonemptyCompacts Plane) : ∃ e ∈ k, ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ φ in 𝓝 0, 0 < φ →
      ∀ x ∈ {-e} + k, δ • (0, 2⁻¹) + x ∈ convexHull ℝ {0, -(φ, 2⁻¹) + x, (0, 2⁻¹) + x} := by
  obtain ⟨p, hp, right⟩ := k.isCompact.exists_isMaxOn k.nonempty continuousOn_fst
  have face : IsCompact (k ∩ {x | p.1 ≤ x.1} : Set Plane) :=
    k.isCompact.inter_right (isClosed_le continuous_const continuous_fst)
  obtain ⟨e, ⟨he, rightmost : p.1 ≤ e.1⟩, lowest⟩ :=
    face.exists_isMinOn ⟨p, hp, le_refl p.1⟩ continuousOn_snd
  have side : ∀ x ∈ {-e} + k, x.1 ≤ 0 ∧ (0 ≤ x.1 → 0 ≤ x.2) := by
    rintro _ ⟨_, rfl, x, hx, rfl⟩
    simpa using ⟨(right hx).out.trans rightmost, fun le => lowest ⟨hx, rightmost.trans le⟩⟩
  refine ⟨e, he, fun δ ⟨pos, lt_one⟩ => ?_⟩
  have left : ∀ᶠ φ in 𝓝 0, ∀ x ∈ {-e} + k, 0 < max (2 * x.2 + δ) (φ * (2 * x.2 + δ) - x.1) :=
    (NonemptyCompacts.isCompact _).eventually_forall_of_forall_eventually fun x hx =>
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by grind [side x hx])
  filter_upwards [left] with φ left hφ x hx
  have nonpos : x.1 ≤ 0 := (side x hx).1
  have below : x.1 ≤ φ * (2 * x.2 + δ) :=
    (lt_max_iff.1 (left x hx)).elim (fun _ => nonpos.trans (by positivity)) (sub_pos.1 · |>.le)
  let w := ![φ * (1 - δ), -x.1 * (1 - δ), φ * (2 * x.2 + δ) - (1 + δ) * x.1]
  have nonneg (i) (_ : i ∈ univ) : 0 ≤ w i := by fin_cases i <;> simp [w] <;> nlinarith
  have total : 0 < ∑ i, w i := sum_pos' nonneg ⟨0, mem_univ _, mul_pos hφ (sub_pos.2 lt_one)⟩
  have mean : univ.centerMass w ![0, -(φ, 2⁻¹) + x, (0, 2⁻¹) + x] = δ • (0, 2⁻¹) + x := by
    rw [centerMass, inv_smul_eq_iff₀ total.ne']
    ext <;> simp [w, Fin.sum_univ_three] <;> ring
  exact mean ▸ centerMass_mem_convexHull _ nonneg total (by simp [Fin.forall_fin_succ])
namespace Gaussian
open Layout Partitions
variable {K κ ι : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)} [F.IsHomogeneous]
  {k : NonemptyCompacts Plane}
theorem ghzRateOn_sub_gromovProduct_le {a b d : Plane}
    (mean : ∀ x ∈ k, d + x ∈ convexHull ℝ {0, a + x, b + x}) :
    let P := edge 1 b ⊔ edge 1 a
    F.ghzRateOn k - F.gromovProduct 0 a d ≤
      F.ghzRateOn (P ⊔ ({a} + k) ⊔ ({b} + k)) - F.ghzRateOn P := by
  intro P
  set Y := P ⊔ ({a} + k) ⊔ ({b} + k)
  have sides : ↑P = segment ℝ b 0 ∪ segment ℝ a 0 := by simp [P, coe_edge]
  have spans : ↑({d, a, b} + k) ⊆ convexHull ℝ (Y : Set Plane) := by
    rintro _ ⟨p, hp, x, hx : x ∈ k, rfl⟩
    have corners : {0, a + x, b + x} ⊆ (Y : Set Plane) := by
      simp [Y, Set.insert_subset_iff, right_mem_segment, *]
    obtain rfl | vertex := hp
    · exact convexHull_mono corners (mean x hx)
    · exact subset_convexHull _ _ (corners (.inr (by simpa using vertex)))
  have sum : F.ghzRateOn {d, a, b} + F.ghzRateOn k ≤ F.ghzRateOn Y :=
    (F.ghzRateOn_add ..).ge.trans (F.ghzRateOn_le_of_subset_convexHull spans)
  have corner := calc F.ghzRateOn P
    _ ≤ F.ghzRateOn {0, d, a, b} :=
        F.ghzRateOn_le_of_subset_convexHull (by simp [sides, segment_subset_convexHull])
    _ ≤ F.ghzRateOn {d, a, b} + F.gromovProduct 0 a d := by
        apply F.ghzRateOn_insert_le <;> simp
  linarith
variable [Fintype κ] [Fintype ι] {n : ℕ}
abbrev logCardMinRowsColumns {A : Type} [Fintype A] (x : Fin n → κ × ι × A) : ℝ :=
  min (log (card (rearrangements (row ∘ x)))) (log (card (rearrangements (Prod.snd ∘ x))))
theorem size_mul_exp_le_size_refineByFibres_block {S b a} {x : Fin n → κ × ι × Patterns S}
    (m : Matrix κ ι (𝓞 K)) {P} (inside : S.fullEdges ≤ P) (C R) :
    let E := blockLayout b a x
    let μ := blockCoeff x m
    E.size F μ * exp ((F.ghzRateOn (P ⊔ C ⊔ R) - F.ghzRateOn P) * logCardMinRowsColumns x) ≤
      ((E.refineByFibres Block.column C).refineByFibres Block.row R).size F μ := by
  intro E μ
  set L := E.refineByFibres Block.column C
  have coeff_smul (τ : Equiv.Perm (Fin n)) (y) : μ (τ • y) = μ y :=
    τ.symm.prod_comp fun l => m (y.1 l).1 (y.1 l).2.1
  have symmetric (τ : Equiv.Perm (Fin n)) (p s t) :
      E.partitionAt p s t ↔ E.partitionAt p (τ • s) (τ • t) := .symm <|
    τ.symm.forall_congr_right (q := fun l => (arrayLayout S b a).partitionAt p (s.1 l) (t.1 l))
  have symmetric' (τ : Equiv.Perm (Fin n)) (p s t) :
      L.partitionAt p s t ↔ L.partitionAt p (τ • s) (τ • t) :=
    and_congr (symmetric τ ..) (by simp)
  set V := F.ghzRateOn
  let columns := log (card (rearrangements (Prod.snd ∘ x)))
  let rows := log (card (rearrangements (row ∘ x)))
  have first : E.size F μ * exp ((V (P ⊔ C) - V P) * columns) ≤ L.size F μ :=
    size_mul_exp_le_size_refineByFibres_of_smul F blockLayout_column inside symmetric coeff_smul
  have second : L.size F μ * exp ((V (P ⊔ C ⊔ R) - V (P ⊔ C)) * rows) ≤
      (L.refineByFibres Block.row R).size F μ :=
    size_mul_exp_le_size_refineByFibres_of_smul F (inf_le_left.trans blockLayout_row)
      (sup_le_sup_right inside _) symmetric' coeff_smul
  have gains : (V (P ⊔ C ⊔ R) - V P) * min rows columns ≤
      (V (P ⊔ C) - V P) * columns + (V (P ⊔ C ⊔ R) - V (P ⊔ C)) * rows := by
    rw [← sub_add_sub_cancel' (V (P ⊔ C)), add_mul]
    gcongr <;> simp [V, F.ghzRateOn_mono]
  grw [gains, exp_add, ← mul_assoc, first, second]
  exact size_nonneg ..
variable [F.IsCurved] {ε : ℝ} (hε : 0 < ε)
include hε
variable (κ k) in
theorem exists_eventually_ghzRateOn_sub_le : ∃ e ∈ k, ∀ᶠ S in lateStages, ∃ η ≥ 0,
    let P := edge 1 rowStart ⊔ edge 1 S.columnStart
    let k' := {-e} + k
    η * log (card (κ × Patterns S)) ≤ ε ∧ F.ghzRateOn k' - η ≤
      F.ghzRateOn (P ⊔ ({S.columnStart} + k') ⊔ ({rowStart} + k')) - F.ghzRateOn P := by
  obtain ⟨e, he, inside⟩ := k.exists_eventually_mem_convexHull
  refine ⟨e, he, eventually_lateStages (.of_forall fun I => ?_)⟩
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  let ℓ := log (card (κ × Pattern I))
  have log_card {M : ℕ} (hM : 1 ≤ M) : log (card (κ × (Fin M → Pattern I))) ≤ M * ℓ := by
    have count : card (κ × (Fin M → Pattern I)) ≤ card (κ × Pattern I) ^ M := by
      grw [Fintype.card_prod, Fintype.card_prod, mul_pow, ← Nat.le_self_pow (by omega),
        Fintype.card_pi_const]
    simpa only [Nat.cast_pow, log_pow] using log_natCast_le_log_natCast count
  let limit (δ : ℝ) := 4 * δ / (1 + δ) / u ^ 4
  obtain ⟨δ, small, hδ⟩ : ∃ δ, limit δ * ℓ < ε ∧ δ ∈ Set.Ioo 0 1 := by
    have near : ∀ᶠ δ in 𝓝 0, limit δ * ℓ < ε :=
      ContinuousAt.eventually_lt (by fun_prop (disch := simp)) continuousAt_const (by simpa [limit])
    exact ((near.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT one_pos)).exists
  let η (M) := F.gromovProduct 0 (-(width u M, 2⁻¹)) (δ • rowStart)
  have converges : Tendsto (fun M : ℕ => M * η M) atTop (𝓝 (limit δ)) := by
    simpa only [one_smul, mul_one] using tendsto_mul_gromovProduct F u one_pos hδ.1
  have error : ∀ᶠ M : ℕ in atTop, M * η M * ℓ ≤ ε :=
    (converges.mul_const ℓ).eventually_le_const small
  filter_upwards [error, (tendsto_width u).eventually (inside δ hδ), eventually_ge_atTop 1]
    with M error thin hM
  have nonneg : 0 ≤ η M := F.gromovProduct_nonneg ..
  refine ⟨η M, nonneg, ?_, ghzRateOn_sub_gromovProduct_le (thin (by positivity))⟩
  calc η M * log (card (κ × (Fin M → Pattern I)))
    _ ≤ η M * (M * ℓ) := by grw [log_card hM]
    _ ≤ ε := by linarith
variable (k) in
theorem eventually_size_mul_exp_le (b a) (m : Matrix κ ι (𝓞 K)) :
    ∀ᶠ S in lateStages, ∀ (n : ℕ) (x : Fin n → κ × ι × Patterns S) r,
      let E := blockLayout b a x
      let μ := blockCoeff x m
      (∀ P, (E.partitionAt.spread P fun _ => k).size F μ ≤ r) →
        E.size F μ * exp (F.ghzRateOn k * logCardMinRowsColumns x - n * ε) ≤ r := by
  obtain ⟨e, he, growth⟩ := exists_eventually_ghzRateOn_sub_le (F := F) κ k hε
  filter_upwards [growth, tendsto_ε.eventually (eventually_mem_Ioo 0)]
    with S ⟨η, hη, thin, grows⟩ ⟨_, (short : 2 * S.ε < 1)⟩ n x r E μ bound
  set k' := {-e} + k
  set A := S.columnStart
  set B := rowStart
  let L := (E.refineByFibres Block.column ({A} + k')).refineByFibres Block.row ({B} + k')
  have rows : log (card (rearrangements (row ∘ x))) ≤ n * log (card (κ × Patterns S)) := by
    simpa using log_natCast_le_log_natCast (set_fintype_card_le_univ (rearrangements (row ∘ x)))
  have error : η * logCardMinRowsColumns x ≤ n * ε := by
    grw [← thin, mul_left_comm, ← rows, logCardMinRowsColumns, min_le_left]
  have gain : E.size F μ * exp (F.ghzRateOn k * logCardMinRowsColumns x - n * ε) ≤ L.size F μ := by
    have nonneg : 0 ≤ E.size F μ := size_nonneg ..
    grw [← error, ← sub_mul, ← F.ghzRateOn_singleton_add k (-e), grows]
    exact size_mul_exp_le_size_refineByFibres_block m
      (sup_le_sup (edge_mono short.le) (edge_mono short.le)) ..
  refine gain.trans (ciSup_le fun Q => ?_)
  let T := E.partitionAt.spread (Q ∪ {A, B}) fun _ => k
  have moved {o q} (hq : q ∈ {o} + k') : q + e ∈ {o} + k := by
    simpa [k', ← SetLike.mem_coe, add_comm e, add_assoc] using hq
  have finer (q : Q) : T.partitionAt (q + e) ≤ L.partitionAt q := by
    refine fun s t known => ⟨⟨?own, fun hq => ?column⟩, fun hq => ?row⟩
    case own => exact spread_le (by simp) ⟨_, rfl, e, he, rfl⟩ known
    case column => exact blockLayout_column (spread_le (by simp [A]) (moved hq) known)
    case row => exact blockLayout_row (spread_le (by simp [B]) (moved hq) known)
  have le := comap_le_size F (μ := μ) finer
  rw [F.comap_add_const] at le
  exact le.trans (bound _)
end Gaussian
end
end

-- New.Model.Gaussian.ProductFormula.LocalFunctional
section
open Finset Filter NumberField IsDedekindDomain Topology Tensor Real Bornology Classical
  TopologicalSpace Pointwise ValuedPoint
open Fintype (card)
noncomputable section
namespace Tensor.GeodesicFunctional
variable {K O' : Type} [Field K] [NumberField K] [CommRing O'] [Algebra (𝓞 K) O']
  {F : GeodesicFunctional (𝓞 K)}
variable (F) in
theorem exists_rel_map_boundBaseChange (v : ValuedPoint O') :
    ∀ b : TensorClass v.Ω Plane, ∃ x, (Tensor.IsAsympRestriction 0 {(b, x)} (F.logBounds.map v.boundBaseChange)) :=
  exists_rel_of_wire_le 0 fun p =>
    ⟨_, ⟨(.wire _ 0 p, F.dist 0 p * log 2), by simp, rfl⟩, by simp [TensorClass.wire]⟩
theorem exists_localFunctional_eq {v : ValuedPoint O'}
    (trivial : ∀ z ≠ 0, v.val (algebraMap (𝓞 K) O' z) = 1) (hF : F.ObeysLiouville) :
    ∃ G : F.LocalFunctional v, ∀ a, G.functional (.map (algebraMap (𝓞 K) v.Ω) a) = F a := by
  let 𝒱 : WeightedValuedPoints K := {
    valuedPoint (_ : Unit) := v
    weight := 1
    sum_weight := by simp
    massCoeff := 0
    product_formula ne small _ := by simpa [trivial _ ne] using small () }
  have least (a y) (implied : (a, y) ∈ v.localLogBounds F.logBounds) : F a ≤ exp y := by
    have adelic : (a, y) ∈ F.adelicLogBounds 𝒱 :=
      ⟨log a.mass, le_exp_log _, fun _ => y, fun _ => implied, by simp [𝒱]⟩
    exact (hF 𝒱 adelic :)
  obtain ⟨G, -, eq⟩ : ∃ G : Functional v.Ω Plane,
      F.logBounds.map v.boundBaseChange ≤ G.logBounds ∧
        ∀ a, G (.map (algebraMap (𝓞 K) v.Ω) a) = F a :=
    F.exists_comp_eq (F.exists_rel_map_boundBaseChange v) _ (fun q hq => ⟨q, hq, rfl⟩) least
  exact ⟨{ G with
    comap_ghz y := by simpa using eq (.push y (.ghz Bool))
    le a := (eq a).le }, eq⟩
end Tensor.GeodesicFunctional
section
namespace Gaussian.Layout
end Gaussian.Layout
open Gaussian.Layout
variable {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)}
  {𝒱 : WeightedValuedPoints K} {k : NonemptyCompacts Plane}
theorem Gaussian.Layout.size_spread_mul_le (S T : WeightedSamples (𝓞 K) Plane) (Q Q') :
    (S.partitions.spread Q fun _ => k).size F S.weight *
      (T.partitions.spread Q' fun _ => k).size F T.weight ≤
        ((S.kron T).partitions.spread (Q ∪ Q') fun _ => k).size F (S.kron T).weight :=
  (size_prod ..).ge.trans (size_le_of_partitionAt F (by simp +contextual [forall_and]))
variable (F k) in
def Gaussian.Layout.pins : AddSubmonoid (TensorClass (𝓞 K) Plane × ℝ) := F.logBounds ⊓ {
  carrier := {(S, z) | ∃ (T : WeightedSamples (𝓞 K) Plane) (h : ℝ) (Q : Finset Plane),
    classOf T.partitions T.weight = S ∧
    mass T.weight ≤ exp h ∧
    exp (z + F.ghzRateOn k * h) ≤ (T.partitions.spread Q fun _ => k).size F T.weight}
  zero_mem' := ⟨⟨⊤, (1 : Unit → 𝓞 K)⟩, 0, ∅, rfl, by simp [mass, house], by simp [size]⟩, add_mem' := by
    rintro ⟨_, z⟩ ⟨_, z'⟩ ⟨S, h, Q, rfl, mass_le, large⟩ ⟨T, h', Q', rfl, mass_le', large'⟩
    refine ⟨S.kron T, h + h', Q ∪ Q', rfl, mass_kron_le_exp mass_le mass_le', ?_⟩
    grw [mul_add, add_add_add_comm, exp_add, large, large', size_spread_mul_le]
    exact size_nonneg .. }
variable [F.IsHomogeneous]
theorem Gaussian.Layout.push_ghz_mem_pins {V : Type} [Fintype V] [Nonempty V] (y : V → Plane) :
    (.push y (.ghz Bool), F.ghzRate y * log (card Bool)) ∈ pins F k := by
  let U : WeightedSamples (𝓞 K) Plane := ⟨.push ⊥ y, (1 : Bool → 𝓞 K)⟩
  let S : NonemptyCompacts Plane := ⟨⟨_, (Set.finite_range y).isCompact⟩, Set.range_nonempty y⟩
  let L := U.partitions.spread (univ.image y) fun _ => k
  have value : F (.push y (.ghz Bool)) = exp (F.ghzRate y * log (card Bool)) := F.comap_ghz ..
  have discrete : ∀ p ∈ S + k, L.partitionAt p ≤ ⊥ := by
    rintro p ⟨_, ⟨v, rfl⟩, mem⟩
    calc L.partitionAt p ≤ U.partitions (y v) := Partitions.spread_le (by simp) ⟨_, rfl, mem⟩
      _ ≤ ⊥ := fun _ _ same => Partitions.push_apply.1 same v rfl
  refine ⟨value.le, U, log (card Bool), univ.image y, rfl, mass_one_le _, ?_⟩
  calc exp (F.ghzRate y * log (card Bool) + F.ghzRateOn k * log (card Bool))
    _ ≤ exp (F.ghzRateOn (S + k) * log (card Bool)) := by
        grw [F.ghzRateOn_add, add_mul, F.ghzRate_le_ghzRateOn (S := S) (⟨·, rfl⟩)]
    _ ≤ L.size F 1 := exp_le_size F discrete
variable (k) in
theorem Gaussian.Layout.exists_add_mem_localLogBounds {O' : Type} [CommRing O'] [Algebra (𝓞 K) O']
    {v : ValuedPoint O'} {p : TensorClass (𝓞 K) Plane × ℝ}
    (small : ∀ G : F.LocalFunctional v, G.functional (p.1.map (algebraMap (𝓞 K) v.Ω)) < exp p.2) :
    ∃ e ∈ pins F k, p + e ∈ v.localLogBounds F.logBounds := by
  let ι : TensorClass (𝓞 K) Plane × ℝ →+ _ := v.boundBaseChange
  have lt (G : Functional v.Ω Plane) (obeys : F.logBounds.map ι ≤ G.logBounds)
      (eq : ∀ e ∈ (pins F k).map ι, G e.1 = exp e.2) : G (ι p).1 < exp p.2 :=
    small { G with
      comap_ghz y := by simpa [ι, F.comap_ghz] using eq _ ⟨_, push_ghz_mem_pins y, rfl⟩
      le T := le_of_forall_lt_exp (F.nonneg T) fun y lt => (obeys ⟨(T, y), lt.le, rfl⟩ :) }
  obtain ⟨_, ⟨e, pin, rfl⟩, restriction⟩ : ∃ e' ∈ (pins F k).map ι, (Tensor.IsAsympRestriction 0 {(ι p + e')} (F.logBounds.map ι)) :=
    exists_add_rel_of_forall_lt (F.exists_rel_map_boundBaseChange v)
      (AddSubmonoid.monotone_map inf_le_left) lt
  rw [← map_add] at restriction
  exact ⟨e, pin, restriction⟩
theorem Gaussian.Layout.size_spread_le (keeps : ∀ Q, SpreadSizeLE F 𝒱 Q fun _ => k)
    (rate : F.ghzRateOn k = 𝒱.massCoeff) {Ω : Type} [Fintype Ω] (L : Layout Ω) {μ : Ω → 𝓞 K} {h}
    {y : 𝒱.ι → ℝ} (mass_le : mass μ ≤ exp h)
    (small : ∀ i (G : F.LocalFunctional (𝒱.valuedPoint i)),
      L.size G.functional (algebraMap (𝓞 K) _ ∘ μ) < exp (y i)) (Q) :
    (L.partitionAt.spread Q fun _ => k).size F μ ≤
      exp (∑ i, 𝒱.weight i * y i + 𝒱.massCoeff * h) := by
  let T : WeightedSamples (𝓞 K) Plane := ⟨L.partitionAt.restrict Q, μ⟩
  refine (size_le_of_partitionAt F (L := T.partitions.spread Q fun _ => k)
    (by simp +contextual [T])).trans ?_
  let a := classOf T.partitions μ
  obtain ⟨⟨b, z⟩, pin, common⟩ : ∃ s ∈ pins F k,
      ∀ i, (a, y i) + s ∈ (𝒱.valuedPoint i).localLogBounds F.logBounds := by
    choose e pin cost using fun i => exists_add_mem_localLogBounds k (p := (a, y i))
      fun G => (apply_tensorOn_le_size ..).trans_lt (small i G)
    refine ⟨∑ j, e j, sum_mem fun j _ => pin j, fun i => ?_⟩
    have others : ∑ j ∈ univ.erase i, e j ∈ F.logBounds := sum_mem fun j _ => (pin j).1
    rw [← add_sum_erase _ e (mem_univ i), ← add_assoc]
    exact add_mem_localLogBounds (cost i) (subset_localLogBounds others) (by simp)
  obtain ⟨S, h', Q', rfl, mass_le' : mass S.weight ≤ exp h', gain : exp (z + F.ghzRateOn k * h') ≤
      (S.partitions.spread Q' fun _ => k).size F S.weight⟩ := pin.2
  refine le_of_mul_le_mul_right ?_ (exp_pos (z + F.ghzRateOn k * h'))
  calc _ ≤ ((T.kron S).partitions.spread (Q ∪ Q') fun _ => k).size F (T.kron S).weight := by
        grw [gain, size_spread_mul_le]
        exact size_nonneg ..
    _ ≤ exp (∑ i, 𝒱.weight i * (y i + z) + 𝒱.massCoeff * (h + h')) :=
        keeps _ _ _ ⟨h + h', mass_kron_le_exp mass_le mass_le', (y · + z), common, rfl⟩
    _ = exp (∑ i, 𝒱.weight i * y i + 𝒱.massCoeff * h) * exp (z + F.ghzRateOn k * h') := by
        simp [mul_add, sum_add_distrib, ← sum_mul, ← exp_add, rate]
        ring
variable (𝒱) in
theorem Gaussian.Layout.exists_nonempty_localFunctional (hF : F.ObeysLiouville) :
    ∃ i, Nonempty (F.LocalFunctional (𝒱.valuedPoint i)) := by
  by_contra! none
  obtain ⟨k, rate, keeps⟩ := exists_spreadSizeLE 𝒱 hF
  have small : (1 : ℝ) ≤ exp (-1) := by
    simpa [size] using size_spread_le keeps rate (discreteOn 0 Unit) (μ := 1) (h := 0) (y := -1)
      (mass_le := by simp [mass, house]) (small := fun i => (none i).elim) ∅
  norm_num at small
variable {K : Type} [Field K] [NumberField K] {h t : ℝ}
theorem Tensor.exists_valuedPoint_val_eq_exp_ord (E : Type) [Field E] [Algebra K E]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (ht : 0 < t) :
    ∃ w : ValuedPoint (𝓞 E),
      ∀ a : 𝓞 K, a ≠ 0 → w.val (algebraMap _ _ a) = exp (-(t * 𝔭.ord (a : K))) := by
  have base : 1 < NNReal.mk _ (exp_nonneg t) := one_lt_exp_iff.2 ht
  let v := (𝔭.valuation K).map ⟨_, (WithZeroMulInt.toNNReal_strictMono base).monotone⟩
  obtain ⟨u, hu⟩ := FunctionField.exists_valuation_comap_eq (K := E) v
  have integral (a : 𝓞 E) : u a ≤ 1 :=
    (Valuation.integer.integers u).mem_of_integral a.isIntegral_coe.tower_top
  refine ⟨⟨u.comap (algebraMap (𝓞 E) E), integral⟩, fun a ha => ?_⟩
  calc (u (algebraMap K E a) : ℝ) = 𝔭.adicAbv base (a : K) := congr($hu a)
    _ = _ := by simp [𝔭.adicAbv_eq_exp, ha, mul_comm]
variable {O' : Type} [CommRing O'] [Algebra (𝓞 K) O'] {v : HeightOneSpectrum (𝓞 K) → ValuedPoint O'}
  {P : Finset (HeightOneSpectrum (𝓞 K))}
theorem Gaussian.Layout.sum_normalizedLogNorm_mul_ord_le {z : 𝓞 K} (ne : z ≠ 0) (le : ‖z‖ ≤ exp h) :
    ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm * 𝔭.ord (z : K) ≤ h := by
  have one_le : 1 ≤ ‖z‖ := one_le_house_of_isIntegral z.isIntegral_coe (by simpa)
  calc _ ≤ normalizedLogAbsNorm (z : K) := sum_normalizedLogNorm_mul_divisor_le P z
    _ ≤ h := (normalizedLogAbsNorm_le_log_of_house_le (one_le.trans le) le).trans_eq (log_exp h)
def Tensor.WeightedValuedPoints.ofPrimes (ht : 0 < t)
    (hv : ∀ 𝔭 (a : 𝓞 K), a ≠ 0 → (v 𝔭).val (algebraMap _ _ a) = exp (-(t * 𝔭.ord (a : K))))
    {w : ℝ} (total : ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm = w) (pos : 0 < w) :
    WeightedValuedPoints K where
  valuedPoint (𝔭 : P) := v 𝔭
  weight 𝔭 := w⁻¹ * 𝔭.1.normalizedLogNorm
  sum_weight := by simp [← mul_sum, sum_attach, total, pos.ne']
  massCoeff := w⁻¹ * t
  product_formula {z y h} ne small le := by
    have deep (𝔭 : P) : -(t * 𝔭.1.ord (z : K)) ≤ y 𝔭 := exp_le_exp.1 (hv _ z ne ▸ small 𝔭)
    grw [← sum_normalizedLogNorm_mul_ord_le (P := P) ne le, ← deep, mul_sum, ← sum_coe_sort P]
    · simp [mul_mul_mul_comm]
    · exact (mul_pos (inv_pos.2 pos) (HeightOneSpectrum.normalizedLogNorm_pos _)).le
end
end
end

-- New.Model.Gaussian.ProductFormula.Rank
section
open Finset Tensor Real Filter Topology Discrete NumberField IsDedekindDomain
open Fintype (card)
open scoped NNReal Classical House
namespace Gaussian
open Layout
section Array
variable {K O O' κ ι : Type} [Field K] [NumberField K] [CommRing O] [CommRing O'] [Algebra (𝓞 K) O]
  [Algebra (𝓞 K) O'] [Fintype κ] [Fintype ι] {n : ℕ} {m : Matrix κ ι (𝓞 K)} {m' : Matrix κ ι O}
  {F : GeodesicFunctional (𝓞 K)} {σ : ValuedPoint O} {G : F.LocalFunctional σ} {S : Stage}
  {b : κ → Label} {a : ι → Label} {z B : ℝ}
theorem blockSize_mapAlgebraMap (x : Fin n → κ × ι × Patterns S) :
    blockSize b a (m.mapAlgebraMap O) G x = blockWeight F b a x *
      (blockLayout b a x).size G.functional (algebraMap (𝓞 K) σ.Ω ∘ blockCoeff x m) := by
  simp [blockSize, Function.comp_def, blockCoeff, ← IsScalarTower.algebraMap_apply]
variable (G) in
theorem size_algebraMap_le {Ω : Type} [Fintype Ω] (E : Layout Ω) (μ : Ω → 𝓞 K) :
    E.size G.functional (algebraMap (𝓞 K) σ.Ω ∘ μ) ≤ E.size F μ :=
  ciSup_le fun P => (G.le (E.tensorOn μ P)).trans (apply_tensorOn_le_size F P)
theorem stageSize_le_of_localFunctional
    (extension : ∀ a, G.functional (.map (algebraMap (𝓞 K) σ.Ω) a) = F a)
    {u : ValuedPoint O'} (G' : F.LocalFunctional u) :
    stageSize S b a (m.mapAlgebraMap O') G' ≤ stageSize S b a (m.mapAlgebraMap O) G := by
  refine stageSize_le_of_blockSize_le _ _ (stageSize_nonneg ..) fun n x => ?_
  have same : (blockLayout b a x).size G.functional (algebraMap (𝓞 K) σ.Ω ∘ blockCoeff x m) =
      (blockLayout b a x).size F (blockCoeff x m) :=
    iSup_congr fun P => extension (tensorOn _ _ P)
  grw [← blockSize_le_pow _ G x, blockSize_mapAlgebraMap, blockSize_mapAlgebraMap, same,
    size_algebraMap_le G']
theorem blockSize_le_pow_mul_exp (hz : 0 < z) (le : stageSize S b a m' G ≤ z + B)
    (x : Fin n → κ × ι × Patterns S) : blockSize b a m' G x ≤ z ^ n * exp (n / z * B) := by
  have tangent : z + B ≤ z * exp (B / z) := by
    grw [← add_one_le_exp, mul_add_one, mul_div_cancel₀ _ hz.ne', add_comm]
  calc _ ≤ stageSize S b a m' G ^ n := blockSize_le_pow ..
    _ ≤ (z * exp (B / z)) ^ n := pow_le_pow_left₀ (stageSize_nonneg ..) (le.trans tangent) n
    _ = _ := by rw [mul_pow, ← exp_nat_mul, div_mul_comm, mul_comm _ (n : ℝ)]
theorem sum_le_of_pow_lt_blockSize (hz : 0 < z) {x : Fin n → κ × ι × Patterns S}
    (large : z ^ n < blockSize 0 a m' G x) {d : κ → ℝ} {e : ι → ℝ}
    (le : stageSize S (0, d ·) (e +ᵥ a) m' G ≤ z + B) :
    ∑ l, (d (x l).1 + e (x l).2.1) ≤ n / z * B := by
  set D := ∑ l, (d (x l).1 + e (x l).2.1)
  have raised : blockWeight F (0, d ·) (e +ᵥ a) x = exp D * blockWeight F 0 a x := by
    rw [← exp_add, ← sum_add_distrib]
    exact congrArg exp (sum_congr rfl fun _ _ => by simp [logWeight, Label.vadd_def]; ring)
  refine exp_le_exp.1 (le_of_mul_le_mul_right ?_ (pow_pos hz n))
  calc exp D * z ^ n ≤ exp D * blockSize 0 a m' G x := by grw [large]
    _ ≤ _ := by simpa only [blockSize, raised, mul_assoc, mul_comm (z ^ n)] using!
        blockSize_le_pow_mul_exp hz le x
variable {h : κ → ℝ} {c : ι → ℝ}
theorem exists_sum_exp_lt (rows : ∀ j, mass (m j) ≤ exp (h j)) :
    ∃ c : ι → ℝ, (∀ i, ∑ j, ‖m j i‖ / exp (h j) ≤ exp (c i)) ∧ ∑ i, exp (c i) < card κ + 1 := by
  let s (i) := ∑ j, ‖m j i‖ / exp (h j)
  have total : ∑ i, s i ≤ card κ := by
    simpa [s, mass, sum_comm (γ := ι), ← sum_div] using
      sum_le_sum (s := univ) fun j _ => (div_le_one (exp_pos _)).2 (rows j)
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt one_pos (card ι : ℝ)
  have pos (i) : 0 < s i + ε := by positivity
  refine ⟨(log <| s · + ε), fun i => by grw [exp_log (pos i), ← hε, add_zero], ?_⟩
  simpa [exp_log, pos, sum_add_distrib] using add_lt_add_of_le_of_lt total small
theorem sum_prod_le_of_comp_mem_rearrangements {Ω α : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
    {p : (Fin n → Ω) → Prop} [Fintype (Subtype p)] (f : Ω → α) {w : Fin n → α}
    (mem : ∀ y : Subtype p, f ∘ y.1 ∈ rearrangements w) {u : Ω → ℝ} (nonneg : ∀ s, 0 ≤ u s)
    {g : α → ℝ} (fibres : ∀ v, ∑ s with f s = v, u s ≤ exp (g v)) {C : ℝ}
    (total : ∑ l, g (w l) ≤ C) :
    ∑ y : Subtype p, ∏ l, u (y.1 l) ≤ exp (C + log (card (rearrangements w))) := by
  let k (y : Subtype p) : rearrangements w := ⟨f ∘ y.1, mem y⟩
  have same_image (w') : ∑ y with k y = w', ∏ l, u (y.1 l) ≤ exp C :=
    calc _ ≤ ∏ l, ∑ s with f s = w'.1 l, u s := by
          rw [prod_univ_sum]
          exact sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn
            (by simp +contextual [image_subset_iff, k, Subtype.ext_iff, funext_iff])
            (fun _ _ => le_rfl) fun y _ _ => prod_nonneg fun l _ => nonneg (y l)
      _ ≤ exp (∑ l, g (w'.1 l)) := by
          rw [exp_sum]
          exact prod_le_prod₀ (fun _ _ => sum_nonneg fun s _ => nonneg s) fun _ _ => fibres _
      _ ≤ exp C := exp_le_exp.2 ((rearrangements.sum_comp w' g).trans_le total)
  grw [← sum_fiberwise _ k, same_image, sum_const, nsmul_eq_mul', exp_add, ← le_exp_log, card_univ]
theorem mass_blockCoeff_le {A : Type} [Fintype A] {x : Fin n → κ × ι × A} {H C : ℝ} (hC : 0 ≤ C)
    (rows : ∀ j, mass (m j) ≤ exp (h j)) (columns : ∀ i, ∑ j, ‖m j i‖ / exp (h j) ≤ exp (c i))
    (rows_le : ∑ l, h (x l).1 ≤ H) (columns_le : ∑ l, c (x l).2.1 ≤ C) :
    mass (blockCoeff x m) ≤ exp (H + C + logCardMinRowsColumns x) := by
  let u (s : κ × ι × A) := ‖m s.1 s.2.1‖ / exp (h s.1)
  have factor (y : Block x) : ‖blockCoeff x m y‖ ≤ exp H * ∏ l, u (y.1 l) := by
    have same : ∑ l, h (y.1 l).1 = ∑ l, h (x l).1 := rearrangements.sum_comp (Block.row y) (h ·.1)
    grw [← rows_le, prod_div_distrib, ← exp_sum, same, mul_div_cancel₀ _ (exp_ne_zero _)]
    exact Finset.norm_prod_le ..
  have nonneg (s) : 0 ≤ u s := by positivity
  have row_le (v : κ × A) : ∑ s with row s = v, u s ≤ exp 0 := by
    simpa [u, sum_filter, Fintype.sum_prod_type, Prod.ext_iff, ite_and, ← sum_div,
      div_le_one (exp_pos _), mass] using rows v.1
  have byRows : ∑ y : Block x, ∏ l, u (y.1 l) ≤ exp (C + log (card (rearrangements (row ∘ x)))) :=
    sum_prod_le_of_comp_mem_rearrangements row (fun y => (Block.row y).2) nonneg row_le (by simpa)
  have column_le (v : ι × A) : ∑ s with s.2 = v, u s ≤ exp (c v.1) := by
    simpa [u, sum_filter, Fintype.sum_prod_type (α₁ := κ)] using columns v.1
  have byColumns :
      ∑ y : Block x, ∏ l, u (y.1 l) ≤ exp (C + log (card (rearrangements (Prod.snd ∘ x)))) :=
    sum_prod_le_of_comp_mem_rearrangements Prod.snd (fun y => (Block.column y).2) nonneg column_le
      columns_le
  have both : ∑ y : Block x, ∏ l, u (y.1 l) ≤ exp (C + logCardMinRowsColumns x) := by
    rw [← min_add_add_left, exp_monotone.map_min]
    exact le_min byRows byColumns
  grw [mass, factor, ← mul_sum, both, ← exp_add, add_assoc]
variable [F.IsCurved] [F.IsHomogeneous]
variable (a) in
theorem eventually_sum_le_of_rank_lt [Nonempty κ] (hm : m'.mulVec.Surjective) {d : κ → ℝ}
    {e : ι → ℝ} (lt : (profileRank fun _ => G).rank (0, d ·) (0, e ·) m' < card κ + B) :
    ∀ᶠ t : ℝ≥0 in 𝓝 0, ∀ᶠ z in 𝓝[<] (profileRank fun _ => G).rank 0 (t • a) m', 0 < z ∧
      ∀ᶠ S in lateStages, ∀ (n : ℕ) (x : Fin n → κ × ι × Patterns S),
        z ^ n < blockSize 0 (t • a) m' G x → ∑ l, (d (x l).1 + e (x l).2.1) ≤ n / z * B := by
  set N := profileRank fun _ => G
  let r (t : ℝ≥0) := N.rank 0 (t • a) m'
  have limit : Tendsto r (𝓝 0) (𝓝 (card κ)) := by
    simpa [← N.rank_zero_zero hm] using! N.tendsto_rank_smul_add m' a 0 0
  filter_upwards [limit.eventually_const_lt (Nat.cast_pos.2 Fintype.card_pos),
    (N.tendsto_rank_smul_add m' a _ e).eventually_lt (limit.add_const B) lt]
    with t (pos : 0 < r t) (lt : N.rank (0, d ·) (e +ᵥ t • a) m' < r t + B)
  filter_upwards [Ioo_mem_nhdsLT pos,
    nhdsWithin_le_nhds ((tendsto_id.add_const B).eventually_const_lt lt)]
    with z ⟨hz, _⟩ (lt : N.rank (0, d ·) (e +ᵥ t • a) m' < z + B)
  exact ⟨hz, (tendsto_stageSize.eventually_le_const lt).mono fun S le n x large =>
    sum_le_of_pow_lt_blockSize hz large le⟩
variable (G a) in
theorem eventually_exists_pow_lt_blockSize [Nonempty κ] (hm : m.mulVec.Surjective)
    (rows : ∀ j, mass (m j) ≤ exp (h j)) : ∀ᶠ t : ℝ≥0 in 𝓝 0,
      ∀ᶠ z in 𝓝[<] (profileRank fun _ => G).rank 0 (t • a) (m.mapAlgebraMap O), 0 < z ∧
      ∀ᶠ S in lateStages, ∃ (n : ℕ) (x : Fin n → κ × ι × Patterns S),
        z ^ n < blockSize 0 (t • a) (m.mapAlgebraMap O) G x ∧
        mass (blockCoeff x m) ≤ exp (n / z * (∑ j, h j + 2) + logCardMinRowsColumns x) := by
  set m' := m.mapAlgebraMap O
  let N := profileRank fun _ => G
  let B := ∑ j, h j + 1
  obtain ⟨δ, hδ, tangent⟩ : ∃ δ > 0, ∑ j, exp (δ * h j) < card κ + δ * B := by
    have slope : Tendsto (fun δ => (∑ j, exp (δ * h j) - card κ) / δ) (𝓝[>] 0) (𝓝 (∑ j, h j)) := by
      simpa using tendsto_slope_sum_laplace (0, h ·)
    obtain ⟨δ, lt, pos : 0 < δ⟩ :=
      ((slope.eventually_lt_const (lt_add_one _)).and self_mem_nhdsWithin).exists
    exact ⟨δ, pos, by rwa [div_lt_iff₀' pos, sub_lt_iff_lt_add'] at lt⟩
  obtain ⟨c, columns, total : ∑ i, exp (c i) < card κ + 1⟩ := exists_sum_exp_lt rows
  have rows_lt := calc N.rank (0, δ * h ·) 0 m'
    _ ≤ ∑ j, exp (δ * h j) := by
        simpa [Function.comp_def] using! N.rank_const_le 1 (0, δ * h ·) 0 m'
    _ < card κ + δ * B := tangent
  have columns_lt := calc N.rank 0 (0, c ·) m'
    _ ≤ ∑ i, exp (c i) := by simpa [frames.eq_unfold] using! N.rank_zero_le m' 1 (0, c ·)
    _ < card κ + 1 := total
  have onto : m'.mulVec.Surjective := m.mulVec_surjective_map _ hm
  filter_upwards [eventually_sum_le_of_rank_lt a onto (e := 0) rows_lt,
    eventually_sum_le_of_rank_lt a onto (d := 0) columns_lt] with t rows_sum columns_sum
  filter_upwards [self_mem_nhdsWithin, rows_sum, columns_sum]
    with z below ⟨hz, rows_sum⟩ ⟨_, columns_sum⟩
  refine ⟨hz, ?_⟩
  filter_upwards [tendsto_stageSize.eventually_const_lt below, rows_sum, columns_sum]
    with S (lt : z < stageSize S 0 (t • a) m' G) rows_sum columns_sum
  obtain ⟨n, x, large⟩ : ∃ (n : ℕ) (x : Fin n → _), z ^ n < blockSize 0 (t • a) m' G x := by
    by_contra! small
    exact lt.not_ge (stageSize_le_of_blockSize_le m' G hz.le small)
  have rows_le : ∑ l, h (x l).1 ≤ n / z * B := by
    refine le_of_mul_le_mul_left ?_ hδ
    simpa [← mul_sum, mul_left_comm δ] using rows_sum n x large
  have columns_le : ∑ l, c (x l).2.1 ≤ n / z := by simpa using columns_sum n x large
  refine ⟨n, x, large, ?_⟩
  rw [show n / z * (∑ j, h j + 2) = n / z * B + n / z by ring]
  exact mass_blockCoeff_le (by positivity) rows columns rows_le columns_le
theorem lt_sum_of_stageSize_le (hF : F.ObeysLiouville) {𝒱 : WeightedValuedPoints K}
    (price : 0 < 𝒱.massCoeff) (hz : 0 < z)
    (blocks : ∀ᶠ S in lateStages, ∃ (n : ℕ) (x : Fin n → κ × ι × Patterns S),
      z ^ n < blockSize 0 a (m.mapAlgebraMap O) G x ∧
      mass (blockCoeff x m) ≤ exp (n / z * B + logCardMinRowsColumns x)) {Z : 𝒱.ι → ℝ}
    (le : ∀ i, ∀ᶠ S in lateStages, ∀ G' : F.LocalFunctional (𝒱.valuedPoint i),
      stageSize S 0 a (m.mapAlgebraMap _) G' ≤ Z i) :
    z < ∑ i, 𝒱.weight i * Z i + 𝒱.massCoeff * (B + 1) := by
  obtain ⟨k, rate, keeps⟩ := exists_spreadSizeLE 𝒱 hF
  set l := 𝒱.massCoeff
  have spreads := eventually_size_mul_exp_le (F := F) k (div_pos price hz) 0 a m
  obtain ⟨S, ⟨n, x, large, mass_le⟩, le, spreads⟩ :=
    (blocks.and ((eventually_all.2 le).and spreads)).exists
  let μ := blockCoeff x m
  let M := logCardMinRowsColumns x
  let E := blockLayout 0 a x
  let weight := blockWeight F 0 a x
  have unweighted : z ^ n / weight < E.size F μ := by
    grw [div_lt_iff₀' (exp_pos _), large, blockSize_mapAlgebraMap, size_algebraMap_le]
  obtain ⟨s, below, above⟩ := exists_between unweighted
  obtain ⟨ζ, rfl⟩ : ∃ ζ, exp ζ = s := ⟨log s, exp_log (below.trans_le' (by positivity))⟩
  let y (i) := ζ + n / z * (Z i - z)
  have small (i) (G' : F.LocalFunctional (𝒱.valuedPoint i)) :
      E.size G'.functional (algebraMap (𝓞 K) (𝒱.valuedPoint i).Ω ∘ μ) < exp (y i) := by
    refine lt_of_mul_lt_mul_left (a := weight) ?_ (exp_nonneg _)
    calc _ = blockSize 0 a (m.mapAlgebraMap _) G' x := (blockSize_mapAlgebraMap x).symm
      _ ≤ z ^ n * exp (n / z * (Z i - z)) := blockSize_le_pow_mul_exp hz (by simp [le]) x
      _ < weight * exp ζ * exp (n / z * (Z i - z)) := by grw [(div_lt_iff₀' (exp_pos _)).1 below]
      _ = _ := by rw [mul_assoc, ← exp_add]
  have mean : ∑ i, 𝒱.weight i * y i = ζ + n / z * (∑ i, 𝒱.weight i * Z i - z) := by
    simp [y, mul_add, mul_sub, sum_add_distrib, ← sum_mul, mul_left_comm _ (n / z), ← mul_sum]
  have liouville := calc exp (ζ + (l * M - n * (l / z)))
    _ < E.size F μ * exp (F.ghzRateOn k * M - n * (l / z)) := by grw [exp_add, above, rate]
    _ ≤ exp (∑ i, 𝒱.weight i * y i + l * (n / z * B + M)) :=
        spreads n x _ (size_spread_le keeps rate E mass_le small)
  refine lt_of_mul_lt_mul_left ?_ (show 0 ≤ n / z by positivity)
  linear_combination exp_lt_exp.1 liouville + mean
variable (b a m) in
theorem exists_eventually_stageSize_le
    (extension : ∀ a, G.functional (.map (algebraMap (𝓞 K) σ.Ω) a) = F a)
    (u : ValuedPoint O') [Nonempty (F.LocalFunctional u)] {ε : ℝ} (hε : 0 < ε) :
    ∃ G' : Stage → F.LocalFunctional u, ∀ᶠ S in lateStages,
      ∀ G'' : F.LocalFunctional u, stageSize S b a (m.mapAlgebraMap O') G'' ≤
        (profileRank G').rank b a (m.mapAlgebraMap O') + ε := by
  let size (S) (G' : F.LocalFunctional u) := stageSize S b a (m.mapAlgebraMap O') G'
  have bounded (S) : BddAbove (.range (size S)) :=
    ⟨_, Set.forall_mem_range.2 (stageSize_le_of_localFunctional extension)⟩
  choose G' (near : ∀ S, iSup (size S) - ε / 2 < size S (G' S)) using
    fun S => exists_lt_of_lt_ciSup (sub_lt_self (iSup (size S)) (half_pos hε))
  have close : ∀ᶠ S in lateStages,
      size S (G' S) ≤ (profileRank G').rank b a (m.mapAlgebraMap O') + ε / 2 :=
    tendsto_stageSize.eventually_le_const (lt_add_of_pos_right _ (half_pos hε))
  exact ⟨G', close.mono fun S _ G'' => by linarith [le_ciSup (bounded S) G'', near S]⟩
end Array
theorem RankFamily.frequently_weightedLoss_le {K ρ κ : Type} [Field K] [NumberField K] [Fintype ρ]
    [Fintype κ] [Nonempty ρ] {v : Matrix ρ κ (𝓞 K)} {P p} (hv : v.mulVec.Surjective)
    (hP : P.Nonempty) :
    ∃ᶠ i in smallScaleFilter K, weightedLoss P v p i ≤ ∑ j, log (mass (v j)) + 4 := by
  obtain ⟨F, _, _, hF : F.ObeysLiouville⟩ := exists_obeysLiouville K
  let w₀ : ValuedPoint K := ⟨1, Valuation.one_apply_le_one⟩
  have trivial (a : 𝓞 K) (ne : a ≠ 0) : w₀.val a = 1 := Valuation.one_apply_of_ne_zero (by simpa)
  obtain ⟨G₀, extension⟩ := F.exists_localFunctional_eq trivial hF
  let N := profileRank fun _ => G₀
  let H := ∑ j, log (mass (v j))
  suffices ∀ᶠ t in 𝓝[>] 0, ∃ L : RankFamily K,
      (L.rank, L.scale) = (N, t) ∧ weightedLoss P v p L ≤ H + 4 from
    frequently_comap.2 <| (frequently_curry_iff _).2 <| frequently_top.2 ⟨N, this.frequently⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds <|
    eventually_exists_pow_lt_blockSize G₀ p hv fun j => le_exp_log (mass (v j))]
    with t (ht : 0 < t) blocks
  choose w hw using fun 𝔭 =>
    exists_valuedPoint_val_eq_exp_ord (K := K) (t := t) (AlgebraicClosure K) 𝔭 ht
  obtain ⟨W, total⟩ : ∃ W, ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm = W := ⟨_, rfl⟩
  have pos : 0 < W := total ▸ sum_pos (fun 𝔭 _ => 𝔭.normalizedLogNorm_pos) hP
  let 𝒱 : WeightedValuedPoints K := .ofPrimes ht hw total pos
  have price : 0 < 𝒱.massCoeff := mul_pos (inv_pos.2 pos) ht
  have nonempty (𝔭) : Nonempty (F.LocalFunctional (w 𝔭)) := by
    simpa [WeightedValuedPoints.ofPrimes] using! exists_nonempty_localFunctional
      (.ofPrimes ht hw (sum_singleton _ 𝔭) 𝔭.normalizedLogNorm_pos) hF
  choose G largest using fun 𝔭 => exists_eventually_stageSize_le v 0 (t • p) extension (w 𝔭) price
  let M (𝔭) := profileRank (G 𝔭)
  let L : RankFamily K :=
    { scale := t
      rank := N
      rankAt := M
      hasOrderGE 𝔭 e a mem := hasOrderGE_profileRank _ t fun ne => by
        replace ne := ne_zero_of_map ne
        have order : e ≤ 𝔭.ord (a : K) := (𝔭.le_ord_iff_mem_pow ne).2 mem
        grw [hw 𝔭 a ne, ← order, Int.cast_natCast]
      rank_le 𝔭 b a m := le_of_tendsto_of_tendsto' tendsto_stageSize tendsto_stageSize fun S =>
        stageSize_le_of_localFunctional extension (G 𝔭 S) }
  let r := N.rank 0 (t • p) (v.mapAlgebraMap K)
  let Z (𝔭) := (M 𝔭).rank 0 (t • p) (v.mapAlgebraMap _)
  have product : r ≤ ∑ i, 𝒱.weight i * (Z i.1 + 𝒱.massCoeff) + 𝒱.massCoeff * (H + 2 + 1) :=
    le_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds) <| blocks.mono fun z ⟨hz, blocks⟩ =>
      (lt_sum_of_stageSize_le hF price hz blocks (largest ·.1)).le
  have terms : weightedLoss P v p L = ∑ 𝔭 : P, 𝔭.1.normalizedLogNorm * ((r - Z 𝔭) / t) := by
    simp [weightedLoss, GaussianRank.dilationSlope, ← sum_coe_sort P, ← sub_div, L, r, Z]
  have loss := calc 𝒱.massCoeff * weightedLoss P v p L
    _ = ∑ 𝔭 : P, W⁻¹ * t * (𝔭.1.normalizedLogNorm * ((r - Z 𝔭) / t)) := terms ▸ mul_sum ..
    _ = ∑ 𝔭 : P, W⁻¹ * 𝔭.1.normalizedLogNorm * (r - Z 𝔭) := sum_congr rfl fun _ _ => by field
    _ = ∑ i : 𝒱.ι, 𝒱.weight i * (r - Z i.1) := rfl
    _ = r + 𝒱.massCoeff - ∑ i, 𝒱.weight i * (Z i.1 + 𝒱.massCoeff) := by
        simp [mul_sub, mul_add, sum_add_distrib, ← sum_mul]
    _ ≤ 𝒱.massCoeff * (H + 4) := by linear_combination product
  exact ⟨L, rfl, le_of_mul_le_mul_left loss price⟩
end Gaussian
end

-- New.Model.Gaussian.ProductFormula.InvariantMean
section
open Finset Real Filter NumberField IsDedekindDomain Discrete Tensor
open scoped House
noncomputable section
namespace Gaussian
open GaussianRank
variable {K ρ κ : Type} [Field K] [Fintype ρ] [Fintype κ]
  {P : Finset (HeightOneSpectrum (𝓞 K))} {v : Matrix ρ κ (𝓞 K)} (p : κ → Label)
namespace RankFamily
theorem tendsto_rotate (a) : Tendsto (rotate a) (smallScaleFilter K) (smallScaleFilter K) :=
  tendsto_comap_iff.2 <|
    tendsto_of_forall_rank (f := fun N t => (N.rotate a, t)) fun N _ mem => mem (N.rotate a)
variable [NumberField K]
theorem weightedLoss_mono {Q} (subset : P ⊆ Q) : weightedLoss P v p ≤ weightedLoss Q v p :=
  sum_le_sum_of_subset_of_nonneg subset fun 𝔭 _ _ =>
    smul_nonneg 𝔭.normalizedLogNorm_pos.le (sub_nonneg.2 (dilationSlope_le 𝔭 v p))
theorem weightedLoss_nonneg : 0 ≤ weightedLoss P v p := weightedLoss_mono p (empty_subset P)
theorem boundedAtFilter_weightedLoss (hv : v.mulVec.Surjective) :
    (smallScaleFilter K).BoundedAtFilter (weightedLoss P v p) :=
  ((smallScaleFilter K).boundedFilterSubmodule ℝ).sum_mem fun _ _ => Submodule.smul_mem _ _ <|
    (boundedAtFilter_dilationSlope _ (v.mulVec_surjective_map _ hv) p).sub
      (boundedAtFilter_dilationSlope _ (v.mulVec_surjective_map _ hv) p)
variable (P v) in
def slack : RankFamily K → ℝ := (fun _ => ∑ j, log (mass (v j))) - weightedLoss P v p
theorem slack_comp_rotate (a) :
    slack P v p ∘ rotate a = slack P v (PartitionProfile.Symmetry.rotation a • p) := by
  ext i
  simp [slack, weightedLoss, rotate, dilationSlope_rotate]
open Classical in
theorem slack_fromBlocks_le {ρ' κ' : Type} [Fintype ρ'] [Fintype κ'] {v' : Matrix ρ' κ' (𝓞 K)}
    {Q} (p') : slack (P ∪ Q) (.fromBlocks v 0 0 v') (Sum.elim p p') ≤ slack P v p + slack Q v' p' :=
  calc _ = slack (P ∪ Q) v p + slack (P ∪ Q) v' p' := by
        ext i
        simp [slack, mass, house, weightedLoss, Matrix.fromBlocks_map,
          ValuedModule.LogVolume.fromBlocks_eq, mul_sub, mul_add, sum_add_distrib]
        ring
    _ ≤ _ := add_le_add (sub_le_sub_left (weightedLoss_mono p subset_union_left) _)
        (sub_le_sub_left (weightedLoss_mono p' subset_union_right) _)
theorem frequently_le_slack (hv : v.mulVec.Surjective) :
    ∃ᶠ i in smallScaleFilter K, -4 ≤ slack P v p i := by
  classical
  obtain ⟨𝔭⟩ : Nonempty (HeightOneSpectrum (𝓞 K)) := inferInstance
  let one : Matrix Unit Unit (𝓞 K) := 1
  have onto : (Matrix.fromBlocks v 0 0 one).mulVec.Surjective :=
    Matrix.mulVec_surjective_fromBlocks_zero₂₁ hv (⟨·, Matrix.one_mulVec _⟩)
  refine (frequently_weightedLoss_le (P := P ∪ {𝔭}) (p := Sum.elim p 0) onto (by simp)).mono
    fun i bound => ?_
  calc -4 ≤ slack (P ∪ {𝔭}) (.fromBlocks v 0 0 one) (Sum.elim p 0) i :=
        neg_le_sub_iff_le_add.2 bound
    _ ≤ slack P v p i + slack {𝔭} one 0 i := slack_fromBlocks_le p 0 i
    _ ≤ _ := by simpa [slack, one] using weightedLoss_nonneg 0 i
inductive DominatesSlack (c : RankFamily K → ℝ) : Prop
  | intro {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ (𝓞 K)) (hv : v.mulVec.Surjective)
    (p P) (le : slack P v p ≤ c)
variable (K) in
theorem exists_isGeneralizedLimit_weightedLoss_le :
    ∃ μ, (smallScaleFilter K).IsGeneralizedLimit μ ∧
    (∀ a f, (smallScaleFilter K).BoundedAtFilter f → μ (f ∘ rotate a) = μ f) ∧
    ∀ P ⦃ρ κ : Type⦄ [Fintype ρ] [Fintype κ] ⦃v : Matrix ρ κ (𝓞 K)⦄, v.mulVec.Surjective → ∀ p,
      μ (weightedLoss P v p) ≤ ∑ j, log (mass (v j)) := by
  let C : AddSubmonoid (RankFamily K → ℝ) :=
    { carrier := {c | DominatesSlack c}
      zero_mem' := ⟨(0 : Matrix Empty Empty _), Function.surjective_to_subsingleton _, 0, ∅,
        by simp [slack, weightedLoss, Pi.le_def]⟩, add_mem' := by
        rintro c c' ⟨v, hv, p, P, le⟩ ⟨v', hv', p', Q, le'⟩
        exact ⟨_, Matrix.mulVec_surjective_fromBlocks_zero₂₁ hv hv', _, _,
          (slack_fromBlocks_le p p').trans (add_le_add le le')⟩ }
  have kept (a) : ∀ c ∈ C, c ∘ rotate a ∈ C := by
    rintro c ⟨v, hv, p, P, le⟩
    exact ⟨v, hv, _, P, (slack_comp_rotate p a).ge.trans fun i => le _⟩
  have often : ∀ c ∈ C, ∃ᶠ i in smallScaleFilter K, -4 ≤ c i := by
    rintro c ⟨v, hv, p, P, le⟩
    exact (frequently_le_slack p hv).mono fun i => (·.trans (le i))
  obtain ⟨μ, hμ, nonneg, invariant⟩ :=
    Filter.exists_isGeneralizedLimit_nonneg_invariant rotate_comm tendsto_rotate C kept often
  refine ⟨μ, hμ, invariant, fun P _ _ _ _ v hv p => ?_⟩
  have mean : 0 ≤ μ (slack P v p) := nonneg _ ⟨v, hv, p, P, le_rfl⟩
    ((const_boundedAtFilter ..).sub (boundedAtFilter_weightedLoss p hv))
  rwa [slack, map_sub, hμ.map_const, sub_nonneg] at mean
end RankFamily
end Gaussian
end
end
