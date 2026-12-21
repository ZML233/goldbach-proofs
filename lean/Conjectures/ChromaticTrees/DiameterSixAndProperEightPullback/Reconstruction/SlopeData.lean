module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.TwoColourLevels
public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.SlopeProducts
import Mathlib.Tactic.LinearCombination

section

public section


namespace DiameterSix.Slope
open Classical Finset SimpleGraph Graph Assembly LevelsMarkings LevelsSteiner
open Geometry LeafySource
noncomputable section

variable {I D F : Type*} [Fintype I] [Fintype D] [Field F]

abbrev digits (p : D → Unit ⊕ I) (l : (Unit ⊕ I) ⊕ D → ℕ) (v : Unit ⊕ I) : Multiset ℕ :=
  ((univ : Finset D).filter (fun d => p d = v)).val.map (fun d => l (.inr d)-1)

abbrev wings (p : D → Unit ⊕ I) (l : (Unit ⊕ I) ⊕ D → ℕ) : Multiset Wing :=
  univ.val.map (fun i : I => (l (.inl (.inr i)), digits p l (.inr i)))

private theorem measure_as_products (p : D → Unit ⊕ I) (l : (Unit ⊕ I) ⊕ D → ℕ)
    (hl : ∀ d, 0 < l (.inr d)) (en : 0 < Fintype.card I + (digits p l (.inl ())).card)
    (x z t : F) :
    TwoColour.measurement p l x z t = x * twoProducts (l (.inl (.inl ())))
      (Fintype.card I + (digits p l (.inl ())).card - 1) (digits p l (.inl ()))
      (wings p l) x z t (z/x) := by
  have pterm (v : Unit ⊕ I) (α : F) :
      TwoColour.terminal p (fun d => l (.inr d)) v z t α = product (digits p l v) z t α := by
    unfold TwoColour.terminal product digits
    rw [Multiset.map_map]
    change (∏ d ∈ _, _) = ∏ d ∈ _, _
    apply prod_congr _ (fun d _ => ?_)
    · ext; simp
    · dsimp only [Function.comp_apply]
      rw [Nat.sub_add_cancel (hl d)]
  have pk (v : Unit ⊕ I) : (digits p l v).card =
      (@Finset.filter D (fun d => p d = v) (Classical.decPred _) univ).card := by
    rw [digits, Multiset.card_map]
    apply congrArg Finset.card
    ext; simp
  let c := digits p l (.inl ())
  have xp : x^(Fintype.card I + c.card - 1) * x = x^(Fintype.card I) * x^c.card := by
    rw [←pow_succ, Nat.sub_add_cancel en,pow_add]
  let B := fun α : F => ∏ i : I,
    (product (digits p l (.inr i)) z t 1 -
      (1-t*α) * (x^(digits p l (.inr i)).card * z^(l (.inl (.inr i)))) * product (digits p l (.inr i)) z t (z/x))
  have bprod (α : F) : ((wings p l).map (fun w => branch w x z t (z/x) α)).prod = B α := by
    rw [wings,Multiset.map_map]
    rfl
  unfold TwoColour.measurement twoProducts
  simp only [pterm,bprod,TwoColour.countAt,←pk]
  have blue : (∏ i : I, (product (digits p l (.inr i)) z t 1 -
      (1-t)*(x^(digits p l (.inr i)).card * z^(l (.inl (.inr i)))) * product (digits p l (.inr i)) z t (z/x))) = B 1 := by
    simp [B]
  rw [blue]
  change x * product c z t 1 * B 1 - (1-t)*(x^c.card*z^(l (.inl (.inl ())))) *
      product c z t (z/x) * x^Fintype.card I * B (z/x) =
    x * (product c z t 1 * B 1 - (1-t)*(x^(Fintype.card I+c.card-1)*z^(l (.inl (.inl ())))) *
      product c z t (z/x) * B (z/x))
  linear_combination (1-t) * z^(l (.inl (.inl ()))) * product c z t (z/x) * B (z/x) * xp

variable {A B C A' B' C' : Type*} [Fintype A] [Fintype B] [Fintype C]
  [Fintype A'] [Fintype B'] [Fintype C']

abbrev presentCount (s : Levels A B C) (hd : s.graph.diam = 6) :=
  CoreTypesGraph.leafCount (leafParent s hd)

abbrev actualWings (s : Levels A B C) (hd : s.graph.diam = 6) : Multiset Wing :=
  wings (clusterParent s hd) (presentCount s hd)

abbrev actualPool (s : Levels A B C) (hd : s.graph.diam = 6) : Multiset ℕ :=
  digits (clusterParent s hd) (presentCount s hd) (.inl ())

abbrev actualDirect (s : Levels A B C) (hd : s.graph.diam = 6) :=
  presentCount s hd (.inl (.inl ()))

abbrev actualExcess (s : Levels A B C) (hd : s.graph.diam = 6) :=
  Fintype.card (BareIndex s hd ⊕ LeafyIndex s hd) + (actualPool s hd).card - 1

private theorem measure_actual (s : Levels A B C) (hd : s.graph.diam = 6) (x z t : F) :
    TwoColour.levelMeasurement s hd x z t =
      x * twoProducts (actualDirect s hd) (actualExcess s hd) (actualPool s hd) (actualWings s hd)
        x z t (z/x) := by
  apply measure_as_products
  · intro d
    change 0 < ThreeSpin.leafCount (leafParent s hd) (.inr d)
    rw [cluster_count]
    exact cluster_count_pos s hd d
  · have e : BareIndex s hd ⊕ LeafyIndex s hd ≃ Geometry.Wing s := Equiv.sumCompl _
    have hp : 2 ≤ Fintype.card (Geometry.Wing s) := by
      simpa only [Geometry.Wing, siteCount,Fintype.card_fin,Fintype.card_coe] using two_deep_of_diameter_six s hd
    have h := Fintype.card_congr e
    omega


theorem actual_twoProducts_eq (s : Levels A B C) (v : Levels A' B' C')
    (hd : s.graph.diam = 6) (hv : v.graph.diam = 6) (hx : OrdinaryCSFEq s.graph v.graph)
    (x z t : F) (hnx : x ≠ 0) (ht : t ≠ 0) (ht1 : 1-t ≠ 0) :
    twoProducts (actualDirect s hd) (actualExcess s hd) (actualPool s hd) (actualWings s hd) x z t (z/x) =
    twoProducts (actualDirect v hv) (actualExcess v hv) (actualPool v hv) (actualWings v hv) x z t (z/x) := by
  apply mul_left_cancel₀ hnx
  rw [←measure_actual,←measure_actual]
  exact TwoColour.level_measurement_eq s v hd hx x z t hnx ht ht1

end
end DiameterSix.Slope
end
end
