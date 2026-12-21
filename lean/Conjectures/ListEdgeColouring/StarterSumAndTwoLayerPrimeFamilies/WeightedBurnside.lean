import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open Finset
open scoped BigOperators Classical

namespace StarterBurnside

noncomputable def fixedWeight {G X R : Type*} [VAdd G X] [Fintype X] [AddCommMonoid R]
    (w : X → R) (g : G) : R :=
  ∑ x : X, if g +ᵥ x = x then w x else 0

theorem fixedWeight_conjugate {G X R : Type*} [VAdd G X] [Fintype X] [AddCommMonoid R]
    (w : X → R) (g h : G) (f : X ≃ X)
    (hf : ∀ x, f (g +ᵥ x) = h +ᵥ f x) (hw : ∀ x, w (f x) = w x) :
    fixedWeight w g = fixedWeight w h := by
  unfold fixedWeight
  refine Fintype.sum_equiv f _ _ (fun x => ?_)
  rw [← hf, f.injective.eq_iff,hw]

theorem fixedWeight_zero_of_no_fixed {G X R : Type*} [VAdd G X] [Fintype X] [AddCommMonoid R]
    (w : X → R) (g : G) (h : ∀ x : X, g +ᵥ x ≠ x) :
    fixedWeight w g = 0 := by
  simp [fixedWeight,h]

theorem weighted_burnside {G X R : Type*} [AddGroup G] [AddAction G X] [Fintype G] [Fintype X]
    [Fintype (Quotient (AddAction.orbitRel G X))]
    [CommSemiring R] (w : X → R) (hw : ∀ (g : G) (x : X), w (g +ᵥ x) = w x) :
    ∑ g : G, fixedWeight w g =
      (Fintype.card G : R) *
        ∑ ω : Quotient (AddAction.orbitRel G X), w ω.out := by
  classical
  let Ω := Quotient (AddAction.orbitRel G X)
  let (g : G) : Fintype (AddAction.fixedBy X g) := Fintype.ofFinite _
  let e := AddAction.sigmaFixedByEquivOrbitsProdAddGroup G X
  have h (g : G) : fixedWeight w g = ∑ x : AddAction.fixedBy X g, w x := by
    rw [fixedWeight, ← Finset.sum_filter]
    let U := (univ : Finset X).filter (fun x => g +ᵥ x = x)
    let f : U ≃ AddAction.fixedBy X g := Equiv.subtypeEquivRight
      (fun _ => by simp [U,AddAction.mem_fixedBy])
    exact (Finset.sum_coe_sort U w).symm.trans (Fintype.sum_equiv f _ _ (fun _ => rfl))
  simp_rw [h]
  calc
    _ = ∑ z : (Σ g : G, AddAction.fixedBy X g), w z.2.val :=
      (Fintype.sum_sigma' (fun (g : G) (x : AddAction.fixedBy X g) => w x.val)).symm
    _ = ∑ y : Ω × G, w y.1.out := by
      refine Fintype.sum_equiv e _ _ (fun z => ?_)
      change w z.2.val = w (Quotient.mk'' z.2.val : Ω).out
      have hz : AddAction.orbitRel G X z.2.val (Quotient.mk'' z.2.val : Ω).out :=
        Quotient.exact ((Quotient.out_eq' (Quotient.mk'' z.2.val : Ω)).symm)
      obtain ⟨g,hg⟩ := hz
      exact (congrArg w hg).symm.trans (hw g (Quotient.mk'' z.2.val : Ω).out)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [nsmul_eq_mul,← Finset.mul_sum,Ω]

theorem sum_two_layer_fixed_zero {p : ℕ} [NeZero p] {X : Type*}
    [Fintype X] [AddAction (ZMod p × ZMod p) X]
    (w : X → ZMod (p^2)) (hw : ∀ (g : ZMod p × ZMod p) (x : X), w (g +ᵥ x) = w x) :
    ∑ g : ZMod p × ZMod p, fixedWeight w g = 0 := by
  classical
  rw [weighted_burnside w hw, Fintype.card_prod, ZMod.card, ← pow_two]
  simp

theorem split_two_layer_mod {p : ℕ} [NeZero p] {X : Type*}
    [Fintype X] [AddAction (ZMod p × ZMod p) X]
    (w : X → ZMod (p^2)) (hw : ∀ (g : ZMod p × ZMod p) (x : X), w (g +ᵥ x) = w x)
    (haxis₁ : ∀ a : ZMod p, a ≠ 0 → fixedWeight w (a,(0 : ZMod p)) = 0)
    (haxis₂ : ∀ b : ZMod p, b ≠ 0 → fixedWeight w ((0 : ZMod p),b) = 0)
    (hinterior : ∀ a b : ZMod p, a ≠ 0 → b ≠ 0 → fixedWeight w (a,b) = fixedWeight w ((1 : ZMod p),(1 : ZMod p))) :
    (∑ x : X, w x) + (((p-1)^2 : ℕ) : ZMod (p^2)) * fixedWeight w ((1 : ZMod p),(1 : ZMod p)) = 0 := by
  classical
  let nz := (univ : Finset (ZMod p)).erase 0
  have hnz : nz.card = p-1 := by
    simp [nz,card_erase_of_mem (mem_univ (0 : ZMod p)),ZMod.card]
  have h (a : ZMod p) : (∑ b : ZMod p, fixedWeight w (a,b)) =
      fixedWeight w (a,(0 : ZMod p)) + ∑ b ∈ nz, fixedWeight w (a,b) := by
    simpa only [add_comm] using
      (sum_erase_add (univ : Finset (ZMod p)) (fun b => fixedWeight w (a,b)) (mem_univ (0 : ZMod p))).symm
  have he (a : ZMod p) (ha : a ∈ nz) :
      (∑ b : ZMod p, fixedWeight w (a,b)) =
        ((p-1 : ℕ) : ZMod (p^2)) * fixedWeight w ((1 : ZMod p),(1 : ZMod p)) := by
    have hne := (mem_erase.mp ha).1
    rw [h,haxis₁ a hne,zero_add]
    calc
      _ = ∑ _ ∈ nz, fixedWeight w ((1 : ZMod p),(1 : ZMod p)) :=
        Finset.sum_congr rfl (fun b hb => hinterior a b hne (mem_erase.mp hb).1)
      _ = _ := by rw [Finset.sum_const,hnz,nsmul_eq_mul]
  have hz := sum_two_layer_fixed_zero w hw
  rw [Fintype.sum_prod_type] at hz
  have ha : (∑ a : ZMod p, ∑ b : ZMod p, fixedWeight w (a,b)) =
      (∑ b : ZMod p, fixedWeight w ((0 : ZMod p),b)) +
        ∑ a ∈ nz, ∑ b : ZMod p, fixedWeight w (a,b) := by
    simpa only [add_comm] using
      (sum_erase_add (univ : Finset (ZMod p))
        (fun a => ∑ b : ZMod p, fixedWeight w (a,b)) (mem_univ (0 : ZMod p))).symm
  rw [ha,h 0] at hz
  have hz0 : (∑ b ∈ nz, fixedWeight w ((0 : ZMod p),b)) = 0 :=
    Finset.sum_eq_zero (fun b hb => haxis₂ b (mem_erase.mp hb).1)
  rw [hz0,add_zero] at hz
  have hh : (∑ a ∈ nz, ∑ b : ZMod p, fixedWeight w (a,b)) =
      (((p-1)^2 : ℕ) : ZMod (p^2)) * fixedWeight w ((1 : ZMod p),(1 : ZMod p)) := by
    calc
      _ = ∑ _ ∈ nz, ((p-1 : ℕ) : ZMod (p^2)) * fixedWeight w ((1 : ZMod p),(1 : ZMod p)) :=
        Finset.sum_congr rfl he
      _ = _ := by rw [Finset.sum_const,hnz,nsmul_eq_mul,Nat.cast_pow]; ring
  rw [hh] at hz
  convert hz using 2
  simp [fixedWeight,show ((0 : ZMod p), (0 : ZMod p)) = 0 by rfl]


end StarterBurnside
