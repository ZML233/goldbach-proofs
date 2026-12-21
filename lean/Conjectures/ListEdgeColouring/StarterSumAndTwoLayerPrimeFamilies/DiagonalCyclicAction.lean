import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.PrimeCyclicWeight
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.TwoLayerAction

open Finset
open scoped BigOperators Classical
namespace StarterTwoLayer

noncomputable abbrev diagFamilySubAction {p : ℕ}
    (Q : Finset (Finset (Finset (Edge p)))) (h : ∀ a F, F ∈ Q → familyImage (a,a) F ∈ Q) :
    AddAction (ZMod p) Q :=
  @AddAction.mk _ _ _
    (@AddSemigroupAction.mk _ _ _ ⟨fun a F => ⟨familyImage (a,a) F, h a F F.2⟩⟩
      (fun a b F => Subtype.ext (familyImage_add (a,a) (b,b) F.val)))
    (fun F => Subtype.ext (familyImage_zero F.val))

theorem diagonal_cyclic_burnside {p : ℕ} [Fact (Nat.Prime p)]
    (Q : Finset (Finset (Finset (Edge p))))
    (hT : ∀ (a : ZMod p) F, F ∈ Q → familyImage (a,a) F ∈ Q)
    (w : Finset (Finset (Edge p)) → ZMod p)
    (hw : ∀ (a : ZMod p) F, F ∈ Q → w (familyImage (a,a) F) = w F) :
    ∑ F ∈ Q, w F = ∑ F ∈ Q, if familyImage (1,1) F = F then w F else 0 := by
  let := diagFamilySubAction Q hT
  let w' : Q → ZMod p := fun F => w F.val
  have hw' (a : ZMod p) (F : Q) : w' (a +ᵥ F) = w' F := by
    change w (familyImage (a,a) F.val) = w F.val
    exact hw a F F.2
  rw [← Finset.sum_coe_sort Q w]
  change ∑ F : Q, w' F = _
  rw [StarterBurnside.prime_cyclic_mod w' hw']
  unfold StarterBurnside.fixedWeight
  calc
    _ = ∑ F : Q, if familyImage (1,1) F.val = F.val then w F.val else 0 := by
      refine Finset.sum_congr rfl (fun F _ => ?_)
      by_cases ha : (1 : ZMod p) +ᵥ F = F
      · have hq : familyImage (1,1) F.val = F.val := congrArg Subtype.val ha
        simp only [ha,hq,ite_true,w']
      · have hq : familyImage (1,1) F.val ≠ F.val := fun H => ha (Subtype.ext H)
        rw [ite_eq_right ha,ite_eq_right hq]
    _ = _ := Finset.sum_coe_sort Q (fun F : Finset (Finset (Edge p)) => if familyImage (1,1) F = F then w F else 0)

theorem prime_diag_generate {p : ℕ} [Fact (Nat.Prime p)] {α : Type*}
    (f : Shift p → α → α) (h0 : ∀ x, f 0 x = x)
    (hadd : ∀ a b x, f (a+b) x = f a (f b x))
    (x : α) (a : ZMod p) (ha : a ≠ 0) (h : f (a,a) x = x) :
    ∀ b : ZMod p, f (b,b) x = x := by
  have hN (n : ℕ) : f (n • ((a,a) : Shift p)) x = x := by
    induction n with
    | zero => rw [zero_nsmul,h0]
    | succ n ih => rw [succ_nsmul,hadd,h,ih]
  intro b
  have hEq : ((b/a).val • ((a,a) : Shift p)) = (b,b) := by
    apply Prod.ext <;> simp [nsmul_eq_mul,div_mul_cancel₀ _ ha]
  exact hEq ▸ hN (b/a).val

theorem family_diag_generate {p : ℕ} [Fact (Nat.Prime p)]
    (F : Finset (Finset (Edge p))) (a : ZMod p) (ha : a ≠ 0)
    (h : familyImage (a,a) F = F) :
    ∀ b : ZMod p, familyImage (b,b) F = F :=
  prime_diag_generate (fun t => familyImage t) familyImage_zero familyImage_add F a ha h

theorem match_diag_generate {p : ℕ} [Fact (Nat.Prime p)]
    (M : Finset (Edge p)) (a : ZMod p) (ha : a ≠ 0)
    (h : matchImage (a,a) M = M) :
    ∀ b : ZMod p, matchImage (b,b) M = M :=
  prime_diag_generate (fun t => matchImage t) matchImage_zero matchImage_add M a ha h

end StarterTwoLayer
