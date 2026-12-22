import Conjectures.Goldbach.DswStepPerturbedSawinSum.Images
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Incidence
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Dictionary
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Characters
import Conjectures.Goldbach.DswStepPerturbedSawinSum.LocalCohomology

/- ExactRows -/
section
open Finset Dwork Equiv
open scoped Classical
noncomputable section
namespace Fruit.Stage
open Thin.Ordered
open Nuclear.Cube (Integral bottom)
open Nuclear.Cube.Bridge (heights Letters)

def ExactRows : Prop :=
  ∀ {A B J K : Type} [Fintype A] [Fintype B] [Fintype J] [LinearOrder A] [LinearOrder J]
    [DecidableEq B] [Field K] {E : ℕ → Finset B} {α : B → K} {s : B → Kˣ}
    {ι : J ↪ Option B} {D : Model.Arrows E K J} {β : J → Kˣ} {ε h : ℕ},
    Fintype.card J = Fintype.card B → 1 ≤ Fintype.card B → Fintype.card B < Fintype.card A →
    h ≤ Fintype.card A - Fintype.card B → ε ≤ 1 → Rank.Line.Nodes α →
    Model.Valid E → Model.Correct E α s ι D → Model.Exact E D β A ε h

variable {p r m d k h t : ℕ} [Fact p.Prime] {A B K : Type} [Field K]
variable [Fintype A] [Fintype B] [DecidableEq B] [LinearOrder A] [LinearOrder (Option B)]
variable (e : A ≃ Fin d ⊕ Fin k) (hb : 1 ≤ Fintype.card B) (S : Stage p B)

include hb in
theorem exact_subfamily {J : Type} [Fintype J] [LinearOrder J]
    (hj : Fintype.card J = Fintype.card B + 1)
    {α : B → K} {s : B → Kˣ} {ι : J ↪ Option B}
    {D : Model.Arrows (Sigil.shelves B) K J} {β : J → Kˣ}
    (h : ExactRows) (hr : Fintype.card B < Fintype.card A) (ha : Rank.Line.Nodes α)
    (hc : Model.Correct (Sigil.shelves B) α s ι D) (side : Bool) :
    Nuclear.Cube.Bridge.ExactAt D β A side (Fintype.card A - Fintype.card B) := by
  intro j l hl
  have hv : Model.Valid (Sigil.shelves B) := fun _ _ ht => shelf_legal ht
  have he : bottom side ≤ 1 := by cases side <;> simp [bottom]
  exact h (Nuclear.Cube.Bridge.card_rest hj j) hb hr hl he ha hv
    (Nuclear.Cube.Bridge.correct_restrict hc j)

theorem exact_on (φ : padicValSubring p →+* K) (hc : S.Clear) (h : ExactRows)
    (hr : Fintype.card B < Fintype.card A) (side : Bool) :
    Nuclear.Cube.Bridge.ExactAt (stencil hb S φ) (S.units φ hc) A side (Fintype.card A - Fintype.card B) := by
  exact exact_subfamily hb Fintype.card_option h hr (Fiber.Symbol.alpha_nodes φ S)
    (stencil_correct hb S φ) side

theorem exact_bound (a : Option B ≃ Fin m) (φ : padicValSubring p →+* K)
    (hc : S.Clear) (h : ExactRows) (hr : Fintype.card A = r) (hu : Fintype.card B < r)
    (side : Bool) :
    Nuclear.Cube.Bridge.ExactAt (stencil hb S φ) (S.units φ hc) A side (r-m+1) := by
  have hm := Fintype.card_congr a
  rw [Fintype.card_option,Fintype.card_fin] at hm
  rw [show r-m+1 = Fintype.card A - Fintype.card B by omega]
  exact exact_on hb S φ hc h (by omega) side

theorem integ : Integral (still e hb S) (heights B A) := edgeIntegral hb S rfl

theorem adequate (φ : padicValSubring p →+* K) (hc : S.Clear) (H : ℕ) :
    Nuclear.Cube.Bridge.Agree (integ e hb S) φ (stencil hb S φ) (S.units φ hc) H :=
  stage_agree hb S φ rfl _ hc H

theorem symbols (a : Option B ≃ Fin m) (hc : S.Clear) (h : ExactRows)
    (hr : Fintype.card A = r) (hu : Fintype.card B < r) (side : Bool)
    (ht : bottom side ≤ t) (hm : t+1 ≤ Fintype.card (Option B)) :
    (integ e hb S).Symbols side t (r-m+1) :=
  Nuclear.Cube.Bridge.symbols _ Fintype.card_option (adequate e hb S (padicRed p) hc _)
    (exact_bound hb S a (padicRed p) hc h hr hu side) ht hm

end Fruit.Stage
end
end

/- Ready -/
section
open Finset Dwork Equiv
open scoped Classical
noncomputable section
namespace Fruit.Stage
open Nuclear.Cube (bottom Transport)
open Nuclear.Cube.Bridge (heights)

variable {p r m d k : ℕ} [Fact p.Prime] {A B : Type}
variable [Fintype A] [Fintype B] [DecidableEq B] [LinearOrder A] [LinearOrder (Option B)]
variable (e : A ≃ Fin d ⊕ Fin k) (hb : 1 ≤ Fintype.card B) (S : Stage p B)

set_option maxHeartbeats 1800000 in
theorem restored (p : ℕ) [Fact p.Prime] (hd : d < Fintype.card B) :
    Restored p B e := by
  intro π q b hq ha U V hu hv h
  exact Rank.Facial.super_projected e hd hq ha hu hv h

set_option maxHeartbeats 1000000 in
theorem projection (side : Bool) (h : ℕ) :
    Nuclear.Cube.Bridge.Projection (still e hb S) side h := by
  apply Nuclear.Cube.Bridge.Projection.of_basis
  · intro t _ x y hx
    exact proj_support e p x y hx
  intro x hx
  exact proj_vanish e x hx

theorem character (side : Bool) : Nuclear.Cube.Bridge.Character (still e hb S) e side := by
  apply Nuclear.Cube.Bridge.character_of_rows
  intro g x
  exact proj_point e g x

variable (w : A ≃ Fin d ⊕ Fin (r-d)) (a : Option B ≃ Fin m)

set_option maxHeartbeats 2000000 in
theorem layers (hc : S.Clear) (h : ExactRows) (hr : Fintype.card A = r)
    (hu : Fintype.card B < r) (hd : d < Fintype.card B) (side : Bool) :
    Transport.Layers (still w hb S) (heights B A) side a r d := by
  let φ := (padicValSubring p).subtype
  apply Nuclear.Cube.Bridge.layers_of_shell (r := r) w a Fintype.card_option hu hd
    (stencil_correct hb S φ) (adequate w hb S φ hc _)
    (exact_bound hb S a φ hc h hr hu side)
    (fun l _ => projection w hb S side l) (character w hb S side)
  intro l _ _
  exact Rank.Facial.saturated_dimension (r := r) p w B hd l

theorem ready (hc : S.Clear) (h : ExactRows) (hr : Fintype.card A = r)
    (hu : Fintype.card B < r) (hd : d < Fintype.card B) : Ready w hb a r S where
  ok := integ w hb S
  symbols side _ ht hm := symbols w hb S a hc h hr hu side ht hm
  layers := layers hb S w a hc h hr hu hd

end Fruit.Stage

namespace Fruit.Pivot
open Stage

theorem local_of_exact (h : ExactRows) : Local := by
  intro p r a d _ _ _ _ hb hr _ hd
  have hc : d < Fintype.card (Fin a) := by rwa [Fintype.card_fin]
  have hu : Fintype.card (Fin a) < r := by rw [Fintype.card_fin]; omega
  have he : Fintype.card (Positions r d) = r := positions (by omega)
  let e := Equiv.refl (Positions r d)
  refine ⟨restored e p hc,?_⟩
  intro S hS
  exact ready (r := r) hb S e (finSuccEquiv a).symm hS h he hu hc

theorem three_of_exact (h : ExactRows) :
    LargeResidualBox ∧ SpecialResidualBox ∧ PerturbedSawinSum :=
  three_of_local (local_of_exact h)

end Fruit.Pivot
end
end

/- Complete -/
section
open scoped Classical
namespace Fruit

theorem ordered_exact : Stage.ExactRows := by
  intro A B J K _ _ _ _ _ _ _ E α s ι D β ε h hj _ hr hh hε ha hE hc
  exact Thin.Ordered.Model.deleted_exact E hE α ha s ι β D hc hj hr.le hε hh

theorem solved : LargeResidualBox ∧ SpecialResidualBox ∧ PerturbedSawinSum :=
  Pivot.three_of_exact ordered_exact

end Fruit
end
