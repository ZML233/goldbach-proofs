import Conjectures.BenGreen.U4Dilation.Parameters
import Conjectures.BenGreen.U4Scalars

namespace GreenDilation
noncomputable section
open Finset
open scoped Classical

abbrev Four (X : Type) := Fin 4 → X

variable {p : ℕ} {X : Type} [AddCommGroup X] [Module (ZMod p) X]

def probe (c : ZMod p) (x : Four X) : X :=
  x 0 - x 1 + c • (x 2 - x 3)

variable [Fintype X]

def reps (D : Finset X) (c : ZMod p) (v : X) : Finset (Four X) :=
  univ.filter fun x => (∀ i, x i ∈ D) ∧ probe c x = v

lemma mem_reps {D : Finset X} {c : ZMod p} {v : X} {x : Four X} :
    x ∈ reps D c v ↔ (∀ i, x i ∈ D) ∧ probe c x = v := by
  simp only [reps, mem_filter, mem_univ, true_and]

omit [Fintype X] in
lemma tail_unique {c : ZMod p} {x y : Four X}
    (hv : probe c x = probe c y) (ht : Fin.tail x = Fin.tail y) : x = y := by
  have ht' (i : Fin 3) : x i.succ = y i.succ := congrFun ht i
  have e1 : x 1 = y 1 := ht' 0
  have e2 : x 2 = y 2 := ht' 1
  have e3 : x 3 = y 3 := ht' 2
  simp only [probe, e1, e2, e3, add_left_inj, sub_left_inj] at hv
  funext i
  exact Fin.cases hv ht' i

variable [Fact p.Prime]

private lemma choose_scalar (hp : 5 ≤ p) (D : Finset X) (hne : D.Nonempty)
    (h : 2 * (((D.card : ℝ) / Fintype.card X)⁻¹ - 1)^2 ≤ (p : ℝ) - 1) :
    ∃ c : ZMod p, c ≠ 0 ∧ ∀ v : X,
      ((D.card : ℝ) / Fintype.card X)^4 * (Fintype.card X : ℝ)^3 / 2 ≤
        (reps D c v).card := by
  let n := Module.finrank (ZMod p) X
  let e : X ≃ₗ[ZMod p] (Fin n → ZMod p) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [n])
  let E := D.image e
  have hE : E.card = D.card := card_image_of_injective _ e.injective
  have hc : (Fintype.card X : ℝ) = (p : ℝ)^n := by
    rw [Fintype.card_congr e.toEquiv]
    simp [ZMod.card]
  rw [hc] at h ⊢
  obtain ⟨c, hc0, ht⟩ := Conjectures.BenGreen.U4Scalars p hp n E (hne.image _)
    (by rw [hE]; exact h)
  refine ⟨c, hc0, fun v => ?_⟩
  have ht' := ht (e v)
  rw [hE] at ht'
  refine ht'.trans (Nat.cast_le.mpr ?_)
  apply card_le_card_of_injOn (fun x => fun i => e.symm (x i))
  · intro x hx
    obtain ⟨hx1, hx2⟩ := (mem_filter.mp hx).2
    apply mem_reps.mpr
    constructor
    · intro i
      obtain ⟨y, hy, he⟩ := mem_image.mp (hx1 i)
      change e.symm (x i) ∈ D
      rw [← he, LinearEquiv.symm_apply_apply]
      exact hy
    · simpa only [probe, map_add, map_sub, map_smul, LinearEquiv.symm_apply_apply] using
        congrArg e.symm hx2
  · intro x _ y _ he
    exact funext fun i => e.symm.injective (congrFun he i)

lemma shifted_reps [DecidableEq X] (U : Submodule (ZMod p) X) (D : Finset U) (a : X) (c : ZMod p) (v : U) :
    (reps D c v).card ≤ (reps (D.image fun x : U => a + (x : X)) c v.val).card := by
  apply card_le_card_of_injOn (fun x i => a + (x i : X))
  · intro x hx
    obtain ⟨hx1, hx2⟩ := mem_reps.mp hx
    refine mem_reps.mpr ⟨fun i => mem_image_of_mem (fun z : U => a + z.val) (hx1 i), ?_⟩
    rw [← hx2]
    simp [probe]
  · intro x _ y _ h
    exact funext fun i => Subtype.ext (add_left_cancel (congrFun h i))

variable {K P : ℝ} {Y : Type} [AddCommGroup Y] [Module (ZMod p) Y]
  [DecidableEq X] [DecidableEq Y]

set_option maxHeartbeats 600000 in
/-- The affine agreement is in the ambient space. The probes only need
to represent every point of a large linear subspace. -/
theorem chunk_probes (h : Large p K P) {S : Finset X} {f : X → Y} (hs : Chunk K S f) :
    ∃ (U : Submodule (ZMod p) X) (L : X →ₗ[ZMod p] Y) (b : Y) (D : Finset X) (c : ZMod p),
      D ⊆ S ∧ (∀ x ∈ D, f x = L x + b) ∧
      (Fintype.card X : ℝ) ≤ P^14 * D.card ∧
      (Fintype.card X : ℝ) ≤ P^13 * Fintype.card U ∧
      ∀ v : U, (Fintype.card X : ℝ)^3 ≤ P^44 * (reps D c v.val).card := by
  obtain ⟨U, L, a, b, D, hu, hd, hne, he, hL⟩ := chunk_slice h hs
  obtain ⟨c, _, hc⟩ := choose_scalar h.primeBound D hne he
  let A := D.image fun x : U => a + (x : X)
  have hA : A.card = D.card :=
    card_image_of_injective D (f := fun x : U => a + x.val) (fun _ _ e => Subtype.ext (add_left_cancel e))
  have hP := h.pos
  refine ⟨U, L, b, A, c, ?_, ?_, ?_, hu, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact (hL y hy).1
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact (hL y hy).2
  · rw [hA, show 14 = 13+1 by rfl, pow_succ, mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  · intro v
    have ht := (hc v).trans (Nat.cast_le.mpr (shifted_reps U D a c v))
    have hM : (0 : ℝ) < Fintype.card U := by positivity
    have h1 : (1:ℝ) ≤ P * ((D.card : ℝ) / Fintype.card U) := by
      rw [← mul_div_assoc, one_le_div hM]
      exact hd
    have h2 : (Fintype.card U : ℝ)^3 ≤
        P^5 * (reps A c v.val).card := by
      calc
        _ ≤ (P * ((D.card : ℝ) / Fintype.card U))^4 * (Fintype.card U : ℝ)^3 :=
          le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)
        _ = P^4 * (2 * (((D.card : ℝ) / Fintype.card U)^4 *
            (Fintype.card U : ℝ)^3 / 2)) := by ring
        _ ≤ P^4 * (P * (reps A c v.val).card) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h.twoP ht (by positivity) hP.le) (by positivity)
        _ = _ := by ring
    refine (pow_le_pow_left₀ (by positivity) hu 3).trans ?_
    rw [mul_pow, ← pow_mul]
    exact (mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ P^(13*3))).trans_eq (by ring)

end
end GreenDilation
