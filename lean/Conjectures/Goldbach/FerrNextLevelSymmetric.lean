import Mathlib

open Finset

-- All fibers of a surjective group homomorphism have the same size.
private theorem ferrFiberSize {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] [DecidableEq H]
    (f : G →* H) (hf : Function.Surjective f) (y : H) :
    (univ.filter (fun x => f x = y)).card * Fintype.card H = Fintype.card G := by
  calc
    _ = ∑ _ : H, (univ.filter (fun x => f x = y)).card := by
      rw [sum_const, card_univ, smul_eq_mul, mul_comm]
    _ = ∑ z : H, (univ.filter (fun x => f x = z)).card :=
      sum_congr rfl fun z _ => MonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf z)
    _ = _ := by
      rw [sum_card_fiberwise_eq_card_filter]
      simp

-- Lift a pair of units first to level d * e by CRT, then to level N.
private theorem ferrJointReduction {N d e : ℕ} [NeZero N]
    (hd : d ∣ N) (he : e ∣ N) (hc : Nat.Coprime d e) :
    Function.Surjective ((ZMod.unitsMap hd).prod (ZMod.unitsMap he)) := by
  have hde : d * e ∣ N := hc.mul_dvd_of_dvd_of_dvd hd he
  let E : (ZMod (d * e))ˣ ≃* (ZMod d)ˣ × (ZMod e)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder hc).toMulEquiv).trans MulEquiv.prodUnits
  intro y
  obtain ⟨v, rfl⟩ := E.surjective y
  obtain ⟨u, rfl⟩ := ZMod.unitsMap_surjective hde v
  refine ⟨u, ?_⟩
  have hd' : ZMod.unitsMap hd = (ZMod.unitsMap (dvd_mul_right d e)).comp
      (ZMod.unitsMap hde) := (ZMod.unitsMap_comp _ _).symm
  have he' : ZMod.unitsMap he = (ZMod.unitsMap (dvd_mul_left e d)).comp
      (ZMod.unitsMap hde) := (ZMod.unitsMap_comp _ _).symm
  rw [hd', he']
  apply Prod.ext
  · apply Units.ext
    exact (Prod.fst_zmod_cast (R := ZMod d) (S := ZMod e)
      (ZMod.unitsMap hde u : ZMod (d * e))).symm
  · apply Units.ext
    exact (Prod.snd_zmod_cast (R := ZMod d) (S := ZMod e)
      (ZMod.unitsMap hde u : ZMod (d * e))).symm

private theorem ferrResidue {N k : ℕ} [NeZero N] (hk : k ∣ N) (a u : (ZMod N)ˣ) :
    (a : ZMod N).val % k = (u : ZMod N).val % k ↔
      ZMod.unitsMap hk u = ZMod.unitsMap hk a := by
  rw [Units.ext_iff, ZMod.unitsMap_val, ZMod.unitsMap_val, ZMod.cast_eq_val,
    ZMod.cast_eq_val, ZMod.natCast_eq_natCast_iff', eq_comm]

theorem Conjectures.Goldbach.FerrNextLevelSymmetric : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let P := (Finset.univ : Finset (ZMod N)ˣ).filter (fun a : (ZMod N)ˣ => (a : ZMod N).val.Prime ∧ (-(a : ZMod N)).val.Prime)
    let X := (Finset.univ : Finset (DirichletCharacter ℂ N))
    let S := fun χ : DirichletCharacter ℂ N => ∑ a ∈ P, χ (a : ZMod N)
    let D := fun d : ℕ => X.filter (fun χ : DirichletCharacter ℂ N => χ.conductor ∣ d)
    let B := fun (d : ℕ) (u : (ZMod N)ˣ) => (P.filter (fun a => (a : ZMod N).val % d = (u : ZMod N).val % d)).card
    (∀ d e : ℕ, d ∣ N → e ∣ N → Nat.Coprime d e → (∑ u : (ZMod N)ˣ, B d u * B e u) * d.totient * e.totient = N.totient * P.card^2)) := by
  classical
  intro N _ _ _ P X S D B d e hd he hc
  let : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos N)).ne'⟩
  let : NeZero e := ⟨(Nat.pos_of_dvd_of_pos he (NeZero.pos N)).ne'⟩
  let F := (ZMod.unitsMap hd).prod (ZMod.unitsMap he)
  let target := fun t : (ZMod N)ˣ × (ZMod N)ˣ =>
    (ZMod.unitsMap hd t.1, ZMod.unitsMap he t.2)
  -- The frozen filter coerces P to residues. This image preserves cardinality.
  have countUnits (k : ℕ) (u : (ZMod N)ˣ) :
      B k u = (P.filter (fun a : (ZMod N)ˣ =>
        (a : ZMod N).val % k = (u : ZMod N).val % k)).card := by
    let : DecidableEq (ZMod N) := fun x y => Classical.propDecidable (x = y)
    dsimp only [B]
    rw [bind_pure_comp (fun a : (ZMod N)ˣ => (a : ZMod N)) P, Finset.fmap_def,
      filter_image, card_image_of_injective _ Units.val_injective]
  -- For fixed u the two counts choose the two coordinates independently.
  have count (u : (ZMod N)ˣ) :
      B d u * B e u = ∑ t ∈ P ×ˢ P, if F u = target t then 1 else 0 := by
    rw [countUnits, countUnits, sum_boole, Nat.cast_id, ← card_product]
    apply congrArg Finset.card
    ext t
    simp only [mem_product, mem_filter, ferrResidue hd, ferrResidue he,
      F, target, MonoidHom.prod_apply, Prod.mk.injEq]
    tauto
  -- Sum over ordered pairs first. Each pair prescribes one fiber of F.
  calc
    _ = ∑ _t ∈ P ×ˢ P, N.totient := by
      simp_rw [count]
      rw [sum_comm, sum_mul, sum_mul]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_boole, Nat.cast_id, mul_assoc]
      have h := ferrFiberSize F (ferrJointReduction hd he hc) (target t)
      rw [Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
        ZMod.card_units_eq_totient] at h
      exact h
    _ = _ := by rw [sum_const, card_product, smul_eq_mul, sq, mul_comm]
