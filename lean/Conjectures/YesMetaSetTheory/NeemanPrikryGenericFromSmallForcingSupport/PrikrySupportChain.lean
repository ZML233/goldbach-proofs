import Conjectures.YesMetaSetTheory.NeemanPrikryRankedControlHitsDenseStem.PrikrySupportGround

/-! # 同一小力迫下的递增支撑

在 Neeman 4.4.9–4.4.10 中，让每个地面支撑包含同一个低秩传递段。
原力迫的条件、序及指定零元在该段中。沿同一个泛型作名称商之后，
支撑仍递增，每个扩张对象最终被支撑，且旧集合的支撑恰为其地面支撑。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Model.Forcing.Internal

universe u v
variable {K : Structure.{u}} {L : Structure.{v}}

private theorem prikry_support_order_reflect_l (ZL : L.Models ZF) (Z : K.Models ZF)
    (j : L.Domain → K.Domain) (elementary : Pe_d j) {P R z : L.Domain}
    (order : Cond_order_d K (j P) (j R) (j z)) : Cond_order_d L P R z := by
  let ρ : Env L 3 := ⟨Fin.cases z (Fin.cases R (fun _ => P)), fun _ => P⟩
  exact (cond_order_sat_l ZL.1 ρ (.bound 2) (.bound 1) .newest).mp
    ((elementary (cond_order_m (.bound 2) (.bound 1) .newest)
      (by simp -implicitDefEqProofs) ρ).mpr
      ((cond_order_sat_l Z.1 (image_env_l j ρ) (.bound 2) (.bound 1) .newest).mpr order))

/-- 将同一个旧力迫和泛型限制到各地面支撑。像中的扩张对象恰是原支撑
    的名称沿原泛型的求值。相同名称的求值将前一支撑送入后一支撑。 -/
theorem prikry_supported_extension_chain_l (Z : K.Models ZF)
    {P R z cut : K.Domain} {H : K.Domain → Prop}
    (order : Cond_order_d K P R z) (generic : Generic_d K P R z H)
    (transitive : K.TransitiveSet cut)
    (lowP : K.mem P cut) (lowR : K.mem R cut) (lowZero : K.mem z cut)
    (L : Nat → Structure.{v}) (ZL : ∀ n, (L n).Models ZF)
    (j : (n : Nat) → (L n).Domain → K.Domain) (elementary : ∀ n, Pe_d (j n))
    (support : Nat → K.Domain → Prop)
    (supportRead : ∀ n a, (∃ b, j n b = a) ↔ support n a)
    (lowSupported : ∀ n a, K.mem a cut → support n a)
    (monotone : ∀ m n, m ≤ n → ∀ a, support m a → support n a)
    (cover : ∀ a, ∃ n, support n a) :
    let M := extension_l K Z P R z H
    ∃ (E : Nat → Structure.{v}) (f : (n : Nat) → (E n).Domain → M.Domain)
      (ground : K.Domain → M.Domain),
      (∀ n, (E n).Models ZF) ∧ (∀ n, Pe_d (M := E n) (N := M) (f n)) ∧
      (∀ a, Gval_d K P R z H a (ground a)) ∧
      (∀ a y, M.mem y (ground a) ↔ ∃ t, K.mem t a ∧ ground t = y) ∧
      (∀ n y, (∃ b, f n b = y) ↔ ∃ τ, support n τ ∧ Qval_d K P R z H τ y) ∧
      (∀ n a, (∃ b, f n b = ground a) ↔ support n a) ∧
      (∀ m n, m ≤ n → ∀ a, ∃ b, f n b = f m a) ∧
      (∀ y, ∃ n, ∃ b, f n b = y) := by
  let M := extension_l K Z P R z H
  obtain ⟨base, baseH⟩ := generic.inhabited
  obtain ⟨ground, check, full, _⟩ := check_map_l order Z generic baseH
  have groundValue a : Gval_d K P R z H a (ground a) :=
    (gval_check_map_l order Z generic baseH ground check a (ground a)).mpr rfl
  have stage (n : Nat) : ∃ (E : Structure.{v}) (f : E.Domain → M.Domain),
      E.Models ZF ∧ Pe_d (M := E) (N := M) f ∧
      (∀ y, (∃ b, f b = y) ↔ ∃ τ, support n τ ∧ Qval_d K P R z H τ y) ∧
      (∀ a, (∃ b, f b = ground a) ↔ support n a) := by
    obtain ⟨p, hp⟩ := (supportRead n P).mpr (lowSupported n P lowP)
    obtain ⟨r, hr⟩ := (supportRead n R).mpr (lowSupported n R lowR)
    obtain ⟨b, hb⟩ := (supportRead n z).mpr (lowSupported n z lowZero)
    have imageOrder : Cond_order_d K (j n p) (j n r) (j n b) := by
      simpa only [hp, hr, hb] using order
    have imageGeneric : Generic_d K (j n p) (j n r) (j n b) H := by
      simpa only [hp, hr, hb] using generic
    have sourceOrder := prikry_support_order_reflect_l (ZL n) Z (j n) (elementary n) imageOrder
    have allConditions q (hq : K.mem q (j n p)) : ∃ c, (L n).mem c p ∧ j n c = q := by
      have hqP : K.mem q P := hp ▸ hq
      obtain ⟨c, hc⟩ := (supportRead n q).mpr (lowSupported n q (transitive P lowP q hqP))
      exact ⟨c, (em_member_l (j n) (elementary n) c p).mpr (hc.symm ▸ hq), hc⟩
    obtain ⟨pullback, _⟩ := prikry_support_lift_l (ZL n) Z (j n) (elementary n)
      sourceOrder imageGeneric allConditions
    obtain ⟨f, elem, e, _, _, values, names, old⟩ :=
      prikry_support_ground_image_l (ZL n) Z (j n) (elementary n) sourceOrder imageGeneric allConditions
    have lifted :
        let Target := extension_l K Z (j n p) (j n r) (j n b) H
        ∃ (E : Structure.{v}) (f : E.Domain → Target.Domain) (e : K.Domain → Target.Domain),
          E.Models ZF ∧ Pe_d (M := E) (N := Target) f ∧
          (∀ a, Gval_d K (j n p) (j n r) (j n b) H a (e a)) ∧
          (∀ y, (∃ x, f x = y) ↔ ∃ τ, Qval_d K (j n p) (j n r) (j n b) H (j n τ) y) ∧
          (∀ a, (∃ x, f x = e a) ↔ ∃ c, j n c = a) :=
      ⟨extension_l (L n) (ZL n) p r b (fun q => H (j n q)), f, e,
        preserves_zf_l sourceOrder (ZL n) pullback, elem, values, names, old⟩
    rw [hp, hr, hb] at lifted
    obtain ⟨E, f, e, model, elem, values, names, old⟩ := lifted
    have same a : e a = ground a := (values a).unique_l order Z generic (groundValue a)
    refine ⟨E, f, model, elem, ?_, ?_⟩
    · intro y
      refine (names y).trans ⟨?_, ?_⟩
      · rintro ⟨τ, qval⟩
        exact ⟨j n τ, (supportRead n (j n τ)).mp ⟨τ, rfl⟩, qval⟩
      · rintro ⟨τ, hτ, qval⟩
        obtain ⟨t, ht⟩ := (supportRead n τ).mpr hτ
        exact ⟨t, ht.symm ▸ qval⟩
    · intro a
      rw [← same a, old a, supportRead n a]
  obtain ⟨E, stageMaps⟩ := Classical.axiomOfChoice stage
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice stageMaps
  have names n := (hf n).2.2.1
  refine ⟨E, f, ground, fun n => (hf n).1, fun n => (hf n).2.1, groundValue, full,
    names, fun n => (hf n).2.2.2, ?_, ?_⟩
  · intro m n h a
    obtain ⟨τ, hτ, value⟩ := (names m (f m a)).mp ⟨a, rfl⟩
    exact (names n (f m a)).mpr ⟨τ, monotone m n h τ hτ, value⟩
  · intro y
    obtain ⟨τ, _, value⟩ := value_name_l y
    obtain ⟨n, hτ⟩ := cover τ
    obtain ⟨b, read⟩ := (names n y).mpr ⟨τ, hτ, value⟩
    exact ⟨n, b, read⟩

end YesMetaZFC.SetTheory.LargeCardinal
