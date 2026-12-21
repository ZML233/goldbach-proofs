import Conjectures.YesMetaSetTheory.NeemanPrikryRankedControlHitsDenseStem.PrikrySupportExtension

/-! # Prikry 支撑中的地模型对象

支撑子模型包含小力迫的每个条件。若支撑内的名称在扩张中求值为旧集合，
由滤子中的一个等号力迫条件反射地参数，再用规范名字的单射性识别原集合。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Model.Forcing.Internal

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

private noncomputable def prikry_check_eq_m : Formula 1 6 :=
  .existsE (.existsE (.conj (check_m (.bound 4) (.bound 1) .newest)
    (eq_force_m (.bound 7) (.bound 6) (.bound 5) (.bound 3) (.bound 2) .newest)))

private theorem prikry_check_eq_sat_l (ext : Extensional M) (ρ : Env M 6) :
    Formula.satisfies ρ prikry_check_eq_m ↔
      ∃ a t, Check_d M (ρ.bound 2) a t ∧
        Eq_force_d M (ρ.bound 5) (ρ.bound 4) (ρ.bound 3) (ρ.bound 1) (ρ.bound 0) t := by
  simp only [prikry_check_eq_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    check_sat_l M ext, eq_force_sat_l M ext] <;> rfl

private theorem prikry_check_eq_reflect_l (Z : M.Models ZF) (W : N.Models ZF)
    (j : M.Domain → N.Domain) (elementary : Pe_d j) {P R z b p s : M.Domain}
    (existsInTarget : ∃ a t, Check_d N (j b) a t ∧
      Eq_force_d N (j P) (j R) (j z) (j p) (j s) t) :
    ∃ a t, Check_d M b a t ∧ Eq_force_d M P R z p s t := by
  let ρ : Env M 6 := ⟨fun i => [s, p, b, z, R, P].get i, fun _ => b⟩
  have closed : prikry_check_eq_m.FreeClosed := by
    change (check_m (.bound 4 : Term 8) (.bound 1) .newest).FreeClosed ∧
      (eq_force_m (.bound 7 : Term 8) (.bound 6) (.bound 5) (.bound 3) (.bound 2) .newest).FreeClosed
    exact ⟨check_m_freeClosed _ _ _ rfl rfl rfl,
      eq_force_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl⟩
  exact (prikry_check_eq_sat_l Z.1 ρ).mp
    ((elementary prikry_check_eq_m closed ρ).mpr
      ((prikry_check_eq_sat_l W.1 (image_env_l j ρ)).mpr existsInTarget))

/-- 4.4.9–4.4.10。旧集合在支撑子结构的泛型扩张像中，当且仅当它已在地面支撑中。 -/
theorem prikry_support_ground_image_l (Z : M.Models ZF) (W : N.Models ZF)
    (j : M.Domain → N.Domain) (elementary : Pe_d j) {P R z : M.Domain} {H : N.Domain → Prop}
    (order : Cond_order_d M P R z) (generic : Generic_d N (j P) (j R) (j z) H)
    (conditions : ∀ q, N.mem q (j P) → ∃ p, M.mem p P ∧ j p = q) :
    let U : M.Domain → Prop := fun p => H (j p)
    ∃ f : Name_quot_l M P R z U → Name_quot_l N (j P) (j R) (j z) H,
      Pe_d (M := extension_l M Z P R z U) (N := extension_l N W (j P) (j R) (j z) H) f ∧
      ∃ e : N.Domain → Name_quot_l N (j P) (j R) (j z) H,
        Function.Injective e ∧
        (∀ a y, y ∈ e a ↔ ∃ t, N.mem t a ∧ e t = y) ∧
        (∀ a, Gval_d N (j P) (j R) (j z) H a (e a)) ∧
        (∀ y, (∃ x, f x = y) ↔ ∃ t, Qval_d N (j P) (j R) (j z) H (j t) y) ∧
        ∀ a, (∃ x, f x = e a) ↔ ∃ c, j c = a := by
  obtain ⟨_, f, elementarity, _, range⟩ :=
    prikry_support_lift_l Z W j elementary order generic conditions
  obtain ⟨b', hb'⟩ := generic.inhabited
  obtain ⟨b, hbP, rfl⟩ := conditions b' (generic.proper b' hb').1
  have targetOrder := em_order_l Z.1 W.1 j elementary order
  obtain ⟨e, checks, full, injective⟩ := check_map_l targetOrder W generic hb'
  refine ⟨f, elementarity, e, injective, full,
    (fun a => (gval_check_map_l targetOrder W generic hb' e checks a (e a)).mpr rfl), range, ?_⟩
  intro a
  rw [range (e a)]
  constructor
  · rintro ⟨s, value⟩
    obtain ⟨τ, hτ, _, _⟩ := zf_check_l N W (generic.proper (j b) hb').1 a
    obtain ⟨p', hp', force⟩ :=
      (qval_eq_l targetOrder W generic value (checks a τ hτ)).mpr rfl
    obtain ⟨p, _, rfl⟩ := conditions p' (generic.proper p' hp').1
    obtain ⟨c, t, check, eqForce⟩ :=
      prikry_check_eq_reflect_l Z W j elementary ⟨a, τ, hτ, force⟩
    have ct := (em_check_l Z.1 W.1 j elementary).mp check
    have moved := (em_eq_force_l Z.1 W.1 j elementary).mp eqForce
    have eq := (qval_eq_l targetOrder W generic value (checks (j c) (j t) ct)).mp ⟨j p, hp', moved⟩
    exact ⟨c, (injective eq).symm⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨t, ht, _, _⟩ := zf_check_l M Z hbP c
    exact ⟨t, checks (j c) (j t) ((em_check_l Z.1 W.1 j elementary).mp ht)⟩

end YesMetaZFC.SetTheory.LargeCardinal
