import YesMetaZFC.SetTheory.FunctionSpaceConstruction
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderPrincipal
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Trace

/-! # 零长度超幂的空元组与实际坍塌

唯一的零元坐标是空元组。代表是定义在其单元素集上的函数图，
在这个坐标求值后得到原来的传递载体。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

private theorem je_empty_coordinate_space_l (k : M.Models KP) {z κ : M.Domain}
    (empty : ∀ t, ¬ M.mem t z) :
    ∃ D, M.IsSingletonOf D z ∧ Ep_space_d κ z D := by
  obtain ⟨D, pair⟩ := KP.exists_pair k z z
  have one : M.IsSingletonOf D z := fun t =>
    (pair t).trans ⟨fun h => h.elim id id, Or.inl⟩
  refine ⟨D, one, fun f => (one f).trans ?_⟩
  constructor
  · rintro rfl
    exact ⟨fun _ h => (empty _ h).elim, fun _ h => (empty _ h).elim,
      fun _ h => (empty _ h).elim⟩
  · intro fn
    apply k.1.eq_of_same_members
    intro p
    exact iff_of_false (fun hp => (fn.1 p hp).elim fun a ha => empty a ha.1) (empty p)

/-- 空元组上的求值图是实际代表关系到源载体的传递坍塌。 -/
theoremₛ je_empty_support_collapse_l (Z : M.Models ZF) {z κ A : M.Domain}
    (empty : ∀ t, ¬ M.mem t z) (trans : M.TransitiveSet A) :
    ∃ D Q R F, M.IsSingletonOf D z ∧ Ep_space_d κ z D ∧
      (∀ f, M.mem f Q ↔ Fn0_d D A f) ∧ Wc_iso_d Q R A F ∧
      ∀ f x, Rd_entry_d f x F ↔ M.mem f Q ∧ Rd_entry_d z x f := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain ⟨D, one, coords⟩ := je_empty_coordinate_space_l k (κ := κ) empty
  have zD := (one z).mpr rfl
  obtain ⟨Q, space⟩ := ZF.exists_functionSpace Z I D A
  have reps (f : M.Domain) : M.mem f Q ↔ Fn0_d D A f :=
    (space f).trans ⟨fn0_of_function_l k, fn0_function_l k⟩
  obtainₛ F, ff, values := ⟪f ∈ Q ↦ x ∈ A | rd_entry0_sat_l(z, x, f)⟫ using I
  case total =>
    intro f fQ
    exact (((reps f).mp fQ).2.1 z zD).imp fun _ h => h.2
  case unique =>
    intro f fQ x y zx zy
    exact (fn0_function_l k ((reps f).mp fQ)).1.2 z x y zx zy
  case bound =>
    exact fun f _ fQ hx => (((reps f).mp fQ).bound_l hx).2
  obtainₛ R, _rel, tests := ⟪f, g ∈ Q | ∃ x ∈ A, ∃ y ∈ A,
    rd_entry0_sat_l(z, x, f) ∧ rd_entry0_sat_l(z, y, g) ∧ x ∈ y⟫ using I
  have onto x (hx : M.mem x A) : ∃ f, M.mem f Q ∧ Rd_entry_d f x F := by
    obtain ⟨f, fn, read⟩ := fn0_constant_l k (A := D) hx
    have fQ := (reps f).mpr fn
    exact ⟨f, fQ, (values f x).mpr ⟨fQ, (read z x).mpr ⟨zD, rfl⟩⟩⟩
  have membership {f g x y : M.Domain} (fx : Rd_entry_d f x F) (gy : Rd_entry_d g y F) :
      Rd_entry_d f g R ↔ M.mem x y := by
    obtain ⟨fQ, zx⟩ := (values f x).mp fx
    obtain ⟨gQ, zy⟩ := (values g y).mp gy
    constructor
    · intro edge
      obtain ⟨_, _, a, _, b, _, za, zb, ab⟩ := (tests f g).mp edge
      have ax := (fn0_function_l k ((reps f).mp fQ)).1.2 z a x za zx
      have by' := (fn0_function_l k ((reps g).mp gQ)).1.2 z b y zb zy
      exact ax ▸ by' ▸ ab
    · intro xy
      exact (tests f g).mpr ⟨fQ, gQ, x, ff.output_mem_of_pairMember fx,
        y, ff.output_mem_of_pairMember gy, zx, zy, xy⟩
  refine ⟨D, Q, R, F, one, coords, reps, ⟨trans, fn0_of_function_l k ff, onto, ?_, ?_⟩, values⟩
  · intro f fQ g gQ x _ fx gx
    apply Fn0_d.ext_l Z.1 ((reps f).mp fQ) ((reps g).mp gQ)
    intro t ht
    have tz := (one t).mp ht
    subst t
    exact ⟨x, ((values f x).mp fx).2, ((values g x).mp gx).2⟩
  · exact fun _ _ _ _ _ _ _ _ fx gy => membership fx gy

/-- 从空元组坍塌到完整超幂的因子图逐点读取同一常值。 -/
theoremₛ je_empty_support_factor_l (Z : M.Models ZF)
    {z κ X lam Y j A G T H : M.Domain}
    (empty : ∀ t, ¬ M.mem t z) (trans : M.TransitiveSet A)
    (long : Dj_real_d (ZF.modelsKP Z) κ X lam lam Y j A G T H)
    (const : ∀ x, M.mem x A → ∃ f, M.mem f G ∧ Rs_const_d κ x f) :
    ∃ D Q R F p e, M.IsSingletonOf D z ∧ Ep_space_d κ z D ∧
      (∀ f, M.mem f Q ↔ Fn0_d D A f) ∧ Wc_iso_d Q R A F ∧ Fn0_d A A p ∧
      (∀ x v, Rd_entry_d x v p ↔ M.mem x A ∧
        ∃ f, M.mem f Q ∧ Rs_const_d D x f ∧ Rd_entry_d f v F) ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e A T ∧
      Dj_principal_d κ lam A G T H e ∧
      ∀ x y, Rd_entry_d x y e ↔ ∃ v, Rd_entry_d x v p ∧ Dj_cval_d κ lam G H v y := by
  let k := ZF.modelsKP Z
  obtain ⟨D, Q, R, F, one, coords, reps, collapse, read⟩ :=
    je_empty_support_collapse_l Z (κ := κ) empty trans
  obtain ⟨p, fp, idRead⟩ := fn0_identity_l k A
  obtain ⟨e, he⟩ := long.principal_map_l Z const
  refine ⟨D, Q, R, F, p, e, one, coords, reps, collapse, fp, ?_,
    long.principal_inj_l Z he, he, ?_⟩
  · intro x v
    refine (idRead x v).trans ⟨?_, ?_⟩
    · rintro ⟨xA, rfl⟩
      obtain ⟨f, fQ, fx⟩ := collapse.onto x xA
      have zx := ((read f x).mp fx).2
      exact ⟨xA, f, fQ, fun t ht => ((one t).mp ht).symm ▸ zx, fx⟩
    · rintro ⟨xA, f, _, constant, fv⟩
      have zx := constant z ((one z).mpr rfl)
      have fx := (read f x).mpr ⟨(collapse.function.bound_l fv).1, zx⟩
      exact ⟨xA, (fn0_function_l k collapse.function).1.2 f x v fx fv⟩
  · intro x y
    refine (he.2 x y).trans ⟨?_, ?_⟩
    · intro h
      exact ⟨x, (idRead x x).mpr ⟨h.1, rfl⟩, h.2⟩
    · rintro ⟨v, xv, vy⟩
      obtain ⟨xA, rfl⟩ := (idRead x v).mp xv
      exact ⟨xA, vy⟩

end YesMetaZFC.SetTheory.InnerModel
