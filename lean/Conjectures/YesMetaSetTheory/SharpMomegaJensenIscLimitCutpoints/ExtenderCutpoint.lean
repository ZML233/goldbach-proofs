import Conjectures.YesMetaSetTheory.SharpMomegaJensenIscLimitCutpoints.ExtenderFragmentBounded

/-! # Jensen 扩张子的切点

用实际超幂映射图读取 f 的像。对每个属于源载体的 κ 到 κ 的函数，
其像在 ξ 以下的全部值都必须仍小于 ξ。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

def Je_cutpoint_d (S κ lam P ξ : M.Domain) : Prop :=
  M.mem ξ lam ∧
    ∀ f, M.mem f S → Fn0_d κ κ f → ∀ g, Rd_entry_d f g P →
      ∀ i, M.mem i ξ → ∀ v, Rd_entry_d i v g → M.mem v ξ

variable (ext : Extensional M) in
set_predicate Je_cutpoint_bounded_d / je_cutpoint_m (S T κ lam P ξ) in M using ext :=
  ⟪ξ ∈ lam ∧
    (∀ f ∈ S, fn0_sat_l(κ, κ, f) → ∀ g ∈ T, rd_entry0_sat_l(f, g, P) →
      ∀ i ∈ ξ, ∀ v ∈ lam, rd_entry0_sat_l(i, v, g) → v ∈ ξ)⟫

theorem je_cutpoint_delta_l {n} (S T κ lam P ξ : Term n) :
    (je_cutpoint_m S T κ lam P ξ).IsDelta0 := by
  refine .conj (.mem _ _) (.forallMem _ ?_)
  refine .imp (fn0_delta_l ..) (.forallMem _ ?_)
  refine .imp (rd_entry0_delta_l ..) (.forallMem _ (.forallMem _ ?_))
  exact .imp (rd_entry0_delta_l ..) (.mem _ _)

theorem je_cutpoint_bounded_iff_l {S T κ lam P ξ : M.Domain}
    (map : Fn0_d S T P)
    (imageFn : ∀ f g, Rd_entry_d f g P → Fn0_d κ κ f → Fn0_d lam lam g) :
    Je_cutpoint_bounded_d S T κ lam P ξ ↔ Je_cutpoint_d S κ lam P ξ := by
  constructor
  · rintro ⟨lt, h⟩
    refine ⟨lt, fun f fS fFn g fg i iξ v iv => ?_⟩
    exact h f fS fFn g (map.bound_l fg).2 fg i iξ v ((imageFn f g fg fFn).bound_l iv).2 iv
  · rintro ⟨lt, h⟩
    exact ⟨lt, fun f fS fFn g _ fg i iξ v _ iv => h f fS fFn g fg i iξ v iv⟩

variable (ext : Extensional M) in
set_predicate Je_missing_cutpoint_d / je_missing_cutpoint_m (S T κ lam P U F ξ)
    in M using ext :=
  ⟪je_cutpoint_sat_l(S, T, κ, lam, P, ξ) ∧
    ¬ (∃ G ∈ U, je_fragment_bounded_sat_l(ξ, F, G))⟫

theorem je_missing_cutpoint_delta_l {n} (S T κ lam P U F ξ : Term n) :
    (je_missing_cutpoint_m S T κ lam P U F ξ).IsDelta0 :=
  .conj (je_cutpoint_delta_l ..) (.neg (.existsMem _ (je_fragment_bounded_delta_l ..)))

/-- 缺失的切点有一个实际截取图，且该图在指定的目标载体之外。 -/
theorem je_missing_cutpoint_iff_l (k : M.Models KP)
    {S T κ lam P U X Y F ξ : M.Domain}
    (map : Fn0_d S T P)
    (imageFn : ∀ f g, Rd_entry_d f g P → Fn0_d κ κ f → Fn0_d lam lam g)
    (fn : Fn0_d X Y F) :
    Je_missing_cutpoint_d S T κ lam P U F ξ ↔
      Je_cutpoint_d S κ lam P ξ ∧ ∃ G, Je_fragment_d ξ F G ∧ ¬ M.mem G U := by
  refine and_congr (je_cutpoint_bounded_iff_l map imageFn) ?_
  constructor
  · intro missing
    obtain ⟨G, cut⟩ := Je_fragment_d.exists_l k fn ξ
    exact ⟨G, cut, fun gU => missing ⟨G, gU, (je_fragment_bounded_iff_l k fn).mpr cut⟩⟩
  · rintro ⟨G, cut, missing⟩ ⟨H, hU, inside⟩
    have eq := Je_fragment_d.unique_l k.1 ((je_fragment_bounded_iff_l k fn).mp inside) cut
    exact missing (eq ▸ hU)

/-- 有界分离得到全部缺失截取图的切点组成的实际集合。 -/
theorem je_missing_cutpoints_set_l (k : M.Models KP)
    {S T κ lam P U X Y F : M.Domain}
    (map : Fn0_d S T P)
    (imageFn : ∀ f g, Rd_entry_d f g P → Fn0_d κ κ f → Fn0_d lam lam g)
    (fn : Fn0_d X Y F) :
    ∃ D, ∀ ξ, M.mem ξ D ↔
      Je_cutpoint_d S κ lam P ξ ∧ ∃ G, Je_fragment_d ξ F G ∧ ¬ M.mem G U := by
  let ρ : Env M 7 := ⟨Fin.cases S (Fin.cases T (Fin.cases κ (Fin.cases lam
    (Fin.cases P (Fin.cases U (fun _ => F)))))), fun _ => lam⟩
  let φ : Delta0UnarySchema 7 := {
    code := closedₛ je_missing_cutpoint_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) .newest
    delta0 := deltaₛ je_missing_cutpoint_delta_l .. }
  have read ξ : φ.toUnarySchema.denote ρ ξ ↔ Je_missing_cutpoint_d S T κ lam P U F ξ := by
    simp only [schema_read, φ, je_missing_cutpoint_sat_l k.1] <;> rfl
  obtain ⟨D, separated⟩ := KP.separation_exists_d k φ ρ lam
  refine ⟨D, fun ξ => (separated ξ).trans ?_⟩
  rw [read ξ, je_missing_cutpoint_iff_l k map imageFn fn]
  exact ⟨And.right, fun bad => ⟨bad.1.1, bad⟩⟩

end YesMetaZFC.SetTheory.InnerModel
