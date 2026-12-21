import Conjectures.YesMetaSetTheory.SharpMomegaJensenIscLimitCutpoints.ExtenderFragment
import YesMetaZFC.Model.SetTheory.ProjectBounded

/-! # 扩张子截取图的有界绝对性

对两张实际图，双向有界量词刻画了右坐标截取。沿保持有界真值的
嵌入输运该公式，可以在原模型中取到像恰为目标截取图的实际集合。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

variable (ext : Extensional M) in
set_predicate Je_fragment_bounded_d / je_fragment_bounded_m (ξ F G) in M using ext :=
  ⟪(∀ q ∈ G, ∃ p ∈ F, je_fragment_row_sat_l(ξ, p, q)) ∧
    (∀ p ∈ F, ∃ q ∈ G, je_fragment_row_sat_l(ξ, p, q))⟫

theorem je_fragment_bounded_delta_l {n} (ξ F G : Term n) :
    (je_fragment_bounded_m ξ F G).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (je_fragment_row_delta_l ..)))
    (.forallMem _ (.existsMem _ (je_fragment_row_delta_l ..)))

theorem je_fragment_bounded_iff_l (k : M.Models KP) {ξ A B F G : M.Domain}
    (fn : Fn0_d A B F) : Je_fragment_bounded_d ξ F G ↔ Je_fragment_d ξ F G := by
  constructor
  · intro bounded q
    refine ⟨bounded.1 q, ?_⟩
    rintro ⟨p, pF, pq⟩
    obtain ⟨q', q'G, pq'⟩ := bounded.2 p pF
    exact je_fragment_row_unique_l k.1 pq' pq ▸ q'G
  · intro fragment
    refine ⟨fun q => (fragment q).mp, ?_⟩
    intro p pF
    obtain ⟨_, _, _, _, pair⟩ := fn.1 p pF
    obtain ⟨q, pq⟩ := je_fragment_row_exists_l k (ξ := ξ) pair
    exact ⟨q, (fragment q).mpr ⟨p, pF, pq⟩, pq⟩

section Image

variable (k : M.Models KP) (l : N.Models KP)
variable (e : M.Domain → N.Domain)
variable (bounded : ∀ {n : Nat} {φ : Formula 1 n}, φ.IsDelta0 → ∀ ρ : Env M n,
  Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l e ρ) φ)

include k l bounded in
/-- 有界初等搬运保持实际截取函数图。 -/
theorem je_fragment_delta0_image_l {ξ A B F G : M.Domain} (fn : Fn0_d A B F) :
    Je_fragment_d ξ F G ↔ Je_fragment_d (e ξ) (e F) (e G) := by
  let σ : Env M 3 := ⟨Fin.cases A (Fin.cases B (fun _ => F)), fun _ => A⟩
  have readFn : Fn0_d A B F ↔ Fn0_d (e A) (e B) (e F) :=
    (fn0_sat_l k.1 σ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((bounded (fn0_delta_l (.bound 0) (.bound 1) (.bound 2)) σ).trans
        (fn0_sat_l l.1 (image_env_l e σ) (.bound 0) (.bound 1) (.bound 2)))
  let ρ : Env M 3 := ⟨Fin.cases ξ (Fin.cases F (fun _ => G)), fun _ => ξ⟩
  have read : Je_fragment_bounded_d ξ F G ↔ Je_fragment_bounded_d (e ξ) (e F) (e G) :=
    (je_fragment_bounded_sat_l k.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((bounded (je_fragment_bounded_delta_l (.bound 0) (.bound 1) (.bound 2)) ρ).trans
        (je_fragment_bounded_sat_l l.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)))
  exact (je_fragment_bounded_iff_l k fn).symm.trans
    (read.trans (je_fragment_bounded_iff_l l (readFn.mp fn)))

include k l bounded in
/-- 目标计算出的截取图是源模型中实际截取图的像。 -/
theorem je_fragment_pullback_l {ξ A B F : M.Domain} {H : N.Domain} (fn : Fn0_d A B F)
    (target : Je_fragment_d (e ξ) (e F) H) :
    ∃ G, Je_fragment_d ξ F G ∧ e G = H := by
  obtain ⟨G, cut⟩ := Je_fragment_d.exists_l k fn ξ
  have image : Je_fragment_d (e ξ) (e F) (e G) :=
    (je_fragment_delta0_image_l k l e bounded fn).mp cut
  exact ⟨G, cut, Je_fragment_d.unique_l l.1 image target⟩

end Image

/-- 成员满单射给出可直接用于内模型包含映射的截取图搬运。 -/
theorem je_fragment_full_image_l (k : M.Models KP) (l : N.Models KP)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {ξ A B F G : M.Domain} (fn : Fn0_d A B F) :
    Je_fragment_d ξ F G ↔ Je_fragment_d (e ξ) (e F) (e G) :=
  je_fragment_delta0_image_l k l e (fun d ρ => delta0_image_l e inj full d ρ) fn

end YesMetaZFC.SetTheory.InnerModel
