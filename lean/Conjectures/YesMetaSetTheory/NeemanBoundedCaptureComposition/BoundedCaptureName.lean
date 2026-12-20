import YesMetaZFC.Model.Forcing.Functions.Generic
import YesMetaZFC.Model.Forcing.Stage.NameMap.Construction
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Construction

/-! # Neeman §4.3 的投影捕获名字

捕获表的左坐标可以是任意旧元素，包括图的有序对。将它的左坐标
换成检查名字，并以原条件为权，得到地模型内的实际力迫名字。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

set_predicate It_capture_at_d / it_capture_at_m (F W x p) in M :=
  ⟪∃ a, rd_entry0_sat_l(p, a, F) ∧ rd_entry0_sat_l(x, a, W)⟫

/-- 4.3.3 的加强条件。偏序中左侧条件比右侧强。 -/
noncomputable def It_capture_monotone_d (A R z F W : M.Domain) : Prop :=
  ∀ p q, M.mem q A → Below_d M A R z p q →
    ∀ x, It_capture_at_d F W x q → It_capture_at_d F W x p

private set_predicate It_capture_check_d / it_capture_check_m (b F W s p) in M :=
  ⟪∃ x, check_sat_l(b, x, s) ∧ It_capture_at_d(F,W,x,p)⟫

/-- 当地模型含投影和捕获表时，把投影名字转为该模型内的实际力迫名字。
    名字的直接子名字来自捕获表的左坐标，权重保留为原条件。 -/
theoremₛ it_capture_name_l (Z : M.Models ZF) {A b F W : M.Domain}
    (hb : M.mem b A) :
    ∃ τ, Name_d M A τ ∧ ∀ s p, Entry_d M s p τ ↔
      M.mem p A ∧ ∃ x, Check_d M b x s ∧ It_capture_at_d F W x p := by
  obtain_dep ⟨D, domain⟩ := entry_domain_l M Z W
  obtain_dep ⟨S, catalog, names⟩ := check_image_l Z hb D
  let ρ : Env M 3 := ⟨Fin.cases b (Fin.cases F (fun _ => W)), fun _ => b⟩
  let φ : BinarySchema 3 := {
    code := closedₛ it_capture_check_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest }
  have sat s p : φ.denote ρ s p ↔ It_capture_check_d b F W s p :=
    readₛ it_capture_check_sat_l Z.1 ..
  obtain_dep ⟨τ, named, _, rows⟩ := name_comp_l M Z φ ρ A S names
  refine ⟨τ, named, fun s p => (rows s p).trans ⟨?_, ?_⟩⟩
  · rintro ⟨_, hp, h⟩
    exact ⟨hp, (sat s p).mp h⟩
  · rintro ⟨hp, x, cb, hit⟩
    obtain_dep ⟨a, pa, xa⟩ := hit
    have hx := (domain x).mpr ⟨a, xa⟩
    exact ⟨(catalog s).mpr ⟨x, hx, cb⟩, hp, (sat s p).mpr ⟨x, cb, a, pa, xa⟩⟩

/-- 任何实际泛型都在同一名字上给出 4.3.3 的投影求值。
    每个扩张成员都有原地坐标和一个在泛型内的条件作为见证。 -/
theoremₛ it_capture_value_l (Z : M.Models ZF) {A R z b F W τ : M.Domain}
    {H : M.Domain → Prop} (O : Cond_order_d M A R z) (generic : Generic_d M A R z H)
    (hb : H b) (e : M.Domain → (extension_l M Z A R z H).Domain)
    (checks : ∀ x s, Check_d M b x s → Qval_d M A R z H s (e x))
    (name : Name_d M A τ)
    (rows : ∀ s p, Entry_d M s p τ ↔
      M.mem p A ∧ ∃ x, Check_d M b x s ∧ It_capture_at_d F W x p) :
    ∃ Y : (extension_l M Z A R z H).Domain, Qval_d M A R z H τ Y ∧
      ∀ y, (extension_l M Z A R z H).mem y Y ↔
        ∃ x p, H p ∧ It_capture_at_d F W x p ∧ e x = y := by
  obtain_dep ⟨Y, value⟩ := name_value_l (R := R) (z := z) (U := H) name
  refine ⟨Y, value, fun y => (qval_mem_l O Z generic value).trans ⟨?_, ?_⟩⟩
  · rintro ⟨s, p, sp, hp, sy⟩
    obtain_dep ⟨_, x, cb, hit⟩ := (rows s p).mp sp
    exact ⟨x, p, hp, hit, qval_unique_l (checks x s cb) sy⟩
  · rintro ⟨x, p, hp, hit, rfl⟩
    obtain_dep ⟨s, cb, _, _⟩ := zf_check_l M Z (generic.proper b hb).1 x
    exact ⟨s, p, (rows s p).mpr ⟨(generic.proper p hp).1, x, cb, hit⟩, hp, checks x s cb⟩

end YesMetaZFC.SetTheory.LargeCardinal
