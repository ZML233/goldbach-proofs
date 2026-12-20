import YesMetaZFC.Model.Forcing.Functions.Generic
import Conjectures.YesMetaSetTheory.NeemanPrikryBranchGenericOfTail.PrikryBranchFilter

/-! # 分支滤子的茎并名

每个条件给其茎的图条目赋权。沿分支滤子求值时，每个分支前缀都作为
某个被接受条件的茎出现。由此读出茎并名的全部成员。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel Model.Forcing.Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
/-- Neeman 4.6.9 的规范茎并名。每个条件只给自己茎中的图条目赋权。 -/
theoremₛ prikry_stem_union_name_l {P T b : M.Domain} (hb : M.mem b P)
    (stem : ∀ p c C, M.mem p P → KPair_d M p c C → M.mem c T) :
    ∃ τ, Name_d M P τ ∧ ∀ s p, Entry_d M s p τ ↔
      M.mem p P ∧ ∃ a c C, Check_d M b a s ∧ KPair_d M p c C ∧ M.mem a c := by
  obtain ⟨A, entries⟩ := KP.exists_union (ZF.modelsKP Z) T
  obtain ⟨S, checks, names⟩ := check_image_l Z hb A
  let φ : BinarySchema 1 := {
    code := closedₛ .existsE (.existsE (.existsE
      (.conj (check_m (.bound 5) (.bound 2) (.bound 4))
        (.conj (kpair_m (.bound 3) (.bound 1) .newest) (.mem (.bound 2) (.bound 1)))))) }
  let ρ : Env M 1 := ⟨fun _ => b, fun _ => b⟩
  have read s p : φ.denote ρ s p ↔
      ∃ a c C, Check_d M b a s ∧ KPair_d M p c C ∧ M.mem a c := by
    simp only [schema_eval, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      check_sat_l M Z.1, kpair_sat_l M Z.1, Formula.satisfies_mem_iff]
    rfl
  obtain ⟨τ, name, _, weights⟩ := name_comp_l M Z φ ρ P S names
  refine ⟨τ, name, fun s p => (weights s p).trans ?_⟩
  constructor
  · rintro ⟨_, hp, row⟩
    exact ⟨hp, (read s p).mp row⟩
  · rintro ⟨hp, a, c, C, check, code, entry⟩
    have ha := (entries a).mpr ⟨c, stem p c C hp code, entry⟩
    exact ⟨(checks s).mpr ⟨a, ha, check⟩, hp, (read s p).mpr ⟨a, c, C, check, code, entry⟩⟩

/-- 茎并名在实际分支滤子下恰好取该分支的图。右侧逐项给出原模型图条目。 -/
theorem prikry_branch_stem_union_value_l {ω X F T B G P R : M.Domain} {path : M.Domain → Prop}
    (hw : M.IsOmega ω) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F) (pair : PrikryPair_d (kp_pair_l (ZF.modelsKP Z)) ω F T B G)
    (branch : PrikryPath_d F T path) (O : Cond_order_d M P R P)
    (members : ∀ p, M.mem p P ↔ ∃ c C, KPair_d M p c C ∧ PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G c C)
    (generic : Generic_d M P R P (PrikryBranchFilter_d P path)) :
    let H := PrikryBranchFilter_d P path
    ∃ τ h, Qval_d M P R P H τ h ∧
      ∃ e : M.Domain → Name_quot_l M P R P H,
        Function.Injective e ∧
        (∀ a, Gval_d M P R P H a (e a)) ∧
        ∀ x, x ∈ h ↔ ∃ c a, path c ∧ M.mem a c ∧ e a = x := by
  let H := PrikryBranchFilter_d P path
  obtain ⟨b, hb⟩ := generic.inhabited
  have hbP := (generic.proper b hb).1
  have stem p c C (hp : M.mem p P) (code : KPair_d M p c C) : M.mem c T := by
    obtain ⟨d, D, other, hc⟩ := (members p).mp hp
    obtain ⟨dc, DC⟩ := kpair_injective_l M other code
    subst d D
    exact hc.1.2.1 c hc.1.2.2.1
  obtain ⟨τ, name, weights⟩ := prikry_stem_union_name_l Z hbP stem
  obtain ⟨h, value⟩ := name_value_l (R := R) (z := P) (U := H) name
  obtain ⟨e, checks, _, inj⟩ := check_map_l O Z generic hb
  refine ⟨τ, h, value, e, inj,
    (fun a => (gval_check_map_l O Z generic hb e checks a (e a)).mpr rfl), ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨s, p, entry, hp, sx⟩ := (qval_mem_l O Z generic value).mp hx
    obtain ⟨_, a, c, C, check, code, ac⟩ := (weights s p).mp entry
    exact ⟨c, a, (PrikryBranchFilter_d.read_l hp code).1, ac, qval_unique_l (checks a s check) sx⟩
  · rintro ⟨c, a, hc, ac, rfl⟩
    obtain ⟨p, C, hp, code⟩ := (prikry_branch_stems_l Z hw space pair branch members).mpr hc
    obtain ⟨s, check, _, _⟩ := zf_check_l M Z hbP a
    exact (qval_mem_l O Z generic value).mpr
      ⟨s, p, (weights s p).mpr ⟨hp.1, a, c, C, check, code, ac⟩, hp, checks a s check⟩

end YesMetaZFC.SetTheory.LargeCardinal
