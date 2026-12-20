import YesMetaZFC.Model.Forcing.Functions.Cover
import YesMetaZFC.Model.Forcing.Truth.ClosedTruth
import Conjectures.YesMetaSetTheory.NeemanPrikryStemBound.PrikryStemUnion

/-! # 茎并名集中界的地模型读回

将分支图落在指定旧集合中的部分限制于另一个旧集合。真值定理给出滤子中的
实际条件。该条件以下任一子树的相应图条目满足同一旧集合界。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel Model.Forcing.Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
private theorem prikry_cover_weight_l {P R b τ s t p a A W : M.Domain}
    (O : Cond_order_d M P R P) (hb : M.mem b P)
    (name : Name_d M P τ) (checkA : Check_d M b A s) (checkW : Check_d M b W t)
    (hp : Below_d M P R P p b)
    (coverage : Forces_d M P R P cover_body_m (cover_env_l τ s t) p)
    (weight : ∃ v, Check_d M b a v ∧ Entry_d M v p τ) (ha : M.mem a A) : M.mem a W := by
  obtain ⟨v, check, row⟩ := weight
  let η := (cover_env_l τ s t).push v
  have ns := check_name_l M (check_range_l M Z) hb checkA
  have nt := check_name_l M (check_range_l M Z) hb checkW
  have nv := check_name_l M (check_range_l M Z) hb check
  have names (w : Term 4) : Name_d M P (w.eval η) := by
    cases w with
    | free _ => exact name
    | bound i => exact Fin.cases nv (Fin.cases nt (Fin.cases ns (fun _ => name))) i
  let first : Formula 1 4 := .mem .newest (.bound 3)
  let second : Formula 1 4 := .mem .newest (.bound 2)
  let last : Formula 1 4 := .mem .newest (.bound 1)
  have applyForce {φ ψ : Formula 1 4} (imp : Forces_d M P R P (.imp φ ψ) η p)
      (hyp : Forces_d M P R P φ η p) : Forces_d M P R P ψ η p :=
    forces_mp_l Z.1 (forces_regular_l O Z φ η names).1
      (forces_regular_l O Z ψ η names) hp.1 hp.2.1 imp hyp
  have all := (forces_all_l Z.1 (.imp first (.imp second last)) (cover_env_l τ s t) p).mp
    coverage v nv
  have firstMem : Mem_force_d M P R P p v τ :=
    mem_force_entry_l O Z hp.1 nv hp.1 row (O.refl p hp.1)
  have secondMem : Mem_force_d M P R P p v s :=
    check_mem_force_l O Z hb check checkA hp.1 hp.2.2 ha
  have result := applyForce (applyForce all
    ((forces_mem_l Z.1 .newest (.bound 3) η p).mpr firstMem))
    ((forces_mem_l Z.1 .newest (.bound 2) η p).mpr secondMem)
  exact check_mem_reflect_l O Z hb check checkW hp
    ((forces_mem_l Z.1 .newest (.bound 1) η p).mp result)

/-- §4.6.9。若分支茎中属于旧集合 A 的图条目都属于 W，滤子内有一个
    条件，其下每个条件树中的全部节点满足这个地模型界。A 可取指定有限
    前缀之后的图条目，W 可取其在某个低秩段中的部分。 -/
theorem prikry_branch_stem_bound_l {ω X F T B G P R A W : M.Domain}
    {path : M.Domain → Prop} (hw : M.IsOmega ω) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F)
    (pair : PrikryPair_d (kp_pair_l (ZF.modelsKP Z)) ω F T B G) (branch : PrikryPath_d F T path)
    (O : Cond_order_d M P R P)
    (members : ∀ p, M.mem p P ↔ ∃ c C, KPair_d M p c C ∧ PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G c C)
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p P ∧ M.mem q P ∧ PrikryLe_d p q)
    (generic : Generic_d M P R P (PrikryBranchFilter_d P path))
    (bound : ∀ c a, path c → M.mem a c → M.mem a A → M.mem a W) :
    ∃ p, PrikryBranchFilter_d P path p ∧
      ∀ q c C, Below_d M P R P q p → KPair_d M q c C →
        ∀ s, M.mem s C → ∀ a, M.mem a s → M.mem a A → M.mem a W := by
  let H := PrikryBranchFilter_d P path
  let E := extension_l M Z P R P H
  obtain ⟨b, hb⟩ := generic.inhabited
  have hbP := (generic.proper b hb).1
  have recover p c C (hp : M.mem p P) (code : KPair_d M p c C) :
      PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G c C := by
    obtain ⟨d, D, other, condition⟩ := (members p).mp hp
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M other code
    exact condition
  obtain ⟨τ, name, weights⟩ := prikry_stem_union_name_l Z (T := T) hbP
    (fun p c C hp code => (recover p c C hp code).1.2.1 c (recover p c C hp code).1.2.2.1)
  obtain ⟨h, value⟩ := name_value_l (R := R) (z := P) (U := H) name
  obtain ⟨e, checks, full, inj⟩ := check_map_l O Z generic hb
  obtain ⟨s, checkA, ns, _⟩ := zf_check_l M Z hbP A
  obtain ⟨t, checkW, nt, _⟩ := zf_check_l M Z hbP W
  let ρ := cover_env_l τ s t
  let η : Env E 3 := cover_env_l h (e A) (e W)
  have values i : Qval_d M P R P H (ρ.bound i) (η.bound i) :=
    Fin.cases (checks W t checkW) (Fin.cases (checks A s checkA) (fun _ => value)) i
  have bounded : Formula.satisfies η cover_body_m := by
    simp only [cover_body_m, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_mem_iff]
    change ∀ y, y ∈ h → y ∈ e A → y ∈ e W
    intro y hy hA
    obtain ⟨u, q, row, hq, uv⟩ := (qval_mem_l O Z generic value).mp hy
    obtain ⟨_, a, c, C, check, code, ac⟩ := (weights u q).mp row
    have ey := qval_unique_l (checks a u check) uv
    obtain ⟨a', inA, ea'⟩ := (full A y).mp hA
    have eq := inj (ea'.trans ey.symm)
    exact (full W y).mpr ⟨a, bound c a (PrikryBranchFilter_d.read_l hq code).1 ac (eq ▸ inA), ey⟩
  obtain ⟨p₀, hp₀, force₀⟩ :=
    (forcing_closed_truth_l Z O generic cover_body_m cover_body_closed_l ρ η values).mpr bounded
  obtain ⟨p, hp, before₀, beforeB⟩ := generic.directed p₀ b hp₀ hb
  have proper := generic.proper p hp
  have p₀P := (generic.proper p₀ hp₀).1
  have names i : Name_d M P (ρ.bound i) := Fin.cases nt (Fin.cases ns (fun _ => name)) i
  have lower := (forces_closed_regular_l O Z cover_body_m cover_body_closed_l ρ names).1
  have forceP := lower p₀ p p₀P ⟨proper.1, proper.2, before₀⟩ force₀
  have stemBound q c C (qp : Below_d M P R P q p) (code : KPair_d M q c C)
      (a : M.Domain) (ac : M.mem a c) (inA : M.mem a A) : M.mem a W := by
    have qb := below_trans_l O hbP qp ⟨proper.1, proper.2, beforeB⟩
    obtain ⟨v, check, _, _⟩ := zf_check_l M Z hbP a
    exact prikry_cover_weight_l Z O hbP name checkA checkW qb
      (lower p q proper.1 qp forceP) ⟨v, check, (weights v q).mpr ⟨qp.1, a, c, C, check, code, ac⟩⟩ inA
  refine ⟨p, hp, fun q c C qp qc s hs a ha hA => ?_⟩
  have condition := recover q c C qp.1 qc
  rcases condition.1.2.2.2 s hs with cs | sc
  · obtain ⟨D, cone, cut⟩ := condition.cone_l (kp_pair_l (ZF.modelsKP Z)) Z hw space hs cs
    obtain ⟨r, code⟩ := ((kp_pair_l (ZF.modelsKP Z))).total s D
    have hr := (members r).mpr ⟨s, D, code, cone⟩
    have rq := (order r q).mpr ⟨hr, qp.1, s, D, c, C, code, qc, cs, fun x hx => ((cut x).mp hx).1⟩
    have positive : r ≠ P := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ hr)
    exact stemBound r s D (below_trans_l O proper.1 ⟨hr, positive, rq⟩ qp) code a ha hA
  · exact stemBound q c C qp qc a (sc a ha) hA

end YesMetaZFC.SetTheory.LargeCardinal
