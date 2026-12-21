import Conjectures.YesMetaSetTheory.PredicateHullSharedFirstMasterCode.PredicateDefSuccessor
import YesMetaZFC.Model.SetTheory.Reflection.SkolemImage
import YesMetaZFC.Model.SetTheory.TransitiveImage

/-! # 带谓词 Def 后继的内部真值输运

公式码及参数图按模型自己的有限性回拉。由原司寇伦见证的真值输运，
同一个内部公式定义的子集可通过满成员嵌入双向识别。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Model.Forcing.Internal
universe u v

private theoremₛ jpdef_subset_witness_l {M : Structure.{u}} {C : OrderedPairConvention}
    {I : C.Interpretation M} {ω U T Y : M.Domain} (hy : Jpdef_subset_d I ω U T Y)
    (someMember : ∃ x, M.mem x Y) :
    ∃ c R a i u s n l F r, Spred_d I c U T R ∧ Sformula_d I ω a l F r ∧
      M.mem i ω ∧ M.mem u U ∧ M.mem n ω ∧ M.IsSetFunctionFromTo I s n U ∧
      ∀ x, M.mem x U → (M.mem x Y ↔ Ssk_wit_d I ω c U u a i s x) := by
  obtain ⟨x, hx⟩ := someMember
  rcases hy.2 with empty | ⟨c, R, a, i, u, s, spec, ⟨l, F, r, code⟩, hi, hu, cut⟩
  · exact (empty x hx).elim
  · obtain ⟨n, _, _, hn, fs, _⟩ := (cut x (hy.1 x hx)).mp hx
    exact ⟨c, R, a, i, u, s, n, l, F, r, spec, code, hi, hu, hn, fs, cut⟩

variable {M : Structure.{u}} {N : Structure.{v}}
variable (Z : M.Models ZF) (W : N.Models ZF)

private theoremₛ jpdef_spred_unique_l {U T c R d S : N.Domain}
    (h : Spred_d ((kp_pair_l (ZF.modelsKP W))) c U T R) (g : Spred_d ((kp_pair_l (ZF.modelsKP W))) d U T S) : c = d ∧ R = S := by
  have eq : R = S := Structure.IsSetRelation.eq_of_pairMember_iff W.1
    h.1.2.2.1 g.1.2.2.1 (fun a b => (h.2.2 a b).trans (g.2.2 a b).symm)
  exact ⟨kpair_unique_l N W.1 h.1.1 (eq.symm ▸ g.1.1), eq⟩

variable (e : M.Domain → N.Domain) (inj : Function.Injective e)
variable (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
include inj full

private theoremₛ jpdef_spred_image_l {U T c R : M.Domain} (h : Spred_d ((kp_pair_l (ZF.modelsKP Z))) c U T R) :
    Spred_d ((kp_pair_l (ZF.modelsKP W))) (e c) (e U) (e T) (e R) := by
  have mem {x y : M.Domain} : N.mem (e x) (e y) ↔ M.mem x y := image_member_l e inj full
  have edge := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) W.1
  refine ⟨image_smdl_l e inj full (ZF.modelsKP Z) (ZF.modelsKP W) h.1,
    KP.kp_sub_image_l e full h.2.1, fun x y => ?_⟩
  have test (a b : M.Domain) : N.PairMember ((kp_pair_l (ZF.modelsKP W))) (e a) (e b) (e R) ↔
      N.mem (e a) (e U) ∧ N.mem (e b) (e U) ∧
        (N.mem (e a) (e b) ∨ e a = e b ∧ N.mem (e a) (e T)) := by
    have eq : a = b ↔ e a = e b := ⟨congrArg e, fun equal => inj equal⟩
    exact (edge a b R).symm.trans ((h.2.2 a b).trans
      (and_congr mem.symm (and_congr mem.symm (or_congr mem.symm (and_congr eq mem.symm)))))
  constructor
  · intro xy
    obtain_dep ⟨a, b, ab, rfl, rfl⟩ := (image_entries_l e full h.1.2.2.1 x y).mp xy
    exact (test a b).mp ((edge a b R).mp ab)
  · rintro ⟨xu, yu, xy⟩
    obtain ⟨a, au, rfl⟩ := (full U x).mp xu
    obtain ⟨b, bu, rfl⟩ := (full U y).mp yu
    exact (test a b).mpr ⟨mem.mpr au, mem.mpr bu, xy⟩

private theoremₛ jpdef_subset_push_l {ω U T Y : M.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (hy : Jpdef_subset_d ((kp_pair_l (ZF.modelsKP Z))) ω U T Y) :
    Jpdef_subset_d ((kp_pair_l (ZF.modelsKP W))) (e ω) (e U) (e T) (e Y) := by
  classical
  have mem {x y : M.Domain} : N.mem (e x) (e y) ↔ M.mem x y := image_member_l e inj full
  refine ⟨KP.kp_sub_image_l e full hy.1, ?_⟩
  by_cases someMember : ∃ x, M.mem x Y
  · obtain ⟨c, R, a, i, u, s, n, l, F, r, spec, code, hi, hu, hn, fs, cut⟩ :=
      jpdef_subset_witness_l hy someMember
    have code' : Sformula_d ((kp_pair_l (ZF.modelsKP W))) (e ω) (e a) (e l) (e F) (e r) :=
      ⟨image_kpair_l e full code.1, (image_sfm_l e inj full Z W hw hw').mp code.2.1, mem.mpr code.2.2⟩
    refine Or.inr ⟨e c, e R, e a, e i, e u, e s, jpdef_spred_image_l Z W e inj full spec,
      ⟨e l, e F, e r, code'⟩, mem.mpr hi, mem.mpr hu, ?_⟩
    intro x xu
    obtain ⟨y, yu, rfl⟩ := (full U x).mp xu
    exact mem.trans ((cut y yu).trans (image_ssk_wit_l e inj full Z W hw hw' spec.1 hu code hi hn fs yu))
  · exact Or.inl fun x hx => (full Y x).mp hx |>.elim fun y hy => someMember ⟨y, hy.1⟩

private theoremₛ jpdef_subset_pull_l {ω U T : M.Domain} {Y : N.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (mark : M.MemberSubset T U)
    (hy : Jpdef_subset_d ((kp_pair_l (ZF.modelsKP W))) (e ω) (e U) (e T) Y) :
    ∃ X, Jpdef_subset_d ((kp_pair_l (ZF.modelsKP Z))) ω U T X ∧ e X = Y := by
  classical
  have mem {x y : M.Domain} : N.mem (e x) (e y) ↔ M.mem x y := image_member_l e inj full
  by_cases someMember : ∃ x, N.mem x Y
  · obtain ⟨c', R', a', i', u', s', n', l', F', r', spec', code', hi', hu', hn', fs', cut'⟩ :=
      jpdef_subset_witness_l hy someMember
    obtain ⟨u, hu, rfl⟩ := (full U u').mp hu'
    obtain ⟨i, hi, rfl⟩ := (full ω i').mp hi'
    obtain ⟨c, R, spec⟩ := spred_exists_l ((kp_pair_l (ZF.modelsKP Z))) Z ⟨u, hu⟩ mark
    obtain ⟨rfl, rfl⟩ := jpdef_spred_unique_l W (jpdef_spred_image_l Z W e inj full spec) spec'
    obtain ⟨C, codes⟩ := scode_exists_l ((kp_pair_l (ZF.modelsKP Z))) Z hw
    have codes' := YesMetaZFC.SetTheory.Internal.image_scode_l e inj full Z W hw hw' codes
    obtain ⟨a, ac, rfl⟩ := (full C a').mp ((codes' a').mpr ⟨l', F', r', code'⟩)
    obtain ⟨l, F, r, code⟩ := (codes a).mp ac
    obtain ⟨n, s, hn, fs, rfl, rfl⟩ := image_finite_function_pull_l Z W e inj full hw hw' hn' fs'
    have truth (x : M.Domain) (xu : M.mem x U) :
        N.mem (e x) Y ↔ Ssk_wit_d ((kp_pair_l (ZF.modelsKP Z))) ω c U u a i s x :=
      (cut' (e x) (mem.mpr xu)).trans (image_ssk_wit_l e inj full Z W hw hw' spec.1 hu code hi hn fs xu).symm
    obtainₛ X, cut := ⟪x ∈ U | Ssk_wit_d(ω, c, U, u, a, i, s, x)⟫ using ((kp_pair_l (ZF.modelsKP Z)))
    have defined (x : M.Domain) (xu : M.mem x U) : M.mem x X ↔ Ssk_wit_d ((kp_pair_l (ZF.modelsKP Z))) ω c U u a i s x :=
      (cut x).trans (and_iff_right xu)
    refine ⟨X, ⟨fun x hx => ((cut x).mp hx).1,
      Or.inr ⟨c, R, a, i, u, s, spec, ⟨l, F, r, code⟩, hi, hu, defined⟩⟩, ?_⟩
    apply W.1.eq_of_same_members
    intro y
    constructor
    · intro yX
      obtain ⟨x, hx, rfl⟩ := (full X y).mp yX
      have xu := ((cut x).mp hx).1
      exact (truth x xu).mpr ((defined x xu).mp hx)
    · intro yY
      obtain ⟨x, xu, rfl⟩ := (full U y).mp (hy.1 y yY)
      exact mem.mpr ((defined x xu).mpr ((truth x xu).mp yY))
  · obtain ⟨X, empty⟩ := KP.exists_empty (ZF.modelsKP Z)
    refine ⟨X, ⟨fun x hx => (empty x hx).elim, Or.inl empty⟩, W.1.eq_of_same_members _ _ fun y => ?_⟩
    exact ⟨fun h => (full X y).mp h |>.elim fun x hx => (empty x hx.1).elim,
      fun h => (someMember ⟨y, h⟩).elim⟩

/-- 满成员嵌入保持实际带谓词 Def 后继，包括非标准公式和参数图。 -/
theoremₛ jpdef_step_full_image_zf_l {ω U T D : M.Domain} (hw : M.IsOmega ω)
    (mark : M.MemberSubset T U) (step : Jpdef_step_d ((kp_pair_l (ZF.modelsKP Z))) ω U T D) :
    Jpdef_step_d ((kp_pair_l (ZF.modelsKP W))) (e ω) (e U) (e T) (e D) := by
  obtain ⟨ω', hw'⟩ := ZF.exists_omega W
  have imageOmega : N.IsOmega (e ω) := (KP.kp_omega_image_eq_l (ZF.modelsKP Z) (ZF.modelsKP W) e inj full hw hw').symm ▸ hw'
  intro y
  constructor
  · intro hy
    obtain ⟨Y, hY, rfl⟩ := (full D y).mp hy
    exact jpdef_subset_push_l Z W e inj full hw imageOmega ((step Y).mp hY)
  · intro hy
    obtain ⟨Y, hY, eq⟩ := jpdef_subset_pull_l Z W e inj full hw imageOmega mark hy
    exact (full D y).mpr ⟨Y, (step Y).mpr hY, eq⟩

end YesMetaZFC.SetTheory.InnerModel
