import Conjectures.YesMetaSetTheory.SharpHodBackgroundReflectionPullback.CriticalCode
import YesMetaZFC.SetTheory.Definitional.Project.ClosedEnv
import YesMetaZFC.Model.SetTheory.Types.CanonicalSatisfaction
import YesMetaZFC.Model.SetTheory.Internal.Hereditary

/-! # HOD 临界序列在集合层上的内部实数

在指定集合层上以内部程序的规范自然数码作坐标。一次分离构成实数。
实际临界序列图为每个有限公式给出赋值，包括重复和乱序的坐标。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 内部程序把有限坐标表代入正规编号，因而可直接用临界序列图求值。 -/
def HodCriticalNativeCode_d (ω : M.Domain) (q : HodCriticalQuery) (b : M.Domain) : Prop :=
  ∃ (d : Nat) (below : ∀ i : Fin q.indices.length, q.indices.get i < d),
    ∃ a n F k, ∃ v : Fin d → M.Domain,
      Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F k ∧ (∀ i, Num_d i.val (v i)) ∧
      Scompile_d (kp_pair_l (ZF.modelsKP Z)) ω n F k v (q.formula.bind (fun i => .bound ⟨q.indices.get i, below i⟩)) ∧
      Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a b

private theorem hod_critical_indices_bound_l (xs : List Nat) :
    ∃ d : Nat, ∀ i : Fin xs.length, xs.get i < d := by
  induction xs with
  | nil => exact ⟨0, fun i => i.elim0⟩
  | cons a xs ih =>
    obtain ⟨d, bound⟩ := ih
    refine ⟨max (a + 1) d, fun i => Fin.cases ?_ ?_ i⟩
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.le_max_left _ _)
    · intro j
      exact Nat.lt_of_lt_of_le (bound j) (Nat.le_max_right _ _)

theorem HodCriticalNativeCode_d.exists_l {ω : M.Domain} (hw : M.IsOmega ω)
    (q : HodCriticalQuery) : ∃ b, M.mem b ω ∧ HodCriticalNativeCode_d Z ω q b := by
  obtain ⟨d, below⟩ := hod_critical_indices_bound_l q.indices
  let t (i : Fin q.indices.length) : Term d := .bound ⟨q.indices.get i, below i⟩
  have closed : (q.formula.bind t).FreeClosed :=
    (Definitional.Formula.freeClosed_bind_iff_of_closed t (fun _ => rfl) q.formula).mpr q.closed
  obtain_dep ⟨a, n, F, k, v, program, numerals, compile⟩ :=
    source_compile_l (kp_pair_l (ZF.modelsKP Z)) Z hw (q.formula.bind t) closed
  obtain ⟨b, code⟩ := sc_num_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw program
  exact ⟨b, sc_num_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw code, d, below, a, n, F, k, v, program, numerals, compile, code⟩

theorem HodCriticalNativeCode_d.mem_l {ω b : M.Domain} (hw : M.IsOmega ω)
    {q : HodCriticalQuery} (code : HodCriticalNativeCode_d Z ω q b) : M.mem b ω := by
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, canonical⟩ := code
  exact sc_num_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw canonical

/-- 给定集合结构的隶属码，同一原生查询码在实际序列图上的求值读回该结构的公式真值。 -/
theorem sharp4HOD_local_bit_l {ω X G c R b : M.Domain} (hw : M.IsOmega ω)
    {ne : Nonempty {x : M.Domain // M.mem x X}}
    (s : Nat → (rt_model_l X ne).Domain)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω X)
    (orbit : ∀ n a, Num_d n a → Rd_entry_d a (s n).val G)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (q : HodCriticalQuery) (code : HodCriticalNativeCode_d Z ω q b) :
    Sc_sat_d (kp_pair_l (ZF.modelsKP Z)) ω c b G ↔ q.truth s 0 := by
  have mdl := source.1
  obtain_dep ⟨E, space, _⟩ := senv_space_l (kp_pair_l (ZF.modelsKP Z)) Z ω mdl.2.1
  obtain_dep ⟨d, below, a, n, F, k, v, program, numerals, compile, canonical⟩ := code
  let t (i : Fin q.indices.length) : Term d := .bound ⟨q.indices.get i, below i⟩
  let η : Env (rt_model_l X ne) d := ⟨fun i => s i.val, fun _ => s 0⟩
  let ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) mdl.2.1) d := ⟨η.bound, η.free⟩
  have params (i : Fin d) : M.PairMember (kp_pair_l (ZF.modelsKP Z)) (v i) (ρ.bound i).val G :=
    orbit i.val (v i) (numerals i)
  have sat : Sc_sat_d (kp_pair_l (ZF.modelsKP Z)) ω c b G ↔ Formula.satisfies ρ (q.formula.bind t) :=
    (sc_sat_decode_l (kp_pair_l (ZF.modelsKP Z)) Z hw canonical).trans
      ((satisfies_decode_l (kp_pair_l (ZF.modelsKP Z)) Z.1 mdl program space).trans
        (compile X R mdl.2.1 E space G ((space G).mpr fn) ρ params))
  have read : Formula.satisfies η (q.formula.bind t) ↔ q.truth s 0 :=
    (Formula.satisfies_bind η t q.formula).trans
      (Formula.closed_env_l q.formula q.closed (funext fun _ => rfl))
  exact sat.trans ((smem_formula_l (kp_pair_l (ZF.modelsKP Z)) source ne _ η).symm.trans read)

/-- 以实际内部序列作赋值，在自然数上分离出整个集合结构的查询结果。 -/
theorem sharp4HOD_local_real_l {ω X G : M.Domain} (hw : M.IsOmega ω)
    {ne : Nonempty {x : M.Domain // M.mem x X}}
    (s : Nat → (rt_model_l X ne).Domain)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω X)
    (orbit : ∀ n a, Num_d n a → Rd_entry_d a (s n).val G) :
    ∃ D, M.MemberSubset D ω ∧ ∀ q b, HodCriticalNativeCode_d Z ω q b →
      (M.mem b D ↔ q.truth s 0) := by
  obtain_dep ⟨c, R, mdl, member⟩ :=
    smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z (X := X) (ne.elim fun x => ⟨x.val, x.property⟩)
  have source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R := ⟨mdl, member⟩
  obtainₛ D, spec := ⟪b ∈ ω | Sc_sat_d(ω, c, b, G)⟫ using (kp_pair_l (ZF.modelsKP Z))
  refine ⟨D, fun b hb => ((spec b).mp hb).1, fun q b code => ?_⟩
  exact (spec b).trans ((and_iff_right (HodCriticalNativeCode_d.mem_l Z hw code)).trans
    (sharp4HOD_local_bit_l Z hw s fn orbit source q code))

/-- 真值反射到全 HOD 时，内部实数与原宿主码逐查询对应。 -/
theorem sharp4HOD_internal_real_l {ω X G : M.Domain} (hw : M.IsOmega ω)
    {ne : Nonempty {x : M.Domain // M.mem x X}}
    (s : Nat → (rt_model_l X ne).Domain)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω X)
    (orbit : ∀ n a, Num_d n a → Rd_entry_d a (s n).val G)
    (includeHod : (rt_model_l X ne).Domain → (hod_model_l Z).Domain)
    (reflection : Pe_d includeHod)
    (r : Nat → Prop)
    (host : ∀ q : HodCriticalQuery, ∀ k, r q.encode ↔ q.truth (includeHod ∘ s) k) :
    ∃ D, M.MemberSubset D ω ∧
      (∀ q, ∃ b, M.mem b ω ∧ HodCriticalNativeCode_d Z ω q b) ∧
      ∀ q b, HodCriticalNativeCode_d Z ω q b →
        (M.mem b D ↔ r q.encode) ∧
        ∀ k, M.mem b D ↔ q.truth (includeHod ∘ s) k := by
  obtain ⟨D, sub, read⟩ := sharp4HOD_local_real_l Z hw s fn orbit
  refine ⟨D, sub, HodCriticalNativeCode_d.exists_l Z hw, fun q b bit => ?_⟩
  let ρ : Env (rt_model_l X ne) q.indices.length :=
    ⟨fun i => s (q.indices.get i + 0), fun _ => s 0⟩
  have same : q.truth s 0 ↔ q.truth (includeHod ∘ s) 0 := reflection q.formula q.closed ρ
  have equiv := (read q b bit).trans (same.trans (host q 0).symm)
  exact ⟨equiv, fun k => equiv.trans (host q k)⟩

end YesMetaZFC.SetTheory.InnerModel
