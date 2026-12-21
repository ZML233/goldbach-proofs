import Conjectures.YesMetaSetTheory.SharpHodEmbeddingBackgroundCriticalReal.InternalCode
import YesMetaZFC.Model.SetTheory.Internal.WellFoundedSyntax

/-! # 全部原生程序上的 HOD 临界序列实数

良基背景将实际程序的有限变量号读回宿主自然数。用同一公式在每个反射截段
解释该程序，因而规范读回覆盖原来分离所得实数的每个成员。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 一个合法的原生码及其在传递集合隶属结构上的同一宿主查询。 -/
def HodCriticalDecodedCode_d (ω : M.Domain) (q : HodCriticalQuery) (b : M.Domain) : Prop :=
  (∃ a, Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a b) ∧
  ∀ {X G c R : M.Domain} {ne : Nonempty {x : M.Domain // M.mem x X}},
    M.TransitiveSet X → ∀ t : Nat → (rt_model_l X ne).Domain,
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω X →
      (∀ n a, Num_d n a → Rd_entry_d a (t n).val G) →
      Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → (Sc_sat_d (kp_pair_l (ZF.modelsKP Z)) ω c b G ↔ q.truth t 0)

/-- 给定实际解码，选择一次有限查询，供所有传递截段共同解释同一个程序。 -/
theorem HodCriticalDecodedCode_d.of_decode_l {ω a b : M.Domain} (hw : M.IsOmega ω)
    (wf : WellFounded M.mem) (code : Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a b) :
    ∃ q, HodCriticalDecodedCode_d Z ω q b := by
  have form : ∃ n F k, Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F k := by
    obtain_dep ⟨n, F, k, _, _, h, _, _⟩ := code
    exact ⟨n, F, k, h⟩
  obtain ⟨n, F, k, form⟩ := form
  obtain_dep ⟨d, v, φ, _, vw, closed, read⟩ :=
    sfm_decompile_l Z wf hw form.2.1 form.2.2
  have standard (i : Fin d) : ∃ k : Nat, Num_d k (v i) :=
    std_of_acc_l (ZF.modelsKP Z) hw (wf.apply (v i)) (vw i)
  obtain_dep ⟨idx, numerals⟩ := Classical.axiomOfChoice standard
  let coords := List.ofFn idx
  have length : coords.length = d := List.length_ofFn
  let slot : Fin d → Fin coords.length := Fin.cast length.symm
  let p (i : Fin d) : Term coords.length := .bound (slot i)
  let q : HodCriticalQuery :=
    ⟨coords, φ.bind p, (Definitional.Formula.freeClosed_bind_iff_of_closed p (fun _ => rfl) φ).mpr closed⟩
  have coordinate (i : Fin d) : q.indices.get (slot i) = idx i := by
    change (List.ofFn idx).get (slot i) = idx i
    simp only [List.get_eq_getElem, List.getElem_ofFn] <;> rfl
  refine ⟨q, ⟨a, code⟩, ?_⟩
  intro X G c R ne tr t graph orbit source
  obtain_dep ⟨E, space, _⟩ := senv_space_l (kp_pair_l (ZF.modelsKP Z)) Z ω source.1.2.1
  let η : Env (rt_model_l X ne) d := ⟨fun i => t (idx i), fun _ => t 0⟩
  let ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.1.2.1) d := ⟨η.bound, η.free⟩
  have rows (i : Fin d) : M.PairMember (kp_pair_l (ZF.modelsKP Z)) (v i) (ρ.bound i).val G :=
    orbit (idx i) (v i) (numerals i)
  have sat : Sc_sat_d (kp_pair_l (ZF.modelsKP Z)) ω c b G ↔ Formula.satisfies ρ φ :=
    (sc_sat_decode_l (kp_pair_l (ZF.modelsKP Z)) Z hw code).trans
      ((satisfies_decode_l (kp_pair_l (ZF.modelsKP Z)) Z.1 source.1 form space).trans
        (read X R E c G source.1 (rf_ext_mem_l (kp_pair_l (ZF.modelsKP Z)) Z.1 tr source) space ((space G).mpr graph) ρ rows))
  let τ : Env (rt_model_l X ne) coords.length :=
    ⟨fun i => t (q.indices.get i + 0), fun _ => t 0⟩
  have query : q.truth t 0 ↔ Formula.satisfies η φ := by
    change Formula.satisfies τ (φ.bind p) ↔ _
    refine (Formula.satisfies_bind τ p φ).trans (Formula.closed_env_l φ closed ?_)
    funext i
    change t (q.indices.get (slot i) + 0) = t (idx i)
    simp only [coordinate i, Nat.add_zero]
  exact sat.trans ((smem_formula_l (kp_pair_l (ZF.modelsKP Z)) source ne φ η).symm.trans query.symm)

/-- 全部成员都由实际可解码程序在全 HOD 中的真值刻画。 -/
def HodCriticalCanonicalReal_d (ω D : M.Domain) (s : Nat → ((hod_model_l Z)).Domain) : Prop :=
  ∀ b, M.mem b D ↔ ∃ q, HodCriticalDecodedCode_d Z ω q b ∧ q.truth s 0

theorem HodCriticalCanonicalReal_d.eq_l {ω D E : M.Domain} {s : Nat → ((hod_model_l Z)).Domain}
    (hD : HodCriticalCanonicalReal_d Z ω D s) (hE : HodCriticalCanonicalReal_d Z ω E s) :
    D = E :=
  Z.1.eq_of_same_members D E (fun b => (hD b).trans (hE b).symm)

/-- 在已经给定分离结果时，直接读回原生呈示及实际实数的全部成员。 -/
theorem sharp4HOD_reflected_canonical_of_separation_l {ω X G c R D : M.Domain} (hw : M.IsOmega ω)
    (wf : WellFounded M.mem) (tr : M.TransitiveSet X)
    {ne : Nonempty {x : M.Domain // M.mem x X}}
    (t : Nat → (rt_model_l X ne).Domain) (s : Nat → ((hod_model_l Z)).Domain)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω X)
    (orbit : ∀ n a, Num_d n a → Rd_entry_d a (t n).val G)
    (reflect : ∀ q : HodCriticalQuery, q.truth t 0 ↔ q.truth s 0)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (spec : ∀ b, M.mem b D ↔ M.mem b ω ∧ Sc_sat_d (kp_pair_l (ZF.modelsKP Z)) ω c b G) :
    M.MemberSubset D ω ∧
      (∀ q b, HodCriticalNativeCode_d Z ω q b → (M.mem b D ↔ q.truth s 0)) ∧
      HodCriticalCanonicalReal_d Z ω D s := by
  refine ⟨fun b hb => ((spec b).mp hb).1, ?_, ?_⟩
  · intro q b code
    exact (spec b).trans ((and_iff_right (HodCriticalNativeCode_d.mem_l Z hw code)).trans
      ((sharp4HOD_local_bit_l Z hw t graph orbit source q code).trans (reflect q)))
  · intro b
    constructor
    · intro hb
      have sat := ((spec b).mp hb).2
      obtain ⟨a, ha⟩ : ∃ a, Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a b := by
        obtain ⟨a, ha, _⟩ := sat
        exact ⟨a, ha⟩
      obtain ⟨q, code⟩ := HodCriticalDecodedCode_d.of_decode_l Z hw wf ha
      exact ⟨q, code, (reflect q).mp ((code.2 tr t graph orbit source).mp sat)⟩
    · rintro ⟨q, code, truth⟩
      obtain ⟨a, ha⟩ := code.1
      exact (spec b).mpr ⟨sc_num_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw ha,
        (code.2 tr t graph orbit source).mpr ((reflect q).mpr truth)⟩

/-- 用原来的统一满足公式作一次分离，同时读回原生呈示和实际实数的每一位。 -/
theorem sharp4HOD_reflected_canonical_real_l {ω X G : M.Domain} (hw : M.IsOmega ω)
    (wf : WellFounded M.mem) (tr : M.TransitiveSet X)
    {ne : Nonempty {x : M.Domain // M.mem x X}}
    (t : Nat → (rt_model_l X ne).Domain) (s : Nat → ((hod_model_l Z)).Domain)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω X)
    (orbit : ∀ n a, Num_d n a → Rd_entry_d a (t n).val G)
    (reflect : ∀ q : HodCriticalQuery, q.truth t 0 ↔ q.truth s 0) :
    ∃ D, M.MemberSubset D ω ∧
      (∀ q b, HodCriticalNativeCode_d Z ω q b → (M.mem b D ↔ q.truth s 0)) ∧
      HodCriticalCanonicalReal_d Z ω D s := by
  obtain_dep ⟨c, R, mdl, member⟩ :=
    smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z (X := X) (ne.elim fun x => ⟨x.val, x.property⟩)
  have source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R := ⟨mdl, member⟩
  obtainₛ D, spec := ⟪b ∈ ω | Sc_sat_d(ω, c, b, G)⟫ using (kp_pair_l (ZF.modelsKP Z))
  exact ⟨D, sharp4HOD_reflected_canonical_of_separation_l Z hw wf tr t s graph orbit reflect source spec⟩

end YesMetaZFC.SetTheory.InnerModel
