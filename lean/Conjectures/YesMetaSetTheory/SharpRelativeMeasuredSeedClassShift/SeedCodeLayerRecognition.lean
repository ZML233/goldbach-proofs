import Conjectures.YesMetaSetTheory.SharpRelativeCodeLongRealization.SeedCodeBlueprintInverse
import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.BlueprintSourceStretch
import YesMetaZFC.SetTheory.InnerModel.Relative.TransitiveRecognition

/-! # 相对原码的长项商坍塌识别 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Relative
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

section FiniteAssignments

variable {ω B α T Δ c X R U : M.Domain} (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
  {nx : Nonempty ((fun X : M.Domain => {x // M.mem x X}) X)} {nu : Nonempty ((fun X : M.Domain => {x // M.mem x X}) U)}
variable (F : Bl_finite_eval_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ) ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)) ((fun X : M.Domain => {x // M.mem x X}) α → ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain))
  (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ))
  (k : qM.model.Domain → ((rt_model_l U nu)).Domain) (ek : Pe_d k)

include ek in
private theoremₛ sharp_seed_code_term_truth_l {n : Nat}
    (φ : Formula 1 n) (closed : φ.FreeClosed) (ts : Fin n → (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) ω B α T)
    (p : (fun X : M.Domain => {x // M.mem x X}) α → ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain) (hp : F.valid (List.ofFn ts) p) :
    Formula.satisfies (image_env_l k
      (⟨qM.term ∘ ts, fun _ => qM.term F.base⟩ : Env qM.model n)) φ ↔
    Formula.satisfies (⟨F.value p ∘ ts, fun _ => F.default⟩ : Env ((rt_model_l X nx)) n) φ := by
  let ρ : Env qM.model n := ⟨qM.term ∘ ts, fun _ => qM.term F.base⟩
  let τ : Env ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)) n := ⟨F.value p ∘ ts, fun _ => F.default⟩
  let η : Env ((rt_model_l X nx)) n := ⟨τ.bound, τ.free⟩
  have truth := qM.truth_l F (source_core_l φ) (source_core_closed_l φ closed) ts hp
  exact (ek φ closed ρ).symm.trans ((source_core_sat_l φ ρ).symm.trans
    (truth.trans ((source_core_sat_l φ τ).trans (smem_formula_l (kp_pair_l (ZF.modelsKP Z)) src nx φ η).symm)))

include F ek in
private theoremₛ sharp_seed_code_collapse_zf_l (trU : M.TransitiveSet U)
    (sourceZF : ((rt_model_l X nx)).Models ZF) : ((rt_model_l U nu)).Models ZF := by
  refine ⟨rt_model_ext_l Z.1 trU nu,
    fun φ hφ => (Structure.satisfiesSentence_iff ((rt_model_l U nu)) φ).mpr (fun free => ?_)⟩
  let ts : Fin 0 → (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) ω B α T := Fin.elim0
  obtain ⟨p, hp⟩ := F.place (List.ofFn ts)
  let ρ : Env qM.model 0 := ⟨qM.term ∘ ts, fun _ => qM.term F.base⟩
  let τ : Env ((rt_model_l X nx)) 0 := ⟨F.value p ∘ ts, fun _ => F.default⟩
  let η : Env ((rt_model_l U nu)) 0 := image_env_l k ρ
  have sourceSat : Formula.satisfies τ φ.formula := by
    have h := (Structure.satisfiesSentence_iff ((rt_model_l X nx)) φ).mp (sourceZF.2 φ hφ) τ.free
    exact (Formula.closed_env_l φ.formula φ.freeClosed
      (η := τ) (funext fun i => Fin.elim0 i)).mp h
  have transfer : Formula.satisfies η φ.formula ↔ Formula.satisfies τ φ.formula :=
    sharp_seed_code_term_truth_l Z src (nx := nx) (nu := nu) F qM k ek φ.formula φ.freeClosed ts p hp
  exact (Formula.closed_env_l φ.formula φ.freeClosed
    (ρ := η) (η := ⟨Fin.elim0, free⟩)
    (funext fun i => Fin.elim0 i)).mp (transfer.mpr sourceSat)

include ek in
private theoremₛ sharp_seed_code_collapse_member_l
    (sourceKP : ((rt_model_l X nx)).Models KP) (targetKP : ((rt_model_l U nu)).Models KP)
    (s : ((rt_model_l X nx)).Domain) (seedRead : ∀ p, F.value p F.base = s)
    (everySource : ∀ x : ((rt_model_l X nx)).Domain, La_d s x)
    (onto : Function.Surjective k) (x : ((rt_model_l U nu)).Domain) :
    La_d (k (qM.term F.base)) x := by
  obtain ⟨q, rfl⟩ := onto x
  obtain ⟨t, rfl⟩ := qM.onto q
  let ts : Fin 2 → (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) ω B α T := Fin.cases F.base (fun _ => t)
  obtain ⟨p, hp⟩ := F.place (List.ofFn ts)
  let φ : Formula 1 2 := la_m (.bound 0) (.bound 1)
  have closed : φ.FreeClosed := la_m_freeClosed _ _ rfl rfl
  let ρ : Env qM.model 2 := ⟨qM.term ∘ ts, fun _ => qM.term F.base⟩
  let τ : Env ((rt_model_l X nx)) 2 := ⟨F.value p ∘ ts, fun _ => F.default⟩
  let η : Env ((rt_model_l U nu)) 2 := image_env_l k ρ
  have sourceTruth : Formula.satisfies τ φ ↔ La_d (τ.bound 0) (τ.bound 1) :=
    la_sat_l (M := ((rt_model_l X nx))) sourceKP τ (.bound 0) (.bound 1)
  have targetTruth : Formula.satisfies η φ ↔ La_d (η.bound 0) (η.bound 1) :=
    la_sat_l (M := ((rt_model_l U nu))) targetKP η (.bound 0) (.bound 1)
  let sourcePoint : ((rt_model_l X nx)).Domain := F.value p t
  have seedSlot : τ.bound 0 = s := seedRead p
  have pointSlot : τ.bound 1 = sourcePoint := rfl
  have sourceMember : La_d (M := ((rt_model_l X nx))) (τ.bound 0) (τ.bound 1) := by
    rw [seedSlot, pointSlot]
    exact everySource sourcePoint
  have transfer : Formula.satisfies η φ ↔ Formula.satisfies τ φ :=
    sharp_seed_code_term_truth_l Z src (nx := nx) (nu := nu) F qM k ek φ closed ts p hp
  exact targetTruth.mp (transfer.mpr (sourceTruth.mpr sourceMember))

end FiniteAssignments

/-- 原码的有限赋值把源相对层内部的 ZF 和「每个集合由指定种子构造」
    传到原长项商的同一传递坍塌。其准确序数截口因而识别出坍塌的整个载体。 -/
theoremₛ sharp_seed_code_collapse_recognition_l
    {ω θ κ α B H E c X R C S T D L J Cf Qf S₀ P Tf A Ff W G seedSet Δ U : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (oa : M.IsOrdinal α)
    (cover : M.MemberSubset ω θ)
    (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T D L)
    (BX : M.MemberSubset B X) (κX : M.MemberSubset κ X) (HX : M.MemberSubset H X)
    (cap : M.MemberSubset H κ)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B B Cf Qf S₀ P Tf J A Ff)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G Qf W)
    (read : SharpSeedCodeReads_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H J G)
    (bits : ∀ j, M.mem j Δ ↔ M.mem j J ∧ Sharp_seed_task_bit_d (kp_pair_l (ZF.modelsKP Z)) ω G j)
    (witness : Bl_witness_d (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1))
    (sourceHeight : ∀ x, M.mem x κ ↔ M.mem x X ∧ M.IsOrdinal x)
    (sourceLayer : Relative.Ja_value_d seedSet κ X)
    {nx : Nonempty ((fun X : M.Domain => {x // M.mem x X}) X)} (sourceZF : (rt_model_l X nx).Models ZF)
    (seedB : M.mem seedSet B)
    (trU : M.TransitiveSet U) (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ))
    {nu : Nonempty ((fun X : M.Domain => {x // M.mem x X}) U)} (k : qM.model.Domain → (rt_model_l U nu).Domain)
    (ek : Pe_d k) (onto : Function.Surjective k)
    (seedValue : (k (qM.term (.gen (.inl ⟨seedSet, seedB⟩)))).val = seedSet) :
    (rt_model_l U nu).Models ZF ∧
    ∃ δ, M.IsOrdinal δ ∧ (∀ a, M.mem a δ ↔ M.mem a U ∧ M.IsOrdinal a) ∧
      Relative.Ja_value_d seedSet δ U := by
  obtain_dep ⟨Δ', bits', bp, ind⟩ :=
    sharp_seed_blueprint_of_code_graph_l Z hw family graph read cover en inc
  have same : Δ' = Δ :=
    Z.1.eq_of_same_members Δ' Δ (fun a => (bits' a).trans (bits a).symm)
  subst Δ'
  let base : (fun ω B α T : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) ω B α T := .gen (.inl ⟨seedSet, seedB⟩)
  let Source := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1
  let Eval : Bl_finite_eval_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ) Source ((fun X : M.Domain => {x // M.mem x X}) α → Source.Domain) :=
    bl_finite_source_l Z src tr weak BX HX hw oa ord κX cap ind family bp cover en inc witness base
  let N := rt_model_l U nu
  let s : (rt_model_l X nx).Domain := ⟨seedSet, BX seedSet seedB⟩
  have everySource (x : (rt_model_l X nx).Domain) : La_d s x :=
    ((ja_level_class_l Z tr nx sourceZF s ord sourceHeight sourceLayer).2 x).mp x.property
  have seedRead (p : (fun X : M.Domain => {x // M.mem x X}) α → Source.Domain) : Eval.value p Eval.base = s := by
    apply Subtype.ext
    change (bl_value_l Z src weak BX hw p base).val = seedSet
    exact bl_value_spec_l Z src weak BX hw p base
  have zU : N.Models ZF :=
    sharp_seed_code_collapse_zf_l Z src (nx := nx) (nu := nu) Eval qM k ek trU sourceZF
  let sU : N.Domain := k (qM.term base)
  have everyTarget (x : N.Domain) : La_d sU x :=
    sharp_seed_code_collapse_member_l Z src (nx := nx) (nu := nu) Eval qM k ek
      (ZF.modelsKP sourceZF) (ZF.modelsKP zU) s seedRead everySource onto x
  obtain ⟨δ, Y, oδ, cut, layer, recognized⟩ :=
    ja_transitive_recognition_l Z trU nu zU sU
  have eq : Y = U := recognized.mpr everyTarget
  rw [show sU.val = seedSet from seedValue, eq] at layer
  exact ⟨zU, δ, oδ, cut, layer⟩

end YesMetaZFC.SetTheory.InnerModel
