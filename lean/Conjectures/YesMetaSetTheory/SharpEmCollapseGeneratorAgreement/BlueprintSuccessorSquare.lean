import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.BlueprintStretchMap
import YesMetaZFC.SetTheory.KP.Ordinal

/-! # 同一 EM 蓝图的初段包含与后继移位交换 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {ω B T α β γ : M.Domain}

private theorem bl_rename_comp_l (f : (fun α : M.Domain => {x // M.mem x α}) α → (fun α : M.Domain => {x // M.mem x α}) β) (g : (fun α : M.Domain => {x // M.mem x α}) β → (fun α : M.Domain => {x // M.mem x α}) γ)
    (t : (fun α : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) α) :
    bl_rename_m Z g (bl_rename_m Z f t) = bl_rename_m Z (g ∘ f) t := by
  induction t with
  | gen a =>
    cases a <;> rfl
  | app l n ts ih =>
    change Wt_term_m.app l n (fun i => bl_rename_m Z g (bl_rename_m Z f (ts i))) =
      Wt_term_m.app l n (fun i => bl_rename_m Z (g ∘ f) (ts i))
    exact congrArg (Wt_term_m.app l n) (funext ih)

include Z in
private theorem bl_successor_names_l {a : M.Domain} (lim : M.IsLimitOrdinal a) :
    ∃ s : (fun α : M.Domain => {x // M.mem x α}) a → (fun α : M.Domain => {x // M.mem x α}) a, (∀ i, M.SuccessorOf (s i).val i.val) ∧
      ∀ i j, M.mem i.val j.val → M.mem (s i).val (s j).val := by
  have existsName (i : (fun α : M.Domain => {x // M.mem x α}) a) : ∃ j : (fun α : M.Domain => {x // M.mem x α}) a, M.SuccessorOf j.val i.val := by
    obtain ⟨j, oj, next⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (lim.1.mem i.property)
    obtain ⟨k, ka, ik⟩ := lim.2.2 i.val i.property
    have ok := lim.1.mem ka
    have sub : M.MemberSubset j k := fun y hy => ((next y).mp hy).elim
      (fun yi => ok.transitive i.val ik y yi)
      (fun eq => (Z.1.eq_of_same_members y i.val eq).symm ▸ ik)
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oj ok with eq | jk | kj
    · exact ⟨⟨j, eq.symm ▸ ka⟩, next⟩
    · exact ⟨⟨j, lim.1.transitive k ka j jk⟩, next⟩
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) k (sub k kj)).elim
  let s (i : (fun α : M.Domain => {x // M.mem x α}) a) := Classical.choose (existsName i)
  have next (i : (fun α : M.Domain => {x // M.mem x α}) a) := Classical.choose_spec (existsName i)
  refine ⟨s, next, ?_⟩
  intro i j ij
  have oj := lim.1.mem j.property
  have sub : M.MemberSubset (s i).val j.val := fun y hy => ((next i y).mp hy).elim
    (fun yi => oj.transitive i.val ij y yi)
    (fun eq => (Z.1.eq_of_same_members y i.val eq).symm ▸ ij)
  exact ordinal_down_l (ZF.modelsKP Z) (lim.1.mem (s i).property) (lim.1.mem (s j).property)
    sub (next j).predecessor_mem

/-- 在两边都由同一蓝图解释词项时，任意实现后继作用与初段包含的图都交换。 -/
theorem bl_successor_square_l {D : M.Domain}
    (qA : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T D))
    (qB : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B β T D))
    (sub : M.MemberSubset α β)
    (sA : (fun α : M.Domain => {x // M.mem x α}) α → (fun α : M.Domain => {x // M.mem x α}) α) (sB : (fun α : M.Domain => {x // M.mem x α}) β → (fun α : M.Domain => {x // M.mem x α}) β)
    (nextA : ∀ i, M.SuccessorOf (sA i).val i.val)
    (nextB : ∀ i, M.SuccessorOf (sB i).val i.val)
    (f : qA.model.Domain → qB.model.Domain)
    (jA : qA.model.Domain → qA.model.Domain) (jB : qB.model.Domain → qB.model.Domain)
    (incl : ∀ t, f (qA.term t) = qB.term (bl_rename_m Z (fun i => ⟨i.val, sub i.val i.property⟩) t))
    (shiftA : ∀ t, jA (qA.term t) = qA.term (bl_rename_m Z sA t))
    (shiftB : ∀ t, jB (qB.term t) = qB.term (bl_rename_m Z sB t)) :
    ∀ x, f (jA x) = jB (f x) := by
  let nameIncl (i : (fun α : M.Domain => {x // M.mem x α}) α) : (fun α : M.Domain => {x // M.mem x α}) β := ⟨i.val, sub i.val i.property⟩
  have nextIncl : nameIncl ∘ sA = sB ∘ nameIncl :=
    funext fun i => Subtype.ext (Structure.SuccessorOf.eq Z.1 (nextA i) (nextB (nameIncl i)))
  intro x
  obtain ⟨t, rfl⟩ := qA.onto x
  calc
    f (jA (qA.term t)) = qB.term (bl_rename_m Z nameIncl (bl_rename_m Z sA t)) :=
      (congrArg f (shiftA t)).trans (incl _)
    _ = qB.term (bl_rename_m Z (nameIncl ∘ sA) t) :=
      congrArg qB.term (bl_rename_comp_l Z sA nameIncl t)
    _ = qB.term (bl_rename_m Z (sB ∘ nameIncl) t) := by rw [nextIncl]
    _ = qB.term (bl_rename_m Z sB (bl_rename_m Z nameIncl t)) :=
      congrArg qB.term (bl_rename_comp_l Z nameIncl sB t).symm
    _ = jB (f (qA.term t)) := ((congrArg jB (incl t)).trans (shiftB _)).symm

/-- 同一蓝图接到嵌套的极限序数长度时，三张初等映射由标准项商产生。
    后继移位在每个自然序数名字上，以及这两个长度所允许的其他名字上，均按同一个后继定义。 -/
theorem bl_stretch_successor_square_l
    {c X R C S D K H θ E κ J Δ Cf Q S₀ P Tf A Ff : M.Domain}
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T D K) (BX : M.MemberSubset B X)
    (hw : M.IsOmega ω) (limA : M.IsLimitOrdinal α) (limB : M.IsLimitOrdinal β)
    (sub : M.MemberSubset α β) (ord : M.IsOrdinal κ) (κX : M.MemberSubset κ X)
    (HX : M.MemberSubset H X) (cap : M.MemberSubset H κ)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)
    (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B B Cf Q S₀ P Tf J A Ff)
    (bp : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H J Δ)
    (cover : M.MemberSubset ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    (witness : Bl_witness_d (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1))
    (baseA : (fun α : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) α) (baseB : (fun α : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) β)
    (qA : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ)) (qB : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B β T Δ)) :
    let nameIncl : (fun α : M.Domain => {x // M.mem x α}) α → (fun α : M.Domain => {x // M.mem x α}) β := fun i => ⟨i.val, sub i.val i.property⟩
    ∃ (sA : (fun α : M.Domain => {x // M.mem x α}) α → (fun α : M.Domain => {x // M.mem x α}) α) (sB : (fun α : M.Domain => {x // M.mem x α}) β → (fun α : M.Domain => {x // M.mem x α}) β)
      (f : qA.model.Domain → qB.model.Domain)
      (jA : qA.model.Domain → qA.model.Domain) (jB : qB.model.Domain → qB.model.Domain),
      (∀ i, M.SuccessorOf (sA i).val i.val) ∧
      (∀ i, M.SuccessorOf (sB i).val i.val) ∧
      Function.Injective f ∧ Pe_d f ∧ Pe_d jA ∧ Pe_d jB ∧
      (∀ t, f (qA.term t) = qB.term (bl_rename_m Z nameIncl t)) ∧
      (∀ t, jA (qA.term t) = qA.term (bl_rename_m Z sA t)) ∧
      (∀ t, jB (qB.term t) = qB.term (bl_rename_m Z sB t)) ∧
      ∀ x, f (jA x) = jB (f x) := by
  dsimp only
  let iAB (i : (fun α : M.Domain => {x // M.mem x α}) α) : (fun α : M.Domain => {x // M.mem x α}) β := ⟨i.val, sub i.val i.property⟩
  obtain ⟨sA, nextA, incA⟩ := bl_successor_names_l Z limA
  obtain ⟨sB, nextB, incB⟩ := bl_successor_names_l Z limB
  obtain ⟨f, fi, fe, ft⟩ := bl_stretch_elementary_l Z src tr weak BX hw limA.1 limB.1 ord κX
    HX cap ind family bp cover en inc witness baseA baseB qA qB iAB (fun _ _ h => h)
  obtain ⟨jA, _, eA, tA⟩ := bl_stretch_elementary_l Z src tr weak BX hw limA.1 limA.1 ord κX
    HX cap ind family bp cover en inc witness baseA baseA qA qA sA incA
  obtain ⟨jB, _, eB, tB⟩ := bl_stretch_elementary_l Z src tr weak BX hw limB.1 limB.1 ord κX
    HX cap ind family bp cover en inc witness baseB baseB qB qB sB incB
  exact ⟨sA, sB, f, jA, jB, nextA, nextB, fi, fe, eA, eB, ft, tA, tB,
    bl_successor_square_l Z qA qB sub sA sB nextA nextB f jA jB ft tA tB⟩

end YesMetaZFC.SetTheory.Internal
