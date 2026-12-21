import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.BlueprintSuccessorSquare
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.PureFormulaCollapse

/-! # 同一锐锋蓝图的实际坍塌在生成元以下相容 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

variable {ω B T α β : M.Domain}

private theoremₛ sharp_em_short_term_l (sub : M.MemberSubset α β)
    (t : (fun a : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B a T) β) (support : Bp_supported_d (kp_pair_l (ZF.modelsKP Z)) α t) :
    ∃ s : (fun a : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B a T) α, bl_rename_m Z (fun i => ⟨i.val, sub i.val i.property⟩) s = t := by
  induction t with
  | gen a =>
    cases a with
    | inl b => exact ⟨.gen (.inl b), rfl⟩
    | inr i =>
      have hi : M.mem i.val α := support i (List.mem_singleton.mpr rfl)
      exact ⟨.gen (.inr ⟨i.val, hi⟩), rfl⟩
  | app l n ts ih =>
    have inside (i : Fin n) (a : (fun a : M.Domain => {x // M.mem x a}) β) (ha : a ∈ (ts i).ord_support) :
        a ∈ (Wt_term_m.app l n ts).ord_support := by
      change a ∈ (List.ofFn fun k => (ts k).ord_support).flatten
      exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, ha⟩
    obtain ⟨ss, es⟩ := wt_collect_l (fun i => ih i (fun a ha => support a (inside i a ha)))
    exact ⟨.app l n ss, congrArg (Wt_term_m.app l n) (funext es)⟩

private theorem sharp_em_elementary_mem_l {N P : Structure.{u}}
    {f : N.Domain → P.Domain} (elem : Pe_d f) (x y : N.Domain) :
    N.mem x y ↔ P.mem (f x) (f y) := by
  let ρ : Env N 2 := ⟨Fin.cases x (fun _ => y), fun _ => x⟩
  let φ : Formula 1 2 := .mem .newest (.bound 1)
  exact (Formula.satisfies_mem_iff ρ .newest (.bound 1)).symm.trans
    ((elem φ (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed]) ρ).trans
      (Formula.satisfies_mem_iff (image_env_l f ρ) .newest (.bound 1)))

include Z in
/-- 成员满射只需在长侧的一个传递截口上验证。其下每个点的全部成员仍在截口内，
    因而两个成员表示的实际集合值由外部良基归纳识别。 -/
private theoremₛ sharp_em_fixed_of_cut_l {N : Structure.{u}} {U : M.Domain}
    {nu : Nonempty {x // M.mem x U}} (wf : WellFounded M.mem)
    (tr : M.TransitiveSet U) (left : N.Domain → (rt_model_l U nu).Domain)
    (right : N.Domain → M.Domain) (onto : Function.Surjective left)
    (memLeft : ∀ x y, N.mem x y ↔ M.mem (left x).val (left y).val)
    (memRight : ∀ x y, N.mem x y ↔ M.mem (right x) (right y)) (a : N.Domain)
    (cutTr : M.TransitiveSet (right a))
    (hit : ∀ y, M.mem y (right a) → ∃ x, right x = y) :
    ∀ x, M.mem (right x) (right a) ∨ x = a → right x = (left x).val := by
  have wfN : WellFounded N.mem :=
    Subrelation.wf (fun {x y} h => (memLeft x y).mp h)
      (InvImage.wf (fun x => (left x).val) wf)
  intro x
  induction x using wfN.induction with
  | h x ih =>
    intro below
    have lower {y : M.Domain} (yx : M.mem y (right x)) : M.mem y (right a) :=
      below.elim (fun xa => cutTr (right x) xa y yx) (fun eq => eq ▸ yx)
    have fixed {v : N.Domain} (vx : N.mem v x) : right v = (left v).val :=
      ih v vx (Or.inl (lower ((memRight v x).mp vx)))
    apply Z.1.eq_of_same_members (right x) (left x).val
    intro y
    constructor
    · intro yx
      obtain ⟨v, hv⟩ := hit y (lower yx)
      have vx := (memRight v x).mpr (hv.symm ▸ yx)
      exact ((fixed vx).symm.trans hv) ▸ (memLeft v x).mp vx
    · intro yx
      obtain ⟨v, hv⟩ := onto ⟨y, tr _ (left x).property y yx⟩
      have ev : (left v).val = y := congrArg Subtype.val hv
      have vx := (memLeft v x).mpr (ev.symm ▸ yx)
      exact ((fixed vx).trans ev) ▸ (memRight v x).mp vx

section Quotients
variable {D U V : M.Domain}
    (qA : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T D))
    (qB : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B β T D))
    {nuA : Nonempty {x // M.mem x U}} {nuB : Nonempty {x // M.mem x V}}
    (cA : qA.model.Domain → (rt_model_l U nuA).Domain)
    (cB : qB.model.Domain → (rt_model_l V nuB).Domain)
    (sub : M.MemberSubset α β)

/-- 初段改名在两份实际坍塌的生成元和其下各点上给出相同的集合值。
    长侧项支撑提供所需的成员满射。 -/
theoremₛ sharp_em_prefix_fixed_cut_l (wf : WellFounded M.mem)
    (tr : M.TransitiveSet U) (onto : Function.Surjective cA)
    (memA : ∀ x y, qA.model.mem x y ↔ M.mem (cA x).val (cA y).val)
    (memB : ∀ x y, qB.model.mem x y ↔ M.mem (cB x).val (cB y).val)
    (f : qA.model.Domain → qB.model.Domain) (fe : Pe_d f)
    (incl : ∀ t, f (qA.term t) = qB.term (bl_rename_m Z (fun i : (fun a : M.Domain => {x // M.mem x a}) α => (⟨i.val, sub i.val i.property⟩ : (fun a : M.Domain => {x // M.mem x a}) β)) t))
    (i : (fun a : M.Domain => {x // M.mem x a}) α) (cutTr : M.TransitiveSet (cB ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => qB.term (.gen (.inr ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => (⟨i.val, sub i.val i.property⟩ : (fun a : M.Domain => {x // M.mem x a}) β)) i)))) i)).val)
    (capture : ∀ y, M.mem y (cB ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => qB.term (.gen (.inr ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => (⟨i.val, sub i.val i.property⟩ : (fun a : M.Domain => {x // M.mem x a}) β)) i)))) i)).val →
      ∃ t : (fun a : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B a T) β, Bp_supported_d (kp_pair_l (ZF.modelsKP Z)) α t ∧ (cB (qB.term t)).val = y) :
    (cB ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => qB.term (.gen (.inr ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => (⟨i.val, sub i.val i.property⟩ : (fun a : M.Domain => {x // M.mem x a}) β)) i)))) i)).val = (cA ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => qA.term (.gen (.inr i))) i)).val ∧
    ∀ x, qA.model.mem x ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => qA.term (.gen (.inr i))) i) → (cB (f x)).val = (cA x).val := by
  have atSeed : f ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => qA.term (.gen (.inr i))) i) = (fun i : (fun a : M.Domain => {x // M.mem x a}) α => qB.term (.gen (.inr ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => (⟨i.val, sub i.val i.property⟩ : (fun a : M.Domain => {x // M.mem x a}) β)) i)))) i := incl (.gen (.inr i))
  have edges (x y : qA.model.Domain) :
      qA.model.mem x y ↔ M.mem (cB (f x)).val (cB (f y)).val :=
    (sharp_em_elementary_mem_l fe x y).trans (memB _ _)
  have hit (y : M.Domain) (hy : M.mem y (cB (f ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => qA.term (.gen (.inr i))) i))).val) :
      ∃ x, (cB (f x)).val = y := by
    rw [atSeed] at hy
    obtain ⟨t, ht, value⟩ := capture y hy
    obtain ⟨s, hs⟩ := sharp_em_short_term_l Z sub t ht
    refine ⟨qA.term s, ?_⟩
    rw [incl s, hs]
    exact value
  have fixed := sharp_em_fixed_of_cut_l Z wf tr cA (fun x => (cB (f x)).val) onto
    memA edges ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => qA.term (.gen (.inr i))) i) (by rw [atSeed]; exact cutTr) hit
  exact ⟨by simpa only [atSeed] using fixed ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => qA.term (.gen (.inr i))) i) (Or.inr rfl),
    fun x hx => fixed x (Or.inl ((edges x ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => qA.term (.gen (.inr i))) i)).mp hx))⟩

/-- 在同一实际坍塌截口内同时读出移位前后的值。小截口由 r 生成，
    i 为支撑捕获截口，并界住 r 与其后继对应的两个生成元。 -/
theoremₛ sharp_em_collapse_successor_below_l (wf : WellFounded M.mem)
    (tr : M.TransitiveSet U) (onto : Function.Surjective cA)
    (memA : ∀ x y, qA.model.mem x y ↔ M.mem (cA x).val (cA y).val)
    (memB : ∀ x y, qB.model.mem x y ↔ M.mem (cB x).val (cB y).val)
    (sA : (fun a : M.Domain => {x // M.mem x a}) α → (fun a : M.Domain => {x // M.mem x a}) α) (sB : (fun a : M.Domain => {x // M.mem x a}) β → (fun a : M.Domain => {x // M.mem x a}) β)
    (nextA : ∀ i, M.SuccessorOf (sA i).val i.val)
    (nextB : ∀ i, M.SuccessorOf (sB i).val i.val)
    (f : qA.model.Domain → qB.model.Domain) (fe : Pe_d f)
    (jA : qA.model.Domain → qA.model.Domain) (jB : qB.model.Domain → qB.model.Domain)
    (elemA : Pe_d jA)
    (incl : ∀ t, f (qA.term t) = qB.term (bl_rename_m Z (fun i : (fun a : M.Domain => {x // M.mem x a}) α => (⟨i.val, sub i.val i.property⟩ : (fun a : M.Domain => {x // M.mem x a}) β)) t))
    (shiftA : ∀ t, jA (qA.term t) = qA.term (bl_rename_m Z sA t))
    (shiftB : ∀ t, jB (qB.term t) = qB.term (bl_rename_m Z sB t))
    (r i : (fun a : M.Domain => {x // M.mem x a}) α) (cutTr : M.TransitiveSet (cB ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => qB.term (.gen (.inr ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => (⟨i.val, sub i.val i.property⟩ : (fun a : M.Domain => {x // M.mem x a}) β)) i)))) i)).val)
    (capture : ∀ y, M.mem y (cB ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => qB.term (.gen (.inr ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => (⟨i.val, sub i.val i.property⟩ : (fun a : M.Domain => {x // M.mem x a}) β)) i)))) i)).val →
      ∃ t : (fun a : M.Domain => Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B a T) β, Bp_supported_d (kp_pair_l (ZF.modelsKP Z)) α t ∧ (cB (qB.term t)).val = y)
    (lower : qA.model.mem ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => qA.term (.gen (.inr i))) r) ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => qA.term (.gen (.inr i))) i))
    (upper : qA.model.mem ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => qA.term (.gen (.inr i))) (sA r)) ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => qA.term (.gen (.inr i))) i)) :
    ∀ x, qA.model.mem x ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => qA.term (.gen (.inr i))) r) →
      (cB (f x)).val = (cA x).val ∧ (cB (jB (f x))).val = (cA (jA x)).val := by
  obtain ⟨atSeed, fixed⟩ := sharp_em_prefix_fixed_cut_l Z qA qB cA cB sub
    wf tr onto memA memB f fe incl i cutTr capture
  have below {x y : qA.model.Domain} (xy : qA.model.mem x y)
      (yi : qA.model.mem y ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => qA.term (.gen (.inr i))) i)) : qA.model.mem x ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => qA.term (.gen (.inr i))) i) := by
    have bound := (memA _ _).mp yi
    rw [← atSeed] at bound
    have edge := cutTr _ bound _ ((memA _ _).mp xy)
    apply (memA x ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => qA.term (.gen (.inr i))) i)).mpr
    rwa [atSeed] at edge
  intro x hx
  have moved : qA.model.mem (jA x) ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => qA.term (.gen (.inr i))) (sA r)) := by
    have shiftedSeed : jA ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => qA.term (.gen (.inr i))) r) = (fun i : (fun a : M.Domain => {x // M.mem x a}) α => qA.term (.gen (.inr i))) (sA r) := shiftA (.gen (.inr r))
    rw [← shiftedSeed]
    exact (sharp_em_elementary_mem_l elemA x ((fun i : (fun a : M.Domain => {x // M.mem x a}) α => qA.term (.gen (.inr i))) r)).mp hx
  have square := bl_successor_square_l Z qA qB sub sA sB nextA nextB f jA jB incl shiftA shiftB x
  exact ⟨fixed x (below hx lower),
    (congrArg (fun y => (cB y).val) square).symm.trans (fixed (jA x) (below moved upper))⟩

end Quotients
end YesMetaZFC.SetTheory.InnerModel
