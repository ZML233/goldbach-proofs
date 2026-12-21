import Conjectures.YesMetaSetTheory.SharpMomegaOriginalExtenderFiniteFragments.ActiveExtenderAtom
import Conjectures.YesMetaSetTheory.SharpMomegaOriginalExtenderFiniteFragments.ActiveRestrictedQuery

/-! # 用层内扩张子片段读取原主动查询

同一传递窗口内的顶测度命中都被原测试列和支持界覆盖时，层内片段决定
原查询矩阵。等价同时处理否定及进入有界量词后的实参。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

private theoremₛ momega_bounded_top_agreement_l {V : M.Domain}
    {seq : M.Domain → Prop} {top left : M.Domain → M.Domain → Prop}
    (tv : M.TransitiveSet V)
    (agreement : ∀ a T, M.mem a V → M.mem T V → (top a T ↔ left a T))
    {d} (p : MomegaBounded d) : ∀ ρ : Env M d, (∀ i, M.mem (ρ.bound i) V) →
      (p.sat seq top ρ ↔ p.sat seq left ρ) := by
  induction p with
  | pure _ _ _ =>
    intro ρ _
    exact Iff.rfl
  | sequence _ =>
    intro ρ _
    exact Iff.rfl
  | measure a T =>
    intro ρ inside
    exact agreement _ _ (inside a) (inside T)
  | neg _ ih =>
    intro ρ inside
    exact not_congr (ih ρ inside)
  | conj _ _ ih₁ ih₂ =>
    intro ρ inside
    exact and_congr (ih₁ ρ inside) (ih₂ ρ inside)
  | disj _ _ ih₁ ih₂ =>
    intro ρ inside
    exact or_congr (ih₁ ρ inside) (ih₂ ρ inside)
  | all s p ih =>
    intro ρ inside
    change (∀ x, M.mem x (ρ.bound s) → p.sat seq top (ρ.push x)) ↔
      (∀ x, M.mem x (ρ.bound s) → p.sat seq left (ρ.push x))
    have lift x (hx : M.mem x (ρ.bound s)) : p.sat seq top (ρ.push x) ↔ p.sat seq left (ρ.push x) :=
      ih (ρ.push x) (Fin.cases (tv _ (inside s) x hx) inside)
    exact ⟨fun h x hx => (lift x hx).mp (h x hx), fun h x hx => (lift x hx).mpr (h x hx)⟩
  | some s p ih =>
    intro ρ inside
    change (∃ x, M.mem x (ρ.bound s) ∧ p.sat seq top (ρ.push x)) ↔
      (∃ x, M.mem x (ρ.bound s) ∧ p.sat seq left (ρ.push x))
    exact exists_congr fun x => and_congr_right fun hx =>
      ih (ρ.push x) (Fin.cases (tv _ (inside s) x hx) inside)

variable (Z : M.Models ZF)

theoremₛ Momega_extender_atom_d.query_l {α X E ω κ L F A c R zero one V D g ξ : M.Domain}
    (oa : M.IsOrdinal α) (source : Ja_value_d E α X) (active : Momega_active_predicate_d X E F zero one A)
    (ne : zero ≠ one) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (tv : M.TransitiveSet V)
    (atom : Momega_extender_atom_d (ZF.modelsKP Z) ω κ L X F D g ξ)
    (covered : ∀ a T U, M.mem a V → M.mem T V → Rd_entry_d a U F → M.mem T U →
      (∃ n, M.mem n ω ∧ Fn0_d n ξ a) ∧ ∃ i, Rd_entry_d i T g)
    {d} (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) d)
    (z o x : {v // M.mem v X}) (hz : z.val = zero) (ho : o.val = one) (p : MomegaBounded (d + 1))
    (inside : ∀ i, M.mem ((ρ.push x).bound i).val V) :
    Formula.satisfies (((ρ.push z).push o).push x) (pr_momega_restricted_query_m p) ↔
      p.sat (fun a => M.mem a E) (fun a T => Rd_entry_d a T D) (pr_env_l (kp_pair_l (ZF.modelsKP Z)) (hs := hs) (ρ.push x)) := by
  have agreement a T (aV : M.mem a V) (tV : M.mem T V) :
      (∃ U, Rd_entry_d a U F ∧ M.mem T U) ↔ Rd_entry_d a T D := by
    constructor
    · rintro ⟨U, row, hit⟩
      obtain_dep ⟨⟨n, hn, fn⟩, i, test⟩ := covered a T U aV tV row hit
      exact (atom.measure_l (ZF.modelsKP Z) hn fn test).mpr ⟨U, row, hit⟩
    · intro hit
      obtain_dep ⟨_, _, C, _, _, fragment⟩ := atom
      exact ((fragment.entry_l (ZF.modelsKP Z)).mp hit).2.2
  exact (pr_momega_active_query_sat_l Z oa source active ne hs ρ z o x hz ho p).trans
    (momega_bounded_top_agreement_l tv agreement p _ inside)

/-- 同一原嵌入构造的实际片段可用于原主动矩阵的有界真值。 -/
theoremₛ sharp4MOmega_active_query_weak_fragment_l
    {ω E P B α β μ X Y j κ k K R ξ L S₀ F zero one A g c Q V : M.Domain}
    (lim : M.IsLimitOrdinal α) (ob : M.IsOrdinal β) (ab : M.mem α β)
    (source : Ja_value_d E α X) (target : Ja_value_d E β Y)
    (sourceCode : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) E β) (height : Ra_height_d μ X) (μY : M.mem μ Y)
    (large : ∀ θ, M.mem θ μ → ∀ f, M.mem f Y → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f μ θ)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y B j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S₀ F) (family : Em_source_d ω κ L X F)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A Q) (tv : M.TransitiveSet V)
    (ξX : M.mem ξ X) (oL : M.IsOrdinal L) (ξL : M.mem ξ L)
    (gX : M.mem g X) (gfun : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) g) (domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) κ g)
    (covered : ∀ a T U, M.mem a V → M.mem T V → Rd_entry_d a U F → M.mem T U →
      (∃ n, M.mem n ω ∧ Fn0_d n ξ a) ∧ ∃ i, Rd_entry_d i T g)
    {d} (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := Q) hs.1.2.1) d)
    (z o x : {v // M.mem v X}) (hz : z.val = zero) (ho : o.val = one) (p : MomegaBounded (d + 1))
    (inside : ∀ i, M.mem ((ρ.push x).bound i).val V) :
    ∃ D, M.mem D X ∧ Momega_extender_atom_d (ZF.modelsKP Z) ω κ L X F D g ξ ∧
      (Formula.satisfies (((ρ.push z).push o).push x) (pr_momega_restricted_query_m p) ↔
        p.sat (fun a => M.mem a E) (fun a T => Rd_entry_d a T D) (pr_env_l (kp_pair_l (ZF.modelsKP Z)) (hs := hs) (ρ.push x))) := by
  obtain_dep ⟨D, dX, atom⟩ := sharp4MOmega_extender_atom_exists_l Z lim ob ab source target sourceCode
    acceptable height μY large emb crit derived family active ne (ho ▸ o.property) ξX oL ξL gX gfun domain
  exact ⟨D, dX, atom, atom.query_l Z lim.1 source active ne hs tv covered ρ z o x hz ho p inside⟩

end YesMetaZFC.SetTheory.InnerModel
