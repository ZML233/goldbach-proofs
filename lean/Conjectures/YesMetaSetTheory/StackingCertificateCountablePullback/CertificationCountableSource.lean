import Conjectures.YesMetaSetTheory.StackingCertifiedCutpointFactor.CertificationAssembly
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.SetTheory.HereditaryPairBound
import YesMetaZFC.SetTheory.Card.CountablePair

/-! # 坍塌认证源中的可数参数

把实际可数集写成一个内部 ω 序列的值域。源的序列闭性和目标遗传层的
并集闭性让同一张初等图反射该值域。查询的数字编码及被测集合列都使用此构造。
-/
namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 坍塌认证源包含其每个内部可数的子集，包括空集。 -/
theoremₛ stacking_countable_subset_source_l
    {ω A H a b R S j χ D : M.Domain} (hw : M.IsOmega ω)
    (wA : M.mem ω A) (trA : M.TransitiveSet A) (lim : M.IsLimitOrdinal χ)
    (layer : H_d (kp_pair_l (ZF.modelsKP Z)) χ H) (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) a A R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) b H S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a b A H j)
    (closed : ∀ f, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω A → M.mem f A)
    (included : M.MemberSubset D A) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) D ω) : M.mem D A := by
  have trH := ZF.h_transitive_l (kp_pair_l (ZF.modelsKP Z)) Z layer
  have fixed := map.omega_l (kp_pair_l (ZF.modelsKP Z)) Z hw trA trH src dst wA
  have wH := map.1.1.output_mem_of_pairMember fixed
  by_cases nonempty : ∃ x, M.mem x D
  · obtain ⟨d, hd⟩ := nonempty
    obtain ⟨g, inj⟩ := small
    obtainₛ f, fn, read := ⟪n ∈ ω ↦ x ∈ D | Rd_entry_d(x, n, g) ∨
      (x = d ∧ ∀ y ∈ D, ¬ Rd_entry_d(y, n, g))⟫ using (kp_pair_l (ZF.modelsKP Z))
    case total =>
      intro n _
      by_cases found : ∃ y, M.mem y D ∧ Rd_entry_d y n g
      · exact found.imp fun y hy => Or.inl hy.2
      · exact ⟨d, Or.inr ⟨rfl, fun y hy edge => found ⟨y, hy, edge⟩⟩⟩
    case unique =>
      intro n _ x y hx hy
      rcases hx with hx | ⟨rfl, hx⟩
      · rcases hy with hy | ⟨rfl, hy⟩
        · exact inj.2 x y n hx hy
        · exact (hy x (inj.1.input_mem_of_pairMember hx) hx).elim
      · rcases hy with hy | ⟨rfl, _⟩
        · exact (hx y (inj.1.input_mem_of_pairMember hy) hy).elim
        · rfl
    case bound =>
      intro n x _ hx
      exact hx.elim (fun edge => inj.1.input_mem_of_pairMember edge) (fun h => h.1.symm ▸ hd)
    have fA := closed f (fn0_function_l (ZF.modelsKP Z) ((fn0_of_function_l (ZF.modelsKP Z) fn).mono_target_l included))
    obtain_dep ⟨f', f'H, ff'⟩ := map.1.1.2.2 f fA
    obtainₛ V, unionV := ⟪⋃f'⟫
    obtainₛ T, unionT := ⟪⋃V⟫
    have tH := ZF.h_union_limit_l Z lim layer (ZF.h_union_limit_l Z lim layer f'H unionV) unionT
    obtain_dep ⟨D', range⟩ := rd_fun_exists_l (ZF.modelsKP Z) .range f' f' f'
    have d'H := ZF.h_subsets_l (kp_pair_l (ZF.modelsKP Z)) Z lim layer tH D' (fun x hx => by
      obtain_dep ⟨i, p, pair, hp⟩ := (range x).mp hx
      obtain_dep ⟨s, sp, xs⟩ := (kpair_union_l M pair x).mpr (.inr rfl)
      exact (unionT x).mpr ⟨s, (unionV s).mpr ⟨p, hp, sp⟩, xs⟩)
    let φ : Formula 1 2 := rd_graph_m .range (.bound 1) (.bound 1) (.bound 1) .newest
    let env (f : M.Domain) : Env M 1 := ⟨fun _ => f, fun _ => f⟩
    have sat f B : Formula.satisfies ((env f).push B) φ ↔ Rd_fun_d .range f f f B :=
      rd_graph_sat_l (ZF.modelsKP Z) _ .range (.bound 1) (.bound 1) (.bound 1) .newest
    have reflected := map.exists_delta_l Z hw trA trH src dst φ
      (by simp -implicitDefEqProofs [φ]) (rd_graph_delta_l ..) (env f) (env f') (fun _ => ff')
    obtain_dep ⟨B, bA, spec⟩ := reflected.mpr ⟨D', d'H, (sat f' D').mpr range⟩
    have sourceRange := (sat f B).mp spec
    have eq := Z.1.eq_of_same_members B D fun x => ⟨fun hx => by
      obtain_dep ⟨n, edge⟩ := (sourceRange x).mp hx
      exact fn.output_mem_of_pairMember edge,
      fun hx => by
        obtain_dep ⟨n, hn, xn⟩ := inj.1.2.2 x hx
        exact (sourceRange x).mpr ⟨n, (read n x).mpr ⟨hn, .inl xn⟩⟩⟩
    exact eq ▸ bA
  · let φ : Formula 1 1 := Formula.forallMem .newest .falsum
    let env : Env M 0 := ⟨Fin.elim0, fun _ => ω⟩
    have no x : ¬ M.mem x D := fun hx => nonempty ⟨x, hx⟩
    have dH := ZF.h_subsets_l (kp_pair_l (ZF.modelsKP Z)) Z lim layer wH D (fun x hx => (no x hx).elim)
    have reflected := map.exists_delta_l Z hw trA trH src dst φ
      (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed])
      (.forallMem _ .falsum) env env (fun i => Fin.elim0 i)
    simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_falsum_iff] at reflected
    obtain_dep ⟨B, bA, empty⟩ := reflected.mpr ⟨D, dH, no⟩
    exact Z.1.eq_of_same_members B D (fun x => iff_of_false (empty x) (no x)) ▸ bA

private theoremₛ stacking_omega_pair_source_l
    {ω A n x p : M.Domain} (hn : M.mem n ω) (hx : M.mem x A) (trA : M.TransitiveSet A)
    (closed : ∀ f, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω A → M.mem f A)
    (pair : KPair_d M p n x) : M.mem p A := by
  obtainₛ f, fn, read := ⟪i ∈ ω ↦ y ∈ A | y = x⟫ using (kp_pair_l (ZF.modelsKP Z))
  have nx : Rd_entry_d n x f := (read n x).mpr ⟨hn, rfl⟩
  obtain_dep ⟨q, code, qf⟩ := nx
  exact kpair_unique_l M Z.1 code pair ▸ trA f (closed f fn) q qf

/-- 数字关系由其所有坐标对入源及 ω×ω 的内部可数性整体入源。 -/
theoremₛ stacking_omega_relation_source_l
    {ω A H a b R S j χ D : M.Domain} (hw : M.IsOmega ω)
    (wA : M.mem ω A) (trA : M.TransitiveSet A) (lim : M.IsLimitOrdinal χ)
    (layer : H_d (kp_pair_l (ZF.modelsKP Z)) χ H) (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) a A R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) b H S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a b A H j) (closed : ∀ f, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω A → M.mem f A)
    (rel : M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) D ω) : M.mem D A := by
  obtainₛ P, prod := ⟪ω × ω⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ ident, idf := ⟪idₛ(ω)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have self : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) ω ω := ⟨ident, idf.1⟩
  have count := ZF.countable_product_l (kp_pair_l (ZF.modelsKP Z)) Z hw self self prod
  have bounds p (hp : M.mem p D) : ∃ n x, M.mem n ω ∧ M.mem x ω ∧ KPair_d M p n x := by
    obtain_dep ⟨n, x, pair⟩ := rel.1 p hp
    have h := rel.2 n x ⟨p, pair, hp⟩
    exact ⟨n, x, h.1, h.2, pair⟩
  have sub : M.MemberSubset D P := fun p hp => by
    obtain_dep ⟨n, x, hn, hx, pair⟩ := bounds p hp
    exact (prod p).mpr ⟨n, hn, x, hx, pair⟩
  obtain ⟨inc, hi⟩ := ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) sub
  obtain ⟨g, hg⟩ := count
  apply stacking_countable_subset_source_l Z hw wA trA lim layer src dst map closed
      (small := ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) hi hg)
  intro p hp
  obtain_dep ⟨n, x, hn, hx, pair⟩ := bounds p hp
  exact stacking_omega_pair_source_l Z hn (trA ω wA x hx) trA closed pair

/-- 源中取值的数字列整体入源，也适用于任意自然数子域。 -/
theoremₛ stacking_numbered_graph_source_l
    {ω A H a b R S j χ D W f : M.Domain} (hw : M.IsOmega ω)
    (wA : M.mem ω A) (trA : M.TransitiveSet A) (lim : M.IsLimitOrdinal χ)
    (layer : H_d (kp_pair_l (ZF.modelsKP Z)) χ H) (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) a A R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) b H S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a b A H j) (closed : ∀ s, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s ω A → M.mem s A)
    (dω : M.MemberSubset D ω) (wIncluded : M.MemberSubset W A) (fn : Fn0_d D W f) : M.mem f A := by
  obtainₛ g, gf, read := ⟪p ∈ f ↦ n ∈ ω | ∃ x ∈ W, kpair0_sat_l(p, n, x)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro p hp
    obtain_dep ⟨n, _, x, hx, pair⟩ := fn.1 p hp
    exact ⟨n, x, hx, pair⟩
  case unique =>
    rintro p _ n m ⟨x, _, pair⟩ ⟨y, _, code⟩
    exact (kpair_injective_l M pair code).1
  case bound =>
    rintro p n hp ⟨x, _, pair⟩
    exact dω n (fn.bound_l ⟨p, pair, hp⟩).1
  have injective : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g f ω := ⟨gf, fun p q n pn qn => by
    obtain_dep ⟨hp, x, _, pair⟩ := (read p n).mp pn
    obtain_dep ⟨hq, y, _, code⟩ := (read q n).mp qn
    have nx : Rd_entry_d n x f := ⟨p, pair, hp⟩
    have ny : Rd_entry_d n y f := ⟨q, code, hq⟩
    have eq := (fn0_function_l (ZF.modelsKP Z) fn).1.2 n x y nx ny
    exact kpair_unique_l M Z.1 (eq ▸ pair) code⟩
  apply stacking_countable_subset_source_l Z hw wA trA lim layer src dst map closed
      (small := ⟨g, injective⟩)
  intro p hp
  obtain_dep ⟨n, hn, x, hx, pair⟩ := fn.1 p hp
  exact stacking_omega_pair_source_l Z (dω n hn) (wIncluded x hx) trA closed pair

end YesMetaZFC.SetTheory.InnerModel.Stacking
