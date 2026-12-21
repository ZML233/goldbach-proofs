import Conjectures.YesMetaSetTheory.SharpNondomesticCofinalQuotientCopies.TopExtenderLimitLegCopy
import YesMetaZFC.Model.SetTheory.Internal.ClosureLetters

/-! # 原顶超幂商的可数共尾系统 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 支撑和函数均沿第 `i` 条原入腿进入指定投影 `q` 的同一个代表。 -/
set_predicate Nd_top_quotient_image_d / nd_top_quotient_image_m (P q i y) in M :=
  ⟪∃ f a a' g g', Rd_entry_d(i, f, P) ∧ Rd_entry_d(a, a', f) ∧
    Rd_entry_d(g, g', f) ∧ Ep_repr_d(q, a', g', y)⟫

private theoremₛ nd_top_quotient_move_l {ω α T Q G d N W P i j f g x y}
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω α T Q G) (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P)
    (ij : Rd_entry_d i j T) (hf : Rd_entry_d i f P) (hg : Rd_entry_d j g P)
    (xy : Rd_entry_d x y f) : ∃ z, Rd_entry_d z y g := by
  obtain_dep ⟨σ, edge⟩ := diagram.map_l Z ij
  obtain_dep ⟨z, _, zy⟩ := ((cone.toIt_embedding_d.comp_l Z diagram (fun _ hi => hi) edge hf hg).2 x y).mp xy
  exact ⟨z, zy⟩

/-- 沿给定的内部 ω 共尾列，把原腿在 `q` 中的像装配成实际定向系统。
商载体和关系仍是 `B`、`S`。每个带标号元素的值通过原 `q` 的代表读取。 -/
theoremₛ Nd_top_predicate_history_d.limit_quotient_cofinal_system_l
    {ω c₀ α T Q G E C d N W P ν J Λ F H J₂ O₂ V₂ D₂ p₂ T₂ R₂ q B S}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ν J N W) (sub : M.MemberSubset Λ N)
    (family : Em_source_d ω ν Λ N F)
    (cofinal : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) H ω α)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω ν Λ N W F J₂ O₂ V₂ D₂ p₂ T₂ R₂)
    (limit : Di_limit_d D₂ p₂ T₂ R₂ q B S) :
    ∃ L A p U R e, Di_system_d ω L A p U R ∧ Di_limit_d A p U R e B S ∧
      (∀ n m, Rd_entry_d n m L ↔ M.mem n ω ∧ M.mem m ω ∧ (n = m ∨ M.mem n m)) ∧
      (∀ v n y, Rd_entry_d v n p → Rd_entry_d v y e → KPair_d M v n y) ∧
      (∀ n i y, Rd_entry_d n i H →
        (Nd_top_quotient_image_d P q i y ↔ ∃ v, Rd_entry_d v n p ∧ Rd_entry_d v y e)) ∧
      (∀ a b i j x y, Rd_entry_d a i p → Rd_entry_d b j p →
        Rd_entry_d a x e → Rd_entry_d b y e → (Rd_entry_d a b U ↔ Rd_entry_d i j L ∧ x = y)) ∧
      ∀ a b i j x y, Rd_entry_d a i p → Rd_entry_d b j p →
        Rd_entry_d a x e → Rd_entry_d b y e → (Rd_entry_d a b R ↔ i = j ∧ Rd_entry_d x y S) := by
  have hw := target.omega
  have hf := cofinal.isSetFunctionFromTo
  let diagram := h.tree.diagram
  obtainₛ B₀, ran := ⟪ranₛ(H)⟫ via hf
  have later {i} (hi : M.mem i α) : ∃ n j, Rd_entry_d n j H ∧ M.mem i j := by
    obtain_dep ⟨j, jr, ij⟩ := ((cofinal.range_isCofinalSubset Z.1 ran).2.2 i).mp hi
    obtain_dep ⟨n, nj⟩ := (ran j).mp jr
    exact ⟨n, j, nj, ij⟩
  have through {i j x} (ij : Rd_entry_d i j T)
      (hx : Nd_top_quotient_image_d P q i x) : Nd_top_quotient_image_d P q j x := by
    obtain_dep ⟨f, a, a', g, g', if₀, aa, gg, repr⟩ := hx
    obtain_dep ⟨r, jr⟩ := (cone.domain j).mp (diagram.order.bound i j ij).2
    obtain_dep ⟨b, ba⟩ := nd_top_quotient_move_l Z diagram cone ij if₀ jr aa
    obtain_dep ⟨k, kg⟩ := nd_top_quotient_move_l Z diagram cone ij if₀ jr gg
    exact ⟨r, b, a', k, g', jr, ba, kg, repr⟩
  have cover y (hy : M.mem y B) : ∃ n i, Rd_entry_d n i H ∧ Nd_top_quotient_image_d P q i y := by
    obtain_dep ⟨n, a, _, f, hn, _, ha, _, hfN, _, repr⟩ := ep_repr_surjective_l Z family system limit hy
    have haN := sc_finite_function_l (ZF.modelsKP Z) hw target.transitive (target.algebra_l (ZF.modelsKP Z)).pair
      (target.algebra_l (ZF.modelsKP Z)).union target.omega_mem sub hn ha
    obtain_dep ⟨j, r, a₀, jr, aa⟩ := cone.cover a haN
    obtain_dep ⟨k, s, f₀, ks, ff⟩ := cone.cover f hfN
    have hj := (cone.domain j).mpr ⟨r, jr⟩
    have hk := (cone.domain k).mpr ⟨s, ks⟩
    have common : ∃ m i, Rd_entry_d m i H ∧ M.mem j i ∧ M.mem k i := by
      rcases h.linear.chain j k hj hk with jk | kj
      · obtain_dep ⟨m, i, mi, ki⟩ := later hk
        have hi := hf.output_mem_of_pairMember mi
        have ji := (diagram.order.forward j k jk).elim (fun eq => eq.symm ▸ ki)
          (fun lt => (diagram.order.ordinal.mem hi).transitive k ki j lt)
        exact ⟨m, i, mi, ji, ki⟩
      · obtain_dep ⟨m, i, mi, ji⟩ := later hj
        have hi := hf.output_mem_of_pairMember mi
        have ki := (diagram.order.forward k j kj).elim (fun eq => eq.symm ▸ ji)
          (fun lt => (diagram.order.ordinal.mem hi).transitive j ji k lt)
        exact ⟨m, i, mi, ji, ki⟩
    obtain_dep ⟨m, i, mi, ji, ki⟩ := common
    have hi := hf.output_mem_of_pairMember mi
    obtain_dep ⟨u, iu⟩ := (cone.domain i).mp hi
    obtain_dep ⟨a₁, a₁a⟩ := nd_top_quotient_move_l Z diagram cone
      (h.linear.forward_l diagram.order hj hi (Or.inr ji)) jr iu aa
    obtain_dep ⟨f₁, f₁f⟩ := nd_top_quotient_move_l Z diagram cone
      (h.linear.forward_l diagram.order hk hi (Or.inr ki)) ks iu ff
    exact ⟨m, i, mi, u, a₁, a, f₁, f, iu, a₁a, f₁f, repr⟩
  obtain_dep ⟨L, order, le, _⟩ := it_linear_order_l (ZF.modelsKP Z) (hw.isOrdinal (ZF.modelsKP Z))
  have directed : Di_order_d ω L := ⟨order.refl, order.trans, order.bound, fun n m hn hm => by
    rcases (hw.isOrdinal (ZF.modelsKP Z)).wellOrder.linear.compare n hn m hm with eq | nm | mn
    · exact ⟨m, hm, (le n m).mpr ⟨hn, hm, Or.inl (Z.1.eq_of_same_members n m eq)⟩, order.refl m hm⟩
    · exact ⟨m, hm, (le n m).mpr ⟨hn, hm, Or.inr nm⟩, order.refl m hm⟩
    · exact ⟨n, hn, order.refl n hn, (le m n).mpr ⟨hm, hn, Or.inr mn⟩⟩⟩
  obtainₛ D, prod := ⟪ω × B⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ A, nodes := ⟪v ∈ D | ∃ n y i, kpair_sat_l(v, n, y) ∧
    Rd_entry_d(n, i, H) ∧ Nd_top_quotient_image_d(P, q, i, y)⟫
  have inside : M.MemberSubset A D := fun v hv => ((nodes v).mp hv).1
  obtain_dep ⟨p₀, e₀, first, second, pairMaps⟩ := cl_pair_maps_l Z prod
  obtainₛ p, pr := ⟪p₀ ↾ A⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ e, er := ⟪e₀ ↾ A⟫ using (kp_pair_l (ZF.modelsKP Z))
  have pf := pr.isSetFunctionFromTo first inside
  have ef := er.isSetFunctionFromTo second inside
  have fp := fn0_of_function_l (ZF.modelsKP Z) pf
  have fe := fn0_of_function_l (ZF.modelsKP Z) ef
  have tagged {v n y} (vn : Rd_entry_d v n p) (vy : Rd_entry_d v y e) :
      KPair_d M v n y ∧ ∃ i, Rd_entry_d n i H ∧ Nd_top_quotient_image_d P q i y := by
    have hv := pf.input_mem_of_pairMember vn
    obtain_dep ⟨_, m, x, i, tag, mi, images⟩ := (nodes v).mp hv
    obtain ⟨vm, vx⟩ := pairMaps v m x (inside v hv) tag
    have em := first.1.2 v m n vm ((pr.2 v n).mp vn).2
    have ex := second.1.2 v x y vx ((er.2 v y).mp vy).2
    subst m x
    exact ⟨tag, i, mi, images⟩
  have put {n i y} (ni : Rd_entry_d n i H) (images : Nd_top_quotient_image_d P q i y) :
      ∃ v, Rd_entry_d v n p ∧ Rd_entry_d v y e := by
    have hy : M.mem y B := by
      obtain_dep ⟨_, _, _, _, _, _, _, _, repr⟩ := images
      obtain_dep ⟨_, _, _, _, uy⟩ := repr
      exact (limit.projection.bound_l uy).2
    obtain_dep ⟨v, tag⟩ := ((kp_pair_l (ZF.modelsKP Z))).total n y
    have hvD := (prod v).mpr ⟨n, hf.input_mem_of_pairMember ni, y, hy, tag⟩
    have hv := (nodes v).mpr ⟨hvD, n, y, i, tag, ni, images⟩
    obtain ⟨vn, vy⟩ := pairMaps v n y hvD tag
    exact ⟨v, (pr.2 v n).mpr ⟨hv, vn⟩, (er.2 v y).mpr ⟨hv, vy⟩⟩
  have row n i y (ni : Rd_entry_d n i H) :
      Nd_top_quotient_image_d P q i y ↔ ∃ v, Rd_entry_d v n p ∧ Rd_entry_d v y e := by
    refine ⟨put ni, ?_⟩
    rintro ⟨v, vn, vy⟩
    obtain_dep ⟨_, j, nj, images⟩ := tagged vn vy
    exact hf.1.2 n j i nj ni ▸ images
  have mono a n m y (an : Rd_entry_d a n p) (nm : Rd_entry_d n m L) (ay : Rd_entry_d a y e) :
      ∃ b, Rd_entry_d b m p ∧ Rd_entry_d b y e := by
    obtain_dep ⟨_, i, ni, images⟩ := tagged an ay
    obtain_dep ⟨hn, hm, eq | lt⟩ := (le n m).mp nm
    · subst m
      exact ⟨a, an, ay⟩
    · obtain_dep ⟨j, hj, mj⟩ := hf.2.2 m hm
      have ij := cofinal.isIncreasing.2 n hn m hm lt i j ni mj
      exact put mj (through (h.linear.forward_l diagram.order (hf.output_mem_of_pairMember ni) hj (Or.inr ij)) images)
  obtain_dep ⟨U, R, compressed, step, relation⟩ := di_cone_system_l (V := S) Z directed fp fe
    (fun _ _ _ _ an bn ax bx => kpair_unique_l M Z.1 (tagged an ax).1 (tagged bn bx).1) mono
  have range y : M.mem y B ↔ ∃ v, Rd_entry_d v y e := by
    refine ⟨?_, fun ⟨v, vy⟩ => ef.output_mem_of_pairMember vy⟩
    intro hy
    obtain_dep ⟨n, i, ni, images⟩ := cover y hy
    obtain_dep ⟨v, _, vy⟩ := put ni images
    exact ⟨v, vy⟩
  exact ⟨L, A, p, U, R, e, compressed,
    di_cone_limit_l compressed fe range step relation limit.bounded limit.graph, le,
    fun _ _ _ vn vy => (tagged vn vy).1, row, step, relation⟩

end YesMetaZFC.SetTheory.LargeCardinal
