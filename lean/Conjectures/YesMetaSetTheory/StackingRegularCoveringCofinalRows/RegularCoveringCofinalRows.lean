import Conjectures.YesMetaSetTheory.StackingRegularCoveringCofinalRows.CoveringCofinalSelection
import Conjectures.YesMetaSetTheory.StackingCoveringTowerCollapseCofinality.RegularCollapseCoveringCofinality

/-! # Stacking 定理 3.4 的原共尾行与坍塌转移

在同一个比较阶段，左侧选择进入精细结构壳的原鼠及参数，右侧选择进入
原连续壳链转移图值域的凝聚行及参数。左侧子族保留折叠栈的原高度共尾图。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private set_predicate Stacking_hull_rows_at_d / stacking_hull_rows_at_m (F P H i a) in M :=
  ⟪∃ A p U, Rd_entry_d(i, A, F) ∧ Rd_entry_d(i, p, P) ∧ Rd_entry_d(a, U, H) ∧ A ∈ U ∧ p ∈ U⟫

private set_predicate Stacking_transfer_rows_at_d / stacking_transfer_rows_at_m (N P H f i a) in M :=
  ⟪∃ A p X t v, Rd_entry_d(i, A, N) ∧ Rd_entry_d(i, p, P) ∧ Rd_entry_d(a, X, H) ∧
    Rd_entry_d(t, A, f) ∧ Rd_entry_d(v, p, f) ∧ t ∈ X ∧ v ∈ X⟫

variable (C : M.Models ZFC)

/-- 选出同一个允许阶段。左侧由细壳上的进入见证启动，右侧的进入见证由
    β 行的原坍塌与原壳链的连续性推出。子族的转移图是两张实际坍塌的复合。 -/
theoremₛ stacking_regular_covering_cofinal_rows_l
    {ω γ c T R seed B Q towerGraph β Xβ Pβ fβ kβ η lam ν rows F G
      allowed H hullValues leftParams N rightParams targetStack Stackβ : M.Domain}
    (hw : M.IsOmega ω) (trT : M.TransitiveSet T) (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c T R)
    (oγ : M.IsOrdinal γ)
    (tower : Stacking_regular_covering_tower_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω γ c T R seed B Q towerGraph)
    (atβ : Rd_entry_d β Xβ towerGraph) (trPβ : M.TransitiveSet Pβ) (collapseβ : Mc_iso_d Xβ Pβ fβ)
    (reverseβ : ∀ x a, Rd_entry_d a x kβ ↔ Rd_entry_d x a fβ)
    (stackInSeed : M.mem targetStack seed) (stackβ : Rd_entry_d Stackβ targetStack kβ)
    (rowCf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) η lam) (stageCf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ν β)
    (different : ν ≠ η) (admissible : M.IsCofinalSubset allowed β)
    (rowFn : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F η)
    (rowRead : ∀ i A, Rd_entry_d i A F ↔ ∃ D, Rd_entry_d i D rows ∧ Rd_entry_d A D kβ)
    (height : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) G η lam)
    (heightRead : ∀ i a, Rd_entry_d i a G ↔ M.mem i η ∧ ∃ A, Rd_entry_d i A F ∧ Ra_height_d a A)
    (hullFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) H β hullValues) (hullMono : Cc_increasing_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) H)
    (leftFn : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) leftParams η)
    (enters : ∀ i, M.mem i η → ∃ a U A p, M.mem a β ∧ Rd_entry_d a U H ∧ Rd_entry_d i A F ∧
      Rd_entry_d i p leftParams ∧ M.mem A U ∧ M.mem p U)
    (rightFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) N η Stackβ)
    (rightParamFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) rightParams η Stackβ) :
    ∃ a X U Pα fα kα Stackα transition L V selectedRows selectedHeights,
      M.mem a β ∧ M.mem a allowed ∧ Rd_entry_d a X towerGraph ∧ Rd_entry_d a U H ∧
      M.TransitiveSet Pα ∧ Mc_iso_d X Pα fα ∧
      (∀ t x, Rd_entry_d x t kα ↔ Rd_entry_d t x fα) ∧
      Rd_entry_d Stackα targetStack kα ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) transition Stackα Stackβ ∧
      (∀ x y, Rd_entry_d x y transition ↔ M.mem x Stackα ∧
        ∃ t, M.mem t X ∧ Rd_entry_d x t kα ∧ Rd_entry_d y t kβ) ∧
      (∀ x x' y y', Rd_entry_d x y transition → Rd_entry_d x' y' transition →
        (M.mem x x' ↔ M.mem y y')) ∧
      M.IsCofinalSubset L η ∧ M.IsCofinalSubset V η ∧
      (∀ i A, Rd_entry_d i A selectedRows ↔ M.mem i L ∧ Rd_entry_d i A F) ∧
      (∀ i b, Rd_entry_d i b selectedHeights ↔ M.mem i L ∧ Rd_entry_d i b G) ∧
      (∀ i A p, Rd_entry_d i A selectedRows → Rd_entry_d i p leftParams → M.mem A U ∧ M.mem p U) ∧
      (∀ i A p, M.mem i V → Rd_entry_d i A N → Rd_entry_d i p rightParams →
        ∃ x y, Rd_entry_d x A transition ∧ Rd_entry_d y p transition) ∧
      ∀ x, M.mem x lam → ∃ i A b D, Rd_entry_d i A selectedRows ∧ Rd_entry_d i b selectedHeights ∧
        M.mem x b ∧ Ra_height_d b A ∧ Rd_entry_d i D rows ∧ Rd_entry_d A D kβ := by
  let oβ := admissible.1.1
  have βγ := tower.function.input_mem_of_pairMember atβ
  have collapseStackβ := (reverseβ targetStack Stackβ).mp stackβ
  have subStackβ : M.MemberSubset Stackβ Pβ :=
    trPβ Stackβ (collapseβ.function.bound_l collapseStackβ).2
  let φL : BinarySchema 3 := {
    code := closedₛ stacking_hull_rows_at_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let envL : Env M 3 := (⟨fun _ => F, fun _ => F⟩ : Env M 1).push leftParams |>.push H
  have satL i a : φL.denote envL i a ↔ Stacking_hull_rows_at_d F leftParams H i a :=
    readₛ stacking_hull_rows_at_sat_l (ZFC.models_zf_l C).1 ..
  obtain_dep ⟨gL, fnL, readL⟩ := ZFC.uniformize_formula_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C φL envL (X := η) (Y := β) (by
    intro i iη
    obtain ⟨a, U, A, p, aβ, aU, iA, ip, AU, pU⟩ := enters i iη
    exact ⟨a, aβ, (satL i a).mpr ⟨A, p, U, iA, ip, aU, AU, pU⟩⟩)
  let φR : BinarySchema 4 := {
    code := closedₛ stacking_transfer_rows_at_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  let envR : Env M 4 := (⟨fun _ => N, fun _ => N⟩ : Env M 1).push rightParams |>.push towerGraph |>.push fβ
  have satR i a : φR.denote envR i a ↔ Stacking_transfer_rows_at_d N rightParams towerGraph fβ i a :=
    readₛ stacking_transfer_rows_at_sat_l (ZFC.models_zf_l C).1 ..
  obtain_dep ⟨gR, fnR, readR⟩ := ZFC.uniformize_formula_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) C φR envR (X := η) (Y := β) (by
    intro i iη
    obtain ⟨A, ASβ, iA⟩ := rightFn.2.2 i iη
    obtain ⟨p, pSβ, ip⟩ := rightParamFn.2.2 i iη
    obtain ⟨t, tA⟩ := collapseβ.onto A (subStackβ A ASβ)
    obtain ⟨v, vp⟩ := collapseβ.onto p (subStackβ p pSβ)
    have tXβ := (collapseβ.function.bound_l tA).1
    have vXβ := (collapseβ.function.bound_l vp).1
    obtain ⟨s, Y, sβ, sY, tY⟩ := (tower.continuous β Xβ atβ admissible.1 t).mp tXβ
    obtain ⟨r, W, rβ, rW, vW⟩ := (tower.continuous β Xβ atβ admissible.1 v).mp vXβ
    rcases oβ.compare_eq_l (ZFC.models_zf_l C).1 sβ rβ with same | sr | rs
    · subst r
      have eq := tower.function.1.2 s Y W sY rW
      exact ⟨s, sβ, (satR i s).mpr ⟨A, p, Y, t, v, iA, ip, sY, tA, vp, tY, eq.symm ▸ vW⟩⟩
    · exact ⟨r, rβ, (satR i r).mpr ⟨A, p, W, t, v, iA, ip, rW, tA, vp,
        tower.increasing s r Y W sr sY rW t tY, vW⟩⟩
    · exact ⟨s, sβ, (satR i s).mpr ⟨A, p, Y, t, v, iA, ip, sY, tA, vp,
        tY, tower.increasing r s W Y rs rW sY v vW⟩⟩)
  obtain_dep ⟨l, L, lβ, cofL, fibresL⟩ := stacking_covering_stage_fibre_l (ZFC.models_zf_l C) rowCf stageCf different fnL
  obtain_dep ⟨r, V, rβ, cofV, fibresR⟩ := stacking_covering_stage_fibre_l (ZFC.models_zf_l C) rowCf stageCf different fnR
  obtain ⟨a, aAllowed, la, ra⟩ : ∃ a, M.mem a allowed ∧ M.mem l a ∧ M.mem r a := by
    rcases oβ.compare_eq_l (ZFC.models_zf_l C).1 lβ rβ with same | lr | rl
    · subst r
      obtain ⟨a, aAllowed, la⟩ := (admissible.2.2 l).mp lβ
      exact ⟨a, aAllowed, la, la⟩
    · obtain ⟨a, aAllowed, ra⟩ := (admissible.2.2 r).mp rβ
      exact ⟨a, aAllowed, (oβ.mem (admissible.2.1 a aAllowed)).transitive r ra l lr, ra⟩
    · obtain ⟨a, aAllowed, la⟩ := (admissible.2.2 l).mp lβ
      exact ⟨a, aAllowed, la, (oβ.mem (admissible.2.1 a aAllowed)).transitive l la r rl⟩
  have aβ := admissible.2.1 a aAllowed
  obtain ⟨X, _, aX⟩ := tower.function.2.2 a (oγ.transitive β βγ a aβ)
  obtain ⟨U, _, aU⟩ := hullFn.2.2 a aβ
  obtain_dep ⟨d, W, _, _, sub, elem, includes, _, _, _, _⟩ := tower.stages a X aX
  obtain_dep ⟨Pα, fα, kα, _, _, trPα, collapseα, _, reverseα, _, _⟩ :=
    selem_collapse_l (ZFC.models_zf_l C) hw trT dst sub elem
  have subX : M.MemberSubset X Xβ := tower.increasing a β X Xβ aβ aX atβ
  obtain ⟨Stackα, stackαPα, collapseStackα⟩ :=
    collapseα.function.2.1 targetStack (includes targetStack stackInSeed)
  have stackα := (reverseα targetStack Stackα).mpr collapseStackα
  obtainₛ transition, transitionFn, transitionRead := ⟪x ∈ Stackα ↦ y ∈ Stackβ |
    ∃ t ∈ X, Rd_entry_d(x, t, kα) ∧ Rd_entry_d(y, t, kβ)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
  case total =>
    intro x xStackα
    obtain ⟨t, tx⟩ := collapseα.onto x (trPα Stackα stackαPα x xStackα)
    have tX := (collapseα.function.bound_l tx).1
    obtain ⟨y, _, ty⟩ := collapseβ.function.2.1 t (subX t tX)
    exact ⟨y, t, tX, (reverseα t x).mpr tx, (reverseβ t y).mpr ty⟩
  case unique =>
    intro x _ y z hy hz
    obtain ⟨t, _, xt, yt⟩ := hy
    obtain ⟨v, _, xv, zv⟩ := hz
    have same := collapseα.injective t v x ((reverseα t x).mp xt) ((reverseα v x).mp xv)
    subst v
    exact (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l C)) collapseβ.function).1.2 t y z ((reverseβ t y).mp yt) ((reverseβ t z).mp zv)
  case bound =>
    rintro x y xStackα ⟨t, _, xt, yt⟩
    have tInStack := (collapseα.member t targetStack x Stackα ((reverseα t x).mp xt) collapseStackα).mpr xStackα
    exact (collapseβ.member t targetStack y Stackβ ((reverseβ t y).mp yt) collapseStackβ).mp tInStack
  have transitionInjective : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) transition Stackα Stackβ := by
    refine ⟨transitionFn, ?_⟩
    intro x y a xa ya
    obtain ⟨_, t, _, xt, at'⟩ := (transitionRead x a).mp xa
    obtain ⟨_, v, _, yv, av⟩ := (transitionRead y a).mp ya
    have eq := collapseβ.injective t v a ((reverseβ t a).mp at') ((reverseβ v a).mp av)
    subst v
    exact (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l C)) collapseα.function).1.2 t x y ((reverseα t x).mp xt) ((reverseα t y).mp yv)
  have transitionMember x x' y y' (xy : Rd_entry_d x y transition) (x'y' : Rd_entry_d x' y' transition) :
      M.mem x x' ↔ M.mem y y' := by
    obtain ⟨_, t, _, xt, yt⟩ := (transitionRead x y).mp xy
    obtain ⟨_, v, _, x'v, y'v⟩ := (transitionRead x' y').mp x'y'
    exact (collapseα.member t v x x' ((reverseα t x).mp xt) ((reverseα v x').mp x'v)).symm.trans
      (collapseβ.member t v y y' ((reverseβ t y).mp yt) ((reverseβ v y').mp y'v))
  obtainₛ selectedRows, rRows := ⟪F ↾ L⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
  obtainₛ selectedHeights, rHeights := ⟪G ↾ L⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
  refine ⟨a, X, U, Pα, fα, kα, Stackα, transition, L, V, selectedRows, selectedHeights,
    aβ, aAllowed, aX, aU, trPα, collapseα, reverseα, stackα, transitionInjective, transitionRead, transitionMember,
    cofL, cofV, rRows.2, rHeights.2, ?_, ?_, ?_⟩
  · intro i A p iA ip
    obtain ⟨iL, iF⟩ := (rRows.2 i A).mp iA
    obtain ⟨_, s, sl, is⟩ := (fibresL i).mp iL
    obtain ⟨D, q, Y, iD, iq, sY, DY, qY⟩ := (satL i s).mp (readL i s is)
    have sa := (oβ.mem aβ).transitive l la s sl
    have eD := rowFn.2.1.2 i D A iD iF
    have eq := leftFn.2.1.2 i q p iq ip
    exact ⟨eD ▸ hullMono s a Y U sa sY aU D DY, eq ▸ hullMono s a Y U sa sY aU q qY⟩
  · intro i A p iV iA ip
    obtain ⟨_, s, sr, is⟩ := (fibresR i).mp iV
    obtain ⟨D, q, Y, t, v, iD, iq, sY, tD, vq, tY, vY⟩ := (satR i s).mp (readR i s is)
    have sa := (oβ.mem aβ).transitive r ra s sr
    have tX := tower.increasing s a Y X sa sY aX t tY
    have vX := tower.increasing s a Y X sa sY aX v vY
    obtain ⟨x, _, tx⟩ := collapseα.function.2.1 t tX
    obtain ⟨y, _, vy⟩ := collapseα.function.2.1 v vX
    have eD := rightFn.1.2 i D A iD iA
    have eq := rightParamFn.1.2 i q p iq ip
    have tInStack := (collapseβ.member t targetStack A Stackβ (eD ▸ tD) collapseStackβ).mpr
      (rightFn.output_mem_of_pairMember iA)
    have vInStack := (collapseβ.member v targetStack p Stackβ (eq ▸ vq) collapseStackβ).mpr
      (rightParamFn.output_mem_of_pairMember ip)
    exact ⟨x, y, (transitionRead x A).mpr ⟨(collapseα.member t targetStack x Stackα tx collapseStackα).mp tInStack,
      t, tX, (reverseα t x).mpr tx, (reverseβ t A).mpr (eD ▸ tD)⟩,
      (transitionRead y p).mpr ⟨(collapseα.member v targetStack y Stackα vy collapseStackα).mp vInStack,
        v, vX, (reverseα v y).mpr vy, (reverseβ v p).mpr (eq ▸ vq)⟩⟩
  · intro x xLam
    obtain ⟨R₀, range, _⟩ := height.isLimit.2.2
    obtain ⟨b, bR, xb⟩ := ((height.range_isCofinalSubset (ZFC.models_zf_l C).1 range).2.2 x).mp xLam
    obtain ⟨j, jb⟩ := (range b).mp bR
    have gFn := height.isSetFunctionFromTo
    have jη := gFn.input_mem_of_pairMember jb
    obtain ⟨i, iL, ji⟩ := (cofL.2.2 j).mp jη
    have iη := cofL.2.1 i iL
    obtain ⟨h, hlam, ih⟩ := gFn.2.2 i iη
    have bh := height.isIncreasing.2 j jη i iη ji b h jb ih
    have xh := (height.isLimitOrdinal.1.mem hlam).transitive b bh x xb
    obtain ⟨_, A, iA, hA⟩ := (heightRead i h).mp ih
    obtain ⟨D, iD, AD⟩ := (rowRead i A).mp iA
    exact ⟨i, A, h, D, (rRows.2 i A).mpr ⟨iL, iA⟩,
      (rHeights.2 i h).mpr ⟨iL, ih⟩, xh, hA, iD, AD⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
