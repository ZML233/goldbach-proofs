import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.Model.SetTheory.Embedding.Range
import YesMetaZFC.Model.SetTheory.Embedding.TransitiveRestriction

/-! # Stacking mice，Lemma 5.1 Claim 3

从 Claim 2 的内部限制图构造复合 k = π(χ) ∘ (π ↾ P)。
把 χ 逆转到其像后，Mostowski 坍塌固定其中的传递栈。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThree
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在目标传递模型中构造实际复合图。以 (π ↾ H) ∘ χ 证明其初等性，
    并由 χ 对传递栈的固定逐点识别复合在栈上的值。 -/
theoremₛ stacking_kunen_certifying_graph_l
    {ω X Y R S c d π P Q H T χ χ' h Stack p e t Rₚ Rₑ Rₜ : M.Domain}
    (wf : WellFounded M.mem)
    (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (πmap : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (trP : M.TransitiveSet P) (trStack : M.TransitiveSet Stack)
    (trH : M.TransitiveSet H) (trT : M.TransitiveSet T)
    (pCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) p P Rₚ) (hCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) e H Rₑ) (tCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) t T Rₜ)
    (χmap : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω p e P H χ)
    (cover : ∀ a, M.mem a Stack → ∃ b, Rd_entry_d b a χ)
    (pImage : Rd_entry_d P Q π) (hImage : Rd_entry_d H T π)
    (χImage : Rd_entry_d χ χ' π)
    (pY : M.mem P Y) (hY : M.mem h Y) (hFn : Fn0_d P Q h)
    (restrict : ∀ x y, Rd_entry_d x y h ↔ M.mem x P ∧ Rd_entry_d x y π)
    (ny : Nonempty {x // M.mem x Y}) (ky : (rt_model_l Y ny).Models KP) :
    ∃ k, M.mem k Y ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω p t P T k ∧
      (∀ x z, Rd_entry_d x z k ↔
        M.mem x P ∧ ∃ y, Rd_entry_d x y π ∧ Rd_entry_d y z χ') ∧
      M.MemberSubset Stack P ∧
      (∀ x, M.mem x Stack → ∀ z, Rd_entry_d x z k ↔ Rd_entry_d x z π) := by
  obtain ⟨stackP, χFixed⟩ := mem_embedding_fixed_l Z trP χmap.1
    (fun _ _ _ _ xa yb => χmap.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw pCode hCode xa yb) trStack cover
  have χFn := (πmap.function_l Z hw trX trY src dst pImage hImage χImage).mp
    (fn0_of_function_l (ZF.modelsKP Z) χmap.1.1)
  let N := rt_model_l Y ny
  let A : N.Domain := ⟨P, pY⟩
  let B : N.Domain := ⟨Q, πmap.1.1.output_mem_of_pairMember pImage⟩
  let C : N.Domain := ⟨T, πmap.1.1.output_mem_of_pairMember hImage⟩
  let f : N.Domain := ⟨h, hY⟩
  let g : N.Domain := ⟨χ', πmap.1.1.output_mem_of_pairMember χImage⟩
  have fFn := (rt_fn_l trY ny Z.1 A B f).mpr hFn
  have gFn := (rt_fn_l trY ny Z.1 B C g).mpr χFn
  obtain_dep ⟨k, comp⟩ := cp0_exists_l ky fFn gFn
  have outer := (rt_cp_l trY ny Z.1 A B C f g k).mp comp
  have graph x z : Rd_entry_d x z k.val ↔
      M.mem x P ∧ ∃ y, Rd_entry_d x y π ∧ Rd_entry_d y z χ' := by
    refine (outer.entry_l hFn χFn).trans ⟨?_, ?_⟩
    · rintro ⟨y, xy, yz⟩
      obtain ⟨hx, xy'⟩ := (restrict x y).mp xy
      exact ⟨hx, y, xy', yz⟩
    · rintro ⟨hx, y, xy, yz⟩
      exact ⟨y, (restrict x y).mpr ⟨hx, xy⟩, yz⟩
  obtain_dep ⟨j, jMap, jRead⟩ := πmap.transitive_restrict_l
    Z wf hw trX trY src dst hImage trH trT hCode tCode
  obtain_dep ⟨l, lMap, lRead⟩ := smap_comp_kp_l (ZF.modelsKP Z) χmap jMap
  have eq : l = k.val := by
    apply (fn0_of_function_l (ZF.modelsKP Z) lMap.1.1).ext_l Z.1 outer.1
    intro x hx
    obtain_dep ⟨y, hy, xy⟩ := χmap.1.1.2.2 x hx
    obtain_dep ⟨z, _, yz⟩ := πmap.1.1.2.2 y
      (trX H (πmap.1.1.input_mem_of_pairMember hImage) y hy)
    obtain_dep ⟨w, _, xw⟩ := πmap.1.1.2.2 x
      (trX P (πmap.1.1.input_mem_of_pairMember pImage) x hx)
    have wz := (πmap.entry_l Z hw trX trY src dst xw yz χImage).mp xy
    exact ⟨z, (lRead x z).mpr ⟨y, xy, (jRead y z).mpr ⟨hy, yz⟩⟩,
      (graph x z).mpr ⟨hx, w, xw, wz⟩⟩
  refine ⟨k.val, k.property, eq ▸ lMap, graph, stackP, fun x hx z => ⟨?_, ?_⟩⟩
  · intro xz
    obtain_dep ⟨_, y, xy, yz⟩ := (graph x z).mp xz
    have yy := (πmap.entry_l Z hw trX trY src dst xy xy χImage).mp (χFixed x hx)
    exact (fn0_function_l (ZF.modelsKP Z) χFn).1.2 y y z yy yz ▸ xy
  · intro xz
    have zz := (πmap.entry_l Z hw trX trY src dst xz xz χImage).mp (χFixed x hx)
    exact (graph x z).mpr ⟨stackP x hx, z, xz, zz⟩

include Z in
/-- 在 N 内分离栈中属于 κ 的子集，再收集截断扩张子的实际有序对。
    逐边方程使用原 π；构造中只使用 N 内已有的 k。 -/
theoremₛ stacking_kunen_extender_trace_l
    {Y P T k π Stack κ μ : M.Domain}
    (trY : M.TransitiveSet Y)
    (ny : Nonempty {x // M.mem x Y}) (ky : (rt_model_l Y ny).Models KP)
    (pY : M.mem P Y) (tY : M.mem T Y) (kY : M.mem k Y)
    (stackY : M.mem Stack Y) (κY : M.mem κ Y) (μY : M.mem μ Y)
    (kFn : Fn0_d P T k) (stackP : M.MemberSubset Stack P)
    (agree : ∀ x, M.mem x Stack → ∀ z, Rd_entry_d x z k ↔ Rd_entry_d x z π) :
    ∃ D F, M.mem D Y ∧ M.mem F Y ∧
      (∀ x, M.mem x D ↔ M.mem x Stack ∧ M.MemberSubset x κ) ∧
      ∀ x z, Rd_entry_d x z F ↔ M.mem x D ∧
        ∃ y, Rd_entry_d x y π ∧ ∀ a, M.mem a z ↔ M.mem a y ∧ M.mem a μ := by
  let N := rt_model_l Y ny
  let P₀ : N.Domain := ⟨P, pY⟩
  let T₀ : N.Domain := ⟨T, tY⟩
  let S₀ : N.Domain := ⟨Stack, stackY⟩
  let K : N.Domain := ⟨κ, κY⟩
  let L : N.Domain := ⟨μ, μY⟩
  let f : N.Domain := ⟨k, kY⟩
  have fn := (rt_fn_l trY ny Z.1 P₀ T₀ f).mpr kFn
  let τ : Delta0UnarySchema 1 := {
    code := closedₛ Formula.subset .newest (.bound 1)
    delta0 := deltaₛ .atom _ _ _ }
  let η : Env N 1 := ⟨fun _ => K, fun _ => K⟩
  have subset (x : N.Domain) : τ.toUnarySchema.denote η x ↔ N.MemberSubset x K := by
    simp only [schema_eval, τ, Formula.satisfies_subset_iff] <;> rfl
  obtain_dep ⟨D, cut⟩ := KP.separation_exists_d ky τ η S₀
  have dom (x : M.Domain) : M.mem x D.val ↔ M.mem x Stack ∧ M.MemberSubset x κ := by
    constructor
    · intro hx
      let a : N.Domain := ⟨x, trY D.val D.property x hx⟩
      obtain ⟨ha, sub⟩ := (cut a).mp hx
      exact ⟨ha, fun z hz => (subset a).mp sub ⟨z, trY x a.property z hz⟩ hz⟩
    · rintro ⟨hx, sub⟩
      let a : N.Domain := ⟨x, trY Stack stackY x hx⟩
      exact (cut a).mpr ⟨hx, (subset a).mpr fun z hz => sub z.val hz⟩
  let ρ : Env N 3 := ⟨fun i => [f, T₀, L].get i, fun _ => L⟩
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 3) (.conj
      (rd_entry0_m (.bound 2) .newest (.bound 3))
      (.conj (Formula.subset (.bound 1) .newest)
        (.conj (Formula.subset (.bound 1) (.bound 5))
          (Formula.forallMem (.bound 5) (.imp (.mem .newest (.bound 1)) (.mem .newest (.bound 2)))))))
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..)
      (.conj (.atom _ _ _) (.conj (.atom _ _ _) (.forallMem _ (.imp (.mem _ _) (.mem _ _)))))) }
  let σ := S1_binary.of_delta0 φ
  have values (x z : N.Domain) : σ.schema.denote ρ x z ↔
      ∃ y, N.mem y T₀ ∧ Rd_entry_d x y f ∧
        ∀ a, N.mem a z ↔ N.mem a y ∧ N.mem a L := by
    rw [S1_binary.of_delta0_sat_l]
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_subset_iff, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_mem_iff, rd_entry0_sat_l ky.1]
    change (∃ y, N.mem y T₀ ∧ Rd_entry_d x y f ∧ N.MemberSubset z y ∧
      N.MemberSubset z L ∧ (∀ a, N.mem a L → N.mem a y → N.mem a z)) ↔ _
    refine exists_congr fun y => and_congr_right fun _ => and_congr_right fun _ => ?_
    exact ⟨fun ⟨zy, zl, yz⟩ a =>
      ⟨fun ha => ⟨zy a ha, zl a ha⟩, fun ⟨hy, hl⟩ => yz a hl hy⟩,
      fun h => ⟨fun a ha => ((h a).mp ha).1, fun a ha => ((h a).mp ha).2,
        fun a hl hy => (h a).mpr ⟨hy, hl⟩⟩⟩
  have domP (x : N.Domain) (hx : N.mem x D) : N.mem x P₀ :=
    stackP x.val ((dom x.val).mp hx).1
  obtain_dep ⟨F, pairs⟩ := KP.s1_graph_l ky σ ρ D
    (fun x hx => by
      obtain_dep ⟨y, hy, xy⟩ := fn.2.1 x (domP x hx)
      obtain ⟨z, inter⟩ := KP.intersection_exists_d ky y L
      exact ⟨z, (values x z).mpr ⟨y, hy, xy, inter⟩⟩)
    (fun x hx z w hz hw => by
      obtain_dep ⟨y, hy, xy, iz⟩ := (values x z).mp hz
      obtain_dep ⟨b, hb, xb, iw⟩ := (values x w).mp hw
      have eq := fn.2.2 x (domP x hx) y hy b hb xy xb
      subst b
      exact ky.1.eq_of_same_members z w fun a => (iz a).trans (iw a).symm)
  have edges (x z : N.Domain) :
      Rd_entry_d x z F ↔ N.mem x D ∧ σ.schema.denote ρ x z := by
    constructor
    · rintro ⟨p, pxz, pF⟩
      obtain_dep ⟨a, ha, b, hb, pab⟩ := (pairs p).mp pF
      obtain ⟨rfl, rfl⟩ := kpair_injective_l N pab pxz
      exact ⟨ha, hb⟩
    · rintro ⟨hx, hz⟩
      obtain ⟨p, pxz⟩ := (kp_pair_l ky).total x z
      exact ⟨p, pxz, (pairs p).mpr ⟨x, hx, z, hz, pxz⟩⟩
  have entry := rt_entry_l trY ny Z.1
  refine ⟨D.val, F.val, D.property, F.property, dom, fun x z => ⟨?_, ?_⟩⟩
  · intro xz
    have bounds := rd_entry_transitive_l trY F.property xz
    let a : N.Domain := ⟨x, bounds.1⟩
    let b : N.Domain := ⟨z, bounds.2⟩
    obtain ⟨xD, h⟩ := (edges a b).mp ((entry a b F).mpr xz)
    obtain_dep ⟨y, _, ay, iz⟩ := (values a b).mp h
    refine ⟨xD, y.val, (agree x ((dom x).mp xD).1 y.val).mp ((entry a y f).mp ay), fun t => ⟨?_, ?_⟩⟩
    · intro ht
      exact (iz ⟨t, trY z bounds.2 t ht⟩).mp ht
    · rintro ⟨ty, tμ⟩
      exact (iz ⟨t, trY y.val y.property t ty⟩).mpr ⟨ty, tμ⟩
  · rintro ⟨xD, y, xy, iz⟩
    have xyk := (agree x ((dom x).mp xD).1 y).mpr xy
    have bounds := rd_entry_transitive_l trY kY xyk
    let a : N.Domain := ⟨x, bounds.1⟩
    let b : N.Domain := ⟨y, bounds.2⟩
    obtain ⟨w, iw⟩ := KP.intersection_exists_d ky b L
    have eq : w.val = z := Z.1.eq_of_same_members w.val z fun t => by
      constructor
      · intro ht
        exact (iz t).mpr ((iw ⟨t, trY w.val w.property t ht⟩).mp ht)
      · intro ht
        obtain ⟨ty, tμ⟩ := (iz t).mp ht
        exact (iw ⟨t, trY y bounds.2 t ty⟩).mpr ⟨ty, tμ⟩
    have ab := (entry a b f).mpr xyk
    have hw := (values a w).mpr ⟨b, (fn.bound_l ab).2, ab, iw⟩
    exact eq ▸ (entry a w F).mp ((edges a w).mpr ⟨xD, hw⟩)

end YesMetaZFC.SetTheory.InnerModel.Stacking.StackingKunenClaimThree
