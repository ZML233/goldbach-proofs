import Conjectures.YesMetaSetTheory.SharpMomegaOriginalExtenderFiniteFragments.ActiveExtenderAtom

/-! # 主动测度片段的初等像

传递容器界住测度图的支撑和值。用同一有界公式搬运片段的充分性和必要性，
并随测试函数搬运它的整个实际值域。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (ext : Extensional M) in
private set_predicate Momega_fragment_box_d / momega_fragment_box_m (ω ξ C F D U) in M using ext :=
  ⟪Formula.satisfies_isTransitive_iff(U) ∧ F ∈ U ∧
    (∀ p ∈ D, ∃ a ∈ U, ∃ T ∈ C, ∃ V ∈ U,
      kpair0_sat_l(p, a, T) ∧ (∃ n ∈ ω, fn0_sat_l(n, ξ, a)) ∧
        rd_entry0_sat_l(a, V, F) ∧ T ∈ V) ∧
    (∀ a ∈ U, ∀ T ∈ C, ∀ V ∈ U,
      (∃ n ∈ ω, fn0_sat_l(n, ξ, a)) ∧ rd_entry0_sat_l(a, V, F) ∧ T ∈ V →
        rd_entry0_sat_l(a, T, D))⟫

private theoremₛ momega_fragment_box_delta_l {n} (ω ξ C F D U : Term n) :
    (momega_fragment_box_m ω ξ C F D U).IsDelta0 := by
  refine .conj (Formula.isTransitive_delta0 _) (.conj (.mem ..) (.conj ?_ ?_))
  · exact .forallMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (kpair0_delta_l ..) (.conj (.existsMem _ (fn0_delta_l ..))
        (.conj (rd_entry0_delta_l ..) (.mem ..)))))))
  · exact .forallMem _ (.forallMem _ (.forallMem _
      (.imp (.conj (.existsMem _ (fn0_delta_l ..)) (.conj (rd_entry0_delta_l ..) (.mem ..)))
        (rd_entry0_delta_l ..))))

private theoremₛ momega_fragment_box_iff_l (k : M.Models KP) {ω ξ C F D U : M.Domain} :
    Momega_fragment_box_d ω ξ C F D U ↔
      M.TransitiveSet U ∧ M.mem F U ∧ Momega_extender_fragment_d ω ξ C F D := by
  constructor
  · rintro ⟨tu, fU, list, complete⟩
    refine ⟨tu, fU, fun p => ⟨?_, ?_⟩⟩
    · intro pD
      obtain_dep ⟨a, _, T, tC, V, _, pair, finite, row, hit⟩ := list p pD
      exact ⟨a, T, pair, finite, tC, V, row, hit⟩
    · rintro ⟨a, T, pair, finite, tC, V, row, hit⟩
      obtain ⟨aU, vU⟩ := rd_entry_transitive_l tu fU row
      obtain_dep ⟨q, qPair, qD⟩ := complete a aU T tC V vU ⟨finite, row, hit⟩
      exact kpair_unique_l M k.1 qPair pair ▸ qD
  · rintro ⟨tu, fU, fragment⟩
    refine ⟨tu, fU, ?_, ?_⟩
    · intro p pD
      obtain_dep ⟨a, T, pair, finite, tC, V, row, hit⟩ := (fragment p).mp pD
      obtain ⟨aU, vU⟩ := rd_entry_transitive_l tu fU row
      exact ⟨a, aU, T, tC, V, vU, pair, finite, row, hit⟩
    · intro a _ T tC V _ test
      obtain_dep ⟨p, pair⟩ := (kp_pair_l k).total a T
      exact ⟨p, pair, (fragment p).mpr ⟨a, T, pair, test.1, tC, V, test.2.1, test.2.2⟩⟩

variable (ext : Extensional M) in
private set_predicate Momega_test_range_d / momega_test_range_m (κ C g) in M using ext :=
  ⟪fn0_sat_l(κ, C, g) ∧ ∀ T ∈ C, ∃ i ∈ κ, rd_entry0_sat_l(i, T, g)⟫

private theoremₛ momega_test_range_delta_l {n} (κ C g : Term n) :
    (momega_test_range_m κ C g).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))

private theoremₛ momega_test_range_iff_l (k : M.Models KP) {κ C g : M.Domain} :
    Momega_test_range_d κ C g ↔ Fn0_d κ C g ∧ M.IsRangeOf (kp_pair_l k) C g := by
  constructor
  · rintro ⟨fn, onto⟩
    refine ⟨fn, fun T => ⟨?_, ?_⟩⟩
    · intro tC
      obtain_dep ⟨i, _, edge⟩ := onto T tC
      exact ⟨i, edge⟩
    · rintro ⟨i, edge⟩
      exact (fn.bound_l edge).2
  · rintro ⟨fn, range⟩
    refine ⟨fn, fun T tC => ?_⟩
    obtain_dep ⟨i, edge⟩ := (range T).mp tC
    exact ⟨i, (fn.bound_l edge).1, edge⟩

variable (Z : M.Models ZF)

/-- 在同一初等图上搬运实际有界测度片段及测试值域，得到目标短图上的主动原子。 -/
theoremₛ momega_extender_atom_from_fragment_image_l
    {ω b d X N R S i κ κ' L L' ξ ξ' C C' F F' D D' U U' g g' : M.Domain}
    (hw : M.IsOmega ω) (tX : M.TransitiveSet X) (tN : M.TransitiveSet N)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) b X R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b d X N i)
    (ww : Rd_entry_d ω ω i) (kk : Rd_entry_d κ κ' i) (ll : Rd_entry_d L L' i)
    (xx : Rd_entry_d ξ ξ' i) (cc : Rd_entry_d C C' i) (ff : Rd_entry_d F F' i)
    (dd : Rd_entry_d D D' i) (uu : Rd_entry_d U U' i) (gg : Rd_entry_d g g' i)
    (ξL : M.mem ξ L) (tu : M.TransitiveSet U) (fU : M.mem F U)
    (fn : Fn0_d κ C g) (range : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) C g)
    (fragment : Momega_extender_fragment_d ω ξ C F D) :
    Momega_extender_atom_d (ZF.modelsKP Z) ω κ' L' N F' D' g' ξ' := by
  have box := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw tX tN src dst map (n := 6)
    (momega_fragment_box_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
    (momega_fragment_box_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl)
    (momega_fragment_box_delta_l ..)
    ⟨Fin.cases U (Fin.cases D (Fin.cases F (Fin.cases C (Fin.cases ξ (fun _ => ω))))), fun _ => ω⟩
    ⟨Fin.cases U' (Fin.cases D' (Fin.cases F' (Fin.cases C' (Fin.cases ξ' (fun _ => ω))))), fun _ => ω⟩
    (Fin.cases uu (Fin.cases dd (Fin.cases ff (Fin.cases cc (Fin.cases xx (fun _ => ww))))))
  simp only [momega_fragment_box_sat_l Z.1] at box
  have fragment' := ((momega_fragment_box_iff_l (ZF.modelsKP Z)).mp
    (box.mp ((momega_fragment_box_iff_l (ZF.modelsKP Z)).mpr ⟨tu, fU, fragment⟩))).2.2
  have tests := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw tX tN src dst map (n := 3)
    (momega_test_range_m (.bound 2) (.bound 1) .newest)
    (momega_test_range_m_freeClosed _ _ _ rfl rfl rfl) (momega_test_range_delta_l ..)
    ⟨Fin.cases g (Fin.cases C (fun _ => κ)), fun _ => κ⟩
    ⟨Fin.cases g' (Fin.cases C' (fun _ => κ')), fun _ => κ'⟩
    (Fin.cases gg (Fin.cases cc (fun _ => kk)))
  simp only [momega_test_range_sat_l Z.1] at tests
  obtain ⟨fn', range'⟩ := (momega_test_range_iff_l (ZF.modelsKP Z)).mp
    (tests.mp ((momega_test_range_iff_l (ZF.modelsKP Z)).mpr ⟨fn, range⟩))
  exact ⟨(map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst xx ll).mp ξL, map.1.1.output_mem_of_pairMember gg,
    C', fn', range', fragment'⟩

end YesMetaZFC.SetTheory.InnerModel

