import Conjectures.YesMetaSetTheory.SharpMomegaOriginalExtenderFiniteFragments.ActiveExtenderAtom

/-! # 传递包络内的原主动原子

测试集用实际测试函数的边读取。支撑及测度值由原扩张子图所在的传递包络界定。
这样三元原子的三个槽都可以是变量，片段本身仍须是原测度图的精确限制。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (ext : Extensional M) in
private set_predicate Momega_isc_test_row_d / momega_isc_test_row_m
    (ω κ ζ G g a T V) in M using ext :=
  ⟪(∃ n ∈ ω, fn0_sat_l(n, ζ, a)) ∧
    (∃ i ∈ κ, rd_entry0_sat_l(i, T, g)) ∧ rd_entry0_sat_l(a, V, G) ∧ T ∈ V⟫

private theoremₛ momega_isc_test_row_delta_l {d} (ω κ ζ G g a T V : Term d) :
    (momega_isc_test_row_m ω κ ζ G g a T V).IsDelta0 :=
  .conj (.existsMem _ (fn0_delta_l ..))
    (.conj (.existsMem _ (rd_entry0_delta_l ..)) (.conj (rd_entry0_delta_l ..) (.mem ..)))

variable (ext : Extensional M) in
set_predicate Momega_isc_bounded_atom_d / momega_isc_bounded_atom_m
    (U ω κ ζ G D g) in M using ext :=
  ⟪fn0_sat_l(κ, U, g) ∧
    (∀ p ∈ D, ∃ a ∈ U, ∃ T ∈ U, ∃ V ∈ U,
      kpair0_sat_l(p, a, T) ∧ Momega_isc_test_row_d(ω, κ, ζ, G, g, a, T, V)) ∧
    (∀ a ∈ U, ∀ T ∈ U, ∀ V ∈ U,
      Momega_isc_test_row_d(ω, κ, ζ, G, g, a, T, V) → rd_entry0_sat_l(a, T, D))⟫

theoremₛ momega_isc_bounded_atom_delta_l {d} (U ω κ ζ G D g : Term d) :
    (momega_isc_bounded_atom_m U ω κ ζ G D g).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj
    (.forallMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (kpair0_delta_l ..) (momega_isc_test_row_delta_l ..))))))
    (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (momega_isc_test_row_delta_l ..) (rd_entry0_delta_l ..))))))

/-- 片段闭合条件由实际边来界定。函数的值域由同一图恢复。 -/
theoremₛ momega_isc_bounded_atom_iff_l (Z : M.Models ZF)
    {U ω κ ζ G D g L X : M.Domain} (tr : M.TransitiveSet U)
    (GU : M.mem G U) (gU : M.mem g U) (gX : M.mem g X) (ζL : M.mem ζ L) :
    Momega_isc_bounded_atom_d U ω κ ζ G D g ↔
      Momega_extender_atom_d (ZF.modelsKP Z) ω κ L X G D g ζ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  constructor
  · rintro ⟨fn, list, complete⟩
    obtain_dep ⟨C, range⟩ := rd_fun_exists_l k .range g g g
    have tests : M.IsRangeOf I C g := range
    have fnC : M.IsSetFunctionFromTo I g κ C := by
      have f := fn0_function_l k fn
      refine ⟨f.1, f.2.1, fun i hi => ?_⟩
      obtain_dep ⟨T, _, iT⟩ := fn.2.1 i hi
      exact ⟨T, (tests T).mpr ⟨i, iT⟩, iT⟩
    refine ⟨ζL, gX, C, fn0_of_function_l k fnC, tests, fun p => ⟨?_, ?_⟩⟩
    · intro pD
      obtain_dep ⟨a, _, T, _, V, _, pair, small, ⟨i, _, edge⟩, row, hit⟩ := list p pD
      exact ⟨a, T, pair, small, (tests T).mpr ⟨i, edge⟩, V, row, hit⟩
    · rintro ⟨a, T, pair, small, tC, V, row, hit⟩
      obtain_dep ⟨i, edge⟩ := (tests T).mp tC
      obtain ⟨aU, vU⟩ := rd_entry_transitive_l tr GU row
      have tU := (rd_entry_transitive_l tr gU edge).2
      obtain_dep ⟨q, tag, qD⟩ := complete a aU T tU V vU
        ⟨small, ⟨i, (fn.bound_l edge).1, edge⟩, row, hit⟩
      exact kpair_unique_l M Z.1 tag pair ▸ qD
  · rintro ⟨_, _, C, fn, range, fragment⟩
    have values T (tC : M.mem T C) : ∃ i, M.mem i κ ∧ Rd_entry_d i T g := by
      obtain_dep ⟨i, edge⟩ := (range T).mp tC
      exact ⟨i, (fn.bound_l edge).1, edge⟩
    refine ⟨fn.mono_target_l (fun T tC => ?_), ?_, ?_⟩
    · obtain_dep ⟨i, _, edge⟩ := values T tC
      exact (rd_entry_transitive_l tr gU edge).2
    · intro p pD
      obtain_dep ⟨a, T, pair, small, tC, V, row, hit⟩ := (fragment p).mp pD
      obtain ⟨aU, vU⟩ := rd_entry_transitive_l tr GU row
      obtain_dep ⟨i, hκ, edge⟩ := values T tC
      exact ⟨a, aU, T, (rd_entry_transitive_l tr gU edge).2, V, vU, pair,
        small, ⟨i, hκ, edge⟩, row, hit⟩
    · rintro a _ T _ V _ ⟨small, ⟨i, _, edge⟩, row, hit⟩
      obtain_dep ⟨p, pair⟩ := I.total a T
      exact ⟨p, pair, (fragment p).mpr
        ⟨a, T, pair, small, (range T).mpr ⟨i, edge⟩, V, row, hit⟩⟩

/-- 共同查询界落在截取支撑内时，更换完整图不改变实参的原子真值。 -/
theoremₛ Momega_extender_atom_d.support_cut_iff_l (k : M.Models KP)
    {ω κ ζ G D g ξ L X F : M.Domain}
    (cut : Momega_support_cut_d ω L F G) (oξ : M.IsOrdinal ξ)
    (inside : M.MemberSubset ξ L) :
    Momega_extender_atom_d k ω κ ξ X F D g ζ ↔
      Momega_extender_atom_d k ω κ ξ X G D g ζ := by
  have fragment {C} (ζξ : M.mem ζ ξ) :
      Momega_extender_fragment_d ω ζ C F D ↔ Momega_extender_fragment_d ω ζ C G D := by
    have read (p) :
        (∃ a T, KPair_d M p a T ∧ (∃ n, M.mem n ω ∧ Fn0_d n ζ a) ∧ M.mem T C ∧
          ∃ V, Rd_entry_d a V F ∧ M.mem T V) ↔
        (∃ a T, KPair_d M p a T ∧ (∃ n, M.mem n ω ∧ Fn0_d n ζ a) ∧ M.mem T C ∧
          ∃ V, Rd_entry_d a V G ∧ M.mem T V) := by
      constructor
      · rintro ⟨a, T, pair, ⟨n, nw, ha⟩, tC, V, row, hit⟩
        exact ⟨a, T, pair, ⟨n, nw, ha⟩, tC, V,
          cut.entry_l.mpr ⟨⟨n, nw, ha.mono_target_l (fun y hy => inside y (oξ.transitive ζ ζξ y hy))⟩, row⟩, hit⟩
      · rintro ⟨a, T, pair, finite, tC, V, row, hit⟩
        exact ⟨a, T, pair, finite, tC, V, (cut.entry_l.mp row).2, hit⟩
    exact ⟨fun h p => (h p).trans (read p), fun h p => (h p).trans (read p).symm⟩
  exact ⟨fun ⟨ζξ, gX, C, fn, range, h⟩ => ⟨ζξ, gX, C, fn, range, (fragment ζξ).mp h⟩,
    fun ⟨ζξ, gX, C, fn, range, h⟩ => ⟨ζξ, gX, C, fn, range, (fragment ζξ).mpr h⟩⟩

end YesMetaZFC.SetTheory.InnerModel

