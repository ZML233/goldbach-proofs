import Conjectures.YesMetaSetTheory.SharpMomegaOriginalExtenderFiniteFragments.ActiveExtenderAtom
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRudimentary

/-! # 共同片段中的有界限制公式

除掉顶谓词后，检查有限支撑、测试函数和两张实际片段之间的交。传递容器
界住有序对坐标，因此局部检查为 Δ₀，能在原 premouse 的被动语言中读取。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (ext : Extensional M) in
private set_predicate Momega_local_test_d / momega_local_test_m (ω κ ξ g U p) in M using ext :=
  ⟪∃ a ∈ U, ∃ T ∈ U, kpair0_sat_l(p, a, T) ∧
    (∃ n ∈ ω, fn0_sat_l(n, ξ, a)) ∧ ∃ j ∈ κ, rd_entry0_sat_l(j, T, g)⟫

private theoremₛ momega_local_test_delta_l {d} (ω κ ξ g U p : Term d) :
    (momega_local_test_m ω κ ξ g U p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.conj (.existsMem _ (fn0_delta_l ..)) (.existsMem _ (rd_entry0_delta_l ..)))))

variable (ext : Extensional M) in
/-- `S` 是共同片段 `D` 在界 `ξ` 及测试列 `g` 上的实际限制。 -/
set_predicate Momega_local_piece_d / momega_local_piece_m (ω κ D b δ S g ξ U) in M using ext :=
  ⟪ξ ∈ δ ∧ Formula.satisfies_isTransitive_iff(U) ∧ D ⊆ U ∧ fn0_sat_l(κ, U, g) ∧
    (∀ j ∈ κ, ∃ T ∈ U, rd_entry0_sat_l(j, T, g) ∧ ∃ k ∈ κ, rd_entry0_sat_l(k, T, b)) ∧
    (∀ p ∈ S, p ∈ D ∧ Momega_local_test_d(ω, κ, ξ, g, U, p)) ∧
    (∀ p ∈ D, Momega_local_test_d(ω, κ, ξ, g, U, p) → p ∈ S)⟫

theoremₛ momega_local_piece_delta_l {d} (ω κ D b δ S g ξ U : Term d) :
    (momega_local_piece_m ω κ D b δ S g ξ U).IsDelta0 :=
  .conj (.mem ..) (.conj (Formula.isTransitive_delta0 _) (.conj (.atom ..)
    (.conj (fn0_delta_l ..)
      (.conj (.forallMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
        (.existsMem _ (rd_entry0_delta_l ..)))))
        (.conj (.forallMem _ (.conj (.mem ..) (momega_local_test_delta_l ..)))
          (.forallMem _ (.imp (momega_local_test_delta_l ..) (.mem ..))))))))

variable (ext : Extensional M) in
set_predicate Momega_piece_family_d / momega_piece_family_m (ω κ D b δ n H D₀ B₀ U) in M using ext :=
  ⟪fn0_sat_l(n, U, H) ∧ fn0_sat_l(n, U, D₀) ∧ fn0_sat_l(n, U, B₀) ∧
    ∀ i ∈ n, ∀ S ∈ U, ∀ g ∈ U, ∀ ξ ∈ U,
      (rd_entry0_sat_l(i, S, D₀) ∧ rd_entry0_sat_l(i, g, H) ∧ rd_entry0_sat_l(i, ξ, B₀)) →
      Momega_local_piece_d(ω, κ, D, b, δ, S, g, ξ, U)⟫

private theoremₛ momega_piece_family_delta_l {d} (ω κ D b δ n H D₀ B₀ U : Term d) :
    (momega_piece_family_m ω κ D b δ n H D₀ B₀ U).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) (.conj (fn0_delta_l ..)
    (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))
        (momega_local_piece_delta_l ..))))))))

/-- 被动 premouse 语言同时核验三列中每组原实参的限制关系。 -/
noncomputable def pr_momega_piece_family_m {d}
    (ω κ D b δ n H D₀ B₀ U : Term d) : Formula 1 d :=
  pr_base_m (momega_piece_family_m ω κ D b δ n H D₀ B₀ U)

theoremₛ pr_momega_piece_family_sat_l (k : M.Models KP) {c X E R : M.Domain}
    (hs : Spred_d (kp_pair_l k) c X E R) (tr : M.TransitiveSet X) {d}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d)
    (ω κ D b δ n H D₀ B₀ U : Term d) :
    Formula.satisfies ρ (pr_momega_piece_family_m ω κ D b δ n H D₀ B₀ U) ↔
      Momega_piece_family_d (ω.eval ρ).val (κ.eval ρ).val (D.eval ρ).val (b.eval ρ).val (δ.eval ρ).val
        (n.eval ρ).val (H.eval ρ).val (D₀.eval ρ).val (B₀.eval ρ).val (U.eval ρ).val := by
  let I := kp_pair_l k
  exact (pr_base_sat_l I k hs tr ρ _ (momega_piece_family_delta_l ..)).trans (by
    simp only [momega_piece_family_sat_l k.1, pr_eval_l I (hs := hs)])

theoremₛ Momega_piece_family_d.row_l {ω κ D b δ n H D₀ B₀ U i S g ξ : M.Domain}
    (h : Momega_piece_family_d ω κ D b δ n H D₀ B₀ U)
    (iS : Rd_entry_d i S D₀) (ig : Rd_entry_d i g H) (iξ : Rd_entry_d i ξ B₀) :
    Momega_local_piece_d ω κ D b δ S g ξ U :=
  h.2.2.2 i (h.1.bound_l ig).1 S (h.2.1.bound_l iS).2 g (h.1.bound_l ig).2
    ξ (h.2.2.1.bound_l iξ).2 ⟨iS, ig, iξ⟩

variable (Z : M.Models ZF)

/-- 共同大块一旦固定，两张原片段的限制关系可由同一被动 Δ₀ 公式核验。 -/
theoremₛ Momega_extender_atom_d.local_piece_iff_l {ω κ L X F D b δ S g ξ U E α : M.Domain}
    (oa : M.IsOrdinal α) (level : Ja_value_d E α X) (oL : M.IsOrdinal L)
    (whole : Momega_extender_atom_d (ZF.modelsKP Z) ω κ L X F D b δ)
    (gX : M.mem g X) :
    (Momega_extender_atom_d (ZF.modelsKP Z) ω κ L X F S g ξ ∧ M.mem ξ δ ∧ M.TransitiveSet U ∧ M.MemberSubset D U ∧
      (∀ j T, Rd_entry_d j T g → M.mem T U) ∧
      (∀ j T, Rd_entry_d j T g → ∃ k, M.mem k κ ∧ Rd_entry_d k T b)) ↔
      Momega_local_piece_d ω κ D b δ S g ξ U := by
  obtain_dep ⟨δL, _, C, _, range, fragment⟩ := whole
  have oδ := oL.mem δL
  constructor
  · rintro ⟨⟨_, _, C₀, fn, range₀, piece⟩, ξδ, tu, sub, tests, covers⟩
    have fnU := fn.retarget_l tests
    refine ⟨ξδ, tu, sub, fnU, ?_, ?_, ?_⟩
    · intro j jκ
      obtain_dep ⟨T, tU, edge⟩ := fnU.2.1 j jκ
      exact ⟨T, tU, edge, covers j T edge⟩
    · intro p ps
      obtain_dep ⟨a, T, pair, ⟨n, nw, fa⟩, tC, hit⟩ := (piece p).mp ps
      obtain_dep ⟨j, jt⟩ := (range₀ T).mp tC
      have jκ := (fn.bound_l jt).1
      have tC' := (range T).mpr (by
        obtain_dep ⟨k, _, kt⟩ := covers j T jt
        exact ⟨k, kt⟩)
      have pD := (fragment p).mpr ⟨a, T, pair, ⟨n, nw, fa.mono_target_l (oδ.transitive ξ ξδ)⟩, tC', hit⟩
      obtain ⟨aU, tU⟩ := pair.mem_l M tu (sub p pD)
      exact ⟨pD, a, aU, T, tU, pair, ⟨n, nw, fa⟩, j, jκ, jt⟩
    · intro p pD check
      obtain_dep ⟨a, _, T, _, pair, fa, j, _, jt⟩ := check
      obtain_dep ⟨a', T', pair', _, _, hit⟩ := (fragment p).mp pD
      obtain ⟨eqA, eqT⟩ := kpair_injective_l M pair pair'
      subst a' T'
      exact (piece p).mpr ⟨a, T, pair, fa, (range₀ T).mpr ⟨j, jt⟩, hit⟩
  · rintro ⟨ξδ, tu, sub, fnU, listed, into, back⟩
    have covers j T (edge : Rd_entry_d j T g) : ∃ k, M.mem k κ ∧ Rd_entry_d k T b := by
      have bound := fnU.bound_l edge
      obtain_dep ⟨S, sU, js, k, kκ, ks⟩ := listed j bound.1
      have eq := fnU.2.2 j bound.1 S sU T bound.2 js edge
      exact ⟨k, kκ, eq ▸ ks⟩
    have cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa level).1
    obtain_dep ⟨C₀, _, ran⟩ := cl.exists_l (ZF.modelsKP Z) .range gX gX gX
    have range₀ : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) C₀ g := ran
    have fn := fnU.retarget_l (fun j T edge => (range₀ T).mpr ⟨j, edge⟩)
    refine ⟨⟨oL.transitive δ δL ξ ξδ, gX, C₀, fn, range₀, fun p => ⟨?_, ?_⟩⟩, ξδ, tu, sub,
      fun _ _ edge => (fnU.bound_l edge).2, covers⟩
    · intro ps
      obtain_dep ⟨pD, a, _, T, _, pair, fa, j, _, jt⟩ := into p ps
      obtain_dep ⟨a', T', pair', _, _, hit⟩ := (fragment p).mp pD
      obtain ⟨eqA, eqT⟩ := kpair_injective_l M pair pair'
      subst a' T'
      exact ⟨a, T, pair, fa, (range₀ T).mpr ⟨j, jt⟩, hit⟩
    · rintro ⟨a, T, pair, ⟨n, nw, fa⟩, tC, hit⟩
      obtain_dep ⟨j, jt⟩ := (range₀ T).mp tC
      obtain_dep ⟨k, _, kt⟩ := covers j T jt
      have pD := (fragment p).mpr ⟨a, T, pair, ⟨n, nw, fa.mono_target_l (oδ.transitive ξ ξδ)⟩,
        (range T).mpr ⟨k, kt⟩, hit⟩
      obtain ⟨aU, tU⟩ := pair.mem_l M tu (sub p pD)
      exact back p pD ⟨a, aU, T, tU, pair, ⟨n, nw, fa⟩, j, (fn.bound_l jt).1, jt⟩

end YesMetaZFC.SetTheory.InnerModel
