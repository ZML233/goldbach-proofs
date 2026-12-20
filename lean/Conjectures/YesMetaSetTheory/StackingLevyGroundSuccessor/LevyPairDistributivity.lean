import Conjectures.YesMetaSetTheory.LevyPairOrderExists
import YesMetaZFC.Model.Forcing.Distributive.Basic
import YesMetaZFC.Model.SetTheory.TransfiniteChoice

/-! # 二元 Lévy 坍缩的短稠密交

把此前各项编码为模型内部的函数图。每步先取旧前缀的并图下界，再进入
当前稠密集。全列的并图下界同时落在原稠密族中。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
private set_predicate Levy_dense_step_d / levy_dense_step_m (B R H δ p f q) in M using I :=
  ⟪∃ i ∈ δ, Formula.satisfies_isDomain_iff(i, f) ∧
    Below_d(B, R, B, q, p) ∧ Entry_d(i, q, H) ∧
    ∀ j r, Entry_d(j, r, f) → Below_d(B, R, B, q, r)⟫

/-- 模型内部任意长度 δ < κ 的下降封闭稠密族都有稠密交。 -/
theoremₛ levy_pair_short_distributive_l (C : M.Models ZFC) {ω κ Y B R δ : M.Domain}
    (hw : M.IsOmega ω) (wκ : M.mem ω κ)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ)
    (conditions : ∀ p, M.mem p B ↔ ∃ μ, M.mem μ κ ∧
      Coll_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) μ κ Y p)
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    (O : Cond_order_d M B R B) (dκ : M.mem δ κ) :
    Distributive_d (M := M) B R B δ := by
  intro H p dense lower hp np
  let Z := ZFC.models_zf_l C
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  let ρ : Env M 5 := ((((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push H).push δ).push p
  let φ : BinarySchema 5 := { code := closedₛ (levy_dense_step_m
    (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
  have sat f q : φ.denote ρ f q ↔ Levy_dense_step_d I B R H δ p f q :=
    readₛ levy_dense_step_sat_l I Z.1 ..
  have row {γ f i q : M.Domain} (seq : M.IsRecursiveSequence I (φ.denote ρ) f γ)
      (hi : M.mem i γ) (iq : Entry_d M i q f) :
      Below_d M B R B q p ∧ Entry_d M i q H ∧
        ∀ j r, M.mem j i → Entry_d M j r f → Below_d M B R B q r := by
    obtain_dep ⟨s, rs, step⟩ := seq.2 i hi q iq
    obtain_dep ⟨j, _, js, qp, jq, prior⟩ := (sat s q).mp step
    have restricted := seq.1.restriction hi rs
    have eq : i = j := Z.1.eq_of_same_members i j fun k =>
      (restricted.2.2 k).trans (js k).symm
    subst j
    exact ⟨qp, jq, fun j r ji jr => prior j r ((rs.2 j r).mpr ⟨ji, jr⟩)⟩
  have bound {γ f : M.Domain} (gκ : M.mem γ κ)
      (seq : M.IsRecursiveSequence I (φ.denote ρ) f γ) :
      ∃ q, Below_d M B R B q p ∧
        ∀ i r, Entry_d M i r f → Below_d M B R B q r := by
    classical
    by_cases inhabited : ∃ i, M.mem i γ
    · have fn : M.IsSetFunctionFromTo I f γ B := ⟨seq.1.2.1, seq.1.2.2, fun i hi => by
        obtain_dep ⟨q, iq⟩ := (seq.1.2.2 i).mp hi
        exact ⟨q, (row seq hi iq).1.1, iq⟩⟩
      obtain_dep ⟨q, hq, qf⟩ := levy_pair_chain_l Z C hw wκ reg conditions order gκ fn
        (fun i j r s ij ir js => ((row seq (fn.input_mem_of_pairMember js) js).2.2 i r ij ir).2.2)
      have qn : q ≠ B := fun eq => KP.mem_irrefl_d K B (eq ▸ hq)
      obtain_dep ⟨i, hi⟩ := inhabited
      obtain_dep ⟨r, _, ir⟩ := fn.2.2 i hi
      have qr : Below_d M B R B q r := ⟨hq, qn, qf i r ir⟩
      exact ⟨q, below_trans_l O hp qr (row seq hi ir).1,
        fun i r ir => ⟨hq, qn, qf i r ir⟩⟩
    · exact ⟨p, below_refl_l O hp np, fun i r ir =>
        (inhabited ⟨i, (seq.1.2.2 i).mpr ⟨r, ir⟩⟩).elim⟩
  have dord : M.IsOrdinal δ := reg.isCardinal.1.mem dκ
  have step : ∀ i f, M.mem i δ → M.IsRecursiveSequence I (φ.denote ρ) f i →
      ∃ q, φ.denote ρ f q := by
    intro i f hi seq
    obtain_dep ⟨r, rp, prior⟩ := bound (reg.isCardinal.1.transitive δ dκ i hi) seq
    obtain_dep ⟨q, qr, iq⟩ := dense i hi r rp
    refine ⟨q, (sat f q).mpr ⟨i, hi, seq.1.2.2, below_trans_l O hp qr rp, iq, ?_⟩⟩
    intro j s js
    have hj := (seq.1.2.2 j).mpr ⟨s, js⟩
    exact below_trans_l O (row seq hj js).1.1 qr (prior j s js)
  obtain_dep ⟨f, seq⟩ := ZFC.transfinite_dependent_choice_l I C hw dord φ ρ step
  obtain_dep ⟨q, qp, qf⟩ := bound dκ seq
  refine ⟨q, qp, fun i hi => ?_⟩
  obtain_dep ⟨r, ir⟩ := (seq.1.2.2 i).mp hi
  have claim := row seq hi ir
  exact lower i hi r q claim.1.1 (qf i r ir) claim.2.1

end YesMetaZFC.Model.Forcing.Internal
