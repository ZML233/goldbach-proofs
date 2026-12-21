import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.BlueprintLongSetCollapse
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.SetTheory.Card.OrdinalImage
import Conjectures.YesMetaSetTheory.SharpDerivedMeasureAndGeneratorTerms.Uniqueness

/-! # 同一 EM 坍塌的序数初段基数界 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ bl_prefix_alphabet_bound_l {ω β B₀ A o p ν : M.Domain}
    (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω ν)
    (alphabet : Ep_alphabet_d β B₀ A o p)
    (base : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) B₀ ν) (indexBound : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) β ν) :
    M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) A ν := by
  obtain_dep ⟨L, left⟩ := ZF.exists_cartesianRow Z (kp_pair_l (ZF.modelsKP Z)) o B₀
  obtain_dep ⟨R, right⟩ := ZF.exists_cartesianRow Z (kp_pair_l (ZF.modelsKP Z)) p β
  obtain_dep ⟨i, bi⟩ := (ZF.equinumerous_cartesianRow Z (kp_pair_l (ZF.modelsKP Z)) left).symm Z (kp_pair_l (ZF.modelsKP Z))
  obtain_dep ⟨j, bj⟩ := (ZF.equinumerous_cartesianRow Z (kp_pair_l (ZF.modelsKP Z)) right).symm Z (kp_pair_l (ZF.modelsKP Z))
  obtain ⟨f, bf⟩ := base
  obtain ⟨g, bg⟩ := indexBound
  exact ZF.infinite_union_two_l (kp_pair_l (ZF.modelsKP Z)) Z hw inf
    (ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) bi.1 bf)
    (ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) bj.1 bg)
    (fun x => (alphabet.read x).trans (or_congr (left x).symm (right x).symm))

/-- 只计实际长商中支撑落在 β 的项。用 β 上的恒等图读取编译词中的序数标签，
    再对同一个坍塌取值图形成到截口 a 的满射。 -/
theoremₛ Bl_model_m.pure_prefix_cardinal_bound_l
    {ω κ β a c X B C S T D K Δ B₀ A W F o p U g ν : M.Domain}
    (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B κ T Δ))
    {nu : Nonempty {x // M.mem x U}}
    (j : qM.model.Domain → (rt_model_l U nu).Domain)
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T D K)
    (empty : ∀ x, ¬ M.mem x B)
    (base : ∀ x, M.mem x B₀ ↔ M.mem x B ∨ x = B)
    (alphabet : Ep_alphabet_d κ B₀ A o p)
    (words : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω A W) (terms : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) F T W)
    (values : Fn0_d F U g)
    (read : ∀ t l w s, M.mem t F → KPair_d M t l w → Bl_code_d Z o p l w s →
      Rd_entry_d t (j (qM.term s)).val g)
    (capture : ∀ x, M.mem x a → ∃ s : Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B κ T,
      Bp_supported_d (kp_pair_l (ZF.modelsKP Z)) β s ∧ (j (qM.term s)).val = x)
    (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω ν) (indexBound : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) β ν) :
    M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) a ν := by
  obtain_dep ⟨Aβ, alphabetβ⟩ := bl_alphabet_l Z β B₀ o p alphabet.distinct
  obtain_dep ⟨Wβ, wordsβ⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw Aβ
  obtainₛ Fβ, termsβ := ⟪T × Wβ⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ h, identity := ⟪idₛ(β)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have idFn := identity.1.1
  have baseBound : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) B ν :=
    ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (fun x hx => (empty x hx).elim)
  have alphabetBound := bl_prefix_alphabet_bound_l Z hw inf alphabetβ
    (ZF.infinite_insert_l (kp_pair_l (ZF.modelsKP Z)) Z hw inf baseBound base) indexBound
  obtain ⟨n, codes⟩ := scode_countable_l (kp_pair_l (ZF.modelsKP Z)) Z hw weak.codes
  obtain ⟨e, omegaBound⟩ := inf.2
  have labelBound := ZF.infinite_product_l (kp_pair_l (ZF.modelsKP Z)) Z hw inf
    (ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) codes omegaBound) inf.2 weak.labels
  have termBound := ZF.infinite_product_l (kp_pair_l (ZF.modelsKP Z)) Z hw inf labelBound
    (ZF.fseq_bound_l (kp_pair_l (ZF.modelsKP Z)) Z hw inf alphabetBound wordsβ) termsβ
  have hit (x : M.Domain) (hx : M.mem x a) : ∃ t, M.mem t Fβ ∧ Rd_entry_d t x g := by
    obtain_dep ⟨s, support, sx⟩ := capture x hx
    obtain_dep ⟨t, l, w, ht, pair, code⟩ := bl_code_l Z hw ord weak alphabet
      ((base B).mpr (Or.inr rfl)) (fun b hb => (base b).mpr (Or.inl hb)) words terms s
    obtain_dep ⟨l', hl, w', hw', pair'⟩ := (terms t).mp ht
    have same := kpair_injective_l M pair' pair
    have lT : M.mem l T := same.1 ▸ hl
    have wW : M.mem w W := same.2 ▸ hw'
    have covers : Bl_covers_d p w h := (code.covers_l Z alphabet.distinct).mpr (fun i hi =>
      (idFn.2.2 i.val (support i hi)).imp fun y hy => hy.2)
    obtain_dep ⟨m, mω, word⟩ := (words w).mp wW
    have shortWord : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) w m Aβ := by
      refine ⟨word.1, word.2.1, ?_⟩
      intro i hi
      obtain_dep ⟨v, vA, iv⟩ := word.2.2 i hi
      refine ⟨v, (alphabetβ.read v).mpr ?_, iv⟩
      rcases (alphabet.read v).mp vA with fixed | ⟨k, _, tag⟩
      · exact Or.inl fixed
      · obtain_dep ⟨y, ky⟩ := covers k ⟨i, v, iv, tag⟩
        exact Or.inr ⟨k, idFn.input_mem_of_pairMember ky, tag⟩
    have wβ := (wordsβ w).mpr ⟨m, mω, shortWord⟩
    exact ⟨t, (termsβ t).mpr ⟨l, lT, w, wβ, pair⟩, sx ▸ read t l w s ht pair code⟩
  obtainₛ V, rows := ⟪t ∈ Fβ | ∃ x ∈ a, Rd_entry_d(t, x, g)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ f, fn, edge := ⟪t ∈ V ↦ x ∈ a | x ∈ a ∧ Rd_entry_d(t, x, g)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case unique =>
    intro t _ x y hx hy
    exact (fn0_function_l (ZF.modelsKP Z) values).1.2 t x y hx.2 hy.2
  have onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) f V a := by
    intro x hx
    obtain_dep ⟨t, ht, tx⟩ := hit x hx
    have tV := (rows t).mpr ⟨ht, x, hx, tx⟩
    exact ⟨t, tV, (edge t x).mpr ⟨tV, hx, tx⟩⟩
  obtain ⟨i, hi⟩ := ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (fun t ht => ((rows t).mp ht).1)
  obtain ⟨b, hb⟩ := termBound
  exact ZF.ordinal_image_bound_l (kp_pair_l (ZF.modelsKP Z)) Z inf.1.1
    (ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) hi hb) fn onto

end YesMetaZFC.SetTheory.Internal

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 枚举读取同一个传递 EM 坍塌的生成元。极限生成元以下的值有严格更早的项支撑。 -/
noncomputable def Sharp_em_prefix_cover_d (ω κ E : M.Domain) : Prop :=
  ∃ c X B C S T D K Δ B₀ A W F o p U g,
    Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T D K ∧ (∀ x, ¬ M.mem x B) ∧
    (∀ x, M.mem x B₀ ↔ M.mem x B ∨ x = B) ∧ Ep_alphabet_d κ B₀ A o p ∧
    Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω A W ∧ M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) F T W ∧ Fn0_d F U g ∧
    ∃ qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B κ T Δ),
    ∃ nu : Nonempty {x // M.mem x U},
    ∃ j : qM.model.Domain → (rt_model_l U nu).Domain,
      (∀ t l w s, M.mem t F → KPair_d M t l w → Bl_code_d Z o p l w s →
        Rd_entry_d t (j (qM.term s)).val g) ∧
      (∀ (i : {x // M.mem x κ}) a, Rd_entry_d i.val a E →
        (j (qM.term (.gen (.inr i)))).val = a) ∧
      ∀ (i : {x // M.mem x κ}), M.IsLimitOrdinal i.val →
        ∀ x, M.mem x (j (qM.term (.gen (.inr i)))).val →
          ∃ s : Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B κ T, Bp_supported_d (kp_pair_l (ZF.modelsKP Z)) i.val s ∧ (j (qM.term s)).val = x

/-- 同一个实际 EM 枚举在每个极限指标处继承有限项支撑给出的基数界。 -/
theoremₛ sharp_em_prefix_cover_size_l {ω κ E H : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E κ H)
    (cover : Sharp_em_prefix_cover_d Z ω κ E) :
    ∀ β a ν, M.IsLimitOrdinal β → Rd_entry_d β a E →
      M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω ν → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) β ν →
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) a ν := by
  obtain_dep ⟨c, X, B, C, S, T, D, K, Δ, B₀, A, W, F, o, p, U, g,
    weak, empty, base, alphabet, words, terms, values, qM, nu, j, read, coordinate, capture⟩ := cover
  intro β a ν lim entry inf size
  let i : {x // M.mem x κ} := ⟨β, fn.input_mem_of_pairMember entry⟩
  have value := coordinate i a entry
  exact qM.pure_prefix_cardinal_bound_l Z j hw ord weak empty base alphabet words terms values read
    (fun x hx => capture i lim x (value.symm ▸ hx)) inf size

/-- 同一 Jensen 层上的实数比较直接消费实际项支撑给出的两个初段基数界。 -/
theoremₛ sharp4L_pure_real_unique_of_em_prefix_cover_l
    {ω ell κ X₀ X₁ c₀ c₁ R₀ R₁ B₀ B₁ u₀ u₁ H₀ H₁ f₀ f₁ D₀ D₁ : M.Domain}
    (hw : M.IsOmega ω) (alephω : M.IsAlephNumber (kp_pair_l (ZF.modelsKP Z)) ω ω ell)
    (below : M.MemberSubset ell κ)
    (level₀ : Jh_value_d κ X₀) (level₁ : Jh_value_d κ X₁)
    (source₀ : Smem_d (kp_pair_l (ZF.modelsKP Z)) c₀ X₀ R₀) (source₁ : Smem_d (kp_pair_l (ZF.modelsKP Z)) c₁ X₁ R₁)
    (sub₀ : M.MemberSubset H₀ X₀) (sub₁ : M.MemberSubset H₁ X₁)
    (point₀ : M.mem u₀ X₀) (point₁ : M.mem u₁ X₁)
    (ind₀ : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ X₀ B₀ u₀ H₀)
    (ind₁ : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c₁ X₁ B₁ u₁ H₁)
    (real₀ : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X₀ R₀ H₀ D₀)
    (real₁ : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X₁ R₁ H₁ D₁)
    (fn₀ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f₀ κ H₀) (fn₁ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f₁ κ H₁)
    (normal₀ : M.IsNormalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) f₀ κ) (normal₁ : M.IsNormalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) f₁ κ)
    (cover₀ : Sharp_em_prefix_cover_d Z ω κ f₀) (cover₁ : Sharp_em_prefix_cover_d Z ω κ f₁) :
    D₀ = D₁ :=
  sharp4L_pure_real_unique_l Z hw alephω below level₀ level₁ source₀ source₁ sub₀ sub₁ point₀ point₁
    ind₀ ind₁ real₀ real₁ fn₀ fn₁ normal₀ normal₁
    (sharp_em_prefix_cover_size_l Z hw normal₀.1.1.1.1 fn₀ cover₀)
    (sharp_em_prefix_cover_size_l Z hw normal₁.1.1.1.1 fn₁ cover₁)

end YesMetaZFC.SetTheory.InnerModel
