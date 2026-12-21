import Conjectures.YesMetaSetTheory.SharpMomegaFirstProjectumFromReplay.ActivePredicate
import Conjectures.YesMetaSetTheory.SharpMomegaFirstProjectumFromReplay.PredicateWitnessHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderMacro

/-! # Steel §3.2 的主动 Σ₁ 壳

从同一张顶测度图形成主动层，用被动层的规范良序选择主动语言的见证，
在背景模型内从 ω 作闭包和传递坍塌。壳内测试沿坍塌图读回原测度行。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 主动壳的逆坍塌是 Σ₁ 初等图，固定所有内部自然数。两个标签在原层和
坍塌上分别读回被动序列和原测度图。 -/
theoremₛ sharp4MOmega_active_hull_l (ZC : M.Models ZFC) {ω E α X κ L F : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ne : ∃ x, M.mem x X)
    (source : Ja_value_d E α X) (family : Em_source_d ω κ L X F) :
    let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))
    ∃ zero one A c R H B D f j,
      (∀ x, ¬ M.mem x zero) ∧ M.SuccessorOf one zero ∧
      Momega_active_predicate_d X E F zero one A ∧ Spred_d I c X A R ∧
      (∃ β W C T S U G, M.IsOrdinal β ∧ Ra_order_value_d E β X W ∧
        (∀ a, M.mem a C ↔ ∃ n P r, Ss1_formula_d I ω a n P r) ∧
        M.IsCartesianProduct I T C ω ∧ Fseq_space_d I ω X S ∧
        M.IsSetFunctionFromTo I G U X ∧
        (∀ p x, Rd_entry_d p x G ↔ Ra_s1_select_d I ω c X zero W T S p x) ∧
        Fc_hull_d I ω X T G ω H ∧ Ssk_closed_d I ω c X zero C H) ∧
      Rd_closed_d H ∧ M.TransitiveSet B ∧ M.CardinalLessOrEqual I B ω ∧
      Mc_iso_d H B f ∧ Spred_s1_emb_d I B D X A j ∧ M.IsSetBijectionFromTo I j B H ∧
      (∀ x y, M.PairMember I y x j ↔ Rd_entry_d x y f) ∧
      (∀ y, M.mem y D ↔ ∃ x, M.mem x A ∧ Rd_entry_d x y f) ∧
      (∀ n, M.mem n ω → M.PairMember I n n j) ∧
      (∀ x, M.mem x H → ∃ p y, M.mem p H ∧ KPair_d M p zero x ∧ Rd_entry_d p y f ∧
        (M.mem y D ↔ M.mem x E)) ∧
      ∀ n a T U, M.mem n ω → Fn0_d n L a → M.mem a H → M.mem T H → Rd_entry_d a U F →
        ∃ p q y, M.mem p H ∧ M.mem q H ∧ KPair_d M p one q ∧ KPair_d M q a T ∧
          Rd_entry_d p y f ∧ (M.mem y D ↔ M.mem T U) := by
  let Z := ZFC.models_zf_l ZC
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  obtain_dep ⟨x, xX⟩ := ne
  obtain_dep ⟨one, ⟨zero, empty, succ⟩, oneω⟩ := hw.exists_ordinalOne_mem
  have zeroω := hw.empty_mem_l Z.1 empty
  have distinct : zero ≠ one := fun e => empty zero (e.symm ▸ succ.predecessor_mem)
  obtain_dep ⟨w, hw', nat⟩ := KPi.exists_omega_l K
  have omegaX : M.MemberSubset ω X := fun n hn =>
    ja_natural_mem_l Z source xX ((nat n).mp ((hw'.eq_l Z.1 hw).symm ▸ hn))
  obtain_dep ⟨A, c, R, pred, code⟩ := momega_active_predicate_exists_l Z
    (X := X) (E := E) (F := F) (zero := zero) (one := one) ⟨x, xX⟩
  obtain_dep ⟨β, W, ob, ordered⟩ := ja_order_rep_l Z oa source
  have order := (ra_order_coherence_l K ob ordered).2.1
  have smallω : M.CardinalLessOrEqual I ω ω := ZF.exists_inclusionInjection Z I (fun _ h => h)
  obtain_dep ⟨C, T, S, U, G, H, codes, labels, params, fn, table, hull, small, closed⟩ :=
    ra_s1_witness_hull_l ZC (c := c) (u := zero) hw order omegaX smallω
  have omegaH := hull.1
  have sub := hull.2.1
  obtain_dep ⟨B, D, f, j, rud, trans, iso, elementary, bij, inverse, trace⟩ :=
    spred_s1_witness_collapse_l Z hw (ja_value_trans_l K source) code
      (ja_value_closed_l K oa source).1 sub (omegaH zero zeroω) codes closed
  obtain_dep ⟨_, injection⟩ := small
  have countable := ZF.exists_compositionInjection Z I bij.1 injection
  have fixed n (hn : M.mem n ω) : M.PairMember I n n j := by
    obtain_dep ⟨y, _, entry⟩ := iso.function.2.1 n (omegaH n hn)
    have eq := mc_fixed_transitive_l K (hw.isOrdinal k).transitive omegaH hn
      (iso.toMc_map_d.canonical_l K trans entry)
    exact (inverse n n).mpr (eq.symm ▸ entry)
  have pullback {p y} (entry : Rd_entry_d p y f) : M.mem y D ↔ M.mem p A := by
    refine (trace y).trans ⟨?_, fun hp => ⟨p, hp, entry⟩⟩
    rintro ⟨q, hq, qe⟩
    exact iso.injective q p y qe entry ▸ hq
  refine ⟨zero, one, A, c, R, H, B, D, f, j, empty, succ, pred, code,
    ⟨β, W, C, T, S, U, G, ob, ordered, codes, labels, params, fn, table, hull, closed⟩,
    rud, trans, countable, iso, elementary, bij, inverse, trace, fixed, ?_, ?_⟩
  · intro t tH
    have zeroH := omegaH zero zeroω
    obtain_dep ⟨p, pair⟩ := I.total zero t
    have pH := rud .opair zero t zero zeroH tH zeroH p (rd_opair_value_l Z.1 pair)
    obtain_dep ⟨y, _, entry⟩ := iso.function.2.1 p pH
    exact ⟨p, y, pH, pair, entry,
      (pullback entry).trans (pred.sequence_l distinct (sub p pH) (sub t tH) pair)⟩
  · intro n a T U _ _ aH tH row
    have oneH := omegaH one oneω
    obtain_dep ⟨q, pair⟩ := I.total a T
    have qH := rud .opair a T a aH tH aH q (rd_opair_value_l Z.1 pair)
    obtain_dep ⟨p, tag⟩ := I.total one q
    have pH := rud .opair one q one oneH qH oneH p (rd_opair_value_l Z.1 tag)
    obtain_dep ⟨y, _, entry⟩ := iso.function.2.1 p pH
    exact ⟨p, q, y, pH, qH, tag, pair, entry,
      (pullback entry).trans (pred.measure_l distinct family row (sub p pH) (sub a aH) (sub T tH) tag pair)⟩

end YesMetaZFC.SetTheory.InnerModel
