import Conjectures.YesMetaSetTheory.SteelRawMoveCanonicalChallenge.WeakChallengeEncoding
import Conjectures.YesMetaSetTheory.SteelRawMoveCanonicalChallenge.WeakRawMoveChallenge

/-! # 实际拟树前段的良基性与数字质疑 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
/-- 取决于实际阶段表、序数长度及其严格前段的良基性条件。 -/
set_predicate It_weak_move_prefix_wf_d / it_weak_move_prefix_wf_m (α Q) in M
    using I, (Extensional M) :=
  ⟪∀ j ∈ α, ∀ i ∈ j, ∀ d X S E, rd_entry0_sat_l(i,d,Q) →
    Smdl_d(d,X,S) → Di_mem_d(X,S,E) → Wf_rel_d(X,E)⟫

variable (Z : M.Models ZF)

/-- 树长有实际序数读值时，唯一剩余的必查良基性来自所有非末阶段
    的纯隶属关系。用这些阶段的原坐标形成质疑实码，并保留两种呈现
    上规范质疑的逐项等价和同一对唯一见证。 -/
theorem It_weak_raw_request_d.challenge_failure_l {ω B J z v r w₀ d₀ e₀ b α T Q G : M.Domain}
    (space : Baire_d (kp_pair_l (ZF.modelsKP Z)) ω B) (empty : ∀ x, ¬ M.mem x z) (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J)
    (raw : It_weak_raw_request_d (kp_pair_l (ZF.modelsKP Z)) ω J z v r)
    (input : It_weak_pred_round_input_d r w₀ d₀ e₀ b α T Q G) (oα : M.IsOrdinal α)
    (stages : ∀ i, M.mem i α → ∃ d X S, Rd_entry_d i d Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) d X S) :
    ∃ H D L e w, It_weak_numbered_round_d (kp_pair_l (ZF.modelsKP Z)) ω z H D L ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D α ∧
      Fn0_d ω ω w ∧ It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J w z D L ∧
      (∀ i X R, It_weak_check_stage_d L z i →
        (It_weak_relation_row_d H i X R ↔ It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J w i X R)) ∧
      (∀ c, It_weak_check_stage_d L z c ↔ c = z ∨
        ∃ a i j, M.SuccessorOf c a ∧ Rd_entry_d a i e ∧ M.mem j α ∧ M.mem i j) ∧
      (∀ a i k X R, Rd_entry_d a i e → M.SuccessorOf k a → It_weak_relation_row_d H k X R →
        ∃ d Y S E, Rd_entry_d i d Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ Di_mem_d Y S E ∧
          (Wf_rel_d X R ↔ Wf_rel_d Y E)) ∧
      (∀ c f, It_weak_raw_reply_d (kp_pair_l (ZF.modelsKP Z)) ω J z w c f ↔ It_weak_canonical_challenge_d ω z H L c f) ∧
      (It_weak_rows_wf_d ω z H L ↔ It_weak_move_prefix_wf_d (kp_pair_l (ZF.modelsKP Z)) α Q) ∧
      ((∃ c f, Fn0_d ω ω f ∧ It_weak_raw_challenge_d (kp_pair_l (ZF.modelsKP Z)) ω J z w c f) ↔
        ¬ It_weak_move_prefix_wf_d (kp_pair_l (ZF.modelsKP Z)) α Q) ∧
      ((¬ It_weak_move_prefix_wf_d (kp_pair_l (ZF.modelsKP Z)) α Q) ↔
        ∃ c f, It_weak_raw_reply_d (kp_pair_l (ZF.modelsKP Z)) ω J z w c f ∧ It_weak_canonical_challenge_d ω z H L c f ∧
          Fn0_d ω ω f ∧ It_weak_raw_challenge_d (kp_pair_l (ZF.modelsKP Z)) ω J z w c f ∧
          ∀ d g, It_weak_raw_reply_d (kp_pair_l (ZF.modelsKP Z)) ω J z w d g ∨
            It_weak_canonical_challenge_d ω z H L d g → d = c ∧ g = f) := by
  obtain ⟨_, l, t, q, g, _, _, _, _, _, α', T', Q', G', _, _, _, _, _, length, _, tables, _, input'⟩ := raw
  obtain ⟨_, _, _, _, eqα, eqT, eqQ, eqG⟩ := input.unique_l input'
  subst α' T' Q' G'
  have hω := space.1
  obtain ⟨H, D, L, e, table, enum, _, order, rows⟩ :=
    it_weak_raw_move_numbered_round_l Z hω empty pairing length tables stages
  have orderIso (a b i j : M.Domain) (ai : Rd_entry_d a i e) (bj : Rd_entry_d b j e) :
      Rd_entry_d a b L ↔ M.mem i j := (order a b i j ai bj).1
  have allowed (c : M.Domain) : It_weak_check_stage_d L z c ↔ c = z ∨
      ∃ a i j, M.SuccessorOf c a ∧ Rd_entry_d a i e ∧ M.mem j α ∧ M.mem i j :=
    table.check_ordinal_iff_l Z enum orderIso
  have wfLength : Wf_rel_d D L := by
    obtain ⟨E, wf, read⟩ := wf_membership_l Z α
    exact wf_of_map_l Z wf (fn0_of_function_l (ZF.modelsKP Z) enum.1.1) (fun a b i j ab ai bj =>
      (read i j).mpr ⟨enum.1.1.output_mem_of_pairMember ai, enum.1.1.output_mem_of_pairMember bj,
        (orderIso a b i j ai bj).mp ab⟩)
  have stageRead (a i c X R : M.Domain) (ai : Rd_entry_d a i e)
      (succ : M.SuccessorOf c a) (row : It_weak_relation_row_d H c X R) :
      ∃ d Y S E, Rd_entry_d i d Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ Di_mem_d Y S E ∧
        (Wf_rel_d X R ↔ Wf_rel_d Y E) := by
    rcases ((rows c X R).mp row).2 with ⟨eq, _, _⟩ | ⟨b, j, d, succ', bj, jd, stage⟩
    · exact (empty a (eq ▸ succ.predecessor_mem)).elim
    · have aω := table.numbered z D L table.length_row a (enum.1.1.input_mem_of_pairMember ai)
      have index := succ.predecessor_eq Z.1 (hω.members_areOrdinals (ZF.modelsKP Z) a aω) succ'
      subst b
      have eq := enum.1.1.1.2 a i j ai bj
      subst j
      have data := stage
      obtain ⟨Y, S, _, _, model, _⟩ := data
      obtain ⟨E, pure⟩ := di_mem_exists_l (ZF.modelsKP Z) Y S
      obtain ⟨_, _, _, _, wf⟩ := stage.collapse_l Z model pure
      exact ⟨d, Y, S, E, jd, model, pure, wf⟩
  have prefixWf : It_weak_rows_wf_d ω z H L ↔ It_weak_move_prefix_wf_d (kp_pair_l (ZF.modelsKP Z)) α Q := by
    constructor
    · intro all j hj i hij d X S E atModel model pure
      obtain ⟨a, aD, ai⟩ := enum.2 i (oα.transitive j hj i hij)
      obtain ⟨c, succ, cω⟩ := hω.1.2 a (table.numbered z D L table.length_row a aD)
      have check := (allowed c).mpr (Or.inr ⟨a, i, j, succ, ai, hj, hij⟩)
      obtain ⟨Y, R, row⟩ := table.row_exists c cω check
      obtain ⟨d', Y', S', E', atModel', model', pure', wf⟩ := stageRead a i c Y R ai succ row
      have sameCode := tables.2.2.1.2 i d d' atModel atModel'
      subst d'
      obtain ⟨sameX, sameS⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) model model'
      subst Y' S'
      have sameE := pure.unique_l (ZF.modelsKP Z) pure'
      subst E'
      exact wf.mp (all c cω check Y R row)
    · intro all c _ check X R row
      rcases (allowed c).mp check with eq | ⟨a, i, j, succ, ai, hj, hij⟩
      · subst c
        obtain ⟨sameX, sameR⟩ := row.unique_l Z table.function table.length_row
        subst X R
        exact wfLength
      · obtain ⟨d, Y, S, E, atModel, model, pure, wf⟩ := stageRead a i c X R ai succ row
        exact wf.mpr (all j hj i hij d Y S E atModel model pure)
  have shape (c X R : M.Domain) (_ : It_weak_check_stage_d L z c)
      (row : It_weak_relation_row_d H c X R) :
      M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) R X ∧ ∀ x, ¬ Rd_entry_d x x R := by
    rcases ((rows c X R).mp row).2 with ⟨_, sameX, sameR⟩ | ⟨_, _, _, _, _, _, stage⟩
    · subst X R
      refine ⟨table.length_edges, ?_⟩
      intro x xx
      obtain ⟨i, _, xi⟩ := enum.1.1.2.2 x (table.length_edges.2 x x xx).1
      exact KP.mem_irrefl_d (ZF.modelsKP Z) i ((orderIso x x i i xi xi).mp xx)
    · obtain ⟨_, _, _, _, _, _, rel, edges⟩ := stage
      exact ⟨⟨rel, fun a b ab => ⟨((edges a b).mp ab).1, ((edges a b).mp ab).2.1⟩⟩,
        fun a aa => ((edges a a).mp aa).2.2.1 rfl⟩
  obtain ⟨w, wFn, lengthRow, rowRead⟩ := table.encode_challenge_input_l Z space empty pairing shape
  obtain ⟨failure, canonical⟩ := table.challenge_failure_iff_l Z hω empty pairing wFn lengthRow rowRead
  exact ⟨H, D, L, e, w, table, enum, wFn, lengthRow, rowRead,
    allowed, stageRead, fun _ _ => it_weak_raw_reply_iff_l Z lengthRow rowRead,
    prefixWf, failure.trans (not_congr prefixWf), (not_congr prefixWf).symm.trans canonical⟩

end YesMetaZFC.SetTheory.LargeCardinal
