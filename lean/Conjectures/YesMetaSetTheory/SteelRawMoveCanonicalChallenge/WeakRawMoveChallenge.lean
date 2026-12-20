import Conjectures.YesMetaSetTheory.SteelRawMoveCanonicalChallenge.WeakRawLengthNumbering
import Conjectures.YesMetaSetTheory.SteelRawMoveCanonicalChallenge.WeakRawStageNumbering
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakRawRoundInput
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakCanonicalChallenge

/-! # 原拟树走法的良基性质疑表 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
/-- 原树长坐标的后继是阶段检查的编号。Q 中的同一结构码确定该行所检查的关系。 -/
set_predicate It_weak_raw_stage_check_row_d / it_weak_raw_stage_check_row_m (ω J q e Q c D R) in M
    using I, (Extensional M) :=
  ⟪∃ a i b, KP.succ0_sat_l(c,a) ∧ rd_entry0_sat_l(a,i,e) ∧
    rd_entry0_sat_l(i,b,Q) ∧ It_weak_raw_stage_relation_d(ω,J,q,a,b,D,R)⟫

variable (Z : M.Models ZF)

private theorem weak_stage_check_row_unique_l {ω J q e Q c D R E S B α : M.Domain}
    (hω : M.IsOmega ω) (sub : M.MemberSubset B ω) (enum : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) e B α)
    (stages : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Q)
    (left : It_weak_raw_stage_check_row_d (kp_pair_l (ZF.modelsKP Z)) ω J q e Q c D R)
    (right : It_weak_raw_stage_check_row_d (kp_pair_l (ZF.modelsKP Z)) ω J q e Q c E S) : D = E ∧ R = S := by
  obtain ⟨a, i, b, sc, ai, ib, code⟩ := left
  obtain ⟨a', i', b', sc', ai', ib', code'⟩ := right
  have ord := hω.members_areOrdinals (ZF.modelsKP Z) a (sub a (enum.input_mem_of_pairMember ai))
  have sameIndex := sc.predecessor_eq Z.1 ord sc'
  subst a'
  have sameStage := enum.1.2 a i i' ai ai'
  subst i'
  have sameCode := stages.2 i b b' ib ib'
  subst b'
  exact (code.unique_l Z code').2

/-- 从同一批原数字行构造已解码拟树的检查表。零号读树长严格序，
    阶段编号的后继读该阶段的纯隶属关系。 -/
theorem it_weak_raw_move_numbered_round_l {ω J z l α t q g T Q G : M.Domain}
    (hω : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x z) (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J)
    (length : Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω l α) (tables : It_weak_raw_tables_d (kp_pair_l (ZF.modelsKP Z)) ω J l α t q g T Q G)
    (stages : ∀ i, M.mem i α → ∃ b X S, Rd_entry_d i b Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) b X S) :
    ∃ H D L e, It_weak_numbered_round_d (kp_pair_l (ZF.modelsKP Z)) ω z H D L ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D α ∧
      (∀ a i, Rd_entry_d a i e ↔ Rc_numbered_member_d (kp_pair_l (ZF.modelsKP Z)) ω l α a i) ∧
      (∀ a b i j, Rd_entry_d a i e → Rd_entry_d b j e →
        (Rd_entry_d a b L ↔ M.mem i j) ∧
        (Rd_entry_d i j T ↔ It_weak_raw_tree_bit_d (kp_pair_l (ZF.modelsKP Z)) ω t a b)) ∧
      ∀ c X R, It_weak_relation_row_d H c X R ↔ M.mem c ω ∧
        ((c = z ∧ X = D ∧ R = L) ∨ It_weak_raw_stage_check_row_d (kp_pair_l (ZF.modelsKP Z)) ω J q e Q c X R) := by
  obtain ⟨D, L, e, sub, rel, enum, number, edges⟩ := it_weak_raw_length_numbering_l Z length tables
  have zω := num_mem_l Z.1 (k := 0) hω empty
  have build (a i c : M.Domain) (ai : Rd_entry_d a i e) (sc : M.SuccessorOf c a) :
      ∃ X R, It_weak_raw_stage_check_row_d (kp_pair_l (ZF.modelsKP Z)) ω J q e Q c X R := by
    obtain ⟨b, Y, S, ib, model⟩ := stages i (enum.1.1.output_mem_of_pairMember ai)
    obtain ⟨a', s, a'i, row, code⟩ := (tables.2.2.2.1 i b).mp ib
    have eq := (((number a i).mp ai).coordinate_eq_l Z a'i).mpr rfl
    subst a'
    obtain ⟨X, R, decoded⟩ := it_weak_raw_stage_relation_l Z pairing row code model
    exact ⟨X, R, a, i, b, sc, ai, ib, decoded⟩
  obtainₛ C, keys := ⟪c ∈ ω | c = z ∨
    ∃ a i, KP.succ0_sat_l(c,a) ∧ rd_entry0_sat_l(a,i,e)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ V, _range, H, fn, values := ⟪c ∈ C ↦ p |
    (c = z ∧ kpair0_sat_l(p,D,L)) ∨
    ∃ X R, kpair0_sat_l(p,X,R) ∧ It_weak_raw_stage_check_row_d(ω,J,q,e,Q,c,X,R)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro c hc
    rcases ((keys c).mp hc).2 with eq | ⟨a, i, sc, ai⟩
    · obtain ⟨p, pack⟩ := ((kp_pair_l (ZF.modelsKP Z))).total D L
      exact ⟨p, Or.inl ⟨eq, pack⟩⟩
    · obtain ⟨X, R, row⟩ := build a i c ai sc
      obtain ⟨p, pack⟩ := ((kp_pair_l (ZF.modelsKP Z))).total X R
      exact ⟨p, Or.inr ⟨X, R, pack, row⟩⟩
  case unique =>
    intro c _ p p' left right
    rcases left with ⟨eq, pack⟩ | ⟨X, R, pack, row⟩
    · rcases right with ⟨_, pack'⟩ | ⟨Y, S, _, a, _, _, sc, _⟩
      · exact ((kp_pair_l (ZF.modelsKP Z))).unique pack pack'
      · exact (empty a (eq ▸ sc.predecessor_mem)).elim
    · rcases right with ⟨eq, _⟩ | ⟨Y, S, pack', row'⟩
      · obtain ⟨a, _, _, sc, _⟩ := row
        exact (empty a (eq ▸ sc.predecessor_mem)).elim
      · obtain ⟨rfl, rfl⟩ := weak_stage_check_row_unique_l Z hω sub enum.1.1 tables.2.2.1 row row'
        exact ((kp_pair_l (ZF.modelsKP Z))).unique pack pack'
  have read c X R : It_weak_relation_row_d H c X R ↔ M.mem c ω ∧
      ((c = z ∧ X = D ∧ R = L) ∨ It_weak_raw_stage_check_row_d (kp_pair_l (ZF.modelsKP Z)) ω J q e Q c X R) := by
    constructor
    · rintro ⟨p, cp, pack⟩
      obtain ⟨hc, field⟩ := (values c p).mp cp
      have cω := ((keys c).mp hc).1
      rcases field with ⟨eq, pack'⟩ | ⟨Y, S, pack', row⟩
      · obtain ⟨rfl, rfl⟩ := kpair_injective_l M pack pack'
        exact ⟨cω, Or.inl ⟨eq, rfl, rfl⟩⟩
      · obtain ⟨rfl, rfl⟩ := kpair_injective_l M pack pack'
        exact ⟨cω, Or.inr row⟩
    · rintro ⟨cω, zero | row⟩
      · obtain ⟨eqKey, eqDomain, eqLength⟩ := zero
        subst c X R
        obtain ⟨p, pack⟩ := ((kp_pair_l (ZF.modelsKP Z))).total D L
        exact ⟨p, (values z p).mpr ⟨(keys z).mpr ⟨zω, Or.inl rfl⟩, Or.inl ⟨rfl, pack⟩⟩, pack⟩
      · obtain ⟨p, pack⟩ := ((kp_pair_l (ZF.modelsKP Z))).total X R
        have hc : M.mem c C := (keys c).mpr ⟨cω, by
          obtain ⟨a, i, _, sc, ai, _⟩ := row
          exact Or.inr ⟨a, i, sc, ai⟩⟩
        exact ⟨p, (values c p).mpr ⟨hc, Or.inr ⟨X, R, pack, row⟩⟩, pack⟩
  have lengthRow := (read z D L).mpr ⟨zω, Or.inl ⟨rfl, rfl, rfl⟩⟩
  refine ⟨H, D, L, e, ⟨fn.1, lengthRow, rel, ?_, ?_⟩, enum, number, edges, read⟩
  · rintro c cω (eq | ⟨a, b, sc, ab⟩)
    · exact ⟨D, L, eq.symm ▸ lengthRow⟩
    · obtain ⟨i, _, ai⟩ := enum.1.1.2.2 a (rel.2 a b ab).1
      obtain ⟨X, R, row⟩ := build a i c ai sc
      exact ⟨X, R, (read c X R).mpr ⟨cω, Or.inr row⟩⟩
  · intro c X R row
    rcases ((read c X R).mp row).2 with ⟨_, rfl, _⟩ | ⟨_, _, _, _, _, _, stage⟩
    · exact sub
    · exact stage.numbered_l Z

/-- 在同一个实际请求上，用树长的严格序判定哪些阶段可以被质疑。 -/
theorem It_weak_raw_request_d.numbered_round_l {ω J z v r w c e₀ b α T Q G : M.Domain}
    (hω : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x z) (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J)
    (raw : It_weak_raw_request_d (kp_pair_l (ZF.modelsKP Z)) ω J z v r)
    (input : It_weak_pred_round_input_d r w c e₀ b α T Q G)
    (stages : ∀ i, M.mem i α → ∃ d X S, Rd_entry_d i d Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) d X S) :
    ∃ H D L e, It_weak_numbered_round_d (kp_pair_l (ZF.modelsKP Z)) ω z H D L ∧
      (∀ k, It_weak_check_stage_d L z k ↔ k = z ∨
        ∃ a i j, M.SuccessorOf k a ∧ Rd_entry_d a i e ∧ M.mem j α ∧ M.mem i j) ∧
      (∀ a i k X R, Rd_entry_d a i e → M.SuccessorOf k a →
        It_weak_relation_row_d H k X R →
        ∃ d Y S E, Rd_entry_d i d Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ Di_mem_d Y S E ∧
          (Wf_rel_d X R ↔ Wf_rel_d Y E)) ∧
      ((∃ k, M.mem k ω ∧ It_weak_bad_check_d H L z k) ↔
        ∃ k f, It_weak_canonical_challenge_d ω z H L k f ∧
          ∀ j g, It_weak_canonical_challenge_d ω z H L j g → j = k ∧ g = f) := by
  obtain ⟨_, l, t, q, g, _, _, _, _, _, α', T', Q', G', _, _, _, _, _, length, _, tables, _, input'⟩ := raw
  obtain ⟨_, _, _, _, ea, et, eq, eg⟩ := input.unique_l input'
  subst α' T' Q' G'
  obtain ⟨H, D, L, e, table, enum, _, order, rows⟩ :=
    it_weak_raw_move_numbered_round_l Z hω empty pairing length tables stages
  refine ⟨H, D, L, e, table,
    fun k => table.check_ordinal_iff_l Z enum (fun a b i j ai bj => (order a b i j ai bj).1),
    ?_, it_weak_canonical_challenge_exists_unique_l Z hω empty table⟩
  intro a i k X R ai sc row
  rcases ((rows k X R).mp row).2 with ⟨eq, _, _⟩ | ⟨u, j, d, sc', uj, jd, stage⟩
  · exact (empty a (eq ▸ sc.predecessor_mem)).elim
  · have aω := table.numbered z D L table.length_row a (enum.1.1.input_mem_of_pairMember ai)
    have en := sc.predecessor_eq Z.1 (hω.members_areOrdinals (ZF.modelsKP Z) a aω) sc'
    subst u
    have es := enum.1.1.1.2 a i j ai uj
    subst j
    have data := stage
    obtain ⟨Y, S, _, _, mdl, _⟩ := data
    obtain ⟨E, pure⟩ := di_mem_exists_l (ZF.modelsKP Z) Y S
    obtain ⟨_, _, _, _, wf⟩ := stage.collapse_l Z mdl pure
    exact ⟨d, Y, S, E, jd, mdl, pure, wf⟩

end YesMetaZFC.SetTheory.LargeCardinal
