import Conjectures.YesMetaSetTheory.SteelRawMoveCanonicalChallenge.WeakChallengeTransport
import YesMetaZFC.SetTheory.Descriptive.Coding.RootedTask

/-! # 将拟树的必查关系编入一个实际实数 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Descriptive

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theorem weak_challenge_bits_unique_l {ω X R b c : M.Domain}
    (left : Rc_bits_d (kp_pair_l (ZF.modelsKP Z)) ω X R b) (right : Rc_bits_d (kp_pair_l (ZF.modelsKP Z)) ω X R c) : b = c := by
  have edges i v := left.1.row_iff_l (ZF.modelsKP Z) right.1 ((left.2 i).trans (right.2 i).symm) v
  exact (fn0_function_l (ZF.modelsKP Z) left.1.1).1.1.eq_of_pairMember_iff Z.1
    (fn0_function_l (ZF.modelsKP Z) right.1.1).1.1 edges

/-- 对必查行逐行编码，再用自然数配对交错。每条必查行的载体和严格边
    在结果中逐项读回。构造只需对象 ZF 内的唯一值替代。 -/
theorem It_weak_numbered_round_d.encode_challenge_input_l {ω B J z H D L : M.Domain}
    (table : It_weak_numbered_round_d (kp_pair_l (ZF.modelsKP Z)) ω z H D L)
    (space : Baire_d (kp_pair_l (ZF.modelsKP Z)) ω B) (empty : ∀ x, ¬ M.mem x z) (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J)
    (shape : ∀ i X R, It_weak_check_stage_d L z i → It_weak_relation_row_d H i X R →
      M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) R X ∧ ∀ x, ¬ Rd_entry_d x x R) :
    ∃ w, Fn0_d ω ω w ∧ It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J w z D L ∧
      ∀ i X R, It_weak_check_stage_d L z i →
        (It_weak_relation_row_d H i X R ↔ It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J w i X R) := by
  obtainₛ C, keys := ⟪i ∈ ω | It_weak_check_stage_d(L,z,i)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ F, fn, values := ⟪i ∈ C ↦ b ∈ B | ∃ X R,
    It_weak_relation_row_d(H,i,X,R) ∧ Rc_bits_d(ω,X,R,b)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    obtain ⟨iω, eligible⟩ := (keys i).mp hi
    obtain ⟨X, R, row⟩ := table.row_exists i iω eligible
    obtain ⟨rel, irrefl⟩ := shape i X R eligible row
    obtain ⟨b, bits, _⟩ := rc_bits_exists_l Z space.1 (table.numbered i X R row) rel irrefl
    exact ⟨b, X, R, row, bits⟩
  case unique =>
    rintro i _ b c ⟨X, R, row, bits⟩ ⟨Y, S, row', bits'⟩
    obtain ⟨eX, eR⟩ := row.unique_l Z table.function row'
    subst Y S
    exact weak_challenge_bits_unique_l Z bits bits'
  case bound =>
    rintro i b _ ⟨_, _, _, bits⟩
    exact (space.2 b).mpr (fn0_function_l (ZF.modelsKP Z) bits.1.1)
  obtain ⟨w, hw, packed⟩ := array_encode_l (kp_pair_l (ZF.modelsKP Z)) Z space pairing (fun i hi => ((keys i).mp hi).1) fn
  have recover i X R (eligible : It_weak_check_stage_d L z i)
      (row : It_weak_relation_row_d H i X R) : It_weak_raw_relation_d (kp_pair_l (ZF.modelsKP Z)) ω J w i X R := by
    have iω := table.check_mem_l Z space.1 empty eligible
    obtain ⟨b, _, ib⟩ := fn.2.2 i ((keys i).mpr ⟨iω, eligible⟩)
    obtain ⟨_, X', R', row', bits⟩ := (values i b).mp ib
    obtain ⟨eX, eR⟩ := row'.unique_l Z table.function row
    subst X' R'
    obtain ⟨rel, irrefl⟩ := shape i X R eligible row
    obtain ⟨c, bits', read⟩ := rc_bits_exists_l Z space.1 (table.numbered i X R row) rel irrefl
    have same := weak_challenge_bits_unique_l Z bits bits'
    subst c
    exact it_weak_raw_row_relation_l Z pairing (packed i b ib) read
  refine ⟨w, fn0_of_function_l (ZF.modelsKP Z) ((space.2 w).mp hw), recover z D L (Or.inl rfl) table.length_row, ?_⟩
  intro i X R eligible
  refine ⟨recover i X R eligible, ?_⟩
  intro raw
  obtain ⟨Y, S, row⟩ := table.row_exists i (table.check_mem_l Z space.1 empty eligible) eligible
  obtain ⟨eX, eR⟩ := raw.unique_l Z (recover i Y S eligible row)
  subst Y S
  exact row

end YesMetaZFC.SetTheory.LargeCardinal
