import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakRoundMove
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakRoundRealHistory

/-! # 由带唯一应答的实际走法构造稳定局史及根实码表 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
private theorem weak_answer_tuple_unique_l {s t c d f : M.Domain}
    (left : Rd_triple_d s c d f) (right : Rd_triple_d t c d f) : s = t := by
  obtain ⟨a, adf, sca⟩ := left
  obtain ⟨b, bdf, tcb⟩ := right
  have same := ((kp_pair_l (ZF.modelsKP Z))).unique adf bdf
  subst b
  exact ((kp_pair_l (ZF.modelsKP Z))).unique sca tcb

/-- 对解码后的原走法应用替代。两种合法应答的唯一性共同决定局史。
    起点实码同时产生内部可数性证据，并在去掉谓词标记后提供原编号。 -/
theorem it_weak_pred_move_history_l {ω n z o P : M.Domain}
    (different : o ≠ z) (requestFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) P) (requestDom : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) ω P)
    (tables : ∀ i r, M.mem i ω → (n = i ∨ M.mem n i) → Rd_entry_d i r P →
      ∀ w c e b α T Q G, It_weak_pred_round_input_d r w c e b α T Q G →
        M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Q ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G)
    (legal : ∀ i r, M.mem i ω → (n = i ∨ M.mem n i) → Rd_entry_d i r P →
      ∃ w c d f X A R Y B S, It_weak_pred_read_move_d (ZF.modelsKP Z) z o r w c d f ∧
        Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S ∧ Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω w X ∧
        M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Y ∧
        ∀ x y a b, Rd_entry_d x a f → Rd_entry_d y b f → (M.mem x y ↔ M.mem a b))
    (uncut : ∀ i j r s w w' c d f a b g, M.mem i ω → (n = i ∨ M.mem n i) →
      M.SuccessorOf j i → Rd_entry_d i r P → Rd_entry_d j s P →
      It_weak_pred_read_move_d (ZF.modelsKP Z) z o r w c d f → It_weak_pred_read_move_d (ZF.modelsKP Z) z o s w' a b g →
        d = a) :
    ∃ H E H', It_weak_pred_stable_history_d (kp_pair_l (ZF.modelsKP Z)) ω n H ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E ∧
      (∀ i s, Rd_entry_d i s H ↔ M.mem i ω ∧
        (((n = i ∨ M.mem n i) ∧ It_weak_pred_answer_row_d (ZF.modelsKP Z) z o P i s) ∨
          (¬ (n = i ∨ M.mem n i) ∧ Rd_entry_d i s P))) ∧
      (∀ i w, Rd_entry_d i w E ↔ M.mem i ω ∧ (n = i ∨ M.mem n i) ∧
        ∃ r c d f, Rd_entry_d i r P ∧ It_weak_pred_read_move_d (ZF.modelsKP Z) z o r w c d f) ∧
      It_weak_stable_history_d (kp_pair_l (ZF.modelsKP Z)) ω n H' ∧
      ∀ i c d f X R, M.mem i ω → (n = i ∨ M.mem n i) →
        It_weak_round_entry_d H' i c d f → Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R →
        ∃ w, Rd_entry_d i w E ∧ Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω w X := by
  classical
  have unique (i r r' w w' c d f a b g : M.Domain)
      (iω : M.mem i ω) (later : n = i ∨ M.mem n i) (ir : Rd_entry_d i r P)
      (ir' : Rd_entry_d i r' P) (left : It_weak_pred_read_move_d (ZF.modelsKP Z) z o r w c d f)
      (right : It_weak_pred_read_move_d (ZF.modelsKP Z) z o r' w' a b g) :
      w = w' ∧ c = a ∧ d = b ∧ f = g := by
    have same := requestFn.2 i r r' ir ir'
    subst r'
    exact left.unique_l Z different (tables i r iω later ir) right
  obtainₛ V, _range, H, hf, read := ⟪i ∈ ω ↦ s |
    ((n = i ∨ n ∈ i) ∧ It_weak_pred_answer_row_d(z, o, P, i, s)) ∨
    (¬ (n = i ∨ n ∈ i) ∧ Rd_entry_d(i, s, P))⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i iω
    obtain ⟨r, ir⟩ := (requestDom i).mp iω
    by_cases later : n = i ∨ M.mem n i
    · obtain ⟨w, c, d, f, _, _, _, _, _, _, answered, _⟩ := legal i r iω later ir
      obtain ⟨p, pf⟩ := ((kp_pair_l (ZF.modelsKP Z))).total d f
      obtain ⟨s, sc⟩ := ((kp_pair_l (ZF.modelsKP Z))).total c p
      exact ⟨s, Or.inl ⟨later, r, w, c, d, f, ir, answered, p, pf, sc⟩⟩
    · exact ⟨r, Or.inr ⟨later, ir⟩⟩
  case unique =>
    intro i iω s t left right
    rcases left with ⟨later, r, w, c, d, f, ir, mv, tuple⟩ | ⟨before, is⟩
    · rcases right with ⟨_, r', w', a, b, g, ir', mv', tuple'⟩ | ⟨before, _⟩
      · obtain ⟨_, rfl, rfl, rfl⟩ := unique i r r' w w' c d f a b g iω later ir ir' mv mv'
        exact weak_answer_tuple_unique_l Z tuple tuple'
      · exact (before later).elim
    · rcases right with ⟨later, _⟩ | ⟨_, it⟩
      · exact (before later).elim
      · exact requestFn.2 i s t is it
  have recover (i s : M.Domain) (later : n = i ∨ M.mem n i) (entry : Rd_entry_d i s H) :
      It_weak_pred_answer_row_d (ZF.modelsKP Z) z o P i s := by
    rcases ((read i s).mp entry).2 with ⟨_, row⟩ | ⟨before, _⟩
    · exact row
    · exact (before later).elim
  have data (i s : M.Domain) (iω : M.mem i ω) (later : n = i ∨ M.mem n i)
      (entry : Rd_entry_d i s H) :
      ∃ r w c d f X A R Y B S, Rd_entry_d i r P ∧ It_weak_pred_read_move_d (ZF.modelsKP Z) z o r w c d f ∧
        Rd_triple_d s c d f ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S ∧ Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω w X ∧
        M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Y ∧
        ∀ x y a b, Rd_entry_d x a f → Rd_entry_d y b f → (M.mem x y ↔ M.mem a b) := by
    obtain ⟨r, w, c, d, f, ir, mv, tuple⟩ := recover i s later entry
    obtain ⟨w', a, b, g, X, A, R, Y, B, S, mv', src, dst, code, inj, atom⟩ := legal i r iω later ir
    obtain ⟨codeEq, sourceEq, targetEq, mapEq⟩ := unique i r r w w' c d f a b g iω later ir ir mv mv'
    subst w' a b g
    exact ⟨r, w, c, d, f, X, A, R, Y, B, S, ir, mv, tuple, src, dst, code, inj, atom⟩
  have play : It_weak_pred_stable_history_d (kp_pair_l (ZF.modelsKP Z)) ω n H := by
    refine ⟨hf.1, hf.2.1, ?_, ?_⟩
    · intro i s iω later entry
      obtain ⟨_, w, c, d, f, X, A, R, Y, B, S, _, _, tuple, src, dst, code, inj, atom⟩ :=
        data i s iω later entry
      exact ⟨c, d, f, tuple, X, A, R, Y, B, S, src, dst, code.root_countable_l Z, inj, atom⟩
    · rintro i j c d f a b g iω later succ ⟨s, hs, tuple⟩ ⟨t, ht, tuple'⟩
      have later' : n = j ∨ M.mem n j := by
        refine Or.inr ((succ n).mpr ?_)
        rcases later with eq | lt
        · subst n
          exact Or.inr (fun _ => Iff.rfl)
        · exact Or.inl lt
      obtain ⟨r, w, c', d', f', ir, mv, pack⟩ := recover i s later hs
      obtain ⟨r', w', a', b', g', jr, mv', pack'⟩ := recover j t later' ht
      obtain ⟨sourceEq, targetEq, mapEq⟩ := Rd_triple_d.unique_l pack tuple
      obtain ⟨nextSourceEq, nextTargetEq, nextMapEq⟩ := Rd_triple_d.unique_l pack' tuple'
      subst c' d' f' a' b' g'
      exact uncut i j r r' w w' c d f a b g iω later succ ir jr mv mv'
  obtainₛ D, members := ⟪i ∈ ω | n = i ∨ n ∈ i⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ V', _range, E, ef, codes := ⟪i ∈ D ↦ w |
    ∃ r c d f, Rd_entry_d(i, r, P) ∧ It_weak_pred_read_move_d(z, o, r, w, c, d, f)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i iD
    obtain ⟨iω, later⟩ := (members i).mp iD
    obtain ⟨r, ir⟩ := (requestDom i).mp iω
    obtain ⟨w, c, d, f, _, _, _, _, _, _, mv, _⟩ := legal i r iω later ir
    exact ⟨w, r, c, d, f, ir, mv⟩
  case unique =>
    rintro i iD w w' ⟨r, c, d, f, ir, mv⟩ ⟨r', a, b, g, ir', mv'⟩
    obtain ⟨iω, later⟩ := (members i).mp iD
    exact (unique i r r' w w' c d f a b g iω later ir ir' mv mv').1
  have codeRead (i w : M.Domain) : Rd_entry_d i w E ↔ M.mem i ω ∧ (n = i ∨ M.mem n i) ∧
      ∃ r c d f, Rd_entry_d i r P ∧ It_weak_pred_read_move_d (ZF.modelsKP Z) z o r w c d f :=
    (codes i w).trans ((and_congr (members i) Iff.rfl).trans and_assoc)
  have rooted (i c d f X A R : M.Domain) (iω : M.mem i ω) (later : n = i ∨ M.mem n i)
      (row : It_weak_round_entry_d H i c d f) (source : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) :
      ∃ w, Rd_entry_d i w E ∧ Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω w X := by
    obtain ⟨s, hs, tuple⟩ := row
    obtain ⟨r, w, c', d', f', X', A', R', _, _, _, ir, mv, pack, src, _, code, _⟩ :=
      data i s iω later hs
    obtain ⟨sourceEq, targetEq, mapEq⟩ := Rd_triple_d.unique_l pack tuple
    subst c' d' f'
    obtain ⟨carrierEq, relationEq⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) src.1 source.1
    subst X' R'
    exact ⟨w, (codeRead i w).mpr ⟨iω, later, r, c, d, f, ir, mv⟩, code⟩
  obtain ⟨H', clean, rootCodes⟩ := it_weak_pred_stable_history_rooted_reduct_l Z play rooted
  exact ⟨H, E, H', play, ef.1, read, codeRead, clean, rootCodes⟩

end YesMetaZFC.SetTheory.LargeCardinal
