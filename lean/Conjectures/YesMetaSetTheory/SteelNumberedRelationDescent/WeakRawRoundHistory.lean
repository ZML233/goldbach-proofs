import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakRawRoundInput
import Conjectures.YesMetaSetTheory.SteelNumberedRelationDescent.WeakRoundMoveHistory

/-! # 从原实数局史构造稳定尾段 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate It_weak_raw_request_at_d / it_weak_raw_request_at_m (ω J z A i r) in M
    using I, (Extensional M) :=
  ⟪∃ v, rd_entry0_sat_l(i,v,A) ∧ It_weak_raw_request_d(ω,J,z,v,r)⟫

variable (Z : M.Models ZF)

/-- 在稳定段取原实数所确定的实际请求，再用同一批应答构造局史、根实码表和
    纯隶属局史。截段与下降的判定仍来自相邻轮次的走法检查。 -/
theorem it_weak_raw_move_history_l {ω J n z o A : M.Domain}
    (different : o ≠ z) (plays : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) A) (domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) ω A)
    (legal : ∀ i v, M.mem i ω → (n = i ∨ M.mem n i) → Rd_entry_d i v A →
      ∃ r w c d f X V R Y B S, It_weak_raw_request_d (kp_pair_l (ZF.modelsKP Z)) ω J z v r ∧
        It_weak_pred_read_move_d (ZF.modelsKP Z) z o r w c d f ∧
        Spred_d (kp_pair_l (ZF.modelsKP Z)) c X V R ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S ∧ Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω w X ∧
        M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Y ∧
        ∀ x y a b, Rd_entry_d x a f → Rd_entry_d y b f → (M.mem x y ↔ M.mem a b))
    (uncut : ∀ i j v v' r s w w' c d f a b g, M.mem i ω → (n = i ∨ M.mem n i) →
      M.SuccessorOf j i → Rd_entry_d i v A → Rd_entry_d j v' A →
      It_weak_raw_request_d (kp_pair_l (ZF.modelsKP Z)) ω J z v r → It_weak_raw_request_d (kp_pair_l (ZF.modelsKP Z)) ω J z v' s →
      It_weak_pred_read_move_d (ZF.modelsKP Z) z o r w c d f → It_weak_pred_read_move_d (ZF.modelsKP Z) z o s w' a b g →
        d = a) :
    ∃ P H E H', M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) P ∧
      (∀ i r, Rd_entry_d i r P ↔ M.mem i ω ∧
        (((n = i ∨ M.mem n i) ∧ It_weak_raw_request_at_d (kp_pair_l (ZF.modelsKP Z)) ω J z A i r) ∨
          (¬ (n = i ∨ M.mem n i) ∧ Rd_entry_d i r A))) ∧
      It_weak_pred_stable_history_d (kp_pair_l (ZF.modelsKP Z)) ω n H ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E ∧
      (∀ i w, Rd_entry_d i w E ↔ M.mem i ω ∧ (n = i ∨ M.mem n i) ∧
        ∃ v r c d f, Rd_entry_d i v A ∧ It_weak_raw_request_d (kp_pair_l (ZF.modelsKP Z)) ω J z v r ∧
          It_weak_pred_read_move_d (ZF.modelsKP Z) z o r w c d f) ∧
      It_weak_stable_history_d (kp_pair_l (ZF.modelsKP Z)) ω n H' ∧
      ∀ i c d f X R, M.mem i ω → (n = i ∨ M.mem n i) →
        It_weak_round_entry_d H' i c d f → Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R →
        ∃ w, Rd_entry_d i w E ∧ Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω w X := by
  classical
  obtainₛ V, _range, P, fn, values := ⟪i ∈ ω ↦ r |
    ((n = i ∨ n ∈ i) ∧ It_weak_raw_request_at_d(ω,J,z,A,i,r)) ∨
      (¬ (n = i ∨ n ∈ i) ∧ Rd_entry_d(i,r,A))⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    obtain ⟨v, iv⟩ := (domain i).mp hi
    by_cases later : n = i ∨ M.mem n i
    · obtain ⟨r, _, _, _, _, _, _, _, _, _, _, raw, _⟩ := legal i v hi later iv
      exact ⟨r, Or.inl ⟨later, v, iv, raw⟩⟩
    · exact ⟨v, Or.inr ⟨later, iv⟩⟩
  case unique =>
    intro i _ r s left right
    rcases left with ⟨later, v, iv, raw⟩ | ⟨before, ir⟩
    · rcases right with ⟨_, v', iv', raw'⟩ | ⟨before, _⟩
      · have eq := plays.2 i v v' iv iv'
        subst v'
        exact raw.unique_l Z raw'
      · exact (before later).elim
    · rcases right with ⟨later, _⟩ | ⟨_, is⟩
      · exact (before later).elim
      · exact plays.2 i r s ir is
  have read (i r : M.Domain) : Rd_entry_d i r P ↔ M.mem i ω ∧
      (((n = i ∨ M.mem n i) ∧ It_weak_raw_request_at_d (kp_pair_l (ZF.modelsKP Z)) ω J z A i r) ∨
        (¬ (n = i ∨ M.mem n i) ∧ Rd_entry_d i r A)) := values i r
  have recover (i r : M.Domain) (later : n = i ∨ M.mem n i) (ir : Rd_entry_d i r P) :
      It_weak_raw_request_at_d (kp_pair_l (ZF.modelsKP Z)) ω J z A i r := by
    rcases ((read i r).mp ir).2 with ⟨_, h⟩ | ⟨before, _⟩
    · exact h
    · exact (before later).elim
  have tables (i r : M.Domain) (_ : M.mem i ω) (later : n = i ∨ M.mem n i) (ir : Rd_entry_d i r P) :
      ∀ w c e b α T Q G, It_weak_pred_round_input_d r w c e b α T Q G →
        M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Q ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G := by
    intro w c e b α T Q G input
    obtain ⟨v, _, raw⟩ := recover i r later ir
    exact raw.table_functions_l Z input
  have answer (i r : M.Domain) (hi : M.mem i ω) (later : n = i ∨ M.mem n i) (ir : Rd_entry_d i r P) :
      ∃ w c d f X V R Y B S, It_weak_pred_read_move_d (ZF.modelsKP Z) z o r w c d f ∧
        Spred_d (kp_pair_l (ZF.modelsKP Z)) c X V R ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S ∧ Rc_read_d (kp_pair_l (ZF.modelsKP Z)) ω w X ∧
        M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Y ∧
        ∀ x y a b, Rd_entry_d x a f → Rd_entry_d y b f → (M.mem x y ↔ M.mem a b) := by
    obtain ⟨v, iv, raw⟩ := recover i r later ir
    obtain ⟨s, w, c, d, f, X, V, R, Y, B, S, raw', mv⟩ := legal i v hi later iv
    have eq := raw'.unique_l Z raw
    subst s
    exact ⟨w, c, d, f, X, V, R, Y, B, S, mv⟩
  have adjacent (i j r s w w' c d f a b g : M.Domain) (hi : M.mem i ω)
      (later : n = i ∨ M.mem n i) (succ : M.SuccessorOf j i) (ir : Rd_entry_d i r P)
      (js : Rd_entry_d j s P) (reply : It_weak_pred_read_move_d (ZF.modelsKP Z) z o r w c d f)
      (next : It_weak_pred_read_move_d (ZF.modelsKP Z) z o s w' a b g) : d = a := by
    have nextLater : n = j ∨ M.mem n j := by
      apply Or.inr
      apply (succ n).mpr
      rcases later with rfl | lt
      · exact Or.inr fun _ => Iff.rfl
      · exact Or.inl lt
    obtain ⟨v, iv, raw⟩ := recover i r later ir
    obtain ⟨v', jv, raw'⟩ := recover j s nextLater js
    exact uncut i j v v' r s w w' c d f a b g hi later succ iv jv raw raw' reply next
  obtain ⟨H, E, H', hist, fnE, _, codes, stable, rooted⟩ :=
    it_weak_pred_move_history_l Z different fn.1 fn.2.1 tables answer adjacent
  refine ⟨P, H, E, H', fn.1, read, hist, fnE, ?_, stable, rooted⟩
  intro i w
  refine (codes i w).trans (and_congr_right fun hi => and_congr_right fun later => ⟨?_, ?_⟩)
  · rintro ⟨r, c, d, f, ir, move⟩
    obtain ⟨v, iv, raw⟩ := recover i r later ir
    exact ⟨v, r, c, d, f, iv, raw, move⟩
  · rintro ⟨v, r, c, d, f, iv, raw, move⟩
    exact ⟨r, c, d, f, (read i r).mpr ⟨hi, Or.inl ⟨later, v, iv, raw⟩⟩, move⟩

end YesMetaZFC.SetTheory.LargeCardinal
