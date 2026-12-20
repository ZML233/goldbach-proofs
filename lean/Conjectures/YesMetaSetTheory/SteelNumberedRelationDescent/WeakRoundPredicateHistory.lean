import Conjectures.YesMetaSetTheory.WeakStableHistoryPayoff.WeakRoundHistory
import YesMetaZFC.Model.SetTheory.DirectedSystem.Predicate

/-! # 从实际带谓词局史读取纯隶属局史

在稳定轮次去掉两端的对角标记，保留原来的全域过渡图。用替代收集这些行，
将有限度预鼠的带谓词代码送到弱博弈的隶属直极限。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate It_weak_pred_round_reduct_d / it_weak_pred_round_reduct_m (t s) in M using I :=
  ⟪∃ c d f X A R Y B S a U b V,
    Rd_triple_d(t, c, d, f) ∧ Spred_d(c, X, A, R) ∧ Spred_d(d, Y, B, S) ∧
    Smem_d(a, X, U) ∧ Smem_d(b, Y, V) ∧ Rd_triple_d(s, a, b, f)⟫

/-- 原局史的稳定轮次保存原预鼠的带谓词代码和同一条全域映射。 -/
structure It_weak_pred_stable_history_d (I : kpair_convention_l.Interpretation M) (ω n H : M.Domain) : Prop where
  function : M.IsSetFunction I H
  domain : M.IsDomainOf I ω H
  certifies : ∀ i t, M.mem i ω → (n = i ∨ M.mem n i) → Rd_entry_d i t H →
    ∃ c d f, Rd_triple_d t c d f ∧
      ∃ X A R Y B S, Spred_d I c X A R ∧ Spred_d I d Y B S ∧ M.CardinalLessOrEqual I X ω ∧
        M.IsSetInjectionFromTo I f X Y ∧
        ∀ x y a b, Rd_entry_d x a f → Rd_entry_d y b f → (M.mem x y ↔ M.mem a b)
  next : ∀ i j c d f a b g, M.mem i ω → (n = i ∨ M.mem n i) → M.SuccessorOf j i →
    It_weak_round_entry_d H i c d f → It_weak_round_entry_d H j a b g → d = a

variable (Z : M.Models ZF)

private theorem weak_pred_mem_reduct_l {c X A R : M.Domain} (model : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) :
    ∃ d E, Smem_d (kp_pair_l (ZF.modelsKP Z)) d X E := by
  obtain ⟨E, pure⟩ := di_mem_exists_l (ZF.modelsKP Z) X R
  obtain ⟨d, code⟩ := ((kp_pair_l (ZF.modelsKP Z))).total X E
  have read (x y : M.Domain) : Rd_entry_d x y E ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y := by
    refine (pure.2 x y).trans ⟨?_, ?_⟩
    · intro edge
      exact (spred_read_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) model x y).2.mp edge.2.2
    · intro edge
      exact ⟨edge.1, edge.2.1, (spred_read_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) model x y).2.mpr edge⟩
  exact ⟨d, E, ⟨⟨code, model.1.2.1, pure.1,
    fun x y xy => ⟨((read x y).mp xy).1, ((read x y).mp xy).2.1⟩⟩, read⟩⟩

private theorem weak_pred_reduct_unique_l {t s s' : M.Domain}
    (left : It_weak_pred_round_reduct_d (kp_pair_l (ZF.modelsKP Z)) t s) (right : It_weak_pred_round_reduct_d (kp_pair_l (ZF.modelsKP Z)) t s') : s = s' := by
  obtain ⟨c, d, f, X, A, R, Y, B, S, a, U, b, V, before, src, dst, pureSrc, pureDst, pack⟩ := left
  obtain ⟨c', d', f', X', A', R', Y', B', S', a', U', b', V', before', src', dst',
    pureSrc', pureDst', pack'⟩ := right
  obtain ⟨rfl, rfl, rfl⟩ := Rd_triple_d.unique_l before before'
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) src.1 src'.1
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) dst.1 dst'.1
  have ea := (smem_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 pureSrc pureSrc').1
  have eb := (smem_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 pureDst pureDst').1
  subst a' b'
  obtain ⟨p, hp, hs⟩ := pack
  obtain ⟨q, hq, hs'⟩ := pack'
  have eq := ((kp_pair_l (ZF.modelsKP Z))).unique hp hq
  subst q
  exact ((kp_pair_l (ZF.modelsKP Z))).unique hs hs'

/-- 每个稳定轮次保留原图并换成两端的纯隶属码。此前的行原样抄入。
    生成的实际局史具有构造后继系统所需的准确论域、全域图和下一轮起点。 -/
theorem it_weak_pred_stable_history_reduct_l {ω n H : M.Domain} (play : It_weak_pred_stable_history_d (kp_pair_l (ZF.modelsKP Z)) ω n H) :
    ∃ H', It_weak_stable_history_d (kp_pair_l (ZF.modelsKP Z)) ω n H' ∧
      ∀ i s, Rd_entry_d i s H' ↔ M.mem i ω ∧
        (((n = i ∨ M.mem n i) ∧ ∃ t, Rd_entry_d i t H ∧ It_weak_pred_round_reduct_d (kp_pair_l (ZF.modelsKP Z)) t s) ∨
          (¬ (n = i ∨ M.mem n i) ∧ Rd_entry_d i s H)) := by
  classical
  obtainₛ V, _range, H', fn, read := ⟪i ∈ ω ↦ s |
    ((n = i ∨ n ∈ i) ∧ ∃ t, Rd_entry_d(i, t, H) ∧ It_weak_pred_round_reduct_d(t, s)) ∨
    (¬ (n = i ∨ n ∈ i) ∧ Rd_entry_d(i, s, H))⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    obtain ⟨t, it⟩ := (play.domain i).mp hi
    by_cases later : n = i ∨ M.mem n i
    · obtain ⟨c, d, f, row, X, A, R, Y, B, S, src, dst, _, _, _⟩ :=
        play.certifies i t hi later it
      obtain ⟨a, U, pureSrc⟩ := weak_pred_mem_reduct_l Z src
      obtain ⟨b, V, pureDst⟩ := weak_pred_mem_reduct_l Z dst
      obtain ⟨p, hp⟩ := ((kp_pair_l (ZF.modelsKP Z))).total b f
      obtain ⟨s, hs⟩ := ((kp_pair_l (ZF.modelsKP Z))).total a p
      exact ⟨s, Or.inl ⟨later, t, it, c, d, f, X, A, R, Y, B, S, a, U, b, V,
        row, src, dst, pureSrc, pureDst, p, hp, hs⟩⟩
    · exact ⟨t, Or.inr ⟨later, it⟩⟩
  case unique =>
    intro i _ s s' l r
    rcases l with ⟨hl, t, it, red⟩ | ⟨hl, is⟩ <;>
      rcases r with ⟨hr, t', it', red'⟩ | ⟨hr, is'⟩
    · have eq := play.function.2 i t t' it it'
      subst t'
      exact weak_pred_reduct_unique_l Z red red'
    · exact (hr hl).elim
    · exact (hl hr).elim
    · exact play.function.2 i s s' is is'
  have recover (i s : M.Domain) (later : n = i ∨ M.mem n i) (entry : Rd_entry_d i s H') :
      ∃ t, Rd_entry_d i t H ∧ It_weak_pred_round_reduct_d (kp_pair_l (ZF.modelsKP Z)) t s := by
    rcases ((read i s).mp entry).2 with ⟨_, t, it, red⟩ | ⟨invalid, _⟩
    · exact ⟨t, it, red⟩
    · exact (invalid later).elim
  refine ⟨H', ⟨fn.1, fn.2.1, ?_, ?_⟩, read⟩
  · intro i s hi later entry
    obtain ⟨t, it, red⟩ := recover i s later entry
    obtain ⟨c, d, f, X, A, R, Y, B, S, a, U, b, V, row, src, dst, pureSrc, pureDst, pack⟩ := red
    obtain ⟨c', d', f', row', X', A', R', Y', B', S', src', dst', count, inj, atom⟩ :=
      play.certifies i t hi later it
    obtain ⟨rfl, rfl, rfl⟩ := Rd_triple_d.unique_l row row'
    obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) src.1 src'.1
    obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) dst.1 dst'.1
    exact ⟨a, b, f, pack, X, U, Y, V, pureSrc, pureDst, count, inj, atom⟩
  · rintro i j a b f a' b' g hi later succ ⟨s, is, pack⟩ ⟨s', js', pack'⟩
    have later' : n = j ∨ M.mem n j := by
      refine Or.inr ((succ n).mpr ?_)
      rcases later with eq | inside
      · subst n
        exact Or.inr (fun x => Iff.rfl)
      · exact Or.inl inside
    obtain ⟨t, it, red⟩ := recover i s later is
    obtain ⟨t', jt', red'⟩ := recover j s' later' js'
    obtain ⟨c, d, f₀, X, A, R, Y, B, S, a₀, U, b₀, V, row, src, dst, pureSrc, pureDst, packed⟩ := red
    obtain ⟨c', d', g₀, X', A', R', Y', B', S', a₀', U', b₀', V', row', src', dst',
      pureSrc', pureDst', packed'⟩ := red'
    obtain ⟨rfl, rfl, rfl⟩ := Rd_triple_d.unique_l pack packed
    obtain ⟨rfl, rfl, rfl⟩ := Rd_triple_d.unique_l pack' packed'
    have eh := play.next i j c d f c' d' g hi later succ ⟨t, it, row⟩ ⟨t', jt', row'⟩
    subst c'
    obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) dst.1 src'.1
    exact (smem_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 pureDst pureSrc').1

end YesMetaZFC.SetTheory.LargeCardinal
