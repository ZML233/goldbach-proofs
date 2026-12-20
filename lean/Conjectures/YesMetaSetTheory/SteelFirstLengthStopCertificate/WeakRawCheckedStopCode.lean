import Conjectures.YesMetaSetTheory.SteelFirstLengthStopCertificate.WeakRawCheckedStop

/-! # 首个终止轮的实际实数证据 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal Descriptive

universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
/-- 证据头部保存终止类型及轮次与原行号的内部配对。载荷保留原请求实数或下降实数。 -/
set_predicate It_weak_checked_stop_code_d / it_weak_checked_stop_code_m
    (ω J z o κ η A W U b) in M using K, K.1, (kp_pair_l K) :=
  ⟪∃ i e c f p, It_weak_checked_first_stop_d(ω,J,z,o,A,U,i) ∧
    It_weak_stop_evidence_at_d(ω,J,z,κ,η,A,W,U,i,e,c,f) ∧ Np_d(J,i,c,p) ∧
    It_weak_tagged_answer_d(ω,J,b,e,p,f)⟫

variable (Z : M.Models ZF)

theorem it_weak_stop_code_coordinates_l {ω J b i j e e' c c' f f' p p' : M.Domain}
    (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) (ip : Np_d (kp_pair_l (ZF.modelsKP Z)) J i c p) (jp : Np_d (kp_pair_l (ZF.modelsKP Z)) J j c' p')
    (left : It_weak_tagged_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J b e p f)
    (right : It_weak_tagged_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J b e' p' f') :
    i = j ∧ e = e' ∧ c = c' ∧ f = f' := by
  obtain ⟨tag, coord, payload⟩ := left.read_unique_l Z pairing right
  subst p'
  obtain ⟨roundEq, rowEq⟩ := np_injective_l (kp_pair_l (ZF.modelsKP Z)) pairing ip jp
  exact ⟨roundEq, tag, rowEq, payload⟩

/-- 由实际终止证据构造内部 Baire 实数。反向从同一实际局史读回终止事件。 -/
theorem it_weak_checked_stop_code_l {ω B J z o κ η A W U : M.Domain}
    (space : Baire_d (kp_pair_l (ZF.modelsKP Z)) ω B) (empty : ∀ x, ¬ M.mem x z)
    (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) (requests : Fn0_d ω B A) :
    (∃ i e c f, It_weak_checked_first_stop_d (ZF.modelsKP Z) ω J z o A U i ∧
      It_weak_stop_evidence_at_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ η A W U i e c f) ↔
      ∃ b, M.mem b B ∧ It_weak_checked_stop_code_d (ZF.modelsKP Z) ω J z o κ η A W U b := by
  constructor
  · rintro ⟨i, e, c, f, stop, evidence⟩
    have types : M.mem e ω ∧ M.mem c ω ∧ Fn0_d ω ω f := by
      obtain ⟨v, iv, event⟩ := evidence
      rcases event with ⟨ez, one, fv, _⟩ | ⟨a, _, success⟩
      · have tagEq := Z.1.eq_of_same_members e z ez
        have valueEq := Z.1.eq_of_same_members f v fv
        subst e f
        exact ⟨num_mem_l Z.1 (k := 0) space.1 empty, num_mem_l Z.1 space.1 one,
          fn0_of_function_l (ZF.modelsKP Z) ((space.2 v).mp (requests.bound_l iv).2)⟩
      · rcases success with ⟨eη, _, _, tag, _⟩ | ⟨eκ, _, w, _, tag, _⟩
        · have tagEq := Z.1.eq_of_same_members e η eη
          subst e
          exact ⟨tag.1, tag.2.1, tag.2.2.1⟩
        · have tagEq := Z.1.eq_of_same_members e κ eκ
          subst e
          exact ⟨tag.1, tag.2.1, tag.2.2.1⟩
    obtain ⟨p, hp, coord⟩ := np_total_l (kp_pair_l (ZF.modelsKP Z)) pairing stop.1 types.2.1
    obtain ⟨b, code⟩ := It_weak_tagged_answer_d.exists_l Z pairing types.1 hp types.2.2
    exact ⟨b, (space.2 b).mpr (fn0_function_l (ZF.modelsKP Z) (code.real_l Z pairing)),
      i, e, c, f, p, stop, evidence, coord, code⟩
  · rintro ⟨b, _, i, e, c, f, p, stop, evidence, _, _⟩
    exact ⟨i, e, c, f, stop, evidence⟩

/-- 有限正收益由一条实际内部实数见证。无限局仍使用原稳定尾段的收益。 -/
theorem it_weak_checked_wins_code_l {ω B J z o κ η A W U : M.Domain} {infinite : Prop}
    (space : Baire_d (kp_pair_l (ZF.modelsKP Z)) ω B) (empty : ∀ x, ¬ M.mem x z)
    (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) (requests : Fn0_d ω B A) :
    It_weak_checked_wins_d (ZF.modelsKP Z) ω J z o κ η A W U infinite ↔
      (∃ b, M.mem b B ∧ It_weak_checked_stop_code_d (ZF.modelsKP Z) ω J z o κ η A W U b) ∨
      ((∀ i, M.mem i ω → It_weak_checked_continue_at_d (ZF.modelsKP Z) ω J z o A U i) ∧ infinite) :=
  or_congr (it_weak_checked_stop_code_l Z space empty pairing requests) Iff.rfl

/-- 某轮树长不可读且此前均继续时，语法错误直接产生终止实码。
    若语法通过，则从同一请求构造规范下降应答，并精确刻画该轮实答何时获胜。 -/
theorem it_weak_first_length_failure_l {ω B J z o κ η A W U i v : M.Domain} {infinite : Prop}
    (space : Baire_d (kp_pair_l (ZF.modelsKP Z)) ω B) (empty : ∀ x, ¬ M.mem x z)
    (pairing : Npair_d (kp_pair_l (ZF.modelsKP Z)) ω J) (hη : M.mem η ω)
    (requests : Fn0_d ω B A) (answers : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) U) (hi : M.mem i ω)
    (iv : Rd_entry_d i v A) (unreadable : ¬ It_weak_length_readable_d (kp_pair_l (ZF.modelsKP Z)) ω J v)
    (prior : ∀ j, M.mem j i → It_weak_checked_continue_at_d (ZF.modelsKP Z) ω J z o A U j) :
    It_weak_checked_first_stop_d (ZF.modelsKP Z) ω J z o A U i ∧
      ((¬ It_weak_raw_length_syntax_d (kp_pair_l (ZF.modelsKP Z)) ω J z v ∧
        ∃ b, M.mem b B ∧ It_weak_checked_stop_code_d (ZF.modelsKP Z) ω J z o κ η A W U b) ∨
        (It_weak_raw_length_syntax_d (kp_pair_l (ZF.modelsKP Z)) ω J z v ∧
          ∃ a, It_weak_canonical_length_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J z η v a ∧
            (∀ b, It_weak_canonical_length_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J z η v b → b = a) ∧
            ∀ b, Rd_entry_d i b U →
              (It_weak_checked_wins_d (ZF.modelsKP Z) ω J z o κ η A W U infinite ↔
                It_weak_tagged_length_answer_d (kp_pair_l (ZF.modelsKP Z)) ω J η v b))) := by
  have hA := (fn0_function_l (ZF.modelsKP Z) requests).1
  have vFn := fn0_of_function_l (ZF.modelsKP Z) ((space.2 v).mp (requests.bound_l iv).2)
  have stop := It_weak_checked_first_stop_d.of_unreadable_l Z hA hi iv unreadable prior
  refine ⟨stop, ?_⟩
  rcases (it_weak_length_read_failure_l Z space.1 empty pairing hη vFn).mp unreadable with
    invalid | ⟨shape, a, canonical, unique⟩
  · obtain ⟨c, one⟩ := num_exists_l (ZF.modelsKP Z) 1
    have event : It_weak_stop_evidence_at_d (kp_pair_l (ZF.modelsKP Z)) ω J z κ η A W U i z c v :=
      ⟨v, iv, Or.inl ⟨fun _ => Iff.rfl, one, fun _ => Iff.rfl, invalid⟩⟩
    exact Or.inl ⟨invalid, (it_weak_checked_stop_code_l Z space empty pairing requests).mp
      ⟨i, z, c, v, stop, event⟩⟩
  · refine Or.inr ⟨shape, a, canonical, unique, fun b ib => ?_⟩
    refine (stop.branch_iff_l Z space.1 hA answers iv ib).trans ⟨?_, ?_⟩
    · rintro (bad | ⟨_, hit⟩ | ⟨ready, _⟩)
      · exact (bad shape).elim
      · exact hit
      · exact (unreadable ready).elim
    · exact fun hit => Or.inr (Or.inl ⟨shape, hit⟩)

end YesMetaZFC.SetTheory.LargeCardinal
