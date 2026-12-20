import Conjectures.YesMetaSetTheory.SteelRawHistoryNumbering
import Conjectures.YesMetaSetTheory.SteelTaggedStablePayoff.WeakRawTaggedAnswer
import Conjectures.YesMetaSetTheory.SteelTaggedStablePayoff.WeakRawFirstStop
import Conjectures.YesMetaSetTheory.SteelTaggedStablePayoff.WeakRawTaggedStrategy
import Conjectures.YesMetaSetTheory.SteelTaggedStablePayoff.WeakRawTaggedStablePayoff

theorem Conjectures.YesMetaSetTheory.SteelTaggedStablePayoff :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {ω B J z o κ A W U V n k : M.Domain},
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let entry := @YesMetaZFC.SetTheory.InnerModel.Rd_entry_d M
  let request := YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_request_d I ω J z
  let readMove := YesMetaZFC.SetTheory.LargeCardinal.It_weak_pred_read_move_d K z o
  let step := @YesMetaZFC.SetTheory.LargeCardinal.It_weak_round_entry_d M
  let tag := fun a e c f : M.Domain =>
    M.mem e ω ∧ M.mem c ω ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d ω ω f ∧
    ∃ h m, YesMetaZFC.SetTheory.Descriptive.Np_d I J e c m ∧
      YesMetaZFC.SetTheory.InnerModel.Fn0_d ω ω h ∧
      (∀ i, M.mem i ω → entry i m h) ∧ YesMetaZFC.SetTheory.Descriptive.Rp_d I J h f a
  let maximal := fun α T b : M.Domain =>
    M.MemberSubset b α ∧ (∃ i, M.mem i b) ∧
    (∀ i, M.mem i b → ∀ j, M.mem j b → entry i j T ∨ entry j i T) ∧
    (∀ i j, entry i j T → M.mem j b → M.mem i b) ∧
    ∀ j, M.mem j α → (∀ i, M.mem i b → entry i j T ∨ entry j i T) → M.mem j b
  let plain := fun v b : M.Domain =>
    ∃ r w l t q g c d f e s α T Q G,
      YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_round_rows_d I J v w l t q g b ∧
      request v r ∧ readMove r w c d f ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_weak_pred_round_input_d r w c e s α T Q G ∧
      (e = z ∨ (e = o ∧ maximal α T s))
  let continues := fun i : M.Domain =>
    ∃ v a b, entry i v A ∧ entry i a U ∧ tag a z z b ∧ plain v b
  let challenge := fun i : M.Domain =>
    ∃ w a, entry i w W ∧ entry i a U ∧
      ∃ c f, tag a κ c f ∧ YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_challenge_d I ω J z w c f
  let wins := fun infinite : Prop =>
    (∃ i, (M.mem i ω ∧ ¬ continues i ∧ (∀ j, M.mem j i → continues j)) ∧ challenge i) ∨
    ((∀ i, M.mem i ω → continues i) ∧ infinite)
  ∀ (space : YesMetaZFC.SetTheory.Descriptive.Baire_d I ω B)
    (pairing : YesMetaZFC.SetTheory.Descriptive.Npair_d I ω J)
    (hz : M.mem z ω) (ho : M.mem o ω) (different : o ≠ z)
    (hk : M.mem k ω) (later : n = k ∨ M.mem n k)
    (requests : YesMetaZFC.SetTheory.InnerModel.Fn0_d ω B A)
    (go : ∀ i, M.mem i ω → continues i)
    (stableMove : ∀ i v b, M.mem i ω → (n = i ∨ M.mem n i) → entry i v A → plain v b →
      ∃ r w c d f X P R Y Q S, request v r ∧ readMove r w c d f ∧
        YesMetaZFC.SetTheory.Internal.Spred_d I c X P R ∧
        YesMetaZFC.SetTheory.Internal.Spred_d I d Y Q S ∧
        YesMetaZFC.SetTheory.Descriptive.Rc_read_d I ω w X ∧ M.IsSetInjectionFromTo I f X Y ∧
        ∀ x y a b, entry x a f → entry y b f → (M.mem x y ↔ M.mem a b))
    (uncut : ∀ i j v v' r s w w' c d f a b g, M.mem i ω → (n = i ∨ M.mem n i) →
      M.SuccessorOf j i → entry i v A → entry j v' A →
      request v r → request v' s → readMove r w c d f → readMove s w' a b g → d = a)
    (payoff : ∀ w, M.mem w V ↔ M.mem w B ∧
      YesMetaZFC.SetTheory.LargeCardinal.Wlp_wins_d I ω B J z o w),
    ∃ H D Q G F L C S A₀ p T R q w, YesMetaZFC.SetTheory.LargeCardinal.It_weak_stable_history_d I ω n H ∧
      M.IsSetFunction I F ∧
      (∀ i, M.mem i D ↔ M.mem i ω ∧ (n = i ∨ M.mem n i)) ∧
      (∀ i t x, YesMetaZFC.SetTheory.LargeCardinal.It_round_decoded_d F i t x ↔
        M.mem i D ∧ YesMetaZFC.SetTheory.LargeCardinal.It_weak_raw_history_value_d K ω J z o A i t x) ∧
      (∀ i c, entry i c Q ↔ M.mem i D ∧ ∃ d f, step H i c d f) ∧
      (∀ i j f, YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i j f ↔
        M.mem i D ∧ M.mem j D ∧ M.SuccessorOf j i ∧ ∃ c d, step H i c d f) ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_tag_d D Q A₀ p R ∧
      YesMetaZFC.SetTheory.Internal.Di_system_d D L A₀ p T R ∧
      YesMetaZFC.SetTheory.Internal.Di_limit_d A₀ p T R q C S ∧
      M.mem w B ∧ (wins (YesMetaZFC.SetTheory.Wf_rel_d C S) ↔ M.mem w V) := by
  intro M Z ω B J z o κ A W U V n k K I entry request readMove step tag maximal plain continues challenge wins
  intro space pairing hz ho different hk later requests go stableMove uncut payoff
  have plain_iff (v b : M.Domain) :
      YesMetaZFC.SetTheory.LargeCardinal.It_weak_plain_answer_d K ω J z o v b ↔ plain v b := by
    constructor
    · rintro ⟨r, w, l, t, q, g, c, d, f, e, s, α, T, Q, G, rows, req, read, input, branch⟩
      refine ⟨r, w, l, t, q, g, c, d, f, e, s, α, T, Q, G, rows, req, read, input, ?_⟩
      rcases branch with eq | ⟨eq, maximalBranch⟩
      · exact Or.inl (Z.1.eq_of_same_members e z eq)
      · exact Or.inr ⟨Z.1.eq_of_same_members e o eq, maximalBranch⟩
    · rintro ⟨r, w, l, t, q, g, c, d, f, e, s, α, T, Q, G, rows, req, read, input, branch⟩
      refine ⟨r, w, l, t, q, g, c, d, f, e, s, α, T, Q, G, rows, req, read, input, ?_⟩
      rcases branch with eq | ⟨eq, maximalBranch⟩
      · subst e
        exact Or.inl (fun _ => Iff.rfl)
      · subst e
        exact Or.inr ⟨fun _ => Iff.rfl, maximalBranch⟩
  have nativeContinue (i : M.Domain) (hi : M.mem i ω) :
      YesMetaZFC.SetTheory.LargeCardinal.It_weak_continue_at_d K ω J z o A U i := by
    obtain ⟨v, a, b, iv, ia, tagged, answer⟩ := go i hi
    exact ⟨v, a, b, iv, ia, tagged, (plain_iff v b).mpr answer⟩
  have infinite_iff (infinite : Prop) : wins infinite ↔ infinite := by
    constructor
    · rintro (⟨i, ⟨hi, stop, _⟩, _⟩ | ⟨_, won⟩)
      · exact (stop (go i hi)).elim
      · exact won
    · exact fun won => Or.inr ⟨go, won⟩
  obtain ⟨H, D, Q, G, F, L, C, S, A₀, p, T, R, q, w, history, fn, members, coordinates,
    carriers, maps, tags, system, limit, hw, win⟩ :=
    YesMetaZFC.SetTheory.LargeCardinal.it_weak_tagged_stable_payoff_l Z (κ := κ) (W := W)
      space pairing hz ho different hk later requests nativeContinue
      (fun i v b hi tail iv answer => stableMove i v b hi tail iv ((plain_iff v b).mp answer))
      uncut payoff
  refine ⟨H, D, Q, G, F, L, C, S, A₀, p, T, R, q, w, history, fn, members, coordinates,
    carriers, maps, tags, system, limit, hw, ?_⟩
  exact (infinite_iff (YesMetaZFC.SetTheory.Wf_rel_d C S)).trans
    ((YesMetaZFC.SetTheory.LargeCardinal.it_weak_tagged_wins_infinite_iff_l Z
      (κ := κ) (W := W) nativeContinue).symm.trans win)
