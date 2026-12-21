import YesMetaZFC.SetTheory.Descriptive.Demand.InputIteration
import YesMetaZFC.SetTheory.Descriptive.Tree.TreeTail

/-! # 图 17 的有限局史与原茎

从初始茎出发，逐次读局史的奇数位置。偶数轮的测度一集合与分支的
实际坐标分开处理。任意有限局史都有确定的读回，故合法性可以在
同一个内部历史空间中定义并分离。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate PrikryGameTailStep_d / prikry_game_tail_step_m (ω X s x t) in M using (kp_pair_l (ZF.modelsKP Z)), Z.1 :=
  ⟪(x ∈ X ∧ fseq_end_sat_l(ω, t, s, x)) ∨
    (x ∉ X ∧ Formula.satisfies_extensionalEq_iff_eq(t, s))⟫

set_predicate PrikryGameTailRow_d / prikry_game_tail_row_m (ω X p t) in M using Z, (kp_pair_l (ZF.modelsKP Z)), Z.1 :=
  ⟪∃ s x, kpair0_sat_l(p, s, x) ∧ prikry_game_tail_step_sat_l(ω, X, s, x, t)⟫

set_predicate PrikryGameStem_d / prikry_game_stem_m (ω S K c d h s) in M using Z, (kp_pair_l (ZF.modelsKP Z)), Z.1 :=
  ⟪∃ n H, Formula.satisfies_isDomain_iff(n, h) ∧ Gi_d[false] (ω, S, K, c, d, h, H) ∧
    rd_entry0_sat_l(n, s, H)⟫

private theorem prikry_game_tail_table_l {ω X S A : M.Domain}
    (hw : M.IsOmega ω) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X S) :
    ∃ D K, M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D S A ∧ Fn0_d D S K ∧
      ∀ s x p t, ((kp_pair_l (ZF.modelsKP Z))).Codes p s x → Rd_entry_d p t K → PrikryGameTailStep_d Z ω X s x t := by
  classical
  obtainₛ D, product := ⟪S × A⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ K, fn, rows := ⟪p ∈ D ↦ t ∈ S | PrikryGameTailRow_d(ω, X, p, t)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro p hp
    obtain ⟨s, hs, x, _, pair⟩ := (product p).mp hp
    by_cases hx : M.mem x X
    · obtain ⟨n, hn, hfn⟩ := (space s).mp hs
      obtain ⟨_, t, _, _, endt⟩ := ZF.fseq_end_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw hn hfn hx
      exact ⟨t, s, x, pair, Or.inl ⟨hx, endt⟩⟩
    · exact ⟨s, s, x, pair, Or.inr ⟨hx, rfl⟩⟩
  case unique =>
    intro p _ t u ht hu
    obtain ⟨s, x, code, left⟩ := ht
    obtain ⟨s', x', code', right⟩ := hu
    obtain ⟨rfl, rfl⟩ := ((kp_pair_l (ZF.modelsKP Z))).injective code code'
    rcases left with ⟨hx, ht⟩ | ⟨hx, rfl⟩
    · rcases right with ⟨_, hu⟩ | ⟨hn, _⟩
      · exact fseq_end_rebuild_l (kp_pair_l (ZF.modelsKP Z)) Z.1 ht hu
      · exact (hn hx).elim
    · rcases right with ⟨hx', _⟩ | ⟨_, rfl⟩
      · exact (hx hx').elim
      · rfl
  case bound =>
    intro p t hp ht
    obtain ⟨s, hs, x, _, pair⟩ := (product p).mp hp
    obtain ⟨s', x', code, step⟩ := ht
    obtain ⟨rfl, rfl⟩ := ((kp_pair_l (ZF.modelsKP Z))).injective pair code
    rcases step with ⟨hx, endt⟩ | ⟨_, rfl⟩
    · obtain ⟨n, hn, hfn⟩ := (space s).mp hs
      obtain ⟨m, u, hm, fu, endu⟩ := ZF.fseq_end_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw hn hfn hx
      exact (fseq_end_rebuild_l (kp_pair_l (ZF.modelsKP Z)) Z.1 endu endt) ▸ (space u).mpr ⟨m, hm, fu⟩
    · exact hs
  refine ⟨D, K, product, fn0_of_function_l (ZF.modelsKP Z) fn, fun s x p t code row => ?_⟩
  obtain ⟨s', x', other, step⟩ := ((rows p t).mp row).2
  obtain ⟨rfl, rfl⟩ := ((kp_pair_l (ZF.modelsKP Z))).injective code other
  exact step

private theorem prikry_game_stem_unique_l {ω S A K c d h n s t : M.Domain}
    (hw : M.IsOmega ω) (hn : M.mem n ω) (hf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) h n A)
    (table : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) K)
    (left : PrikryGameStem_d Z ω S K c d h s)
    (right : PrikryGameStem_d Z ω S K c d h t) : s = t := by
  obtain ⟨i, P, dom, run, row⟩ := left
  obtain ⟨j, Q, dom', run', row'⟩ := right
  have ei := dom.eq Z.1 hf.2.1
  have ej := dom'.eq Z.1 hf.2.1
  subst i j
  exact run.agree_l Z hw table hf.1 run' hn (fun _ _ _ => Iff.rfl) s t row row'

private theorem prikry_game_stem_zero_l {ω S K c d e s : M.Domain}
    (he : ∀ x, ¬ M.mem x e) (read : PrikryGameStem_d Z ω S K c d e s) : s = c := by
  obtain ⟨i, P, dom, run, row⟩ := read
  have eq := dom.eq Z.1 (ds_empty_fun_l (kp_pair_l (ZF.modelsKP Z)) (X := S) he).2.1
  subst i
  exact (fn0_function_l (ZF.modelsKP Z) run.1).1.2 e s c row (run.2.1 e he)

private theorem prikry_game_stem_append_l {ω X S K c d A n h x t s u : M.Domain}
    (hw : M.IsOmega ω) (hd : ¬ M.mem d X) (table : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) K)
    (steps : ∀ s x p u, ((kp_pair_l (ZF.modelsKP Z))).Codes p s x → Rd_entry_d p u K → PrikryGameTailStep_d Z ω X s x u)
    (hf : Fn0_d n A h) (appended : Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) ω t h x)
    (hs : PrikryGameStem_d Z ω S K c d h s) (hu : PrikryGameStem_d Z ω S K c d t u) :
    (Gm_even_d (kp_pair_l (ZF.modelsKP Z)) ω n → u = s) ∧
      (¬ Gm_even_d (kp_pair_l (ZF.modelsKP Z)) ω n → M.mem x X → Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) ω u s x) := by
  obtain ⟨m, i, endt⟩ := appended
  have ei := endt.prefix_sequence.2.2.2.eq Z.1 (fn0_function_l (ZF.modelsKP Z) hf).2.1
  subst i
  obtain ⟨j, P, hp, runP, js⟩ := hs
  obtain ⟨k, Q, hq, runQ, ku⟩ := hu
  have ej := hp.eq Z.1 endt.prefix_sequence.2.2.2
  have ek := hq.eq Z.1 endt.source.2.2.2
  subst j k
  obtain ⟨s', _, ns'⟩ := runQ.1.2.1 n endt.predecessor_mem_omega
  have same := runQ.prefix_l Z hw table endt.source.2.2.1 runP endt.predecessor_mem_omega
    endt.prefix_restriction s' s ns' js
  subst s'
  obtain ⟨y, p, input, code, row⟩ := runQ.2.2 n m s u endt.length_successor ns' ku
  have step := steps s y p u code row
  refine ⟨fun even => ?_, fun odd hx => ?_⟩
  · have dummy : Gi_input_d Z false ω d t n d :=
      Or.inr ⟨fun inputs => (show ¬ Gm_even_d (kp_pair_l (ZF.modelsKP Z)) ω n from inputs.1) even, rfl⟩
    have eq := input.unique_l Z endt.source.2.2.1 dummy
    subst y
    exact step.elim (fun h => (hd h.1).elim) And.right
  · have actual : Gi_input_d Z false ω d t n x := Or.inl ⟨odd, endt.last_value⟩
    have eq := input.unique_l Z endt.source.2.2.1 actual
    subst y
    exact step.elim And.right (fun h => (h.1 hx).elim)

/-- 图 17 的实际局史读回图。第一手前读为初始茎。追加集合手保留当前茎，
    追加合法应答的下一茎由原树字母表上的有限列追加给出。 -/
theoremₛ prikry_game_stem_map_l {ω X S A F c d : M.Domain}
    (hw : M.IsOmega ω) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X S) (histories : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω A F)
    (hc : M.mem c S) (dummy : M.mem d A) (hd : ¬ M.mem d X) :
    ∃ K H, Fn0_d F S H ∧
      (∀ h s, Rd_entry_d h s H ↔ M.mem h F ∧ PrikryGameStem_d Z ω S K c d h s) ∧
      (∀ e s, (∀ x, ¬ M.mem x e) → Rd_entry_d e s H → s = c) ∧
      ∀ n h x t s u, Fn0_d n A h → Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) ω t h x →
        Rd_entry_d h s H → Rd_entry_d t u H →
        (Gm_even_d (kp_pair_l (ZF.modelsKP Z)) ω n → u = s) ∧
          (¬ Gm_even_d (kp_pair_l (ZF.modelsKP Z)) ω n → M.mem x X → Fseq_end_d (kp_pair_l (ZF.modelsKP Z)) ω u s x) := by
  obtain ⟨D, K, prod, table, step⟩ := prikry_game_tail_table_l Z (A := A) hw space
  have tableFn := (fn0_function_l (ZF.modelsKP Z) table).1
  obtainₛ H, graph, rows := ⟪h ∈ F ↦ s ∈ S | PrikryGameStem_d(ω, S, K, c, d, h, s)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro h hF
    obtain ⟨n, hn, hf⟩ := (histories h).mp hF
    obtain ⟨Q, run⟩ := gi_exists_l Z (b := false) hw prod table hc dummy hf.1
      (fun _ _ entry => hf.output_mem_of_pairMember entry)
    obtain ⟨s, _, row⟩ := run.1.2.1 n hn
    exact ⟨s, n, Q, hf.2.1, run, row⟩
  case unique =>
    intro h hF s t hs ht
    obtain ⟨n, hn, hf⟩ := (histories h).mp hF
    exact prikry_game_stem_unique_l Z hw hn hf tableFn hs ht
  case bound =>
    intro h s _ read
    obtain ⟨n, Q, _, run, row⟩ := read
    exact (run.1.bound_l row).2
  refine ⟨K, H, fn0_of_function_l (ZF.modelsKP Z) graph, rows, ?_, ?_⟩
  · intro e s he es
    exact prikry_game_stem_zero_l Z he ((rows e s).mp es).2
  · intro n h x t s u hf app hs hu
    exact prikry_game_stem_append_l Z hw hd tableFn step hf app ((rows h s).mp hs).2 ((rows t u).mp hu).2

end YesMetaZFC.SetTheory.LargeCardinal
