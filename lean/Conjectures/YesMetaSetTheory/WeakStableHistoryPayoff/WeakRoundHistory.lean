import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Projection
import YesMetaZFC.SetTheory.Ord.Natural
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Tuple

/-! # 从弱迭代局史提取稳定轮次

局史的第 i 行保存起点模型、应答模型及所用映射。稳定轮次的映射是全域关系嵌入，
且本轮应答就是下一轮的起点。以下构造对象模型中的两张实际表及其精确读回规则。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

set_predicate It_weak_round_entry_d / it_weak_round_entry_m (H i c d f) in M :=
  ⟪∃ s, Rd_entry_d(i, s, H) ∧ Rd_triple_d(s, c, d, f)⟫

/-- 一个实际局史从 n 起的行包含全域映射，且相邻轮次没有截取。
    n 以前的行仅作为局史的值保留。 -/
structure It_weak_stable_history_d (I : kpair_convention_l.Interpretation M) (ω n H : M.Domain) : Prop where
  function : M.IsSetFunction I H
  domain : M.IsDomainOf I ω H
  certifies : ∀ i s, M.mem i ω → (n = i ∨ M.mem n i) → Rd_entry_d i s H →
    ∃ c d f, Rd_triple_d s c d f ∧
      ∃ X R Y S, Smem_d I c X R ∧ Smem_d I d Y S ∧ M.CardinalLessOrEqual I X ω ∧
        M.IsSetInjectionFromTo I f X Y ∧
        ∀ x y a b, Rd_entry_d x a f → Rd_entry_d y b f → (M.mem x y ↔ M.mem a b)
  next : ∀ i j c d f a b g, M.mem i ω → (n = i ∨ M.mem n i) → M.SuccessorOf j i →
    It_weak_round_entry_d H i c d f → It_weak_round_entry_d H j a b g → d = a

variable (Z : M.Models ZF)

private theorem weak_round_entry_unique_l {H i c d f c' d' f' : M.Domain}
    (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) H) (a : It_weak_round_entry_d H i c d f)
    (b : It_weak_round_entry_d H i c' d' f') :
    c = c' ∧ d = d' ∧ f = f' := by
  obtain ⟨s, hs, pack⟩ := a
  obtain ⟨t, ht, pack'⟩ := b
  have eq := fn.2 i s t hs ht
  subst t
  exact Rd_triple_d.unique_l pack pack'

private theorem weak_stable_sources_l {H D : M.Domain}
    (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) H)
    (total : ∀ i, M.mem i D → ∃ c d f, It_weak_round_entry_d H i c d f) :
    ∃ Q, M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Q ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) D Q ∧
      ∀ i c, Rd_entry_d i c Q ↔ M.mem i D ∧ ∃ d f, It_weak_round_entry_d H i c d f := by
  obtainₛ V, _range, Q, q, read :=
    ⟪i ∈ D ↦ c | ∃ d f, It_weak_round_entry_d(H, i, c, d, f)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case unique =>
    rintro i _ c c' ⟨d, f, a⟩ ⟨d', f', b⟩
    exact (weak_round_entry_unique_l Z fn a b).1
  exact ⟨Q, q.1, q.2.1, read⟩

private theorem weak_stable_maps_l {H D : M.Domain}
    (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) H)
    (total : ∀ i, M.mem i D → ∃ c d f, It_weak_round_entry_d H i c d f) :
    ∃ G, M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G ∧
      ∀ i j f, It_map_d G i j f ↔ M.mem i D ∧ M.mem j D ∧ M.SuccessorOf j i ∧
        ∃ c d, It_weak_round_entry_d H i c d f := by
  obtainₛ U, product := ⟪D × D⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ E, selected := ⟪p ∈ U | ∃ i j, KPair_d(p, i, j) ∧ KP.succ0_sat_l(j, i)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have coordinates (p i j : M.Domain) (tag : KPair_d M p i j) :
      M.mem p E ↔ M.mem i D ∧ M.mem j D ∧ M.SuccessorOf j i := by
    constructor
    · intro hp
      obtain ⟨pU, a, b, tag', sb⟩ := (selected p).mp hp
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag' tag
      obtain ⟨a, ha, b, hb, tag'⟩ := (product p).mp pU
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag' tag
      exact ⟨ha, hb, sb⟩
    · rintro ⟨hi, hj, succ⟩
      exact (selected p).mpr ⟨(product p).mpr ⟨i, hi, j, hj, tag⟩, i, j, tag, succ⟩
  obtainₛ V, _range, G, gf, values := ⟪p ∈ E ↦ f |
    ∃ i j c d, KPair_d(p, i, j) ∧ It_weak_round_entry_d(H, i, c, d, f)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro p hp
    obtain ⟨_, i, j, tag, _⟩ := (selected p).mp hp
    obtain ⟨c, d, f, row⟩ := total i ((coordinates p i j tag).mp hp).1
    exact ⟨f, i, j, c, d, tag, row⟩
  case unique =>
    rintro p _ f g ⟨i, j, c, d, tag, row⟩ ⟨i', j', a, b, tag', row'⟩
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag' tag
    exact (weak_round_entry_unique_l Z fn row row').2.2
  refine ⟨G, gf.1, fun i j f => ⟨?_, ?_⟩⟩
  · rintro ⟨p, tag, pf⟩
    obtain ⟨hp, i', j', c, d, tag', row⟩ := (values p f).mp pf
    obtain ⟨ei, ej⟩ := kpair_injective_l M tag' tag
    subst i' j'
    obtain ⟨hi, hj, succ⟩ := (coordinates p i j tag).mp hp
    exact ⟨hi, hj, succ, c, d, row⟩
  · rintro ⟨hi, hj, succ, c, d, row⟩
    obtain ⟨p, tag⟩ := ((kp_pair_l (ZF.modelsKP Z))).total i j
    have hp := (coordinates p i j tag).mpr ⟨hi, hj, succ⟩
    exact ⟨p, tag, (values p f).mpr ⟨hp, i, j, c, d, tag, row⟩⟩

/-- 从同一局史取稳定轮次的模型表和相邻映射表。
    相邻目标的模型码来自下一轮的起点，因此每条映射有正确的论域和陪域。 -/
theorem it_weak_stable_history_tables_l {ω n H : M.Domain}
    (play : It_weak_stable_history_d (kp_pair_l (ZF.modelsKP Z)) ω n H) :
    ∃ D Q G, (∀ i, M.mem i D ↔ M.mem i ω ∧ (n = i ∨ M.mem n i)) ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Q ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) D Q ∧
      (∀ i c, Rd_entry_d i c Q ↔ M.mem i D ∧ ∃ d f, It_weak_round_entry_d H i c d f) ∧
      (∀ i c, Rd_entry_d i c Q → ∃ X S, Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X S ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) X ω) ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G ∧
      (∀ i j f, It_map_d G i j f ↔ M.mem i D ∧ M.mem j D ∧ M.SuccessorOf j i ∧
        ∃ c d, It_weak_round_entry_d H i c d f) ∧
      (∀ i j, M.mem i D → M.mem j D → M.SuccessorOf j i → ∃ f, It_map_d G i j f) ∧
      ∀ i j f c X S d Y V, M.SuccessorOf j i → It_map_d G i j f → Rd_entry_d i c Q →
        Rd_entry_d j d Q → Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X S → Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y V →
        M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Y ∧
        ∀ x y a b, Rd_entry_d x a f → Rd_entry_d y b f → (Rd_entry_d x y S ↔ Rd_entry_d a b V) := by
  obtainₛ D, indices := ⟪i ∈ ω | n = i ∨ n ∈ i⟫ using (kp_pair_l (ZF.modelsKP Z))
  have rounds (i : M.Domain) : M.mem i D ↔ M.mem i ω ∧ (n = i ∨ M.mem n i) := indices i
  have certificate (i : M.Domain) (hi : M.mem i D) :
      ∃ c d f, It_weak_round_entry_d H i c d f ∧
        ∃ X R Y S, Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) X ω ∧
          M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Y ∧
          ∀ x y a b, Rd_entry_d x a f → Rd_entry_d y b f → (M.mem x y ↔ M.mem a b) := by
    obtain ⟨iω, later⟩ := (rounds i).mp hi
    obtain ⟨s, row⟩ := (play.domain i).mp iω
    obtain ⟨c, d, f, fields, data⟩ := play.certifies i s iω later row
    exact ⟨c, d, f, ⟨s, row, fields⟩, data⟩
  have total (i : M.Domain) (hi : M.mem i D) : ∃ c d f, It_weak_round_entry_d H i c d f := by
    obtain ⟨c, d, f, row, _⟩ := certificate i hi
    exact ⟨c, d, f, row⟩
  have data {i c d f : M.Domain} (hi : M.mem i D) (row : It_weak_round_entry_d H i c d f) :
      ∃ X R Y S, Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) X ω ∧
        M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Y ∧
        ∀ x y a b, Rd_entry_d x a f → Rd_entry_d y b f → (M.mem x y ↔ M.mem a b) := by
    obtain ⟨c', d', f', row', actual⟩ := certificate i hi
    obtain ⟨rfl, rfl, rfl⟩ := weak_round_entry_unique_l Z play.function row' row
    exact actual
  obtain ⟨Q, q, dom, read⟩ := weak_stable_sources_l Z play.function total
  obtain ⟨G, g, maps⟩ := weak_stable_maps_l Z play.function total
  refine ⟨D, Q, G, rounds, q, dom, read, ?_, g, maps, ?_, ?_⟩
  · intro i c ic
    obtain ⟨hi, d, f, row⟩ := (read i c).mp ic
    obtain ⟨X, R, _, _, source, _, count, _, _⟩ := data hi row
    exact ⟨X, R, source.1, count⟩
  · intro i j hi hj succ
    obtain ⟨c, d, f, row⟩ := total i hi
    exact ⟨f, (maps i j f).mpr ⟨hi, hj, succ, c, d, row⟩⟩
  · intro i j f c X S d Y V succ step ic jd source target
    obtain ⟨hi, _, _, a, b, row⟩ := (maps i j f).mp step
    obtain ⟨_, b', f', row'⟩ := (read i c).mp ic
    obtain ⟨_, e, g', following⟩ := (read j d).mp jd
    have ac := (weak_round_entry_unique_l Z play.function row row').1
    subst a
    obtain ⟨iω, later⟩ := (rounds i).mp hi
    have bd := play.next i j c b f d e g' iω later succ row following
    subst b
    obtain ⟨X', S', Y', V', realSource, realTarget, _, inj, atom⟩ := data hi row
    obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) realSource.1 source
    obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) realTarget.1 target
    refine ⟨inj, fun x y a b xa yb => ?_⟩
    have inSource := (realSource.2 x y).trans
      ((and_iff_right (inj.1.input_mem_of_pairMember xa)).trans
        (and_iff_right (inj.1.input_mem_of_pairMember yb)))
    have inTarget := (realTarget.2 a b).trans
      ((and_iff_right (inj.1.output_mem_of_pairMember xa)).trans
        (and_iff_right (inj.1.output_mem_of_pairMember yb)))
    exact inSource.trans ((atom x y a b xa yb).trans inTarget.symm)

end YesMetaZFC.SetTheory.LargeCardinal
