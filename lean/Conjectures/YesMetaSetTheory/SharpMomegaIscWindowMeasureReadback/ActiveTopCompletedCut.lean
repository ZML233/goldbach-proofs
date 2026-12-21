import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback.ActiveSequence

/-! # Steel §3.2 从原完成行在 Jensen 层中生成规范顶截

在原完成行内按实际有限支撑分离短图。原完成行的测度成员属于 Jensen 层，
顶派生测度的成员也在原移位的定义域内，故窗内的查询比较给出整条测度行相等。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

variable (ext : Extensional M) in
private set_predicate Momega_row_box_d / momega_row_box_m (S B p) in M using ext :=
  ⟪∃ a ∈ S, ∃ U ∈ B, kpair0_sat_l(p, a, U)⟫

/-- 给定实际完成图，原层分离出它在原支撑上的规范限制。 -/
theoremₛ momega_completed_cut_in_jensen_l {E α X ω κ K R ξ H : M.Domain}
    (oa : M.IsOrdinal α) (lev : Ja_value_d E α X) (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (ξX : M.mem ξ X) (hX : M.mem H X) :
    ∃ G, M.mem G X ∧ M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) G ∧ Momega_support_cut_d ω ξ H G := by
  obtain_dep ⟨S, sX, space⟩ := (source.sequences_l (ZF.modelsKP Z)).1 ξ ξX
  obtain_dep ⟨B, bX, tb, hB⟩ := ja_transitive_enclosure_l Z lev hX
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ momega_row_box_m (.bound 1) (.bound 2) .newest
    delta0 := by
      rw [Definitional.ClosedFormula.erase_of_open]
      exact .existsMem _ (.existsMem _ (kpair0_delta_l ..)) }
  let ρ : Env M 2 := ⟨Fin.cases S (fun _ => B), fun _ => B⟩
  have sat p : φ.toUnarySchema.denote ρ p ↔ Momega_row_box_d S B p := by
    simp only [φ, schema_read, momega_row_box_sat_l Z.1] <;> rfl
  obtain_dep ⟨G, gX, read⟩ := ja_separation_l Z oa lev hX φ ρ (Fin.cases sX (fun _ => bX))
  have graph : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) G := by
    intro p pg
    obtain_dep ⟨a, _, U, _, tag⟩ := (sat p).mp ((read p).mp pg).2
    exact ⟨a, U, tag⟩
  have entries a U : Rd_entry_d a U G ↔ (∃ n, M.mem n ω ∧ Fn0_d n ξ a) ∧ Rd_entry_d a U H := by
    constructor
    · rintro ⟨p, tag, pg⟩
      obtain_dep ⟨a', ha', U', _, tag'⟩ := (sat p).mp ((read p).mp pg).2
      have same := (kpair_injective_l M tag tag').1
      obtain_dep ⟨n, hn, fn⟩ := (space a').mp ha'
      exact ⟨⟨n, hn, same.symm ▸ fn0_of_function_l (ZF.modelsKP Z) fn⟩, p, tag, ((read p).mp pg).1⟩
    · rintro ⟨⟨n, hn, fn⟩, p, tag, ph⟩
      have aS := (space a).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) fn⟩
      have uB := (rd_entry_transitive_l tb hB (show Rd_entry_d a U H from ⟨p, tag, ph⟩)).2
      exact ⟨p, tag, (read p).mpr ⟨ph, (sat p).mpr ⟨a, aS, U, uB, tag⟩⟩⟩
  exact ⟨G, gX, graph, Momega_support_cut_d.of_entries_l Z.1 graph entries⟩

/-- 若实际原完成行的因子在整个源层上比较种子，Jensen 层容纳该规范短图及原索引载荷。 -/
theoremₛ sharp4MOmega_active_completed_cut_l
    {E α X Y ω κ L K R S F j zero one A r l H ξ : M.Domain}
    (oa : M.IsOrdinal α) (lev : Ja_value_d E α X) (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (shift : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y) (top : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S F)
    (family : Em_source_d ω κ L X F) (active : Momega_active_predicate_d X E F zero one A)
    (ne : zero ≠ one) (zeroX : M.mem zero X) (oneX : M.mem one X)
    (oL : M.IsOrdinal L) (κξ : M.mem κ ξ) (ξL : M.mem ξ L) (ξX : M.mem ξ X)
    (rX : M.mem r X) (rE : M.mem r E) (row : Rd_triple_d r l κ H)
    (ol : M.IsOrdinal l) (ξl : M.mem ξ l) (seed : Momega_window_seed_d (kp_pair_l (ZF.modelsKP Z)) ω κ ξ X j H) :
    ∃ G v t, M.mem G X ∧ Momega_support_cut_d ω ξ F G ∧ Momega_support_cut_d ω ξ H G ∧
      (∀ G', Momega_support_cut_d ω ξ F G' → G = G') ∧ (∃ η, M.mem η ξ) ∧
      M.mem v X ∧ It_payload_d v κ ξ G ∧ KPair_d M t zero r ∧ M.mem t A ∧
      Momega_active_measure_d ω X A one ξ G ∧
      ∀ i b B Q P S₀ E₀, Rd_entry_d i b Q → Rd_entry_d i B S₀ → Rd_entry_d i r P →
        M.mem r B → Rd_entry_d i v E₀ → Steel_indexed_application_d ω Q E₀ S₀ P i l := by
  have tx := source.transitive
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa lev).1
  have hX : M.mem H X := by
    obtain_dep ⟨w, inner, outer⟩ := row
    exact (inner.mem_l M tx (outer.mem_l M tx rX).2).2
  obtain_dep ⟨G, gX, graph, cut⟩ := momega_completed_cut_in_jensen_l Z oa lev source ξX hX
  have ξsub := oL.transitive ξ ξL
  have agree := seed.agreement_l Z shift.1 top ξsub
  obtain_dep ⟨μ, S', f, _, space, rowFamily, _, ξμ, _, _, _⟩ := seed
  have value {n a U B} (hn : M.mem n ω) (ha : Fn0_d n ξ a)
      (aU : Rd_entry_d a U F) (aB : Rd_entry_d a B H) : U = B := by
    have bX := (rd_entry_transitive_l tx hX aB).2
    obtain_dep ⟨_, _, _, _, _, measure⟩ := (top.2.2 a U).mp aU
    have reads {T} (tX : M.mem T X) : M.mem T U ↔ M.mem T B :=
      (agree n a T U hn ha tX aU).trans ⟨fun ⟨V, av, hit⟩ => rowFamily.1.2 a V B av aB ▸ hit,
        fun hit => ⟨B, aB, hit⟩⟩
    apply Z.1.eq_of_same_members
    intro T
    constructor
    · intro hit
      obtain_dep ⟨_, T', edge, _⟩ := (measure T).mp hit
      exact (reads (shift.input_mem_of_pairMember edge)).mp hit
    · intro hit
      exact (reads (tx B bX T hit)).mpr hit
  have entries a U : Rd_entry_d a U G ↔ (∃ n, M.mem n ω ∧ Fn0_d n ξ a) ∧ Rd_entry_d a U F := by
    constructor
    · intro aU
      obtain_dep ⟨⟨n, hn, ha⟩, old⟩ := cut.entry_l.mp aU
      obtain_dep ⟨B, aB⟩ := family.total n a hn (ha.mono_target_l ξsub)
      exact ⟨⟨n, hn, ha⟩, value hn ha aB old ▸ aB⟩
    · rintro ⟨⟨n, hn, ha⟩, aU⟩
      have aS := (space a).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) (ha.mono_target_l ξμ)⟩
      obtain_dep ⟨B, aB⟩ := (rowFamily.2.1 a).mp aS
      exact cut.entry_l.mpr ⟨⟨n, hn, ha⟩, (value hn ha aU aB).symm ▸ aB⟩
  have topCut := Momega_support_cut_d.of_entries_l Z.1 graph entries
  obtain_dep ⟨w, wg⟩ := (kp_pair_l (ZF.modelsKP Z)).total ξ G
  have wX := cl .opair ξ G ξ ξX gX ξX w (rd_opair_value_l Z.1 wg)
  obtain_dep ⟨v, vw⟩ := (kp_pair_l (ZF.modelsKP Z)).total κ w
  have κX := tx ξ ξX κ κξ
  have vX := cl .opair κ w κ κX wX κX v (rd_opair_value_l Z.1 vw)
  have payload : It_payload_d v κ ξ G := ⟨w, vw, wg⟩
  obtain_dep ⟨t, tag⟩ := (kp_pair_l (ZF.modelsKP Z)).total zero r
  have tX := cl .opair zero r zero zeroX rX zeroX t (rd_opair_value_l Z.1 tag)
  have tA := (active.sequence_l ne tX rX tag).mpr rE
  refine ⟨G, v, t, gX, topCut, cut, fun _ next => topCut.unique_l Z.1 next, ⟨κ, κξ⟩,
    vX, payload, tag, tA, ?_, ?_⟩
  · intro n a T hn ha tX'
    obtain_dep ⟨U, aU⟩ := family.total n a hn (ha.mono_target_l ξsub)
    have aG := (entries a U).mpr ⟨⟨n, hn, ha⟩, aU⟩
    have aX := rd_finite_seq_mem_l Z source.omega cl oneX hn (fn0_function_l (ZF.modelsKP Z) (ha.mono_target_l (tx ξ ξX)))
    obtain_dep ⟨u, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total a T
    have uX := cl .opair a T a aX tX' aX u (rd_opair_value_l Z.1 pair)
    obtain_dep ⟨p, tag'⟩ := (kp_pair_l (ZF.modelsKP Z)).total one u
    have pX := cl .opair one u one oneX uX oneX p (rd_opair_value_l Z.1 tag')
    refine ⟨p, u, tag', pair, (active.measure_l ne family aU pX aX tX' tag' pair).trans ?_⟩
    exact ⟨fun hit => ⟨U, (rd_entry_transitive_l tx gX aG).2, aG, hit⟩,
      fun ⟨W, _, aW, hit⟩ => family.function a W U ((entries a W).mp aW).2 aU ▸ hit⟩
  · intro i b B Q P S₀ E₀ owner rows selected member move
    exact ⟨b, B, r, v, κ, ξ, G, H, owner, rows, selected, member, row, move, payload, ol,
      Or.inr ⟨ξl, fun _ _ => cut.entry_l⟩⟩

end YesMetaZFC.SetTheory.InnerModel
