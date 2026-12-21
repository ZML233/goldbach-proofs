import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredHistoryAndEmbeddings.FiniteRelativeMeasuredUniqueness

/-! # 同一正规测度的内部有限锐锋递归 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}}

variable (J : kpair_convention_l.Interpretation M) (ext : Extensional M) in
/-- 源层、真实齐性集及其码同时在原集合论语言中量化。 -/
set_predicate Sharp_measured_step_d / sharp_measured_step_m (ω κ U zero a D) in M using J, ext :=
  ⟪a ⊆ ω ∧ Formula.satisfies_isEmpty_iff(zero) ∧
    ∃ α X c R H, Formula.satisfies_isOrdinal_iff(α) ∧ Ja_value_d(a,α,X) ∧
      (∀ x, x ∈ κ ↔ x ∈ X ∧ Formula.satisfies_isOrdinal_iff(x)) ∧ a ∈ X ∧
      Smem_d(c,X,R) ∧ H ∈ U ∧ mc_indiscernible_sat_l(ω,c,X,zero,a,H) ∧
      (∀ v, v ∈ D ↔ v ∈ ω ∧ sharp_relative_bit_sat_l(ω,c,X,zero,a,H,zero,v))⟫

variable (J : kpair_convention_l.Interpretation M) in
private set_predicate Sharp_measured_previous_d / sharp_measured_previous_m (ω F a) in M using J :=
  ⟪∃ n s, Formula.satisfies_isDomain_iff(n,F) ∧ Formula.satisfies_isSuccessor_iff(n,s) ∧
    Formula.satisfies_isOrdinal_iff(s) ∧ Formula.satisfies_orderedPairMem_iff(s,a,F) ∧ a ⊆ ω⟫

variable (J : kpair_convention_l.Interpretation M) (ext : Extensional M) in
private set_predicate Sharp_measured_recur_d / sharp_measured_recur_m (ω κ U zero A₀ F D) in M using J, ext :=
  ⟪(∃ a, sharp_measured_previous_sat_l(ω,F,a) ∧ sharp_measured_step_sat_l(ω,κ,U,zero,a,D)) ∨
    (¬ (∃ a, sharp_measured_previous_sat_l(ω,F,a)) ∧ Formula.satisfies_extensionalEq_iff_eq(D,A₀))⟫

variable (Z : M.Models ZF)

theoremₛ Sharp_relative_measured_source_m.step_l {ω κ U zero a : M.Domain}
    (source : Sharp_relative_measured_source_m Z ω κ U a) (empty : ∀ x, ¬ M.mem x zero) :
    Sharp_measured_step_d (kp_pair_l (ZF.modelsKP Z)) ω κ U zero a source.D := by
  have same := Z.1.eq_of_empty_l source.empty empty
  have ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω source.c source.X zero a source.H := by
    simpa only [same] using source.indiscernible
  have code : Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω source.c source.X zero a source.H zero source.D := by
    simpa only [same] using source.code
  exact ⟨source.real, empty, source.α, source.X, source.c, source.R, source.H, source.index_ordinal,
    source.layer, source.height, source.name_mem, source.src, source.large, ind, code⟩

/-- 固定测度和输入实数后，后继是单值的原语言关系。 -/
theoremₛ Sharp_measured_step_d.unique_l {ω κ U zero a D E : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (above : M.mem ω κ) (measure : Nm_measure_d κ U)
    (left : Sharp_measured_step_d (kp_pair_l (ZF.modelsKP Z)) ω κ U zero a D) (right : Sharp_measured_step_d (kp_pair_l (ZF.modelsKP Z)) ω κ U zero a E) : D = E := by
  obtain ⟨_, empty, α, X, c, R, H, oα, levelX, heightX, _, srcX, largeH, indH, codeD⟩ := left
  obtain ⟨_, _, β, Y, d, S, L, oβ, levelY, heightY, _, srcY, largeL, indL, codeE⟩ := right
  obtain ⟨_, _, _, _, _, eq⟩ := sharp_relative_measured_code_eq_l Z hw ord above measure
    oα oβ levelX levelY heightX heightY srcX srcY empty empty largeH largeL indH indL codeD codeE
  exact eq

theoremₛ sharp_measured_step_exists_l {ω κ U zero a : M.Domain}
    (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) κ) (above : M.mem ω κ) (measure : Nm_measure_d κ U)
    (empty : ∀ x, ¬ M.mem x zero) (real : M.MemberSubset a ω) : ∃ D, Sharp_measured_step_d (kp_pair_l (ZF.modelsKP Z)) ω κ U zero a D := by
  obtain ⟨source⟩ := sharp_relative_measured_source_exists_l Z hw card above measure real
  exact ⟨source.D, source.step_l Z empty⟩

private theorem sharp_measured_previous_unique_l {ω F a b : M.Domain}
    (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F) (left : Sharp_measured_previous_d (kp_pair_l (ZF.modelsKP Z)) ω F a)
    (right : Sharp_measured_previous_d (kp_pair_l (ZF.modelsKP Z)) ω F b) : a = b := by
  obtain ⟨n, s, dom, next, ord, row, _⟩ := left
  obtain ⟨m, t, dom', next', _, row', _⟩ := right
  have lengthEq := dom.eq Z.1 dom'
  subst m
  have indexEq := next.predecessor_eq Z.1 ord next'
  subst t
  exact fn.2 s a b row row'

private theorem sharp_measured_recur_total_l {ω κ U zero A₀ : M.Domain}
    (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) κ) (above : M.mem ω κ) (measure : Nm_measure_d κ U)
    (empty : ∀ x, ¬ M.mem x zero) :
    M.IsClassFunctionOnTransfiniteSequences (kp_pair_l (ZF.modelsKP Z)) (Sharp_measured_recur_d (kp_pair_l (ZF.modelsKP Z)) ω κ U zero A₀) := by
  classical
  intro F seq
  obtain ⟨_, length⟩ := seq
  by_cases previous : ∃ a, Sharp_measured_previous_d (kp_pair_l (ZF.modelsKP Z)) ω F a
  · obtain ⟨a, ha⟩ := previous
    have real : M.MemberSubset a ω := by
      obtain ⟨_, _, _, _, _, _, real⟩ := ha
      exact real
    obtain ⟨D, code⟩ := sharp_measured_step_exists_l Z hw card above measure empty real
    refine ⟨D, Or.inl ⟨a, ha, code⟩, ?_⟩
    intro E step
    rcases step with ⟨b, hb, other⟩ | ⟨missing, _⟩
    · have eq := sharp_measured_previous_unique_l Z length.2.1 ha hb
      subst b
      exact Sharp_measured_step_d.unique_l Z hw card.1 above measure other code
    · exact (missing ⟨a, ha⟩).elim
  · refine ⟨A₀, Or.inr ⟨previous, rfl⟩, ?_⟩
    intro D step
    rcases step with ⟨a, ha, _⟩ | ⟨_, eq⟩
    · exact (previous ⟨a, ha⟩).elim
    · exact eq

/-- 一张实际图记录同一正规测度下的后继实数。后继资料由前一行读出。 -/
structure SharpMeasuredCodeHistory_d (J : kpair_convention_l.Interpretation M)
    (ω κ U zero A₀ length F : M.Domain) : Prop where
  sequence : M.IsSequenceOfLength J F length
  start : M.PairMember J zero A₀ F
  real_row : ∀ {n A}, M.PairMember J n A F → M.MemberSubset A ω
  step : ∀ {s t A D}, M.SuccessorOf t s → M.PairMember J s A F → M.PairMember J t D F →
    Sharp_measured_step_d J ω κ U zero A D

/-- 在任意实际自然数长度上从底行实数递归产生后继。 -/
theoremₛ sharp_measured_code_history_l {ω κ U zero A₀ length : M.Domain}
    (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) κ) (above : M.mem ω κ) (measure : Nm_measure_d κ U)
    (empty : ∀ x, ¬ M.mem x zero) (lengthω : M.mem length ω) (zeroIn : M.mem zero length)
    (real : M.MemberSubset A₀ ω) : ∃ F, SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP Z)) ω κ U zero A₀ length F := by
  let ρ : Env M 5 := ⟨fun i => [A₀,zero,U,κ,ω].get i, fun _ => A₀⟩
  let φ : BinarySchema 5 := {
    code := closedₛ sharp_measured_recur_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat G D : φ.denote ρ G D ↔ Sharp_measured_recur_d (kp_pair_l (ZF.modelsKP Z)) ω κ U zero A₀ G D :=
    readₛ sharp_measured_recur_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 ..
  have total : M.IsClassFunctionOnTransfiniteSequences (kp_pair_l (ZF.modelsKP Z)) (φ.denote ρ) := by
    intro G seq
    obtain ⟨D, step, unique⟩ := sharp_measured_recur_total_l Z (A₀ := A₀) hw card above measure empty G seq
    exact ⟨D, (sat G D).mpr step, fun E other => unique E ((sat G E).mp other)⟩
  obtain ⟨F, history⟩ := ZF.recursiveSequence_exists Z (kp_pair_l (ZF.modelsKP Z)) ρ φ total (hw.members_areOrdinals (ZF.modelsKP Z) length lengthω)
  have readRow {t D : M.Domain} (row : M.PairMember (kp_pair_l (ZF.modelsKP Z)) t D F) :
      ∃ G, M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) G F t ∧ Sharp_measured_recur_d (kp_pair_l (ZF.modelsKP Z)) ω κ U zero A₀ G D := by
    have tIn := (history.1.2.2 t).mpr ⟨D, row⟩
    obtain ⟨G, cut, step⟩ := history.2 t tIn D row
    exact ⟨G, cut, (sat G D).mp step⟩
  have root : M.PairMember (kp_pair_l (ZF.modelsKP Z)) zero A₀ F := by
    obtain ⟨D, row⟩ := (history.1.2.2 zero).mp zeroIn
    obtain ⟨_, cut, step⟩ := readRow row
    rcases step with ⟨a, previous, _⟩ | ⟨_, eq⟩
    · obtain ⟨_, s, _, _, _, sa, _⟩ := previous
      exact (empty s ((cut.2 s a).mp sa).1).elim
    · exact eq ▸ row
  have realRow {t D : M.Domain} (row : M.PairMember (kp_pair_l (ZF.modelsKP Z)) t D F) : M.MemberSubset D ω := by
    obtain ⟨_, _, step⟩ := readRow row
    rcases step with ⟨_, _, measured⟩ | ⟨_, eq⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, code⟩ := measured
      exact fun v hv => ((code v).mp hv).1
    · exact eq.symm ▸ real
  refine ⟨F, history.1, root, @realRow, ?_⟩
  intro s t a D next prior row
  have tIn := (history.1.2.2 t).mpr ⟨D, row⟩
  obtain ⟨G, cut, step⟩ := readRow row
  have seq := history.1.restriction tIn cut
  have last := (cut.2 s a).mpr ⟨next.predecessor_mem, prior⟩
  have previous : Sharp_measured_previous_d (kp_pair_l (ZF.modelsKP Z)) ω G a :=
    ⟨t, s, seq.2.2, next, seq.1.mem next.predecessor_mem, last, realRow prior⟩
  rcases step with ⟨b, prev, measured⟩ | ⟨missing, _⟩
  · have eq := sharp_measured_previous_unique_l Z seq.2.1 previous prev
    subst b
    exact measured
  · exact (missing ⟨a, previous⟩).elim

/-- 从历史的真实先后两行产生下一步的源层、实际枚举和同一实际实数。 -/
theoremₛ SharpMeasuredCodeHistory_d.measured_step_l {ω κ U zero A₀ length F s t a D : M.Domain}
    (history : SharpMeasuredCodeHistory_d (kp_pair_l (ZF.modelsKP Z)) ω κ U zero A₀ length F)
    (hw : M.IsOmega ω) (card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) κ) (above : M.mem ω κ) (measure : Nm_measure_d κ U)
    (empty : ∀ x, ¬ M.mem x zero) (next : M.SuccessorOf t s)
    (prior : M.PairMember (kp_pair_l (ZF.modelsKP Z)) s a F) (row : M.PairMember (kp_pair_l (ZF.modelsKP Z)) t D F) :
    ∃ source : Sharp_relative_measured_source_m Z ω κ U a, source.B = zero ∧ source.D = D := by
  obtain ⟨source⟩ := sharp_relative_measured_source_exists_l Z hw card above measure (history.real_row prior)
  have eq := Sharp_measured_step_d.unique_l Z hw card.1 above measure (source.step_l Z empty)
    (history.step next prior row)
  exact ⟨source, Z.1.eq_of_empty_l source.empty empty, eq⟩

end YesMetaZFC.SetTheory.InnerModel
