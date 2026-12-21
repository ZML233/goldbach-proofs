import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.RelativeSharpCode
import YesMetaZFC.SetTheory.Ord.Recursion

/-! # 有限后继锐锋实数的内部递归

四张函数图给出各步的局部源资料。后继算子从历史读出前一步实数，用它
命名本步的谓词，再分离实际码位。有限长度内的每个后继都有源资料。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Sharp_finite_source_d / sharp_finite_source_m (C Xs Bs Hs n c X B H) in M using J :=
  ⟪Formula.satisfies_orderedPairMem_iff(n,c,C) ∧ Formula.satisfies_orderedPairMem_iff(n,X,Xs) ∧
    Formula.satisfies_orderedPairMem_iff(n,B,Bs) ∧ Formula.satisfies_orderedPairMem_iff(n,H,Hs)⟫

variable (J : kpair_convention_l.Interpretation M) in
private set_predicate Sharp_finite_previous_d / sharp_finite_previous_m
    (C Xs Bs Hs F c X B H A) in M using J :=
  ⟪∃ n k, Formula.satisfies_isDomain_iff(n,F) ∧ Formula.satisfies_isSuccessor_iff(n,k) ∧
    Formula.satisfies_isOrdinal_iff(k) ∧ Formula.satisfies_orderedPairMem_iff(k,A,F) ∧
    sharp_finite_source_sat_l(C,Xs,Bs,Hs,k,c,X,B,H)⟫

variable (J : kpair_convention_l.Interpretation M) (ext : Extensional M) in
private set_predicate Sharp_finite_stage_d / sharp_finite_stage_m
    (ω zero A₀ C Xs Bs Hs F D) in M using J, ext :=
  ⟪(∃ c X B H A, sharp_finite_previous_sat_l(C,Xs,Bs,Hs,F,c,X,B,H,A) ∧
      (∀ v, v ∈ D ↔ v ∈ ω ∧ sharp_relative_bit_sat_l(ω,c,X,B,A,H,zero,v))) ∨
    (¬ (∃ c X B H A, sharp_finite_previous_sat_l(C,Xs,Bs,Hs,F,c,X,B,H,A)) ∧
      Formula.satisfies_extensionalEq_iff_eq(D,A₀))⟫

variable (Z : M.Models ZF)

/-- 固定源资料和前层实数时，整个输出实数由内部码位确定。 -/
theoremₛ Sharp_relative_real_d.unique_l {ω c X B A H zero D E : M.Domain}
    (left : Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω c X B A H zero D)
    (right : Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω c X B A H zero E) : D = E :=
  Z.1.eq_of_same_members D E (fun v => (left v).trans (right v).symm)

private theorem sharp_finite_previous_unique_l
    {C Xs Bs Hs F c X B H A c' X' B' H' A' : M.Domain}
    (funC : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) C) (funX : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Xs)
    (funB : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Bs) (funH : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Hs)
    (funF : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F)
    (left : Sharp_finite_previous_d (kp_pair_l (ZF.modelsKP Z)) C Xs Bs Hs F c X B H A)
    (right : Sharp_finite_previous_d (kp_pair_l (ZF.modelsKP Z)) C Xs Bs Hs F c' X' B' H' A') :
    c = c' ∧ X = X' ∧ B = B' ∧ H = H' ∧ A = A' := by
  obtain_dep ⟨n, k, dom, next, ord, ka, src⟩ := left
  obtain_dep ⟨n', k', dom', next', _, ka', src'⟩ := right
  have sameLength := dom.eq Z.1 dom'
  subst n'
  have sameIndex := next.predecessor_eq Z.1 ord next'
  subst k'
  exact ⟨funC.2 k c c' src.1 src'.1, funX.2 k X X' src.2.1 src'.2.1,
    funB.2 k B B' src.2.2.1 src'.2.2.1, funH.2 k H H' src.2.2.2 src'.2.2.2,
    funF.2 k A A' ka ka'⟩

private theorem sharp_finite_stage_total_l {ω zero A₀ C Xs Bs Hs : M.Domain}
    (funC : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) C) (funX : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Xs)
    (funB : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Bs) (funH : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Hs) :
    M.IsClassFunctionOnTransfiniteSequences (kp_pair_l (ZF.modelsKP Z)) (Sharp_finite_stage_d (kp_pair_l (ZF.modelsKP Z)) ω zero A₀ C Xs Bs Hs) := by
  classical
  intro F seq
  obtain ⟨_, length⟩ := seq
  have funF := length.2.1
  by_cases read : ∃ c X B H A, Sharp_finite_previous_d (kp_pair_l (ZF.modelsKP Z)) C Xs Bs Hs F c X B H A
  · obtain ⟨c, X, B, H, A, previous⟩ := read
    obtain ⟨D, code⟩ := sharp_relative_real_exists_l Z ω c X B A H zero
    refine ⟨D, Or.inl ⟨c, X, B, H, A, previous, code⟩, ?_⟩
    intro E stage
    rcases stage with ⟨c', X', B', H', A', previous', other⟩ | ⟨missing, _⟩
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
        sharp_finite_previous_unique_l Z funC funX funB funH funF previous previous'
      exact Sharp_relative_real_d.unique_l Z other code
    · exact (missing ⟨c, X, B, H, A, previous⟩).elim
  · refine ⟨A₀, Or.inr ⟨read, rfl⟩, ?_⟩
    intro D stage
    rcases stage with ⟨c, X, B, H, A, previous, _⟩ | fallback
    · exact (read ⟨c, X, B, H, A, previous⟩).elim
    · exact fallback.2

/-- 实际内部函数图的每一条相邻边使用前一行实数作为命名谓词。 -/
structure SharpFiniteCodeHistory_d (J : kpair_convention_l.Interpretation M)
    (ω zero A₀ length C Xs Bs Hs F : M.Domain) : Prop where
  sequence : M.IsSequenceOfLength J F length
  start : M.PairMember J zero A₀ F
  real_row : ∀ {n A}, M.PairMember J n A F → M.MemberSubset A ω
  step : ∀ {s t A D c X B H}, M.SuccessorOf t s →
    M.PairMember J s A F → M.PairMember J t D F →
    Sharp_finite_source_d J C Xs Bs Hs s c X B H →
    Sharp_relative_real_d J ω c X B A H zero D

/-- 用 ZF 的内部递归构造自然数长度的锐锋实数图。 -/
theoremₛ sharp_finite_code_history_l {ω zero A₀ length C Xs Bs Hs : M.Domain}
    (hw : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x zero) (lengthω : M.mem length ω)
    (zeroIn : M.mem zero length) (real : M.MemberSubset A₀ ω)
    (funC : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) C) (funX : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Xs)
    (funB : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Bs) (funH : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Hs)
    (sources : ∀ {s t}, M.mem t length → M.SuccessorOf t s →
      ∃ c X B H, Sharp_finite_source_d (kp_pair_l (ZF.modelsKP Z)) C Xs Bs Hs s c X B H) :
    ∃ F, SharpFiniteCodeHistory_d (kp_pair_l (ZF.modelsKP Z)) ω zero A₀ length C Xs Bs Hs F := by
  let ρ : Env M 7 := ⟨fun i => [Hs,Bs,Xs,C,A₀,zero,ω].get i, fun _ => A₀⟩
  let φ : BinarySchema 7 := {
    code := closedₛ sharp_finite_stage_m
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2)
      (.bound 1) .newest }
  have sat G D : φ.denote ρ G D ↔ Sharp_finite_stage_d (kp_pair_l (ZF.modelsKP Z)) ω zero A₀ C Xs Bs Hs G D :=
    readₛ sharp_finite_stage_sat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 ..
  have total : M.IsClassFunctionOnTransfiniteSequences (kp_pair_l (ZF.modelsKP Z)) (φ.denote ρ) := by
    intro G seq
    obtain ⟨D, stage, unique⟩ :=
      sharp_finite_stage_total_l Z (ω := ω) (zero := zero) (A₀ := A₀) funC funX funB funH G seq
    exact ⟨D, (sat G D).mpr stage, fun E other => unique E ((sat G E).mp other)⟩
  obtain ⟨F, history⟩ :=
    ZF.recursiveSequence_exists Z (kp_pair_l (ZF.modelsKP Z)) ρ φ total (hw.members_areOrdinals (ZF.modelsKP Z) length lengthω)
  have readRow {t D : M.Domain} (row : M.PairMember (kp_pair_l (ZF.modelsKP Z)) t D F) :
      ∃ G, M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) G F t ∧ Sharp_finite_stage_d (kp_pair_l (ZF.modelsKP Z)) ω zero A₀ C Xs Bs Hs G D := by
    obtain ⟨G, cut, stage⟩ := history.2 t ((history.1.2.2 t).mpr ⟨D, row⟩) D row
    exact ⟨G, cut, (sat G D).mp stage⟩
  have root : M.PairMember (kp_pair_l (ZF.modelsKP Z)) zero A₀ F := by
    obtain ⟨D, row⟩ := (history.1.2.2 zero).mp zeroIn
    obtain ⟨_, cut, stage⟩ := readRow row
    rcases stage with ⟨c, X, B, H, A, prev, _⟩ | ⟨_, eq⟩
    · obtain_dep ⟨_, k, _, _, _, ka, _⟩ := prev
      exact (empty k ((cut.2 k A).mp ka).1).elim
    · exact eq ▸ row
  have step {s t A D c X B H : M.Domain} (next : M.SuccessorOf t s)
      (prior : M.PairMember (kp_pair_l (ZF.modelsKP Z)) s A F) (row : M.PairMember (kp_pair_l (ZF.modelsKP Z)) t D F)
      (source : Sharp_finite_source_d (kp_pair_l (ZF.modelsKP Z)) C Xs Bs Hs s c X B H) :
      Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω c X B A H zero D := by
    have tIn := (history.1.2.2 t).mpr ⟨D, row⟩
    obtain ⟨G, cut, stage⟩ := readRow row
    have seq := history.1.restriction tIn cut
    have last := (cut.2 s A).mpr ⟨next.predecessor_mem, prior⟩
    have prev : Sharp_finite_previous_d (kp_pair_l (ZF.modelsKP Z)) C Xs Bs Hs G c X B H A :=
      ⟨t, s, seq.2.2, next, seq.1.mem next.predecessor_mem, last, source⟩
    rcases stage with ⟨c', X', B', H', A', prev', code⟩ | ⟨missing, _⟩
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
        sharp_finite_previous_unique_l Z funC funX funB funH seq.2.1 prev prev'
      exact code
    · exact (missing ⟨c, X, B, H, A, prev⟩).elim
  refine ⟨F, history.1, root, ?_, @step⟩
  intro t D row v hv
  classical
  by_cases nonemptyT : ∃ x, M.mem x t
  · have tIn := (history.1.2.2 t).mpr ⟨D, row⟩
    obtain ⟨s, _, next⟩ := hw.exists_predecessor_of_mem_of_nonempty Z
      (hw.transitive (ZF.modelsKP Z) length lengthω t tIn) nonemptyT
    obtain ⟨A, prior⟩ := (history.1.2.2 s).mp
      (history.1.1.transitive t tIn s next.predecessor_mem)
    obtain ⟨c, X, B, H, source⟩ := sources tIn next
    exact (((step next prior row source) v).mp hv).1
  · have eq : t = zero := Z.1.eq_of_empty_l (fun x hx => nonemptyT ⟨x, hx⟩) empty
    subst t
    have same := history.1.2.1.2 zero D A₀ row root
    exact real v (same ▸ hv)

end YesMetaZFC.SetTheory.InnerModel
