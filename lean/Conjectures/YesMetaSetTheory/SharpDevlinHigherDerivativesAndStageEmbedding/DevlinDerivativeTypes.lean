import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.DevlinDerivativeIteration
import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.DevlinDerivativeCapacity

/-! # Devlin 的一般 γ 型与原导集历史
类型由同时包含该指标和该点的内部历史读取。以下证明读法与所用截界无关。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Sharp_derivative_history_d / sharp_derivative_history_m (τ U F) in M using I :=
  ⟪Formula.satisfies_isSequenceOfLength_iff(F, τ) ∧
    (∀ i V, Formula.satisfies_orderedPairMem_iff(i, V, F) → ∀ x,
      x ∈ V ↔ x ∈ U ∧
        (∀ j W, j ∈ i → Formula.satisfies_orderedPairMem_iff(j, W, F) →
          Sharp_tail_successor_d(W, x)))⟫

/-- 序数指标 `i` 的 γ 型由长度 `i+1`、点界 `x+1` 的内部历史确定。 -/
set_predicate Sharp_gamma_type_d / sharp_gamma_type_m (γ i x) in M using I :=
  ⟪∃ τ χ U F V,
    (∀ j, j ∈ τ ↔ j ∈ i ∨ j = i) ∧
    (∀ y, y ∈ χ ↔ y ∈ x ∨ y = x) ∧
    (∀ y, y ∈ U ↔ y ∈ χ ∧ γ ∈ y ∧ Sharp_gamma_zero_d(γ, y)) ∧
    Sharp_derivative_history_d(τ, U, F) ∧ Formula.satisfies_orderedPairMem_iff(i, V, F) ∧ x ∈ V⟫

private set_predicate Sharp_derivative_disagree_d / sharp_derivative_disagree_m (F G j) in M using I :=
  ⟪∃ V W, Formula.satisfies_orderedPairMem_iff(j, V, F) ∧
    Formula.satisfies_orderedPairMem_iff(j, W, G) ∧ ¬ (V = W)⟫

private theoremₛ derivative_same_row_l (Z : M.Models ZF) {τ U F G i V W : M.Domain}
    (first : SharpTailHistory_d I τ U F) (second : SharpTailHistory_d I τ U G)
    (iV : M.PairMember I i V F) (iW : M.PairMember I i W G) : V = W := by
  let k := ZF.modelsKP Z
  obtainₛ D, diff := ⟪j ∈ τ | Sharp_derivative_disagree_d(F, G, j)⟫ using I
  apply Classical.byContradiction
  intro notEqual
  have iτ := (first.sequence.2.2 i).mpr ⟨V, iV⟩
  have iD := (diff i).mpr ⟨iτ, V, W, iV, iW, fun eq => notEqual (Z.1.eq_of_same_members V W eq)⟩
  obtain ⟨j, jD, least⟩ := first.sequence.1.least_eq_l Z.1
    (fun l hl => ((diff l).mp hl).1) ⟨i, iD⟩
  obtain ⟨jτ, A, B, jA, jB, ne⟩ := (diff j).mp jD
  have prior {l P Q : M.Domain} (lj : M.mem l j)
      (lP : M.PairMember I l P F) (lQ : M.PairMember I l Q G) : P = Q := by
    apply Classical.byContradiction
    intro different
    have lτ := first.sequence.1.transitive j jτ l lj
    have disagree := (diff l).mpr
      ⟨lτ, P, Q, lP, lQ, fun eq => different (Z.1.eq_of_same_members P Q eq)⟩
    rcases least l disagree with same | jl
    · subst l
      exact KP.mem_irrefl_d k j lj
    · exact KP.mem_irrefl_d k j ((first.sequence.1.mem jτ).transitive l lj j jl)
  apply ne
  intro x
  refine (first.read j A jA x).trans ((and_congr Iff.rfl ?_).trans (second.read j B jB x).symm)
  constructor
  · intro all l Q lj lQ
    have lτ := first.sequence.1.transitive j jτ l lj
    obtain ⟨P, lP⟩ := (first.sequence.2.2 l).mp lτ
    exact (prior lj lP lQ) ▸ all l P lj lP
  · intro all l P lj lP
    have lτ := first.sequence.1.transitive j jτ l lj
    obtain ⟨Q, lQ⟩ := (second.sequence.2.2 l).mp lτ
    exact (prior lj lP lQ).symm ▸ all l Q lj lQ

private theoremₛ derivative_successor_members_l (Z : M.Models ZF) {r a : M.Domain}
    (s : M.SuccessorOf r a) (x : M.Domain) : M.mem x r ↔ M.mem x a ∨ x = a :=
  (s x).trans (or_congr_right ⟨Z.1.eq_of_same_members x a, fun e => e ▸ fun _ => Iff.rfl⟩)

/-- 在任意包含指标与点的原历史中，行成员正是同一类型。 -/
theoremₛ SharpTailHistory_d.derivative_type_iff_l (Z : M.Models ZF)
    {τ U F χ γ i V x : M.Domain} (history : SharpTailHistory_d I τ U F)
    (oχ : M.IsOrdinal χ)
    (base : ∀ y, M.mem y U ↔ M.mem y χ ∧ M.mem γ y ∧ Sharp_gamma_zero_d I γ y)
    (iV : M.PairMember I i V F) (xχ : M.mem x χ) :
    M.mem x V ↔ Sharp_gamma_type_d I γ i x := by
  let k := ZF.modelsKP Z
  have iτ := (history.sequence.2.2 i).mpr ⟨V, iV⟩
  obtain ⟨s, os, si⟩ := KP.ordinal_successor_l k (history.sequence.1.mem iτ)
  obtain ⟨a, _, ax⟩ := KP.ordinal_successor_l k (oχ.mem xχ)
  have cutIndex : M.MemberSubset s τ := fun j hj =>
    ((derivative_successor_members_l Z si j).mp hj).elim
      (history.sequence.1.transitive i iτ j) (fun e => e.symm ▸ iτ)
  have cutPoint : M.MemberSubset a χ := fun y hy =>
    ((derivative_successor_members_l Z ax y).mp hy).elim
      (oχ.transitive x xχ y) (fun e => e.symm ▸ xχ)
  obtain ⟨T, G, cut, history', read⟩ :=
    SharpTailHistory_d.derivative_restrict_l I Z history os cutIndex (KP.successor_isOrdinal k (oχ.mem xχ) ax)
  have root y : M.mem y T ↔ M.mem y a ∧ M.mem γ y ∧ Sharp_gamma_zero_d I γ y :=
    (cut y).trans
      ⟨fun h => ⟨h.2, ((base y).mp h.1).2⟩,
        fun h => ⟨(base y).mpr ⟨cutPoint y h.1, h.2⟩, h.1⟩⟩
  obtain ⟨A, iA⟩ := (history'.sequence.2.2 i).mp si.predecessor_mem
  obtain ⟨_, V', iV', aCut⟩ := (read i A).mp iA
  have same := history.sequence.2.1.2 i V' V iV' iV
  subst V'
  have transfer : M.mem x A ↔ M.mem x V :=
    (aCut x).trans ⟨And.left, fun h => ⟨h, ax.predecessor_mem⟩⟩
  constructor
  · intro hx
    exact ⟨s, a, T, G, A, si, ax, root, ⟨history'.sequence, history'.read⟩, iA, transfer.mpr hx⟩
  · rintro ⟨s', a', U', F', W, si', ax', root', graph', iW, hW⟩
    have indexEq := Z.1.eq_of_same_members s' s
      (fun j => (si' j).trans (si j).symm)
    have boundEq := Z.1.eq_of_same_members a' a
      (fun y => (ax' y).trans (ax y).symm)
    subst s'
    subst a'
    have rootEq := Z.1.eq_of_same_members U' T (fun y => (root' y).trans (root y).symm)
    subst U'
    have original : SharpTailHistory_d I s T F' := ⟨graph'.1, graph'.2⟩
    exact transfer.mp ((derivative_same_row_l I Z original history' iW iA) ▸ hW)

/-- 各类型点都继承原零级的极限基数与共尾度见证。 -/
theoremₛ sharp_gamma_type_zero_of_l {γ i x : M.Domain}
    (typed : Sharp_gamma_type_d I γ i x) : Sharp_gamma_zero_d I γ x := by
  obtain ⟨τ, χ, U, F, V, _, _, base, graph, iV, hx⟩ := typed
  exact ((base x).mp ((graph.2 i V iV x).mp hx).1).2.2

/-- 较晚类型点以下的完整低型前缀携带内部双射与原成员序型。 -/
theoremₛ SharpTailHistory_d.derivative_type_prefix_l (Z : M.Models ZF)
    {τ U F χ γ i j V W x : M.Domain} (history : SharpTailHistory_d I τ U F)
    (oχ : M.IsOrdinal χ)
    (base : ∀ y, M.mem y U ↔ M.mem y χ ∧ M.mem γ y ∧ Sharp_gamma_zero_d I γ y)
    (ij : M.mem i j) (iV : M.PairMember I i V F) (jW : M.PairMember I j W F)
    (point : M.mem x W) :
    ∃ A G r, (∀ y, M.mem y A ↔ M.mem y x ∧ Sharp_gamma_type_d I γ i y) ∧
      M.IsSetBijectionFromTo I G x A ∧ Or_subset_rank_d I A x r ∧ M.IsCofinalSubset A x := by
  obtain ⟨A, r, cut, cofinal, rank⟩ :=
    SharpTailHistory_d.derivative_prefix_order_l I Z history base ij iV jW x point
  obtain ⟨G, bij⟩ := ZF.exists_inverseBijection Z I rank.2.1
  have xχ := ((base x).mp ((history.read j W jW x).mp point).1).1
  refine ⟨A, G, r, fun y => (cut y).trans ?_, bij, rank, cofinal⟩
  have read (yx : M.mem y x) := SharpTailHistory_d.derivative_type_iff_l I Z history oχ base iV
    (oχ.transitive x xχ y yx)
  exact ⟨fun h => ⟨h.2, (read h.2).mp h.1⟩, fun h => ⟨(read h.1).mpr h.2, h.1⟩⟩

/-- 第零型正是原文的极限基数及其严格共尾界。 -/
theoremₛ sharp_gamma_type_root_l (Z : M.Models ZF) {γ i x : M.Domain}
    (empty : ∀ y, ¬ M.mem y i) : Sharp_gamma_type_d I γ i x ↔ Sharp_gamma_zero_d I γ x := by
  refine ⟨sharp_gamma_type_zero_of_l I, ?_⟩
  intro typed
  obtain ⟨τ, χ, U, F, V, _, sχ, oχ, base, history, iV⟩ :=
    sharp_gamma_derivative_frame_l I Z (γ := γ) (b := γ) (Structure.IsOrdinal.of_no_members empty)
      typed.1.1.1
  apply (SharpTailHistory_d.derivative_type_iff_l I Z history oχ base iV sχ.predecessor_mem).mp
  exact (history.root_l empty iV x).mpr
    ((base x).mpr ⟨sχ.predecessor_mem, sharp_gamma_zero_above_l I Z typed, typed⟩)

/-- 后继型使用此前同一类型在点以下的完整前缀。 -/
theoremₛ sharp_gamma_type_successor_l (Z : M.Models ZF) {γ i j x : M.Domain}
    (oi : M.IsOrdinal i) (ox : M.IsOrdinal x) (step : M.SuccessorOf j i) :
    Sharp_gamma_type_d I γ j x ↔ Sharp_gamma_type_d I γ i x ∧
      ∃ A, (∀ y, M.mem y A ↔ M.mem y x ∧ Sharp_gamma_type_d I γ i y) ∧
        M.CardinalLessOrEqual I x A := by
  let k := ZF.modelsKP Z
  obtain ⟨τ, χ, U, F, W, sτ, sχ, oχ, base, history, jW⟩ :=
    sharp_gamma_derivative_frame_l I Z (γ := γ) (b := γ) (KP.successor_isOrdinal k oi step) ox
  have iτ := history.sequence.1.transitive j sτ.predecessor_mem i step.predecessor_mem
  obtain ⟨V, iV⟩ := (history.sequence.2.2 i).mp iτ
  have atJ := SharpTailHistory_d.derivative_type_iff_l I Z history oχ base jW sχ.predecessor_mem
  have atI := SharpTailHistory_d.derivative_type_iff_l I Z history oχ base iV sχ.predecessor_mem
  have prefixes (A : M.Domain) :
      (∀ y, M.mem y A ↔ M.mem y V ∧ M.mem y x) ↔
      (∀ y, M.mem y A ↔ M.mem y x ∧ Sharp_gamma_type_d I γ i y) := by
    have reads {y : M.Domain} (yx : M.mem y x) :=
      SharpTailHistory_d.derivative_type_iff_l I Z history oχ base iV
        (oχ.transitive x sχ.predecessor_mem y yx)
    have pair (y : M.Domain) : M.mem y V ∧ M.mem y x ↔
        M.mem y x ∧ Sharp_gamma_type_d I γ i y :=
      ⟨fun h => ⟨h.2, (reads h.2).mp h.1⟩, fun h => ⟨(reads h.1).mpr h.2, h.1⟩⟩
    exact ⟨fun h y => (h y).trans (pair y), fun h y => (h y).trans (pair y).symm⟩
  refine atJ.symm.trans ((history.successor_l Z step iV jW x).trans ?_)
  constructor
  · rintro ⟨hx, A, cut, large⟩
    exact ⟨atI.mp hx, A, (prefixes A).mp cut, large⟩
  · rintro ⟨hx, A, cut, large⟩
    exact ⟨atI.mpr hx, A, (prefixes A).mpr cut, large⟩

/-- 非零极限型是在同一原历史中读取的此前各行的交。 -/
theoremₛ sharp_gamma_type_limit_l (Z : M.Models ZF) {γ j x : M.Domain}
    (lim : M.IsLimitOrdinal j) (ox : M.IsOrdinal x) :
    Sharp_gamma_type_d I γ j x ↔ ∀ i, M.mem i j → Sharp_gamma_type_d I γ i x := by
  obtain ⟨τ, χ, U, F, W, sτ, sχ, oχ, base, history, jW⟩ :=
    sharp_gamma_derivative_frame_l I Z (γ := γ) (b := γ) lim.1 ox
  refine (SharpTailHistory_d.derivative_type_iff_l I Z history oχ base jW sχ.predecessor_mem).symm.trans
    (((SharpTailHistory_d.derivative_limit_l I Z history base lim jW).1 x).trans ?_)
  constructor
  · intro all i ij
    obtain ⟨V, iV⟩ := (history.sequence.2.2 i).mp
      (history.sequence.1.transitive j sτ.predecessor_mem i ij)
    exact (SharpTailHistory_d.derivative_type_iff_l I Z history oχ base iV sχ.predecessor_mem).mp (all i V ij iV)
  · intro all i V ij iV
    exact (SharpTailHistory_d.derivative_type_iff_l I Z history oχ base iV sχ.predecessor_mem).mpr (all i ij)

/-- 原递归的每个类型在共尾度严格超过 γ 的累积点处闭合。 -/
theoremₛ sharp_gamma_type_acc_l (Z : M.Models ZF) {γ i x μ : M.Domain}
    (oi : M.IsOrdinal i) (cf : M.IsCofinality I μ x) (high : M.mem γ μ)
    (acc : ∀ a, M.mem a x → ∃ y, M.mem y x ∧ M.mem a y ∧ Sharp_gamma_type_d I γ i y) :
    Sharp_gamma_type_d I γ i x := by
  obtain ⟨_, seq⟩ := cf.hasCofinalSequence
  obtain ⟨τ, χ, U, F, V, _, sχ, oχ, base, history, iV⟩ :=
    sharp_gamma_derivative_frame_l I Z (γ := γ) (b := γ) oi seq.isLimitOrdinal.1
  have hits a (ax : M.mem a x) : ∃ y, M.mem y x ∧ M.mem a y ∧ M.mem y V := by
    obtain ⟨y, yx, ay, typed⟩ := acc a ax
    exact ⟨y, yx, ay, (SharpTailHistory_d.derivative_type_iff_l I Z history oχ base iV
      (oχ.transitive x sχ.predecessor_mem y yx)).mpr typed⟩
  obtain ⟨a, ax⟩ := seq.isLimitOrdinal.2.1
  exact (SharpTailHistory_d.derivative_type_iff_l I Z history oχ base iV sχ.predecessor_mem).mp
    (SharpTailHistory_d.derivative_acc_l I Z history base iV sχ.predecessor_mem cf high
      ⟨(hits a ax).imp (fun _ h => ⟨h.1, h.2.2⟩), hits⟩)

end YesMetaZFC.SetTheory.InnerModel
