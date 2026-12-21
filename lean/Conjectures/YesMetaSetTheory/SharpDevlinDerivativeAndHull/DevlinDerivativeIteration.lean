import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.DevlinDerivativePrefix
import Conjectures.YesMetaSetTheory.SharpDevlinDerivativeAndHull.DevlinDerivativeClosure

/-! # 从 Devlin 的首个导集读回同一递归的各行 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 从同一历史的第 `i` 行开始，只用该行及其后的原图条目即可读出第 `j` 行。 -/
theoremₛ SharpTailHistory_d.derivative_from_row_l (Z : M.Models ZF)
    {θ U F i j V W : M.Domain} (history : SharpTailHistory_d I θ U F)
    (through : i = j ∨ M.mem i j)
    (iV : M.PairMember I i V F) (jW : M.PairMember I j W F) (x : M.Domain) :
    M.mem x W ↔ M.mem x V ∧
      ∀ l A, M.mem l j → M.PairMember I l A F → (i = l ∨ M.mem i l) →
        Sharp_tail_successor_d I A x := by
  constructor
  · intro hx
    refine ⟨?_, fun l A lj lA _ => history.edge_l lj lA jW hx⟩
    rcases through with same | ij
    · subst j
      have eq := history.sequence.2.1.2 i V W iV jW
      exact eq.symm ▸ hx
    · exact (history.edge_l ij iV jW hx).1
  · rintro ⟨hx, later⟩
    have first := (history.read i V iV x).mp hx
    refine (history.read j W jW x).mpr ⟨first.1, ?_⟩
    intro l A lj lA
    have hi := (history.sequence.2.2 i).mpr ⟨V, iV⟩
    have hl := (history.sequence.2.2 l).mpr ⟨A, lA⟩
    rcases history.sequence.1.compare_eq_l Z.1 hi hl with same | il | li
    · exact later l A lj lA (Or.inl same)
    · exact later l A lj lA (Or.inr il)
    · exact first.2 l A li lA

/-- 使用已有首导集存在定理给出的原图。每一行带有零级、首导集以上、
    相邻后继、非零极限这四个适用的读法，以及高共尾度闭性。 -/
theoremₛ sharp_gamma_derivative_iteration_l (Z : M.Models ZF)
    {θ κ γ b i₀ i₁ : M.Domain}
    (length : M.IsOrdinal θ) (ord : M.IsOrdinal κ) (zero : ∀ x, ¬ M.mem x i₀)
    (firstStep : M.SuccessorOf i₁ i₀) (firstIndex : M.mem i₁ θ) :
    ∃ U F U₀ U₁,
      SharpTailHistory_d I θ U F ∧
      (∀ x, M.mem x U ↔ M.mem x κ ∧ M.mem b x ∧ Sharp_gamma_zero_d I γ x) ∧
      M.PairMember I i₀ U₀ F ∧ M.PairMember I i₁ U₁ F ∧
      ∀ j W, M.PairMember I j W F →
        ((∀ k, ¬ M.mem k j) → ∀ x, M.mem x W ↔ M.mem x U) ∧
        ((i₁ = j ∨ M.mem i₁ j) → ∀ x,
          M.mem x W ↔
          (M.mem x U ∧ ∃ A G,
            (∀ y, M.mem y A ↔ M.mem y x ∧ M.mem b y ∧ Sharp_gamma_zero_d I γ y) ∧
            M.IsSetBijectionFromTo I G x A ∧ M.IsCofinalSubset A x) ∧
          ∀ k V, M.mem k j → M.PairMember I k V F → (i₁ = k ∨ M.mem i₁ k) →
            Sharp_tail_successor_d I V x) ∧
        (∀ i V, M.SuccessorOf j i → M.PairMember I i V F → ∀ x,
          M.mem x W ↔ M.mem x V ∧ ∃ A G,
            (∀ y, M.mem y A ↔ M.mem y V ∧ M.mem y x) ∧
            M.IsSetBijectionFromTo I G x A ∧ M.IsCofinalSubset A x) ∧
        (M.IsLimitOrdinal j → ∀ x,
          M.mem x W ↔ ∀ i V, M.mem i j → M.PairMember I i V F → M.mem x V) ∧
        ∀ α μ, M.mem α κ → M.IsCofinality I μ α → M.mem γ μ →
          Ideal.Oc_acc_d W α → M.mem α W := by
  obtain ⟨U, F, U₀, U₁, history, base, root, i₁U₁, first⟩ :=
    sharp_gamma_first_level_exists_l I Z length ord zero firstStep firstIndex
  refine ⟨U, F, U₀, U₁, history, base, root, i₁U₁, ?_⟩
  intro j W jW
  refine ⟨fun empty x => history.root_l empty jW x, ?_, ?_, ?_, ?_⟩
  · intro through x
    exact (SharpTailHistory_d.derivative_from_row_l I Z history through i₁U₁ jW x).trans
      (and_congr (first x) Iff.rfl)
  · intro i V step iV x
    exact SharpTailHistory_d.derivative_successor_l I Z history base step iV jW x
  · intro limit x
    exact (SharpTailHistory_d.derivative_limit_l I Z history base limit jW).1 x
  · intro α μ bound cf high acc
    exact SharpTailHistory_d.derivative_acc_l I Z history base jW bound cf high acc

end YesMetaZFC.SetTheory.InnerModel
