import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.FiniteCodeHistory
import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.RelativeClassRead

/-! # 有限后继锐锋在实际相对内模型中的读回

从内部递归图中读出相邻两步。相容的局部源和全类 EM 实现给出前层所命名的
相对内模型的后继自嵌入。公式位读回到递归图已经确定的同一个输出实数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v

variable {M P : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF)

/-- 递归图中的下一层实数在全类移位的两侧读取同一个内部公式码位。 -/
theoremₛ SharpFiniteCodeHistory_d.class_step_l
    {𝒞 : OrderedPairConvention} (IP : 𝒞.Interpretation P)
    (wf : WellFounded M.mem)
    {ω zero A₀ length C Xs Bs Hs F s t A κ c X R B H : M.Domain}
    (history : SharpFiniteCodeHistory_d (kp_pair_l (ZF.modelsKP Z)) ω zero A₀ length C Xs Bs Hs F)
    (hw : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x zero)
    (next : M.SuccessorOf t s) (tIn : M.mem t length) (prior : M.PairMember (kp_pair_l (ZF.modelsKP Z)) s A F)
    (sourceRow : Sharp_finite_source_d (kp_pair_l (ZF.modelsKP Z)) C Xs Bs Hs s c X B H)
    (ord : M.IsOrdinal κ) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (localInd : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B A H)
    (hBX : M.MemberSubset B X) (hHκ : M.MemberSubset H κ)
    {nx : Nonempty {x // M.mem x X}} (hAX : M.mem A X)
    (extX : Extensional (rt_model_l X nx))
    (W : N.Models ZF) (i : N.Domain → M.Domain) (inj : Function.Injective i)
    (full : ∀ a y, M.mem y (i a) ↔ ∃ b, N.mem b a ∧ i b = y)
    (cofinal : ∀ a, M.IsOrdinal a → ∃ b, M.mem a (i b))
    {A' : N.Domain} (name : i A' = A)
    (e : (rt_model_l X nx).Domain → (ja_model_l W A').Domain)
    (elem : Pe_d (M := rt_model_l X nx) (N := ja_model_l W A') e)
    (nameE : (e ⟨A, hAX⟩).val = A')
    {ωP T θ : P.Domain} (limit : P.IsLimitOrdinal θ) (indexKP : P.Models KP)
    {β : Type u} :
    let L := ja_model_l Z A
    let named : L.Domain := ⟨A, sharp_relative_em_real_in_l Z hw (history.real_row prior)⟩
    ∀ (base : β → L.Domain) (g : {x // P.mem x θ} → L.Domain),
      SharpRelativeIndiscernibles_d (M := P) (N := L) named base g →
      (∀ x : L.Domain, ∃ u : Wt_term_m (β ⊕ {x // P.mem x θ}) (St_label_m IP ωP T),
        St_term_native_d IP (Sum.elim base g) named u x) →
      (∀ x, M.IsOrdinal (g x).val) →
      (∀ x y, P.mem x.val y.val → M.mem (g x).val (g y).val) →
      (∀ x, M.IsOrdinal x → ∃ y, M.mem x (g y).val) →
      (∃ b, base b = named) →
      (∀ x : L.Domain, x.val = ω ∨ M.mem x.val ω → ∃ b, base b = x) →
      (∀ n : Nat, ∃ u : Fin n → {x // P.mem x θ},
        (∀ a b, a < b → P.mem (u a).val (u b).val) ∧
        ∀ a, ∃ x : (rt_model_l X nx).Domain, M.mem x.val H ∧ i (e x).val = (g (u a)).val) →
      ∃ (D : M.Domain) (j : L.Domain → L.Domain) (γ : L.Domain)
        (h : {x // P.mem x θ} → {x // P.mem x θ}),
        M.PairMember (kp_pair_l (ZF.modelsKP Z)) t D F ∧ Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω c X B A H zero D ∧
        Pe_d (M := L) (N := L) j ∧ M.IsOrdinal γ.val ∧ M.mem ω γ.val ∧
        M.mem γ.val (j γ).val ∧ (∀ x : L.Domain, M.mem x.val γ.val → j x = x) ∧
        j named = named ∧
        (∀ x, P.SuccessorOf (h x).val x.val ∧ j (g x) = g (h x)) ∧
        ∀ {n : Nat} (p : LpExpandedFormula n), p.FreeClosed →
          ∃ len q l Q r num bit, Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l Q r ∧
            Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω q num ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) num len bit ∧ M.mem bit ω ∧
            ∀ (u : Fin n → {x // P.mem x θ}), (∀ a b, a < b → P.mem (u a).val (u b).val) →
              let pred (y : L.Domain) := M.mem y.val A
              let ρ : Env L n := ⟨g ∘ u, fun _ => named⟩
              (M.mem bit D ↔ lp_expanded_satisfies_l pred ρ p) ∧
              (M.mem bit D ↔ lp_expanded_satisfies_l pred (image_env_l j ρ) p) := by
  dsimp only
  intro base g ind covers ords ordered cofinalG containsA containsNat window
  obtain ⟨D, row⟩ := (history.sequence.2.2 t).mp tIn
  have code := history.step next prior row sourceRow
  obtain ⟨E, j, γ, h, classCode, ej, ordγ, ωγ, moved, below, fixed, points, read⟩ :=
    sharp4LA_real_code_and_shift_l Z IP wf hw (history.real_row prior) ord source localInd
      hBX hHκ empty hAX extX W i inj full cofinal name e elem nameE (ωP := ωP)
      (T := T) limit indexKP base g ind covers ords ordered cofinalG containsA containsNat window
  have same : E = D := Sharp_relative_real_d.unique_l Z classCode code
  subst E
  exact ⟨D, j, γ, h, row, code, ej, ordγ, ωγ, moved, below, fixed, points, @read⟩

end YesMetaZFC.SetTheory.InnerModel
