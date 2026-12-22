import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.FiniteRelativeWindowCofinality
import Conjectures.YesMetaSetTheory.SharpFiniteRelativeHistoryExtension.FiniteRelativeHistoryExtension

theorem Conjectures.YesMetaSetTheory.SharpFiniteRelativeHistoryExtension :
  ∀ {M P : YesMetaZFC.SetTheory.Structure} {N : YesMetaZFC.SetTheory.Structure}
    (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {𝒞 : YesMetaZFC.SetTheory.Definitional.Project.OrderedPairConvention} (IP : 𝒞.Interpretation P)
    (wf : WellFounded M.mem)
    {ω zero A₀ n C Xs Bs Hs F s A κ c X R B H Y G η δ E : M.Domain}
    (history : YesMetaZFC.SetTheory.InnerModel.SharpFiniteCodeHistory_d I ω zero A₀ n C Xs Bs Hs F)
    (hw : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x zero) (nω : M.mem n ω)
    (last : M.SuccessorOf n s) (prior : M.PairMember I s A F)
    (funC : M.IsSetFunction I C) (funX : M.IsSetFunction I Xs)
    (funB : M.IsSetFunction I Bs) (funH : M.IsSetFunction I Hs)
    (sourceRow : YesMetaZFC.SetTheory.InnerModel.Sharp_finite_source_d I C Xs Bs Hs s c X B H)
    (ord : M.IsOrdinal κ) (source : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (localInd : YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c X B A H)
    (hBX : M.MemberSubset B X) (hHκ : M.MemberSubset H κ)
    {nx : Nonempty {x // M.mem x X}} (hAX : M.mem A X)
    (extX : YesMetaZFC.SetTheory.Extensional (YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx))
    (W : N.Models YesMetaZFC.SetTheory.ZF) (i : N.Domain → M.Domain) (inj : Function.Injective i)
    (full : ∀ a y, M.mem y (i a) ↔ ∃ b, N.mem b a ∧ i b = y)
    (cofinal : ∀ a, M.IsOrdinal a → ∃ b, M.mem a (i b))
    {A' : N.Domain} (name : i A' = A)
    (e : (YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx).Domain → (YesMetaZFC.SetTheory.InnerModel.ja_model_l W A').Domain)
    (elem : YesMetaZFC.SetTheory.Pe_d (M := YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx) (N := YesMetaZFC.SetTheory.InnerModel.ja_model_l W A') e)
    (nameE : (e ⟨A, hAX⟩).val = A')
    (graph : M.IsSetFunctionFromTo I G X Y)
    (reads : ∀ x : (YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx).Domain, M.mem x.val H → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x.val (i (e x).val) G)
    (enum : M.IsSetBijectionFromTo I E η H)
    (enumInc : M.IsIncreasingOrdinalSequence I E η)
    (prefixLimit : M.IsLimitOrdinal δ) (sub : M.MemberSubset δ η)
    {ωP T θ : P.Domain} (limit : P.IsLimitOrdinal θ) (indexKP : P.Models YesMetaZFC.SetTheory.KP)
    (index : {k // M.mem k δ} → {j // P.mem j θ})
    (initial : ∀ (k : {k // M.mem k δ}) (j : {j // P.mem j θ}),
      P.mem j.val (index k).val → ∃ l, index l = j)
    {β : Type _},
    let L := YesMetaZFC.SetTheory.InnerModel.ja_model_l Z A
    let named : L.Domain := ⟨A, YesMetaZFC.SetTheory.InnerModel.sharp_relative_em_real_in_l Z hw (history.real_row prior)⟩
    ∀ (base : β → L.Domain) (g : {x // P.mem x θ} → L.Domain),
      YesMetaZFC.SetTheory.InnerModel.SharpRelativeIndiscernibles_d (M := P) (N := L) named base g →
      (∀ x : L.Domain, ∃ u : YesMetaZFC.SetTheory.Internal.Wt_term_m (β ⊕ {x // P.mem x θ}) (YesMetaZFC.SetTheory.Internal.St_label_m IP ωP T),
        YesMetaZFC.SetTheory.Internal.St_term_native_d IP (Sum.elim base g) named u x) →
      (∀ x, M.IsOrdinal (g x).val) →
      (∀ x y, P.mem x.val y.val → M.mem (g x).val (g y).val) →
      (∀ x, M.IsOrdinal x → ∃ y, M.mem x (g y).val) →
      (∃ b, base b = named) →
      (∀ x : L.Domain, x.val = ω ∨ M.mem x.val ω → ∃ b, base b = x) →
      (∀ (k : {k // M.mem k δ}) x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d k.val x E → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x (g (index k)).val G) →
      ∃ (m F' D : M.Domain) (j : L.Domain → L.Domain) (γ : L.Domain)
        (h : {x // P.mem x θ} → {x // P.mem x θ}),
        M.SuccessorOf m n ∧ M.mem m ω ∧
        YesMetaZFC.SetTheory.InnerModel.SharpFiniteCodeHistory_d I ω zero A₀ m C Xs Bs Hs F' ∧
        M.IsRestrictionOf I F F' n ∧ M.PairMember I s A F' ∧ M.PairMember I n D F' ∧
        YesMetaZFC.SetTheory.InnerModel.Sharp_relative_real_d I ω c X B A H zero D ∧
        (∀ t d, M.PairMember I t d F' ↔ M.PairMember I t d F ∨ t = n ∧ d = D) ∧
        YesMetaZFC.SetTheory.Pe_d (M := L) (N := L) j ∧ M.IsOrdinal γ.val ∧ M.mem ω γ.val ∧
        M.mem γ.val (j γ).val ∧ (∀ x : L.Domain, M.mem x.val γ.val → j x = x) ∧
        j named = named ∧
        (∀ x, P.SuccessorOf (h x).val x.val ∧ j (g x) = g (h x)) ∧
        ∀ {arity : Nat} (p : YesMetaZFC.SetTheory.InnerModel.LpExpandedFormula arity), p.FreeClosed →
          ∃ len q l Q r num bit, YesMetaZFC.SetTheory.Internal.Num_d arity len ∧ YesMetaZFC.SetTheory.Internal.Sformula_d I ω q l Q r ∧
            YesMetaZFC.SetTheory.Internal.Sc_num_d I ω q num ∧ YesMetaZFC.SetTheory.Oc_pair_d I num len bit ∧ M.mem bit ω ∧
            ∀ (u : Fin arity → {x // P.mem x θ}), (∀ a b, a < b → P.mem (u a).val (u b).val) →
              let pred (y : L.Domain) := M.mem y.val A
              let ρ : YesMetaZFC.SetTheory.Env L arity := ⟨g ∘ u, fun _ => named⟩
              (M.mem bit D ↔ YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l pred ρ p) ∧
              (M.mem bit D ↔ YesMetaZFC.SetTheory.InnerModel.lp_expanded_satisfies_l pred (YesMetaZFC.SetTheory.image_env_l j ρ) p) := by
  exact @YesMetaZFC.SetTheory.InnerModel.SharpFiniteCodeHistory_d.extend_of_enumerated_ordinal_graph_l
