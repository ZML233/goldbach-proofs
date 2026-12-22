import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.FiniteRelativeWindowCofinality

/-! # 给定有限锐锋历史的后继延伸

把同一前层实数的相对码写入原历史的下一行，再用相应枚举和复合图读取全类移位。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v

variable {M P : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF)

/-- 在给定函数图末尾加入同一前层谓词的下一码，保留全部旧行和原来的相邻步。 -/
theoremₛ SharpFiniteCodeHistory_d.append_successor_l
    {ω zero A₀ n C Xs Bs Hs F s A c X B H : M.Domain}
    (history : SharpFiniteCodeHistory_d (kp_pair_l (ZF.modelsKP Z)) ω zero A₀ n C Xs Bs Hs F)
    (hw : M.IsOmega ω) (nω : M.mem n ω)
    (last : M.SuccessorOf n s) (prior : M.PairMember (kp_pair_l (ZF.modelsKP Z)) s A F)
    (funC : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) C) (funX : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Xs)
    (funB : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Bs) (funH : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Hs)
    (sourceRow : Sharp_finite_source_d (kp_pair_l (ZF.modelsKP Z)) C Xs Bs Hs s c X B H) :
    ∃ m F' D, M.SuccessorOf m n ∧ M.mem m ω ∧
      SharpFiniteCodeHistory_d (kp_pair_l (ZF.modelsKP Z)) ω zero A₀ m C Xs Bs Hs F' ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) F F' n ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) s A F' ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) n D F' ∧
      Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω c X B A H zero D ∧
      ∀ t d, M.PairMember (kp_pair_l (ZF.modelsKP Z)) t d F' ↔ M.PairMember (kp_pair_l (ZF.modelsKP Z)) t d F ∨ t = n ∧ d = D := by
  obtain ⟨m, next, mω⟩ := hw.1.2 n nω
  obtain ⟨D, code⟩ := sharp_relative_real_exists_l Z ω c X B A H zero
  obtain ⟨F', seq, rows⟩ := history.sequence.exists_append (value := D) (ZF.modelsKP Z) (kp_pair_l (ZF.modelsKP Z))
    (hw.members_areOrdinals (ZF.modelsKP Z) m mω) next
  have keep {t d : M.Domain} (row : M.PairMember (kp_pair_l (ZF.modelsKP Z)) t d F) : M.PairMember (kp_pair_l (ZF.modelsKP Z)) t d F' :=
    (rows t d).mpr (Or.inl row)
  have appended : M.PairMember (kp_pair_l (ZF.modelsKP Z)) n D F' := (rows n D).mpr (Or.inr ⟨rfl, rfl⟩)
  have cut : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) F F' n := by
    refine ⟨history.sequence.2.1.1, ?_⟩
    intro t d
    constructor
    · intro row
      exact ⟨(history.sequence.2.2 t).mpr ⟨d, row⟩, keep row⟩
    · rintro ⟨ht, row⟩
      rcases (rows t d).mp row with old | ⟨same, _⟩
      · exact old
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) n (same ▸ ht)).elim
  refine ⟨m, F', D, next, mω, ⟨seq, keep history.start, ?_, ?_⟩,
    cut, keep prior, appended, code, rows⟩
  · intro t d row
    rcases (rows t d).mp row with old | ⟨_, same⟩
    · exact history.real_row old
    · rw [same]
      intro x hx
      exact ((code x).mp hx).1
  · intro a b aVal bVal c' X' B' H' step aRow bRow src
    rcases (rows b bVal).mp bRow with bOld | ⟨indexEq, codeEq⟩
    · have bIn := (history.sequence.2.2 b).mpr ⟨bVal, bOld⟩
      have aIn := history.sequence.1.transitive b bIn a step.predecessor_mem
      exact history.step step ((cut.2 a aVal).mpr ⟨aIn, aRow⟩) bOld src
    · subst b bVal
      have sOrd := history.sequence.1.mem last.predecessor_mem
      have predecessorEq := last.predecessor_eq Z.1 sOrd step
      subst a
      have aOld := (cut.2 s aVal).mpr ⟨last.predecessor_mem, aRow⟩
      have aEq := history.sequence.2.1.2 s aVal A aOld prior
      have cEq := funC.2 s c' c src.1 sourceRow.1
      have xEq := funX.2 s X' X src.2.1 sourceRow.2.1
      have bEq := funB.2 s B' B src.2.2.1 sourceRow.2.2.1
      have hEq := funH.2 s H' H src.2.2.2 sourceRow.2.2.2
      subst aVal c' X' B' H'
      exact code

/-- 写入新码后，在同一扩充历史上使用原复合图得到全类自嵌入和全元数读回。 -/
theoremₛ SharpFiniteCodeHistory_d.extend_of_enumerated_ordinal_graph_l
    {𝒞 : OrderedPairConvention} (IP : 𝒞.Interpretation P)
    (wf : WellFounded M.mem)
    {ω zero A₀ n C Xs Bs Hs F s A κ c X R B H Y G η δ E : M.Domain}
    (history : SharpFiniteCodeHistory_d (kp_pair_l (ZF.modelsKP Z)) ω zero A₀ n C Xs Bs Hs F)
    (hw : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x zero) (nω : M.mem n ω)
    (last : M.SuccessorOf n s) (prior : M.PairMember (kp_pair_l (ZF.modelsKP Z)) s A F)
    (funC : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) C) (funX : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Xs)
    (funB : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Bs) (funH : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Hs)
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
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G X Y)
    (reads : ∀ x : (rt_model_l X nx).Domain, M.mem x.val H → Rd_entry_d x.val (i (e x).val) G)
    (enum : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) E η H)
    (enumInc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E η)
    (prefixLimit : M.IsLimitOrdinal δ) (sub : M.MemberSubset δ η)
    {ωP T θ : P.Domain} (limit : P.IsLimitOrdinal θ) (indexKP : P.Models KP)
    (index : {k // M.mem k δ} → {j // P.mem j θ})
    (initial : ∀ (k : {k // M.mem k δ}) (j : {j // P.mem j θ}),
      P.mem j.val (index k).val → ∃ l, index l = j)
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
      (∀ (k : {k // M.mem k δ}) x, Rd_entry_d k.val x E → Rd_entry_d x (g (index k)).val G) →
      ∃ (m F' D : M.Domain) (j : L.Domain → L.Domain) (γ : L.Domain)
        (h : {x // P.mem x θ} → {x // P.mem x θ}),
        M.SuccessorOf m n ∧ M.mem m ω ∧
        SharpFiniteCodeHistory_d (kp_pair_l (ZF.modelsKP Z)) ω zero A₀ m C Xs Bs Hs F' ∧
        M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) F F' n ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) s A F' ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) n D F' ∧
        Sharp_relative_real_d (kp_pair_l (ZF.modelsKP Z)) ω c X B A H zero D ∧
        (∀ t d, M.PairMember (kp_pair_l (ZF.modelsKP Z)) t d F' ↔ M.PairMember (kp_pair_l (ZF.modelsKP Z)) t d F ∨ t = n ∧ d = D) ∧
        Pe_d (M := L) (N := L) j ∧ M.IsOrdinal γ.val ∧ M.mem ω γ.val ∧
        M.mem γ.val (j γ).val ∧ (∀ x : L.Domain, M.mem x.val γ.val → j x = x) ∧
        j named = named ∧
        (∀ x, P.SuccessorOf (h x).val x.val ∧ j (g x) = g (h x)) ∧
        ∀ {arity : Nat} (p : LpExpandedFormula arity), p.FreeClosed →
          ∃ len q l Q r num bit, Num_d arity len ∧ Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω q l Q r ∧
            Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω q num ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) num len bit ∧ M.mem bit ω ∧
            ∀ (u : Fin arity → {x // P.mem x θ}), (∀ a b, a < b → P.mem (u a).val (u b).val) →
              let pred (y : L.Domain) := M.mem y.val A
              let ρ : Env L arity := ⟨g ∘ u, fun _ => named⟩
              (M.mem bit D ↔ lp_expanded_satisfies_l pred ρ p) ∧
              (M.mem bit D ↔ lp_expanded_satisfies_l pred (image_env_l j ρ) p) := by
  dsimp only
  intro base g ind covers ords ordered cofinalG containsA containsNat read
  obtain ⟨m, F', D, next, mω, extended, cut, kept, appended, code, rows⟩ :=
    history.append_successor_l Z hw nω last prior funC funX funB funH sourceRow
  obtain ⟨D', j, γ, h, row, _, embedsAndReads⟩ :=
    extended.class_step_of_enumerated_ordinal_graph_l Z IP wf hw empty last next.predecessor_mem
      kept sourceRow ord source localInd hBX hHκ hAX extX W i inj full cofinal name e elem nameE
      graph reads enum enumInc prefixLimit sub (ωP := ωP) (T := T) limit indexKP index initial
      (β := β) base g ind covers ords ordered cofinalG containsA containsNat read
  have same : D' = D := extended.sequence.2.1.2 n D' D row appended
  subst D'
  exact ⟨m, F', D, j, γ, h, next, mω, extended, cut, kept, appended, code, rows, embedsAndReads⟩

end YesMetaZFC.SetTheory.InnerModel
