import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.FiniteCodeTransition
import YesMetaZFC.SetTheory.Card.Cofinality.Basic

/-! # 有限后继锐锋的有界序数窗口

从逆坍塌图分离源坐标的有界像。共尾性找出全类指标中与这个截口
对应的极限初段，在其中取各有限长度的递增元组，再沿原图拉回源模型。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v

variable {M P : Structure.{u}} {N : Structure.{v}}

/-- 在同一个相干极限初段内取各有限长度的递增坐标，并沿相干性拉回源模型。 -/
theorem sharp_relative_prefix_windows_l {θ : P.Domain} (ord : P.IsOrdinal θ)
    (cut : {j // P.mem j θ}) (limit : P.IsLimitOrdinal cut.val)
    {X H : M.Domain} {nx : Nonempty {x // M.mem x X}}
    (f : (rt_model_l X nx).Domain → M.Domain) (g : {j // P.mem j θ} → M.Domain)
    (align : ∀ j, P.mem j.val cut.val →
      ∃ x : (rt_model_l X nx).Domain, M.mem x.val H ∧ f x = g j) :
    ∀ n : Nat, ∃ s : Fin n → {j // P.mem j θ},
      (∀ a b, a < b → P.mem (s a).val (s b).val) ∧
      ∀ a, ∃ x : (rt_model_l X nx).Domain, M.mem x.val H ∧ f x = g (s a) := by
  let Index := {j // P.mem j cut.val}
  obtain ⟨z, hz⟩ := limit.2.1
  have later (j : Index) : ∃ k : Index, P.mem j.val k.val := by
    obtain ⟨k, hk, jk⟩ := limit.2.2 j.val j.property
    exact ⟨⟨k, hk⟩, jk⟩
  obtain ⟨next, advances⟩ := Classical.axiomOfChoice later
  let s : Nat → Index := Nat.rec ⟨z, hz⟩ (fun _ j => next j)
  have adjacent (m : Nat) : P.mem (s m).val (s (m + 1)).val := advances (s m)
  have increasing (a b : Nat) (lt : a < b) : P.mem (s a).val (s b).val := by
    induction b with
    | zero => exact (Nat.not_lt_zero a lt).elim
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | lt'
      · rw [eq]
        exact adjacent b
      · exact (limit.1.mem (s (b + 1)).property).transitive
          (s b).val (adjacent b) (s a).val (ih lt')
  intro n
  let coordinates (a : Fin n) : {j // P.mem j θ} := ⟨(s a.val).val,
    ord.transitive cut.val cut.property (s a.val).val (s a.val).property⟩
  exact ⟨coordinates, fun a b lt => increasing a.val b.val lt,
    fun a => align (coordinates a) (s a.val).property⟩

variable (Z : M.Models ZF)

include Z in
/-- 严格递增的全类序数坐标在共尾子集的上界处截出一个非零极限初段。 -/
theoremₛ sharp_relative_bounded_prefix_l
    (wf : WellFounded M.mem) (indexKP : P.Models KP)
    {θ : P.Domain} (ord : P.IsOrdinal θ) (g : {j // P.mem j θ} → M.Domain)
    (ords : ∀ j, M.IsOrdinal (g j))
    (ordered : ∀ s t, P.mem s.val t.val → M.mem (g s) (g t))
    (cofinalG : ∀ x, M.IsOrdinal x → ∃ j, M.mem x (g j))
    {α V : M.Domain} (cofinalCut : M.IsCofinalSubset V α)
    (realizes : ∀ y, M.mem y V → ∃ j, g j = y) :
    ∃ cut : {j // P.mem j θ}, P.IsLimitOrdinal cut.val ∧
      ∀ j : {j // P.mem j θ}, P.mem j.val cut.val ↔ M.mem (g j) α := by
  let Index := {j // P.mem j θ}
  have reflect (s t : Index) (st : M.mem (g s) (g t)) : P.mem s.val t.val := by
    rcases ord.compare_eq_l indexKP.1 s.property t.property with eq | lt | gt
    · have same : s = t := Subtype.ext eq
      subst t
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) (g s) st).elim
    · exact lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) (g s)
        ((ords s).transitive (g t) (ordered t s gt) (g s) st)).elim
  have indexWF : WellFounded (fun s t : Index => P.mem s.val t.val) :=
    Subrelation.wf (fun {s t} h => ordered s t h) (InvImage.wf g wf)
  have first (t : Index) (out : ¬ M.mem (g t) α) :
      ∃ cut : Index, ¬ M.mem (g cut) α ∧
        ∀ s : Index, P.mem s.val cut.val → M.mem (g s) α := by
    revert out
    induction t using indexWF.induction with
    | h t ih =>
      intro out
      classical
      by_cases earlier : ∃ s : Index, P.mem s.val t.val ∧ ¬ M.mem (g s) α
      · obtain ⟨s, st, outside⟩ := earlier
        exact ih s st outside
      · exact ⟨t, out, fun s st => Classical.byContradiction (fun no => earlier ⟨s, st, no⟩)⟩
  obtain ⟨t, above⟩ := cofinalG α cofinalCut.1.1
  obtain ⟨cut, outside, before⟩ := first t (fun ht =>
    KP.mem_irrefl_d (ZF.modelsKP Z) α (cofinalCut.1.1.transitive (g t) ht α above))
  have cutSpec (s : Index) : P.mem s.val cut.val ↔ M.mem (g s) α := by
    refine ⟨before s, ?_⟩
    intro below
    rcases ord.compare_eq_l indexKP.1 s.property cut.property with eq | lt | gt
    · have same : s = cut := Subtype.ext eq
      exact (outside (same ▸ below)).elim
    · exact lt
    · exact (outside (cofinalCut.1.1.transitive (g s) below (g cut) (ordered cut s gt))).elim
  refine ⟨cut, ⟨ord.mem cut.property, ?_, ?_⟩, cutSpec⟩
  · obtain ⟨a, ha⟩ := cofinalCut.1.2.1
    obtain ⟨y, yV, _⟩ := (cofinalCut.2.2 a).mp ha
    obtain ⟨s, reads⟩ := realizes y yV
    exact ⟨s.val, (cutSpec s).mpr (reads.symm ▸ cofinalCut.2.1 y yV)⟩
  · intro x xcut
    let s : Index := ⟨x, ord.transitive cut.val cut.property x xcut⟩
    obtain ⟨y, yV, sy⟩ := (cofinalCut.2.2 (g s)).mp ((cutSpec s).mp xcut)
    obtain ⟨t, reads⟩ := realizes y yV
    exact ⟨t.val, (cutSpec t).mpr (reads.symm ▸ cofinalCut.2.1 y yV),
      reflect s t (reads.symm ▸ sy)⟩

/-- 分离有界像并沿同一逆坍塌图拉回每个有限元组。图的函数性识别实际像。 -/
theoremₛ sharp_relative_windows_of_ordinal_graph_l
    (wf : WellFounded M.mem) (indexKP : P.Models KP)
    {θ : P.Domain} (ord : P.IsOrdinal θ) (g : {j // P.mem j θ} → M.Domain)
    (ords : ∀ j, M.IsOrdinal (g j))
    (ordered : ∀ s t, P.mem s.val t.val → M.mem (g s) (g t))
    (cofinalG : ∀ x, M.IsOrdinal x → ∃ j, M.mem x (g j))
    {X H Y G α : M.Domain} {nx : Nonempty {x // M.mem x X}}
    (f : (rt_model_l X nx).Domain → M.Domain)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G X Y)
    (reads : ∀ x : (rt_model_l X nx).Domain, M.mem x.val H → Rd_entry_d x.val (f x) G)
    (bound : M.IsLimitOrdinal α)
    (cofinalGraph : ∀ a, M.mem a α →
      ∃ y x, M.mem y α ∧ M.mem a y ∧ M.mem x H ∧ Rd_entry_d x y G)
    (agree : ∀ y, M.mem y α →
      ((∃ x, M.mem x H ∧ Rd_entry_d x y G) ↔ ∃ j, g j = y)) :
    ∀ n : Nat, ∃ s : Fin n → {j // P.mem j θ},
      (∀ a b, a < b → P.mem (s a).val (s b).val) ∧
      ∀ a, ∃ x : (rt_model_l X nx).Domain, M.mem x.val H ∧ f x = g (s a) := by
  obtainₛ V, spec := ⟪y ∈ α | ∃ x ∈ H, Rd_entry_d(x, y, G)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have sub : M.MemberSubset V α := fun y hy => ((spec y).mp hy).1
  have cofinalCut : M.IsCofinalSubset V α := by
    refine ⟨bound, sub, fun a => ⟨?_, ?_⟩⟩
    · intro ha
      obtain ⟨y, x, hy, ay, hx, edge⟩ := cofinalGraph a ha
      exact ⟨y, (spec y).mpr ⟨hy, x, hx, edge⟩, ay⟩
    · rintro ⟨y, hy, ay⟩
      exact bound.1.transitive y (sub y hy) a ay
  have realizes (y : M.Domain) (hy : M.mem y V) : ∃ j, g j = y :=
    (agree y (sub y hy)).mp ((spec y).mp hy).2
  obtain ⟨cut, limit, atCut⟩ :=
    sharp_relative_bounded_prefix_l Z wf indexKP ord g ords ordered cofinalG cofinalCut realizes
  refine sharp_relative_prefix_windows_l ord cut limit f g ?_
  intro j hj
  obtain ⟨x, hx, edge⟩ := (agree (g j) ((atCut j).mp hj)).mpr ⟨j, rfl⟩
  let source : (rt_model_l X nx).Domain := ⟨x, graph.input_mem_of_pairMember edge⟩
  exact ⟨source, hx, graph.1.2 x _ _ (reads source hx) edge⟩

/-- 从实际有限阶段源和有界序数图读出下一行实数及其全类后继移位。 -/
theoremₛ SharpFiniteCodeHistory_d.class_step_of_ordinal_graph_l
    {𝒞 : OrderedPairConvention} (IP : 𝒞.Interpretation P)
    (wf : WellFounded M.mem)
    {ω zero A₀ length C Xs Bs Hs F s t A κ c X R B H Y G α : M.Domain}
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
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G X Y)
    (reads : ∀ x : (rt_model_l X nx).Domain, M.mem x.val H → Rd_entry_d x.val (i (e x).val) G)
    (bound : M.IsLimitOrdinal α)
    (cofinalGraph : ∀ a, M.mem a α →
      ∃ y x, M.mem y α ∧ M.mem a y ∧ M.mem x H ∧ Rd_entry_d x y G)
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
      (∀ y, M.mem y α →
        ((∃ x, M.mem x H ∧ Rd_entry_d x y G) ↔ ∃ j, (g j).val = y)) →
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
  intro base g ind covers ords ordered cofinalG containsA containsNat agree
  have windows := sharp_relative_windows_of_ordinal_graph_l Z wf indexKP limit.1
    (fun j => (g j).val) ords ordered cofinalG (fun x => i (e x).val)
    graph reads bound cofinalGraph agree
  exact history.class_step_l Z IP wf hw empty next tIn prior sourceRow ord source localInd
    hBX hHκ hAX extX W i inj full cofinal name e elem nameE (ωP := ωP)
    (T := T) limit indexKP base g ind covers ords ordered cofinalG containsA containsNat windows

end YesMetaZFC.SetTheory.InnerModel
