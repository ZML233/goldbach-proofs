import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.RelativeEM
import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.FiniteSuccessor
import YesMetaZFC.SetTheory.KP.Ordinal

/-! # 相对 EM 的真实后继移位及临界点 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u

variable {M : Structure.{u}}

private theorem sharp_em_index_successor_l (K : M.Models KP) {θ : M.Domain}
    (limit : M.IsLimitOrdinal θ) :
    ∃ h : {i // M.mem i θ} → {i // M.mem i θ},
      (∀ i, M.SuccessorOf (h i).val i.val) ∧
      ∀ i j, M.mem i.val j.val → M.mem (h i).val (h j).val := by
  have has (i : {i // M.mem i θ}) :
      ∃ j : {j // M.mem j θ}, M.SuccessorOf j.val i.val := by
    obtain ⟨j, oj, next⟩ := KP.ordinal_successor_l K (limit.1.mem i.property)
    obtain ⟨t, tθ, it⟩ := limit.2.2 i.val i.property
    have ot := limit.1.mem tθ
    have sub : M.MemberSubset j t := fun y hy => ((next y).mp hy).elim
      (fun yi => ot.transitive i.val it y yi)
      (fun eq => (K.1.eq_of_same_members y i.val eq).symm ▸ it)
    rcases KP.ordinal_trichotomy_l K oj ot with eq | jt | tj
    · exact ⟨⟨j, eq.symm ▸ tθ⟩, next⟩
    · exact ⟨⟨j, limit.1.transitive t tθ j jt⟩, next⟩
    · exact (KP.mem_irrefl_d K t (sub t tj)).elim
  let h (i : {i // M.mem i θ}) := Classical.choose (has i)
  have next (i : {i // M.mem i θ}) := Classical.choose_spec (has i)
  refine ⟨h, next, ?_⟩
  intro i j ij
  have oj := limit.1.mem j.property
  have sub : M.MemberSubset (h i).val j.val := fun y hy => (((next i) y).mp hy).elim
    (fun yi => oj.transitive i.val ij y yi)
    (fun eq => (K.1.eq_of_same_members y i.val eq).symm ▸ ij)
  exact ordinal_down_l K (limit.1.mem (h i).property) (limit.1.mem (h j).property)
    sub (next j).predecessor_mem

private theorem sharp_em_member_move_l {f : M.Domain → M.Domain} (elem : Pe_d f)
    (x y : M.Domain) : M.mem x y ↔ M.mem (f x) (f y) := by
  let ρ : Env M 2 := ⟨Fin.cases x (fun _ => y), fun _ => x⟩
  let p : Formula 1 2 := .mem .newest (.bound 1)
  have cp : p.FreeClosed := ⟨rfl, rfl⟩
  exact (Formula.satisfies_mem_iff ρ .newest (.bound 1)).symm.trans
    ((elem p cp ρ).trans (Formula.satisfies_mem_iff (image_env_l f ρ) .newest (.bound 1)))

private theorem sharp_em_ordinal_move_l (K : M.Models KP) {f : M.Domain → M.Domain} (elem : Pe_d f)
    {x : M.Domain} (ox : M.IsOrdinal x) : M.IsOrdinal (f x) := by
  let ρ : Env M 1 := ⟨fun _ => x, fun _ => x⟩
  exact (KP.ord0_sat_l K (image_env_l f ρ) .newest).mp
    ((elem (KP.ord0_m .newest) (KP.ord0_m_freeClosed _ rfl) ρ).mp
      ((KP.ord0_sat_l K ρ .newest).mpr ox))

private theorem sharp_em_minimal_move_l (K : M.Models KP) (wf : WellFounded M.mem)
    {f : M.Domain → M.Domain} (elem : Pe_d f) {x : M.Domain}
    (ox : M.IsOrdinal x) (hx : f x ≠ x) :
    ∃ κ, M.IsOrdinal κ ∧ M.mem κ (f κ) ∧ ∀ y, M.mem y κ → f y = y := by
  revert ox hx
  induction x using wf.induction with
  | h x ih =>
    intro ox hx
    classical
    by_cases below : ∃ y, M.mem y x ∧ f y ≠ y
    · obtain ⟨y, yx, hy⟩ := below
      exact ih y yx (ox.mem yx) hy
    · have fix (y : M.Domain) (yx : M.mem y x) : f y = y :=
        Classical.byContradiction fun hy => below ⟨y, yx, hy⟩
      have move : M.mem x (f x) := by
        rcases KP.ordinal_trichotomy_l K ox (sharp_em_ordinal_move_l K elem ox) with eq | up | down
        · exact (hx eq.symm).elim
        · exact up
        · have bad := (sharp_em_member_move_l elem (f x) x).mp down
          rw [fix (f x) down] at bad
          exact (KP.mem_irrefl_d K _ bad).elim
      exact ⟨x, ox, move, fix⟩

/-- 从实际命名词项实现构造一个背景移位。取最小的移动序数为临界点。
    原坐标的共尾性由后继移位传给它的值域。 -/
theorem sharp_relative_em_successor_l {P : Structure.{u}} {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation P) (extP : Extensional P) (Z : M.Models ZF)
    (wf : WellFounded M.mem)
    {ω : M.Domain} (hw : M.IsOmega ω)
    {ωP T θ : P.Domain} (limit : P.IsLimitOrdinal θ) (indexKP : P.Models KP)
    {B : Type u} (a : M.Domain) (base : B → M.Domain)
    (g : {i // P.mem i θ} → M.Domain)
    (ind : SharpRelativeIndiscernibles_d a base g)
    (covers : ∀ x : M.Domain, ∃ t : Wt_term_m (B ⊕ {i // P.mem i θ}) (St_label_m I ωP T),
      St_term_native_d I (Sum.elim base g) a t x)
    (ords : ∀ i, M.IsOrdinal (g i))
    (increasing : ∀ i j, P.mem i.val j.val → M.mem (g i) (g j))
    (cofinal : ∀ x, M.IsOrdinal x → ∃ i, M.mem x (g i))
    (base_omega : ∃ b, base b = ω)
    (base_nat : ∀ x, M.mem x ω → ∃ b, base b = x) :
    ∃ (f : M.Domain → M.Domain) (κ : M.Domain)
      (h : {i // P.mem i θ} → {i // P.mem i θ}),
      Pe_d f ∧ M.IsOrdinal κ ∧ M.mem ω κ ∧ M.mem κ (f κ) ∧
      (∀ x, M.mem x κ → f x = x) ∧ (∀ b, f (base b) = base b) ∧
      (∀ i, P.SuccessorOf (h i).val i.val ∧ f (g i) = g (h i)) ∧
      (∀ x, M.IsOrdinal x → ∃ i, M.mem x (f (g i))) ∧
      ∀ (t : Wt_term_m (B ⊕ {i // P.mem i θ}) (St_label_m I ωP T)) {x y},
        St_term_native_d I (Sum.elim base g) a t x →
        St_term_native_d I (Sum.elim base (g ∘ h)) a t y → f x = y := by
  let K := ZF.modelsKP Z
  obtain ⟨h, next, preserves⟩ := sharp_em_index_successor_l indexKP limit
  obtain ⟨f, elem, read, fix, act⟩ :=
    sharp_relative_em_shift_l I Z.1 extP limit.1 a base g ind h preserves covers
  have advances (i : {i // P.mem i θ}) : M.mem (g i) (g (h i)) :=
    increasing i (h i) (next i).predecessor_mem
  obtain ⟨i, _⟩ := cofinal ω (hw.isOrdinal K)
  have moved : f (g i) ≠ g i := fun eq =>
    KP.mem_irrefl_d K _ ((act i).symm.trans eq ▸ advances i)
  obtain ⟨κ, ord, move, fixed⟩ := sharp_em_minimal_move_l K wf elem (ords i) moved
  have keep (x : M.Domain) : (∃ b, base b = x) → f x = x := by
    rintro ⟨b, rfl⟩
    exact fix b
  have critical : M.mem ω κ := by
    rcases KP.ordinal_trichotomy_l K (hw.isOrdinal K) ord with eq | lt | gt
    · have eq' : f κ = κ := eq ▸ keep ω base_omega
      exact (KP.mem_irrefl_d K _ (eq' ▸ move)).elim
    · exact lt
    · have eq' := keep κ (base_nat κ gt)
      exact (KP.mem_irrefl_d K _ (eq' ▸ move)).elim
  refine ⟨f, κ, h, elem, ord, critical, move, fixed, fix, fun j => ⟨next j, act j⟩, ?_, read⟩
  intro x ox
  obtain ⟨j, xj⟩ := cofinal x ox
  exact ⟨j, (act j).symm ▸ (ords (h j)).transitive (g j) (advances j) x xj⟩

/-- 在确由命名 EM 词项生成的背景上，直接调用有限后继锐锋的构造。 -/
theorem Sharp_pure_real_d.em_successor_l (Z : M.Models ZF) (wf : WellFounded M.mem)
    {ω C R H A T θ : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω C R H A)
    (hw : M.IsOmega ω) (limit : M.IsLimitOrdinal θ)
    {B : Type u} (base : B → M.Domain) (g : {i // M.mem i θ} → M.Domain)
    (ind : SharpRelativeIndiscernibles_d A base g)
    (covers : ∀ x : M.Domain,
      ∃ t : Wt_term_m (B ⊕ {i // M.mem i θ}) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T),
        St_term_native_d (kp_pair_l (ZF.modelsKP Z)) (Sum.elim base g) A t x)
    (ords : ∀ i, M.IsOrdinal (g i))
    (increasing : ∀ i j, M.mem i.val j.val → M.mem (g i) (g j))
    (cofinal : ∀ x, M.IsOrdinal x → ∃ i, M.mem x (g i))
    (base_omega : ∃ b, base b = ω)
    (base_nat : ∀ x, M.mem x ω → ∃ b, base b = x) :
    let L := ja_model_l Z A
    ∃ (κ : M.Domain) (j : L.Domain → L.Domain) (γ a : L.Domain),
      Pe_d j ∧ M.IsOrdinal κ ∧ M.mem ω κ ∧ γ.val = κ ∧
      M.mem γ.val (j γ).val ∧ j γ ≠ γ ∧
      (∀ x, M.mem x.val γ.val → j x = x) ∧
      a.val = A ∧ j a = a ∧
      (∀ x : L.Domain, M.mem x.val a.val ↔ M.mem x.val ω ∧
        Sharp_pure_bit_d (kp_pair_l (ZF.modelsKP Z)) ω C R H x.val) ∧
      ∀ {n} (p : LpExpandedFormula n), p.FreeClosed → ∀ ρ : Env L n,
        lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val A) ρ p ↔
          lp_expanded_satisfies_l (fun x : L.Domain => M.mem x.val A) (image_env_l j ρ) p := by
  let K := ZF.modelsKP Z
  obtain ⟨f, κ, _, elem, oκ, wκ, move, fixed, _, _, _, _⟩ :=
    sharp_relative_em_successor_l (kp_pair_l K) Z.1 Z wf hw limit K A base g ind covers
      ords increasing cofinal base_omega base_nat
  have full (s y : M.Domain) : M.mem y (id s) ↔ ∃ b, M.mem b s ∧ id b = y :=
    ⟨fun h => ⟨y, h, rfl⟩, fun ⟨b, hb, same⟩ => same ▸ hb⟩
  have cofinal_id (x : M.Domain) (ox : M.IsOrdinal x) : ∃ y, M.mem x (id y) := by
    obtain ⟨y, _, next⟩ := KP.ordinal_successor_l K ox
    exact ⟨y, next.predecessor_mem⟩
  obtain ⟨j, γ, a, ej, _, readκ, shift, ne, below, readA, keep, bits, expanded⟩ :=
    code.successor_embedding_l Z hw oκ wκ f Z elem id (fun _ _ h => h)
      full cofinal_id move fixed
  exact ⟨κ, j, γ, a, ej, oκ, wκ, readκ, shift, ne, below, readA, keep, bits, @expanded⟩

end YesMetaZFC.SetTheory.InnerModel
