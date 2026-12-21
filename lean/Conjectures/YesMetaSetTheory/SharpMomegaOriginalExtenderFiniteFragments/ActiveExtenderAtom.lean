import Conjectures.YesMetaSetTheory.SharpMomegaOriginalExtenderFiniteFragments.ActiveExtenderFragment

/-! # Mitchell–Steel 的三元主动原子

测试函数的定义域是原临界点。第三槽低于原扩张子长度，第一槽是同一原
扩张子在该函数值域上的实际片段。正负读回都使用这个片段与原始测度集合。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
/-- Mitchell–Steel §1 的三元关系 `F(D,g,ξ)`。 -/
set_predicate Momega_extender_atom_d / momega_extender_atom_m (ω κ L X F D g ξ) in M
    using k.1, (kp_pair_l k) :=
  ⟪ξ ∈ L ∧ g ∈ X ∧ ∃ C, fn0_sat_l(κ, C, g) ∧
    Formula.satisfies_isRange_iff(C, g) ∧ Momega_extender_fragment_d(ω, ξ, C, F, D)⟫

theoremₛ Momega_extender_atom_d.unique_l (k : M.Models KP)
    {ω κ L X F D D' g ξ : M.Domain}
    (atom : Momega_extender_atom_d k ω κ L X F D g ξ)
    (other : Momega_extender_atom_d k ω κ L X F D' g ξ) : D = D' := by
  obtain_dep ⟨_, _, C, _, range, fragment⟩ := atom
  obtain_dep ⟨_, _, C', _, range', fragment'⟩ := other
  have eq : C = C' := Structure.IsRangeOf.eq k.1 range range'
  subst C'
  exact fragment.unique_l k.1 fragment'

/-- 在实际查询域上，同一片段同时决定测度值与其否定。 -/
theoremₛ Momega_extender_atom_d.measure_l (k : M.Models KP)
    {ω κ L X F D g ξ n a i T : M.Domain}
    (atom : Momega_extender_atom_d k ω κ L X F D g ξ)
    (hn : M.mem n ω) (ha : Fn0_d n ξ a) (test : Rd_entry_d i T g) :
    Rd_entry_d a T D ↔ ∃ U, Rd_entry_d a U F ∧ M.mem T U := by
  obtain_dep ⟨_, _, C, _, range, fragment⟩ := atom
  have tC := (range T).mpr ⟨i, test⟩
  exact (fragment.entry_l k).trans
    ⟨fun read => read.2.2, fun hit => ⟨⟨n, hn, ha⟩, tC, hit⟩⟩

variable (Z : M.Models ZF)

/-- 对原层的任意临界点长函数，在原层中形成同一三元关系的首值。 -/
theoremₛ sharp4MOmega_extender_atom_exists_l
    {ω E P B α β μ X Y j κ k K R ξ L S₀ F zero one A g : M.Domain}
    (lim : M.IsLimitOrdinal α) (ob : M.IsOrdinal β) (ab : M.mem α β)
    (source : Ja_value_d E α X) (target : Ja_value_d E β Y)
    (sourceCode : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) E β) (height : Ra_height_d μ X) (μY : M.mem μ Y)
    (large : ∀ θ, M.mem θ μ → ∀ f, M.mem f Y → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f μ θ)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y B j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S₀ F) (family : Em_source_d ω κ L X F)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (oneX : M.mem one X) (ξX : M.mem ξ X) (oL : M.IsOrdinal L) (ξL : M.mem ξ L)
    (gX : M.mem g X) (gfun : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) g) (domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) κ g) :
    ∃ D, M.mem D X ∧ Momega_extender_atom_d (ZF.modelsKP Z) ω κ L X F D g ξ := by
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) lim.1 source).1
  obtain_dep ⟨C, cX, ran⟩ := cl.exists_l (ZF.modelsKP Z) .range gX gX gX
  have range : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) C g := ran
  have fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g κ C := by
    refine ⟨gfun, domain, fun i hi => ?_⟩
    obtain_dep ⟨T, edge⟩ := (domain i).mp hi
    exact ⟨T, (range T).mpr ⟨i, edge⟩, edge⟩
  have onto T (tC : M.mem T C) : ∃ i, M.mem i κ ∧ Rd_entry_d i T g := by
    obtain_dep ⟨i, edge⟩ := (range T).mp tC
    exact ⟨i, (domain i).mpr ⟨T, edge⟩, edge⟩
  obtain_dep ⟨D, dX, fragment⟩ := sharp4MOmega_extender_fragment_l Z lim ob ab source target
    sourceCode acceptable height μY large emb crit derived family active ne oneX ξX (oL.transitive ξ ξL)
    gX cX fn onto
  exact ⟨D, dX, ξL, gX, C, fn0_of_function_l (ZF.modelsKP Z) fn, range, fragment⟩

/-- Lemma 2.1 的合法输入处，否定主动原子由实际片段和首槽不等式读回。 -/
theoremₛ momega_extender_atom_neg_l (k : M.Models KP)
    {ω κ L X F D' g ξ : M.Domain}
    (existsFragment : ∃ D, M.mem D X ∧ Momega_extender_atom_d k ω κ L X F D g ξ) :
    ¬ Momega_extender_atom_d k ω κ L X F D' g ξ ↔
      ∃ D, M.mem D X ∧ Momega_extender_atom_d k ω κ L X F D g ξ ∧ D ≠ D' := by
  constructor
  · intro no
    obtain_dep ⟨D, dX, atom⟩ := existsFragment
    exact ⟨D, dX, atom, fun eq => no (eq ▸ atom)⟩
  · rintro ⟨D, _, atom, diff⟩ alt
    exact diff (atom.unique_l k alt)

/-- 不满足原论域条件的输入与合法输入处的错误片段都判为否定原子。 -/
theoremₛ sharp4MOmega_extender_atom_neg_total_l
    {ω E P B α β μ X Y j κ k K R ξ L S₀ F zero one A g D' : M.Domain}
    (lim : M.IsLimitOrdinal α) (ob : M.IsOrdinal β) (ab : M.mem α β)
    (source : Ja_value_d E α X) (target : Ja_value_d E β Y)
    (sourceCode : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) E β) (height : Ra_height_d μ X) (μY : M.mem μ Y)
    (large : ∀ θ, M.mem θ μ → ∀ f, M.mem f Y → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f μ θ)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y B j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S₀ F) (family : Em_source_d ω κ L X F)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (oneX : M.mem one X) (oL : M.IsOrdinal L) (inside : M.MemberSubset L X) :
    ¬ Momega_extender_atom_d (ZF.modelsKP Z) ω κ L X F D' g ξ ↔
      (¬ M.mem ξ L ∨ ¬ M.mem g X ∨ ¬ M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) g ∨ ¬ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) κ g) ∨
        ∃ D, M.mem D X ∧ Momega_extender_atom_d (ZF.modelsKP Z) ω κ L X F D g ξ ∧ D ≠ D' := by
  classical
  constructor
  · intro bad
    by_cases ξL : M.mem ξ L
    · by_cases gX : M.mem g X
      · by_cases gfun : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) g
        · by_cases domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) κ g
          · have existsFragment := sharp4MOmega_extender_atom_exists_l Z lim ob ab source target
              sourceCode acceptable height μY large emb crit derived family active ne oneX
              (inside ξ ξL) oL ξL gX gfun domain
            exact Or.inr ((momega_extender_atom_neg_l (ZF.modelsKP Z) existsFragment).mp bad)
          · exact Or.inl (Or.inr (Or.inr (Or.inr domain)))
        · exact Or.inl (Or.inr (Or.inr (Or.inl gfun)))
      · exact Or.inl (Or.inr (Or.inl gX))
    · exact Or.inl (Or.inl ξL)
  · rintro (invalid | ⟨D, _, atom, diff⟩) other
    · obtain_dep ⟨ξL, gX, C, fn, _, _⟩ := other
      have map := fn0_function_l (ZF.modelsKP Z) fn
      rcases invalid with badBound | badModel | badFunction | badDomain
      · exact badBound ξL
      · exact badModel gX
      · exact badFunction map.1
      · exact badDomain map.2.1
    · exact diff (atom.unique_l (ZF.modelsKP Z) other)

end YesMetaZFC.SetTheory.InnerModel
