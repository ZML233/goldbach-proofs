import Conjectures.YesMetaSetTheory.SharpMomegaOriginalExtenderFiniteFragments.ActiveExtenderAtom

/-! # 否定三元原子的正片段见证 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ momega_constant_test_l {X κ one : M.Domain}
    (cl : Rd_closed_d X) (κX : M.mem κ X) (oneX : M.mem one X) :
    ∃ g, M.mem g X ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) g ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) κ g := by
  obtain_dep ⟨O, oX, singleton⟩ := cl.exists_l (ZF.modelsKP Z) .pair oneX oneX oneX
  obtain_dep ⟨g, gX, product⟩ := ja_prod_l (ZF.modelsKP Z) cl κX oX
  have same {x : M.Domain} (hx : M.mem x O) : x = one := ((singleton x).mp hx).elim id id
  have oneO := (singleton one).mpr (.inl rfl)
  have fn : Fn0_d κ O g := by
    refine ⟨fun p hp => (product p).mp hp, ?_, ?_⟩
    · intro i hi
      obtain_dep ⟨p, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total i one
      exact ⟨one, oneO, p, pair, (product p).mpr ⟨i, hi, one, oneO, pair⟩⟩
    · intro i hi u hu v hv iu iv
      exact (same hu).trans (same hv).symm
  have map := fn0_function_l (ZF.modelsKP Z) fn
  exact ⟨g, gX, map.1, map.2.1⟩

/-- Mitchell–Steel 引理 2.1 中否定 `F` 的原子情形。
合法输入比较同一顶扩张子的唯一片段，坏输入使用同层常值测试的实际片段。 -/
theoremₛ sharp4MOmega_extender_atom_neg_witness_l
    {ω E P B α β μ X Y j κ k K R ξ L S₀ F zero one A g D' : M.Domain}
    (lim : M.IsLimitOrdinal α) (ob : M.IsOrdinal β) (ab : M.mem α β)
    (source : Ja_value_d E α X) (target : Ja_value_d E β Y)
    (sourceCode : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) E β) (height : Ra_height_d μ X) (μY : M.mem μ Y)
    (large : ∀ θ, M.mem θ μ → ∀ f, M.mem f Y → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f μ θ)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y B j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S₀ F) (family : Em_source_d ω κ L X F)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (oneX : M.mem one X) (oL : M.IsOrdinal L) (inside : M.MemberSubset L X)
    {δ : M.Domain} (δL : M.mem δ L) :
    ¬ Momega_extender_atom_d (ZF.modelsKP Z) ω κ L X F D' g ξ ↔
      ∃ D b φ, M.mem D X ∧ M.mem b X ∧ M.mem φ X ∧ Momega_extender_atom_d (ZF.modelsKP Z) ω κ L X F D b φ ∧
        ((¬ M.mem ξ L ∨ ¬ M.mem g X ∨ ¬ M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) g ∨ ¬ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) κ g) ∨
          (b = g ∧ φ = ξ ∧ D ≠ D')) := by
  have read := sharp4MOmega_extender_atom_neg_total_l Z (ξ := ξ) (g := g) (D' := D') lim ob ab
    source target sourceCode acceptable height μY large emb crit derived family active ne oneX oL inside
  refine read.trans ⟨?_, ?_⟩
  · rintro (invalid | ⟨D, dX, atom, diff⟩)
    · have closed := (ja_value_closed_l (ZF.models_kpi_l Z) lim.1 source).1
      obtain_dep ⟨b, bX, gfun, domain⟩ := momega_constant_test_l Z closed crit.source oneX
      have δX := inside δ δL
      obtain_dep ⟨D, dX, atom⟩ := sharp4MOmega_extender_atom_exists_l Z lim ob ab source target sourceCode
        acceptable height μY large emb crit derived family active ne oneX δX oL δL bX gfun domain
      exact ⟨D, b, δ, dX, bX, δX, atom, Or.inl invalid⟩
    · exact ⟨D, g, ξ, dX, atom.2.1, inside ξ atom.1, atom, Or.inr ⟨rfl, rfl, diff⟩⟩
  · rintro ⟨D, b, φ, dX, _, _, atom, reason⟩
    rcases reason with invalid | ⟨hb, hφ, diff⟩
    · exact Or.inl invalid
    · subst b
      subst φ
      exact Or.inr ⟨D, dX, atom, diff⟩

end YesMetaZFC.SetTheory.InnerModel
