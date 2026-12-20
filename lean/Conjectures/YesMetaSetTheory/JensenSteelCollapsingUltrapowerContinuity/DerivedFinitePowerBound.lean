import Conjectures.YesMetaSetTheory.JensenSteelDerivedFunctionBound.CollapsingUltrapowerBound

/-! # 派生有限幂分量对序数代表函数的有界性

先在施加源中分离严格尾集，再沿有限幂子集包含将它送到派生测度的源。
有限幂字母表 μ 可以与原嵌入的临界点 κ 不同。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Claim 5.12 中同一实际派生分量的严格上界。源内分离和有限幂子集
    包含给出严格尾集的容许性。 -/
theoremₛ js_derived_finite_power_bound_l
    {ω μ μ' K X R N V A B π κ κ' L slots F ν γ n a D U f : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (Ntrans : M.TransitiveSet N) (Vtrans : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V B π) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) N π κ κ')
    (πμ : Rd_entry_d μ μ' π) (supports : M.MemberSubset L μ')
    (slotV : M.MemberSubset slots V) (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) π μ L slots F)
    (algebra : Sc_algebra_d N) (rud : Rd_closed_d N) (closed : Ec_closed_d ν N)
    (νκ : M.mem ν κ) (agree : Ea_subset_d ω μ X N)
    (cf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν γ) (γX : M.mem γ X)
    (hn : M.mem n ω) (ha : Fn0_d n L a) (space : Ep_space_d μ n D)
    (aU : Rd_entry_d a U F) (hf : M.mem f X) (fn : Fn0_d D γ f) :
    ∃ b, M.mem b γ ∧ ∃ C, M.mem C U ∧
      ∀ x y, M.mem x C → Rd_entry_d x y f → M.mem y b := by
  obtain ⟨aSlot, m, E, hm, hE, measure⟩ := (derived.2.2 a U).mp aU
  have sameLength := hm.domain_eq_l Z.1 ha
  subst m
  have sameSpace := Z.1.eq_of_same_members E D (fun s => (hE s).trans (space s).symm)
  subst E
  have map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N V := by
    obtain ⟨_, _, _, _, _, _, hj⟩ := emb
    exact hj.1.1
  have DX := source.space_mem_l Z hn space
  have DN := agree n D D hn space (fun _ h => h) DX
  obtain ⟨D', _, DD'⟩ := map.2.2 D DN
  have ωκ := ed_critical_omega_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega emb Ntrans Vtrans crit
  have nκ := crit.ordinal.transitive ω ωκ n hn
  have seed := es_seed_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega emb Ntrans Vtrans (crit.fixed n nκ) πμ DD'
    space supports (slotV a aSlot) ha
  obtain ⟨P, U', field, decisions, ultra⟩ :=
    ed_source_ultrafilter_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega emb Ntrans Vtrans rud DD' seed
  have sameMeasure := ed_filter_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 decisions measure
  subst U'
  have admissible b (hb : M.mem b γ) : ∃ T, M.mem T P ∧ Js_value_tail_d D γ f b T := by
    let φ : UnarySchema 3 := {
      code := closedₛ Formula.existsMem (.bound 2)
        (.conj (rd_entry0_m (.bound 1) .newest (.bound 2)) (.mem (.bound 4) .newest)) }
    let ρ : Env M 3 := ⟨fun i => [f, γ, b].get i, fun _ => b⟩
    have read x : φ.denote ρ x ↔ ∃ y, M.mem y γ ∧ Rd_entry_d x y f ∧ M.mem b y := by
      simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
        rd_entry0_sat_l Z.1, Formula.satisfies_mem_iff]
      rfl
    obtain ⟨c, code⟩ := source.code
    obtain ⟨T, TX, t⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive code source.theory
      φ (by
        simp only [schema_read, φ]
        exact .existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..)))
      ρ (Fin.cases hf (Fin.cases γX (Fin.cases (source.transitive γ γX b hb) (fun i => Fin.elim0 i)))) DX
    have sub : M.MemberSubset T D := fun x hx => ((t x).mp hx).1
    exact ⟨T, (field T).mpr ⟨agree n D T hn space sub TX, sub⟩,
      fun x => (t x).trans (and_congr_right fun _ => read x)⟩
  exact js_derived_function_bounded_l Z source.omega Ntrans Vtrans emb algebra closed
    (crit.fixed ν νκ) (fun i hi => crit.fixed i (crit.ordinal.transitive ν νκ i hi))
    DD' seed measure ultra cf fn admissible

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
