import Conjectures.YesMetaSetTheory.StackingFirstMissingFragmentShortLimitHeight.RegularCollapseFullLength
import Conjectures.YesMetaSetTheory.StackingFirstMissingFragmentShortLimitHeight.RegularCertificationFragment
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFibers
import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderFirstFragment

/-! # 原全长认证算子的最早缺失片段

在指定目标层中，由原被测域形成低于或等于临界点的截取图。原逆坍塌
固定临界点以下的序数，所以这些图正是全长算子的实际低段。最早缺失
片段因此超过临界点，并继承原全长算子的认证。 -/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)

private theoremₛ stacking_low_fragment_in_jensen_l
    {ω P T k κ ξ p t R S G D W V E₀ a : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) p P R) (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) t T S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω p t P T k) (fixed : ∀ ν, M.mem ν κ → Rd_entry_d ν ν k)
    (full : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) G D W) (restrict : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) G k D)
    (oa : M.IsOrdinal a) (lev : Ja_value_d E₀ a V) (dV : M.mem D V)
    (ξV : M.mem ξ V) (small : M.MemberSubset ξ κ) :
    ∃ H, M.mem H V ∧ Je_fragment_d ξ G H := by
  obtain_dep ⟨H, hV, fn, clip⟩ := ja_clip_l (ZFC.models_zf_l C) oa lev dV ξV
  have trace {x y z} (xy : Rd_entry_d x y G) :
      (∀ s, M.mem s z ↔ M.mem s ξ ∧ M.mem s x) ↔ Ra_cut_d ξ y z := by
    have xyk := ((restrict.2 x y).mp xy).2
    have point s (sξ : M.mem s ξ) : M.mem s x ↔ M.mem s y :=
      map.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hw src dst (fixed s (small s sξ)) xyk
    rw [ra_cut_iff_l]
    apply forall_congr'
    intro s
    exact iff_congr Iff.rfl ⟨fun ⟨sξ, sx⟩ => ⟨(point s sξ).mp sx, sξ⟩,
      fun ⟨sy, sξ⟩ => ⟨sξ, (point s sξ).mpr sy⟩⟩
  refine ⟨H, hV, Je_fragment_d.of_entries_l (ZFC.models_zf_l C).1 ?_ ?_⟩
  · intro q hq
    obtain_dep ⟨x, _, y, _, tag⟩ := fn.1 q hq
    exact ⟨x, y, tag⟩
  · intro x z
    refine (clip x z).trans ⟨?_, ?_⟩
    · rintro ⟨xD, xz⟩
      obtain_dep ⟨y, _, xy⟩ := full.2.2 x xD
      exact ⟨y, xy, (trace xy).mp xz⟩
    · rintro ⟨y, xy, yz⟩
      exact ⟨full.input_mem_of_pairMember xy, (trace xy).mpr yz⟩

/-- 以同一原逆坍塌在源栈上的限制判断切点。所得片段与全长算子及
    原局部算子相容，并保留所有更早切点处属于原目标载体的实际片段。 -/
theoremₛ stacking_regular_first_missing_collapse_fragment_l
    {ω θ P T k κ γ lam Stack E targetStack targetE p t R S F D U V E₀ a : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (wκ : M.mem ω κ)
    (lim : M.IsLimitOrdinal θ) (γθ : M.mem γ θ) (hT : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ T)
    (trP : M.TransitiveSet P) (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) p P R) (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) t T S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω p t P T k) (κγ : Rd_entry_d κ γ k)
    (fixed : ∀ ν, M.mem ν κ → Rd_entry_d ν ν k)
    (stackEdge : Rd_entry_d Stack targetStack k) (trStack : M.TransitiveSet Stack)
    (eEdge : Rd_entry_d E targetE k)
    (smallE : ∃ Q, M.TransitiveSet Q ∧ M.mem targetE Q ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Q γ)
    (closed : ∀ f, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) f ω P → M.mem f P)
    (largeTarget : ∃ B μ, M.IsPowerSetOf B γ ∧ M.mem μ θ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) B μ)
    (cert : Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ γ lam Stack E F)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F D U)
    (domain : ∀ x, M.mem x D ↔ M.mem x Stack ∧ M.MemberSubset x κ)
    (rows : ∀ x z, Rd_entry_d x z F ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
      ∃ y, Rd_entry_d x y k ∧ ∀ s, M.mem s z ↔ M.mem s y ∧ M.mem s lam)
    (oa : M.IsOrdinal a) (lev : Ja_value_d E₀ a V) (κV : M.mem κ V)
    (inside : M.mem D V ∨ M.mem Stack V) :
    ∃ G W j α H, M.IsPowerSetOf W γ ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) G D W ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) G k D ∧ Je_fragment_d lam G F ∧
      Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ γ γ Stack E G ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) j k Stack ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) j Stack T ∧
      Rd_entry_d κ γ j ∧ (∀ ν, M.mem ν κ → Rd_entry_d ν ν j) ∧
      M.IsOrdinal α ∧ M.mem κ α ∧ Je_fragment_d α G H ∧
      ((α = γ ∧ H = G) ∨ Je_cutpoint_d Stack κ γ j α ∧ ¬ M.mem H V) ∧
      Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ γ α Stack E H ∧
      (∀ x z, Rd_entry_d x z G ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
        ∃ y, Rd_entry_d x y j ∧ ∀ s, M.mem s z ↔ M.mem s y ∧ M.mem s γ) ∧
      (∀ x z, Rd_entry_d x z H ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
        ∃ y, Rd_entry_d x y j ∧ Ra_cut_d α y z) ∧
      ∀ ξ, M.mem ξ α → Je_cutpoint_d Stack κ γ j ξ →
        ∃ B, M.mem B V ∧ Je_fragment_d ξ H B := by
  have trT := ZF.h_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) hT
  have oγ := cert.2.1.isCardinal.1
  have moved := cert.2.2.2.2.1
  have oκ := oγ.mem moved
  have trV := ja_value_trans_l (ZF.models_kpi_l (ZFC.models_zf_l C)) lev
  have stackP : M.MemberSubset Stack P := trP Stack (map.1.1.input_mem_of_pairMember stackEdge)
  have κStack : M.mem κ Stack :=
    ((domain κ).mp (graph.input_mem_of_pairMember cert.2.2.2.2.2.1)).1
  obtain_dep ⟨G, W, power, full, restrict, oldCut, fullCert, actualRows⟩ :=
    stacking_regular_full_collapse_cert_l C wf hw wκ lim γθ hT trP src dst map κγ
      fixed stackEdge eEdge smallE closed largeTarget cert graph domain rows
  obtainₛ j, lift := ⟪k ↾ Stack⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
  have jFn := lift.isSetFunctionFromTo map.1.1 stackP
  have jInj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) j Stack T := ⟨jFn,
    fun x y z xz yz => map.1.2 x y z ((lift.2 x z).mp xz).2 ((lift.2 y z).mp yz).2⟩
  have fixJ ν (νκ : M.mem ν κ) : Rd_entry_d ν ν j :=
    (lift.2 ν ν).mpr ⟨trStack κ κStack ν νκ, fixed ν νκ⟩
  have imageFn f g (fg : Rd_entry_d f g j) (fn : Fn0_d κ κ f) : Fn0_d γ γ g :=
    (map.function_l (ZFC.models_zf_l C) hw trP trT src dst κγ κγ ((lift.2 f g).mp fg).2).mp fn
  have range x z (xz : Rd_entry_d x z G) : M.MemberSubset z γ :=
    (power z).mp (full.output_mem_of_pairMember xz)
  obtain_dep ⟨α, H, oα, frag, split, earlier⟩ := je_first_missing_fragment_l (ZF.modelsKP (ZFC.models_zf_l C)) (U := V)
    oγ (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l C)) jFn) imageFn (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l C)) full) range
  have dV : M.mem D V := by
    rcases inside with dV | stackV
    · exact dV
    · let φ : Delta0UnarySchema 1 := {
        code := closedₛ Formula.subset .newest (.bound 1)
        delta0 := deltaₛ .atom .. }
      let ρ : Env M 1 := ⟨fun _ => κ, fun _ => κ⟩
      obtain_dep ⟨B, bV, read⟩ := ja_separation_l (ZFC.models_zf_l C) oa lev stackV φ ρ (fun _ => κV)
      have sat x : φ.denote ρ x ↔ M.MemberSubset x κ := by
        simp only [φ, schema_read, Formula.satisfies_subset_iff] <;> rfl
      have eq := (ZFC.models_zf_l C).1.eq_of_same_members D B fun x =>
        (domain x).trans ((read x).trans (and_congr Iff.rfl (sat x))).symm
      exact eq.symm ▸ bV
  have inTarget {ξ B} (ξV : M.mem ξ V) (small : M.MemberSubset ξ κ)
      (fragment : Je_fragment_d ξ G B) : M.mem B V := by
    obtain_dep ⟨B₀, bV, low⟩ := stacking_low_fragment_in_jensen_l C hw src dst map fixed
      full restrict oa lev dV ξV small
    exact Je_fragment_d.unique_l (ZFC.models_zf_l C).1 low fragment ▸ bV
  have above : M.mem κ α := by
    rcases split with ⟨eq, _⟩ | ⟨_, absent⟩
    · exact eq.symm ▸ moved
    · rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l C)) oκ oα with eq | above | below
      · subst α
        exact (absent (inTarget κV (fun _ h => h) frag)).elim
      · exact above
      · exact (absent (inTarget (trV κ κV α below) (oκ.transitive α below) frag)).elim
  have bound : α = γ ∨ M.mem α γ := split.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1.1)
  obtain_dep ⟨H', shortFrag, shortCert⟩ := stacking_collapse_cert_2_2_truncate_l (ZFC.models_zf_l C) fullCert full bound
  have selectedCert : Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ γ α Stack E H :=
    Je_fragment_d.unique_l (ZFC.models_zf_l C).1 shortFrag frag ▸ shortCert
  have fullRows x z : Rd_entry_d x z G ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
      ∃ y, Rd_entry_d x y j ∧ ∀ s, M.mem s z ↔ M.mem s y ∧ M.mem s γ :=
    (actualRows x z).trans (and_congr_right fun xStack => and_congr_right fun _ =>
      exists_congr fun y => and_congr_left fun _ =>
        ⟨fun xy => (lift.2 x y).mpr ⟨xStack, xy⟩, fun xy => ((lift.2 x y).mp xy).2⟩)
  have sub : M.MemberSubset α γ := bound.elim
    (fun eq => eq ▸ fun _ h => h) (fun lt => oγ.transitive α lt)
  exact ⟨G, W, j, α, H, power, full, restrict, oldCut, fullCert, lift, jInj,
    (lift.2 κ γ).mpr ⟨κStack, κγ⟩, fixJ, oα, above, frag, split, selectedCert, fullRows,
    stacking_collapse_fragment_rows_l (ZFC.models_zf_l C) sub frag fullRows, earlier⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
