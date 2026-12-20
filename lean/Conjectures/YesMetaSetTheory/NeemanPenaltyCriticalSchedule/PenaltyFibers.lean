import Conjectures.YesMetaSetTheory.IterationPenaltyRetreat

/-! # 惩罚前的相关阶段与最后一个原像

原像非空由满射给出，可由较大的背景阶段的原像界住。若一个纤维的上确界
尚不在纤维中，相关阶段的闭性与指标图的连续性把该上确界补入纤维。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 条件 (2)、(3) 关于源端极限点的两个部分。 -/
structure It_relevant_continuous_d (α S φ : M.Domain) : Prop where
  closed : ∀ t, M.mem t α → M.IsLimitOrdinal t →
    (∀ u, M.mem u t → ∃ v, M.mem v S ∧ M.mem v t ∧ M.mem u v) → M.mem t S
  continuous : ∀ t y, Rd_entry_d t y φ →
    (∀ u, M.mem u t → ∃ v, M.mem v S ∧ M.mem v t ∧ M.mem u v) →
    ∀ r, M.mem r y → ∃ v ζ, M.mem v t ∧ Rd_entry_d v ζ φ ∧ M.mem r ζ

/-- 每个背景阶段的纤维有最大元，且初段可以同时在两棵树的指标中读出。 -/
theoremₛ it_penalty_fiber_max_l {α θ S φ ξ}
    (oα : M.IsOrdinal α) (lθ : M.IsLimitOrdinal θ)
    (inside : M.MemberSubset S α)
    (indices : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) φ S θ)
    (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) φ S θ)
    (mono : ∀ i j x y, M.mem i j → Rd_entry_d i x φ → Rd_entry_d j y φ → x = y ∨ M.mem x y)
    (cont : It_relevant_continuous_d (M := M) α S φ) (hξ : M.mem ξ θ) :
    ∃ γ, M.mem γ S ∧ Rd_entry_d γ ξ φ ∧
      ∀ i y, Rd_entry_d i y φ → ((i = γ ∨ M.mem i γ) ↔ (y = ξ ∨ M.mem y ξ)) := by
  classical
  let K := ZF.modelsKP Z
  obtain_dep ⟨η, hη, ξη⟩ := lθ.2.2 ξ hξ
  obtain_dep ⟨j, hjS, jη⟩ := onto η hη
  have hj := inside j hjS
  have inSource {i y} (f : Rd_entry_d i y φ) : M.mem i α := inside i (indices.input_mem_of_pairMember f)
  have strictPreimage {i y j' y'} (f : Rd_entry_d i y φ) (g : Rd_entry_d j' y' φ)
      (lt : M.mem y y') : M.mem i j' := by
    rcases oα.compare_eq_l Z.1 (inSource f) (inSource g) with eq | lt' | gt
    · subst j'
      exact (KP.mem_irrefl_d K y ((indices.1.2 i y y' f g).symm ▸ lt)).elim
    · exact lt'
    · rcases mono j' i y' y gt g f with eq | back
      · exact (KP.mem_irrefl_d K y (eq ▸ lt)).elim
      · exact (KP.mem_irrefl_d K y' ((lθ.1.mem (indices.output_mem_of_pairMember g)).transitive y lt y' back)).elim
  obtainₛ F, fs := ⟪i ∈ S | rd_entry0_sat_l(i, ξ, φ)⟫
  obtainₛ γ, un := ⟪⋃ F⟫
  have fα i (hi : M.mem i F) := inside i ((fs i).mp hi).1
  have oγ := Structure.IsOrdinal.of_union K un (fun i hi => oα.mem (fα i hi))
  have γα : M.mem γ α := by
    apply KP.ordinal_mem_transitive_of_subset_l K oγ (oα.mem hj) _ oα.transitive hj
    intro u hu
    obtain_dep ⟨i, hi, ui⟩ := (un u).mp hu
    exact (oα.mem hj).transitive i (strictPreimage ((fs i).mp hi).2 jη ξη) u ui
  have leγ {i} (hi : M.mem i F) : i = γ ∨ M.mem i γ := by
    rcases oα.compare_eq_l Z.1 (fα i hi) γα with eq | lt | gt
    · exact Or.inl eq
    · exact Or.inr lt
    · exact (KP.mem_irrefl_d K γ ((un γ).mpr ⟨i, hi, gt⟩)).elim
  have γF : M.mem γ F := by
    apply Classical.byContradiction
    intro missing
    have allBelow {i} (hi : M.mem i F) : M.mem i γ :=
      (leγ hi).elim (fun eq => (missing (eq ▸ hi)).elim) id
    have cofinal u (hu : M.mem u γ) : ∃ v, M.mem v S ∧ M.mem v γ ∧ M.mem u v := by
      obtain_dep ⟨v, hv, uv⟩ := (un u).mp hu
      exact ⟨v, ((fs v).mp hv).1, allBelow hv, uv⟩
    obtain_dep ⟨i, hiS, iξ⟩ := onto ξ hξ
    have iγ := allBelow ((fs i).mpr ⟨hiS, iξ⟩)
    have limit : M.IsLimitOrdinal γ := ⟨oγ, ⟨i, iγ⟩, fun u hu => by
      obtain_dep ⟨v, _, vγ, uv⟩ := cofinal u hu
      exact ⟨v, vγ, uv⟩⟩
    have γS := cont.closed γ γα limit cofinal
    obtain_dep ⟨y, _, γy⟩ := indices.2.2 γ γS
    rcases mono i γ ξ y iγ iξ γy with eq | lt
    · exact missing ((fs γ).mpr ⟨γS, eq.symm ▸ γy⟩)
    · obtain_dep ⟨v, ζ, vγ, vζ, ξζ⟩ := cont.continuous γ y γy cofinal ξ lt
      obtain_dep ⟨w, hw, vw⟩ := (un v).mp vγ
      rcases mono v w ζ ξ vw vζ ((fs w).mp hw).2 with eq | gt
      · exact KP.mem_irrefl_d K ξ (eq ▸ ξζ)
      · exact KP.mem_irrefl_d K ζ ((lθ.1.mem (indices.output_mem_of_pairMember vζ)).transitive ξ ξζ ζ gt)
  obtain_dep ⟨γS, γξ⟩ := (fs γ).mp γF
  refine ⟨γ, γS, γξ, fun i y iy => ⟨?_, ?_⟩⟩
  · rintro (eq | iγ)
    · have iy' : Rd_entry_d γ y φ := eq ▸ iy
      exact Or.inl (indices.1.2 γ y ξ iy' γξ)
    · exact mono i γ y ξ iγ iy γξ
  · rintro (rfl | yξ)
    · exact leγ ((fs i).mpr ⟨indices.input_mem_of_pairMember iy, iy⟩)
    · exact Or.inr (strictPreimage iy γξ yξ)

/-- 构造罚则前的指标像上确界。该序数低于背景树的长度。 -/
theoremₛ it_penalty_image_bound_l {α θ S φ η}
    (oα : M.IsOrdinal α) (oθ : M.IsOrdinal θ) (hη : M.mem η α)
    (inside : M.MemberSubset S α)
    (cofinal : ∀ i, M.mem i α → ∃ j, M.mem j S ∧ (i = j ∨ M.mem i j))
    (indices : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) φ S θ)
    (mono : ∀ i j x y, M.mem i j → Rd_entry_d i x φ → Rd_entry_d j y φ → x = y ∨ M.mem x y) :
    ∃ s, M.mem s θ ∧
      ∀ x, M.mem x s ↔ ∃ i y, M.mem i η ∧ Rd_entry_d i y φ ∧ M.mem x y := by
  let K := ZF.modelsKP Z
  obtain_dep ⟨j, hj, ηj⟩ := cofinal η hη
  obtain_dep ⟨δ, δθ, jδ⟩ := indices.2.2 j hj
  obtainₛ F, fs := ⟪y ∈ θ | ∃ i ∈ η, rd_entry0_sat_l(i, y, φ)⟫
  obtainₛ s, un := ⟪⋃ F⟫
  have os := Structure.IsOrdinal.of_union K un (fun y hy => oθ.mem ((fs y).mp hy).1)
  have sub : M.MemberSubset s δ := by
    intro x hx
    obtain_dep ⟨y, hy, xy⟩ := (un x).mp hx
    obtain_dep ⟨_, i, iη, iy⟩ := (fs y).mp hy
    have ij := ηj.elim (fun eq => eq ▸ iη)
      (fun lt => (oα.mem (inside j hj)).transitive η lt i iη)
    exact (mono i j y δ ij iy jδ).elim (fun eq => eq ▸ xy) (fun lt => (oθ.mem δθ).transitive y lt x xy)
  refine ⟨s, KP.ordinal_mem_transitive_of_subset_l K os (oθ.mem δθ) sub oθ.transitive δθ, ?_⟩
  intro x
  exact (un x).trans ⟨
    fun ⟨y, hy, xy⟩ => by
      obtain_dep ⟨_, i, hi, iy⟩ := (fs y).mp hy
      exact ⟨i, y, hi, iy, xy⟩,
    fun ⟨i, y, hi, iy, xy⟩ => ⟨y, (fs y).mpr ⟨indices.output_mem_of_pairMember iy, i, hi, iy⟩, xy⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
