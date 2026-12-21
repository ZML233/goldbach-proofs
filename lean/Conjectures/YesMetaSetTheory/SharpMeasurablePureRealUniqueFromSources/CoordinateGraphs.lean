import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.CoordinateMoves
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.CollapseShift
import YesMetaZFC.Model.SetTheory.EM.ElementaryShifts

/-! # Devlin §4.2 的逐坐标集合图与内部不可分辨性

混合壳逆坍缩将较早坐标送到较晚坐标，固定两端之外的坐标。
同一集合图固定下方的参数集和默认点，可用于内部公式的 EM 比较。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v
variable {M : Structure.{u}} {C : M.Domain} {hn : Nonempty {x // M.mem x C}}
variable {ι : Type v} {lt : ι → ι → Prop} {κ ω : M.Domain}
variable {γ : ((rt_model_l C hn)).Domain} {e : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain} {U : ι → M.Domain}

/-- 用原壳的最小序数识别坐标，用同一族的混合壳逆图比较内部真值。 -/
theoremₛ SharpDevlinTails_d.coordinate_shifts_with_shells_l (ZC : M.Models ZFC)
    (d : SharpDevlinTails_d ZC hn lt κ ω γ e U)
    (compare : ∀ p q : ι, p = q ∨ lt p q ∨ lt q p)
    (standard : Omega_std_d ω) {c R B u : M.Domain}
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c C R)
    (param : M.MemberSubset B γ.val) (default : M.mem u γ.val) :
    let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))
    ∃ s : ι → ((rt_model_l C hn)).Domain,
      (∀ p, M.IsOrdinal (s p).val ∧ M.mem γ.val (s p).val) ∧
      (∀ p q, lt p q → M.mem (s p).val (s q).val) ∧
      (∀ p, ∃ X, SharpOrdinalHull_d hn γ (U p) X ∧ M.mem (s p).val X ∧
        ∀ x, M.mem x X → M.mem x (s p).val → M.mem x γ.val) ∧
      ∀ H : M.Domain, (∀ x, M.mem x H ↔ ∃ p, (s p).val = x) →
        Mc_shift_d I ω c C B u H ∧ Mc_indiscernible_d I ω c C B u H := by
  let z := ZFC.models_zf_l ZC
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  have tr := jh_value_transitive_l (ZF.models_kpi_l z) d.layer
  obtain_dep ⟨s, ord, inc, shells, collapse⟩ := d.coordinate_uncollapses_with_shells_l ZC
  have precedes {p q : ι} (edge : M.mem (s p).val (s q).val) : lt p q := by
    rcases compare p q with eq | forward | backward
    · subst q
      exact (KP.mem_irrefl_d k _ edge).elim
    · exact forward
    · exact (KP.mem_irrefl_d k _ ((ord q).1.transitive _ edge _ (inc q p backward))).elim
  refine ⟨s, ord, inc, shells, ?_⟩
  intro H read
  have sub : M.MemberSubset H C := by
    intro x hx
    obtain_dep ⟨p, rfl⟩ := (read x).mp hx
    exact (s p).property
  have hOrd (x : M.Domain) (hx : M.mem x H) : M.IsOrdinal x := by
    obtain_dep ⟨p, rfl⟩ := (read x).mp hx
    exact (ord p).1
  have shift : Mc_shift_d I ω c C B u H := by
    intro x y hx hy xy
    obtain_dep ⟨p, rfl⟩ := (read x).mp hx
    obtain_dep ⟨q, rfl⟩ := (read y).mp hy
    obtain_dep ⟨X, F, shell, iso, j, elem, move, fixed, later, graph⟩ :=
      collapse p q (precedes xy)
    obtain_dep ⟨G, _, map, reverse⟩ :=
      sharp_uncollapse_smap_l z d.omega standard model tr shell.subset iso elem graph
    have entry (x : ((rt_model_l C hn)).Domain) : Rd_entry_d x.val (j x).val G := (reverse _ _).mpr (graph x)
    have point := entry (s p)
    rw [move] at point
    have low (x : M.Domain) (hx : M.mem x (s p).val) : Rd_entry_d x x G := by
      let v : ((rt_model_l C hn)).Domain := ⟨x, tr _ (s p).property x hx⟩
      have hit := entry v
      rw [fixed v hx] at hit
      exact hit
    have lift (x : M.Domain) (hx : M.mem x γ.val) : M.mem x (s p).val :=
      (ord p).1.transitive γ.val (ord p).2 x hx
    refine ⟨G, map, point, low u (lift u default), fun x hx => low x (lift x (param x hx)), ?_⟩
    intro x hx outside
    rcases outside with below | above
    · exact low x below
    · obtain_dep ⟨i, rfl⟩ := (read x).mp hx
      have hit := entry (s i)
      rw [later i (precedes above)] at hit
      exact hit
  exact ⟨shift, Mc_shift_d.indiscernible_l z d.omega model sub hOrd shift⟩

/-- 每个实际坐标值集都由混合壳的逆图证明内部不可分辨性。
    引理保留同一坐标族，供随后构造它在模型内的枚举与值集。 -/
theoremₛ SharpDevlinTails_d.coordinate_shifts_l (ZC : M.Models ZFC)
    (d : SharpDevlinTails_d ZC hn lt κ ω γ e U)
    (compare : ∀ p q : ι, p = q ∨ lt p q ∨ lt q p)
    (standard : Omega_std_d ω) {c R B u : M.Domain}
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c C R)
    (param : M.MemberSubset B γ.val) (default : M.mem u γ.val) :
    let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))
    ∃ s : ι → ((rt_model_l C hn)).Domain,
      (∀ p, M.IsOrdinal (s p).val ∧ M.mem γ.val (s p).val) ∧
      (∀ p q, lt p q → M.mem (s p).val (s q).val) ∧
      ∀ H : M.Domain, (∀ x, M.mem x H ↔ ∃ p, (s p).val = x) →
        Mc_shift_d I ω c C B u H ∧ Mc_indiscernible_d I ω c C B u H := by
  obtain_dep ⟨s, ord, inc, _, shifts⟩ :=
    d.coordinate_shifts_with_shells_l ZC compare standard model param default
  exact ⟨s, ord, inc, shifts⟩

end YesMetaZFC.SetTheory.InnerModel
