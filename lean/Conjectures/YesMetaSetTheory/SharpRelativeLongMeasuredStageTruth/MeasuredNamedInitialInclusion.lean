import Conjectures.YesMetaSetTheory.SharpFiniteMeasuredSuccessorReadback.MeasuredNamedTruth

/-! # The actual elementary inclusion into the first measured named layer -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u

variable {M : Structure.{u}} {Z : M.Models ZF} {ω κ U a : M.Domain}

/-- The ordinal height fixes the cumulative rank bound of the original Jensen layer. -/
theorem Sharp_relative_measured_source_m.rank_subset_l
    (source : Sharp_relative_measured_source_m Z ω κ U a) {V : M.Domain}
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) κ V) : M.MemberSubset source.X V := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain ⟨δ, product, _⟩ := ZF.ordinalMultiplication_existsUnique Z I ω source.index_ordinal
  have height := ja_height_l Z source.omega source.index_ordinal product source.layer
  have eq : δ = κ := Z.1.eq_of_same_members δ κ fun x => (height x).trans (source.height x).symm
  subst δ
  exact (ja_rank_bound_l Z source.omega source.index_ordinal product source.layer rank).1

namespace Sharp_relative_measured_window_m

variable {source : Sharp_relative_measured_source_m Z ω κ U a}
  (window : Sharp_relative_measured_window_m Z source)

/-- The critical point in the larger layer witnesses proper inclusion of the actual layers. -/
theorem source_in_target_l : M.mem source.X (window.image source.X) := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have live := ((window.height κ).mp window.critical_move).1
  have absent (h : M.mem κ source.X) : False :=
    KP.mem_irrefl_d k κ ((source.height κ).mpr ⟨h, source.limit.1⟩)
  rcases KP.ordinal_trichotomy_l k source.index_ordinal window.index with eq | before | after
  · have layerEq := ja_value_unique_l K (eq ▸ source.layer) window.layer
    exact (absent (layerEq.symm ▸ live)).elim
  · exact ja_value_mem_l K before source.layer window.layer
  · have sub : M.MemberSubset (window.image source.α) source.α :=
      source.index_ordinal.transitive _ after
    exact (absent (ja_value_mono_l K sub window.layer source.layer κ live)).elim

/-- The actual inclusion uses the unchanged underlying set of every element. -/
def source_inclusion_l {nx : Nonempty {x // M.mem x source.X}}
    {ny : Nonempty {x // M.mem x (window.image source.X)}}
    (x : (rt_model_l source.X nx).Domain) :
    (rt_model_l (window.image source.X) ny).Domain :=
  ⟨x.val, ja_value_trans_l (ZF.models_kpi_l Z) window.layer
    source.X window.source_in_target_l x.val x.property⟩

/-- Restricting the background Δ₀ map to the original set layers preserves every closed formula. -/
theorem local_map_elementary_l {nx : Nonempty {x // M.mem x source.X}}
    {ny : Nonempty {x // M.mem x (window.image source.X)}} :
    Pe_d (M := rt_model_l source.X nx) (N := rt_model_l (window.image source.X) ny)
      (window.local_map_l (nx := nx) (ny := ny)) := by
  intro n φ closed ρ
  let S := rt_model_l source.X nx
  let T := rt_model_l (window.image source.X) ny
  let e : S.Domain → T.Domain := window.local_map_l
  let σ : Env M (n + 1) := (image_env_l (M := S) (N := M) Subtype.val ρ).push source.X
  let τ := image_env_l window.image σ
  let t : Term (n + 1) := .newest
  let v (i : Fin n) : Term (n + 1) := .bound i.succ
  let ψ := lr_rel_m φ t v
  have cs := lr_rel_closed_l φ closed t v rfl (fun _ => rfl)
  have low := ja_value_trans_l (ZF.models_kpi_l Z) source.layer
  have high := ja_value_trans_l (ZF.models_kpi_l Z) window.layer
  have left := sc_relative_sat_l low nx φ closed ρ σ t v rfl (fun _ => rfl)
  have right := sc_relative_sat_l high ny φ closed (image_env_l e ρ) τ t v rfl (fun _ => rfl)
  exact left.symm.trans ((window.delta ψ cs (lr_rel_delta_l φ t v) σ).trans right)

end Sharp_relative_measured_window_m

variable (C : M.Models ZFC)

namespace Sharp_relative_measured_window_m

variable {source : Sharp_relative_measured_source_m (ZFC.models_zf_l C) ω κ U a}
  (window : Sharp_relative_measured_window_m (ZFC.models_zf_l C) source)

/-- The original diagonal itself fixes the whole source carrier pointwise. -/
theorem fixed_source_l (above : M.mem ω κ) (x : M.Domain) (hx : M.mem x source.X) :
    window.image x = x := by
  obtain ⟨V, rank⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (ZFC.models_zf_l C) source.limit.1
  obtain ⟨i, j, _, _, _, _, fixed, _, diagonal, _⟩ :=
    nu_normal_collapsed_diagonal_read_l C source.measure.ultra source.omega above source.limit.1
      source.measure.nonprincipal source.measure.complete source.measure.normal rank
  exact (Nu_diagonal_value_d.unique_l (window.diagonal x) (diagonal x)).trans
    (fixed x (source.rank_subset_l rank x hx))

/-- The actual inclusion is the elementary restriction of the same diagonal. -/
theorem source_inclusion_elementary_l (above : M.mem ω κ)
    {nx : Nonempty {x // M.mem x source.X}}
    {ny : Nonempty {x // M.mem x (window.image source.X)}} :
    Pe_d (M := rt_model_l source.X nx) (N := rt_model_l (window.image source.X) ny)
      (window.source_inclusion_l (nx := nx) (ny := ny)) := by
  have same : window.local_map_l (nx := nx) (ny := ny) = window.source_inclusion_l :=
    funext fun x => Subtype.ext (window.fixed_source_l C above x.val x.property)
  rw [← same]
  intro n φ closed ρ
  exact window.local_map_elementary_l (nx := nx) (ny := ny) φ closed ρ

/-- An arbitrary named formula keeps its truth at the original source coordinates in the target. -/
theorem source_inclusion_truth_l (above : M.mem ω κ)
    {nx : Nonempty {x // M.mem x source.X}}
    {ny : Nonempty {x // M.mem x (window.image source.X)}}
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed)
    (ρ : Env (rt_model_l source.X nx) n) :
    lp_expanded_satisfies_l (fun x : (rt_model_l source.X nx).Domain => M.mem x.val a) ρ p ↔
    lp_expanded_satisfies_l
      (fun x : (rt_model_l (window.image source.X) ny).Domain => M.mem x.val a)
      (image_env_l (window.source_inclusion_l (ny := ny)) ρ) p := by
  let S := rt_model_l source.X nx
  let T := rt_model_l (window.image source.X) ny
  let e : S.Domain → T.Domain := window.source_inclusion_l
  let name : S.Domain := ⟨a, source.name_mem⟩
  let t : Term (n + 1) := .newest
  let v (i : Fin n) : Term (n + 1) := .bound i.succ
  let q := sharp_named_formula_m p t v
  have cq := sharp_named_formula_closed_l p closed t v rfl (fun _ => rfl)
  have extS := rt_model_ext_l (ZFC.models_zf_l C).1 (ja_value_trans_l (ZF.models_kpi_l (ZFC.models_zf_l C)) source.layer) nx
  have extT := rt_model_ext_l (ZFC.models_zf_l C).1 (ja_value_trans_l (ZF.models_kpi_l (ZFC.models_zf_l C)) window.layer) ny
  have left := sharp_named_formula_sat_l extS p closed name t v (ρ.push name) ρ rfl (fun _ => rfl)
  have right := sharp_named_formula_sat_l extT p closed (e name) t v
    (image_env_l e (ρ.push name)) (image_env_l e ρ) rfl (fun _ => rfl)
  have moved := window.source_inclusion_elementary_l C above (nx := nx) (ny := ny) q cq (ρ.push name)
  exact left.symm.trans (moved.trans right)

/-- The original bit reads the entire unbounded query at the same old coordinates in the target. -/
theorem read_source_inclusion_l (above : M.mem ω κ)
    {nx : Nonempty {x // M.mem x source.X}}
    {ny : Nonempty {x // M.mem x (window.image source.X)}}
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed) :
    ∃ len q l F r num bit, Num_d n len ∧ Sformula_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω q l F r ∧
      Sc_num_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω q num ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) num len bit ∧ M.mem bit ω ∧
      ∀ g : Fin n → (rt_model_l source.X nx).Domain,
        (∀ i, M.mem (g i).val source.H) →
        (∀ i j, i < j → M.mem (g i).val (g j).val) →
        (M.mem bit source.D ↔ lp_expanded_satisfies_l
          (fun x : (rt_model_l (window.image source.X) ny).Domain => M.mem x.val a)
          (image_env_l (window.source_inclusion_l (ny := ny)) ⟨g, fun _ => ⟨a, source.name_mem⟩⟩) p) := by
  obtain ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat, read⟩ :=
    source.read_expanded_l (ZFC.models_zf_l C) (nx := nx) p closed
  refine ⟨len, q, l, F, r, num, bit, arity, form, number, pair, nat, ?_⟩
  intro g inH ordered
  exact (read g inH ordered).trans
    (window.source_inclusion_truth_l C above (nx := nx) (ny := ny) p closed
      ⟨g, fun _ => ⟨a, source.name_mem⟩⟩)

end Sharp_relative_measured_window_m
end YesMetaZFC.SetTheory.InnerModel
