import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.HullExistence
import YesMetaZFC.SetTheory.Card.Cofinality.Basic

/-! # 锐锋坐标在实际凝聚坍塌中的序数共尾性 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

/-- 坐标在壳内的序数中严格共尾。序数谓词在背景模型中解释。 -/
def SharpHullCofinal_d (X H : M.Domain) : Prop :=
  ∀ x, M.mem x X → M.IsOrdinal x → ∃ y, M.mem y H ∧ M.mem x y

variable {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

/-- 壳中的序数谓词经初等包含与实际坍塌图传到传递值域。 -/
theoremₛ SharpOrdinalHull_d.collapse_ordinal_l (k : M.Models KP)
    {b : (rt_model_l C hn).Domain} {H X B F : M.Domain}
    (h : SharpOrdinalHull_d hn b H X) (trC : M.TransitiveSet C) (trB : M.TransitiveSet B)
    (iso : Mc_iso_d X B F) {x y : M.Domain} (edge : Rd_entry_d x y F) :
    M.IsOrdinal x ↔ M.IsOrdinal y := by
  let N := rt_model_l C hn
  let S := rt_model_l X h.nonempty
  let nb := iso.toMc_map_d.nonempty_l h.nonempty
  let T := rt_model_l B nb
  let incl : S.Domain → N.Domain := fun a => ⟨a.val, h.subset _ a.property⟩
  have bounds := iso.function.bound_l edge
  let ρ : Env S 1 := ⟨fun _ => ⟨x, bounds.1⟩, fun _ => ⟨x, bounds.1⟩⟩
  let τ : Env T 1 := ⟨fun _ => ⟨y, bounds.2⟩, fun _ => ⟨y, bounds.2⟩⟩
  let φ : Formula 1 1 := KP.ord0_m .newest
  have closed : φ.FreeClosed := KP.ord0_m_freeClosed _ rfl
  exact (sharp_layer_ordinal_l k trC hn (image_env_l incl ρ) .newest).symm.trans
    ((h.elementary_l φ closed ρ).symm.trans
      ((iso.toMc_map_d.formula_l h.nonempty nb φ closed ρ τ (fun _ => edge)).trans
        (sharp_layer_ordinal_l k trB nb τ .newest)))

/-- 复合原坐标图与实际 Mostowski 图。取坍塌层的序数截口，再用同一图
    双向搬运严格共尾性。 -/
theoremₛ SharpOrdinalHull_d.collapse_coordinates_l (Z : M.Models ZF)
    {α θ H E X : M.Domain} {b : (rt_model_l C hn).Domain}
    (h : SharpOrdinalHull_d hn b H X) (ord : M.IsOrdinal α) (layer : Jh_value_d α C)
    (lim : M.IsLimitOrdinal θ)
    (enum : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ β B F δ V G, J_d β B ∧ Mc_iso_d X B F ∧ M.IsOrdinal δ ∧
      (∀ x, M.mem x δ ↔ M.mem x B ∧ M.IsOrdinal x) ∧
      M.IsSetBijectionFromTo I G θ V ∧ M.IsIncreasingOrdinalSequence I G θ ∧
      (∀ i y, Rd_entry_d i y G ↔ ∃ x, Rd_entry_d i x E ∧ Rd_entry_d x y F) ∧
      (SharpHullCofinal_d X H ↔ M.IsCofinalSubset V δ) := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  obtain_dep ⟨β, B, F, level, iso, _⟩ := jc_condensation_l K ord layer
    (sharp_layer_sigma1_l h.nonempty hn h.subset h.elementary_l)
  have trB := jh_value_transitive_l K level.2
  have trC := jh_value_transitive_l K layer
  have ordinal {x y : M.Domain} (edge : Rd_entry_d x y F) : M.IsOrdinal x ↔ M.IsOrdinal y :=
    h.collapse_ordinal_l k trC trB iso edge
  let fe := enum.1.1
  let cf := (iso.bijection_l k).1.1
  have ex : M.IsSetFunctionFromTo I E θ X := ⟨fe.1, fe.2.1, fun i hi =>
    (fe.2.2 i hi).imp fun x hx => ⟨h.tail x hx.1, hx.2⟩⟩
  obtainₛ G, gf, graph := ⟪F ∘ E⟫ via ex, cf
  have read i y : Rd_entry_d i y G ↔ ∃ x, Rd_entry_d i x E ∧ Rd_entry_d x y F :=
    (graph i y).trans ⟨And.right, fun ⟨x, ix, xy⟩ => ⟨fe.input_mem_of_pairMember ix, x, ix, xy⟩⟩
  obtainₛ V, range := ⟪ranₛ(G)⟫
  have gV : M.IsSetFunctionFromTo I G θ V := ⟨gf.1, gf.2.1, fun i hi =>
    (gf.2.2 i hi).imp fun y hy => ⟨(range y).mpr ⟨i, hy.2⟩, hy.2⟩⟩
  have bij : M.IsSetBijectionFromTo I G θ V := by
    refine ⟨⟨gV, ?_⟩, fun y hy => ((range y).mp hy).imp fun i iy =>
      ⟨gV.input_mem_of_pairMember iy, iy⟩⟩
    intro i j y iy jy
    obtain_dep ⟨x, ix, xy⟩ := (read i y).mp iy
    obtain_dep ⟨w, jw, wy⟩ := (read j y).mp jy
    exact enum.1.2 i j x ix ((iso.injective x w y xy wy).symm ▸ jw)
  have ordG {i y : M.Domain} (iy : Rd_entry_d i y G) : M.IsOrdinal y := by
    obtain_dep ⟨x, ix, xy⟩ := (read i y).mp iy
    exact (ordinal xy).mp (inc.1.2 i (fe.input_mem_of_pairMember ix) x ix)
  have increasing : M.IsIncreasingOrdinalSequence I G θ := by
    refine ⟨⟨⟨lim.1, gf.1, gf.2.1⟩, fun _ _ _ iy => ordG iy⟩, ?_⟩
    intro i hi j hj ij y v iy jv
    obtain_dep ⟨x, ix, xy⟩ := (read i y).mp iy
    obtain_dep ⟨w, jw, wv⟩ := (read j v).mp jv
    exact (iso.member x w y v xy wv).mp (inc.2 i hi j hj ij x w ix jw)
  obtainₛ δ, cut := ⟪x ∈ B | Ord(x)⟫ via₀ k
  have trans : M.TransitiveSet δ := fun a ha x hx =>
    (cut x).mpr ⟨trB a ((cut a).mp ha).1 x hx, ((cut a).mp ha).2.mem hx⟩
  have ordδ := KP.ordinal_of_transitive_l k trans (fun a ha => ((cut a).mp ha).2)
  have sub : M.MemberSubset V δ := fun y hy => by
    obtain_dep ⟨i, iy⟩ := (range y).mp hy
    exact (cut y).mpr ⟨gf.output_mem_of_pairMember iy, ordG iy⟩
  refine ⟨β, B, F, δ, V, G, level, iso, ordδ, cut, bij, increasing, read, ?_⟩
  constructor
  · intro cofinal
    have above (a : M.Domain) (ha : M.mem a δ) : ∃ y, M.mem y V ∧ M.mem a y := by
      obtain_dep ⟨x, xa⟩ := iso.onto a ((cut a).mp ha).1
      obtain_dep ⟨w, wH, xw⟩ := cofinal x (iso.function.bound_l xa).1
        ((ordinal xa).mpr ((cut a).mp ha).2)
      obtain_dep ⟨i, _, iw⟩ := enum.2 w wH
      obtain_dep ⟨y, _, wy⟩ := cf.2.2 w (h.tail w wH)
      exact ⟨y, (range y).mpr ⟨i, (read i y).mpr ⟨w, iw, wy⟩⟩, (iso.member x w a y xa wy).mp xw⟩
    obtain_dep ⟨i, hi⟩ := lim.2.1
    obtain_dep ⟨y, hy, _⟩ := gV.2.2 i hi
    exact ⟨⟨ordδ, ⟨y, sub y hy⟩, fun a ha => (above a ha).imp fun v hv => ⟨sub v hv.1, hv.2⟩⟩,
      sub, fun a => ⟨above a, fun ⟨y, hy, ay⟩ => ordδ.transitive y (sub y hy) a ay⟩⟩
  · intro cofinal x hx ox
    obtain_dep ⟨a, ha, xa⟩ := cf.2.2 x hx
    obtain_dep ⟨y, hy, ay⟩ := (cofinal.2.2 a).mp ((cut a).mpr ⟨ha, (ordinal xa).mp ox⟩)
    obtain_dep ⟨i, iy⟩ := (range y).mp hy
    obtain_dep ⟨w, iw, wy⟩ := (read i y).mp iy
    exact ⟨w, fe.output_mem_of_pairMember iw, (iso.member x w a y xa wy).mpr ay⟩

end YesMetaZFC.SetTheory.InnerModel
