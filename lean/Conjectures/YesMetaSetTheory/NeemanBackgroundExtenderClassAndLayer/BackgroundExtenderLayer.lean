import Conjectures.YesMetaSetTheory.NeemanBackgroundExtenderClassAndLayer.BackgroundExtenderClass
import Conjectures.YesMetaSetTheory.NeemanBackgroundExtenderClassAndLayer.ClassExpandedBounded

/-! # 原背景层在 Neeman §3 的并类中

从原层的传递性和序数高度读出扩张子记录的索引。由此识别同一个
Jensen 载体和实际谓词迹，并搬运该层上的有界扩张公式。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Neeman
open Definitional.Project Internal Stacking
universe u
variable {M : Structure.{u}} {n : Nat} {F : BinarySchema n} {ρ : Env M n}

/-- 已构造的载体在全序列类和原被动截取下给出同一 Jensen 层。
    原迹在全类内部存在，并在原层与全类之间读回有界扩张公式。 -/
theoremₛ Neeman_extender_prefixes_d.jensen_layer_l
    (family : Neeman_extender_prefixes_d F ρ) (Z : M.Models ZF)
    {a η b E X : M.Domain} (oa : M.IsOrdinal a) (ob : M.IsOrdinal b)
    (hE : F.denote ρ b E) (level : Ja_value_d E a X) (height : Ra_height_d η X)
    (ηb : M.MemberSubset η b) :
    ∃ P T, ∃ classLayer : Jp_value_d (neeman_extender_class_s F) ρ a X,
      Je_seq_passive_cut_d E η P ∧ Ja_value_d P a X ∧
      Ra_cut_d P X T ∧ Lp_d (neeman_extender_class_s F) ρ T ∧
      (∀ p, M.mem p T ↔ M.mem p X ∧ (neeman_extender_class_s F).denote ρ p) ∧
      ∀ (nx : Nonempty {x // M.mem x X}) {m : Nat} (f : LpExpandedFormula m),
        LpExpandedDelta0 f → ∀ θ : Env (rt_model_l X nx) m,
          let L := lp_model_l Z (neeman_extender_class_s F) ρ
          let e (x : (rt_model_l X nx).Domain) : L.Domain :=
            ⟨x.val, ⟨a, X, oa, classLayer, x.property⟩⟩
          lp_expanded_satisfies_l (fun x : (rt_model_l X nx).Domain => M.mem x.val T) θ f ↔
            lp_expanded_sat_l Z (neeman_extender_class_s F) ρ (image_env_l e θ) f := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let schema := neeman_extender_class_s F
  have tr := ja_value_trans_l K level
  have below {d D p : M.Domain} (od : M.IsOrdinal d) (hD : F.denote ρ d D)
      (hp : M.mem p X) (h : M.mem p D) : Je_seq_index_below_d p η := by
    obtain_dep ⟨i, x, y, oi, row⟩ := family.indexed od hD p h
    have iX : M.mem i X := by
      obtain_dep ⟨_, _, outer⟩ := row
      exact (outer.mem_l M tr hp).1
    exact ⟨i, (height i).mpr ⟨iX, oi⟩, x, y, row⟩
  obtain ⟨P, cut, readP⟩ := family.passive_cut_l Z ob hE ηb
  have pLevel : Ja_value_d P a X :=
    ja_value_congr_l K oa level (fun p hp =>
      ⟨fun h => (cut p).mpr ⟨h, below ob hE hp h⟩, fun h => ((cut p).mp h).1⟩)
  have localMark (p : M.Domain) (hp : M.mem p X) : M.mem p P ↔ schema.denote ρ p := by
    refine (readP p).trans ⟨And.left, fun h => ⟨h, ?_⟩⟩
    obtain ⟨d, D, od, hD, inD⟩ := (neeman_extender_class_sat_l k F ρ p).mp h
    exact below od hD hp inD
  have classLayer : Jp_value_d schema ρ a X := ⟨P, pLevel, localMark⟩
  obtain ⟨s, os, asucc⟩ := KP.ordinal_successor_l k oa
  obtain ⟨W, hW⟩ := jp_value_exists_l Z schema ρ os
  obtain_dep ⟨D, step, _⟩ := jp_successor_l K oa asucc classLayer hW
  have inClass : Lp_d schema ρ X := ⟨s, W, os, hW, (ja_step_spec_l K step).2.2⟩
  obtain_dep ⟨T, inClassT, trace⟩ := lp_predicate_trace_l K inClass
  have pTrace : Ra_cut_d P X T := ra_cut_iff_l.mpr fun p =>
    (trace p).trans (and_congr_right fun hp => (localMark p hp).symm)
  refine ⟨P, T, classLayer, cut, pLevel, pTrace, inClassT, trace, ?_⟩
  intro nx m f bounded θ
  let A := rt_model_l X nx
  let L := lp_model_l Z schema ρ
  let e (x : A.Domain) : L.Domain := ⟨x.val, ⟨a, X, oa, classLayer, x.property⟩⟩
  let R (x : A.Domain) := M.mem x.val T
  let Q (x : L.Domain) := schema.denote ρ x.val
  change lp_expanded_satisfies_l R θ f ↔ lp_expanded_satisfies_l Q (image_env_l e θ) f
  have marks (x : A.Domain) : R x ↔ Q (e x) :=
    (trace x.val).trans (and_iff_right x.property)
  let C := lp_predicate_expansion_l A R
  let D := lp_predicate_expansion_l L Q
  have inj : Function.Injective e := by
    intro x y same
    apply Subtype.ext
    exact congrArg (fun z : L.Domain => z.val) same
  have full (x : C.Domain) (y : D.Domain) :
      D.mem y (e x) ↔ ∃ z, C.mem z x ∧ e z = y := by
    constructor
    · intro hy
      rcases hy with hy | ⟨equal, mark⟩
      · exact ⟨⟨y.val, tr x.val x.property y.val hy⟩, Or.inl hy, Subtype.ext rfl⟩
      · have same : y = e x := equal
        subst y
        exact ⟨x, Or.inr ⟨rfl, (marks x).mpr mark⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      rcases hz with hz | ⟨equal, mark⟩
      · exact Or.inl hz
      · exact Or.inr ⟨congrArg e equal, (marks z).mp mark⟩
  have asymmA (x y : A.Domain) (h : A.mem x y) : ¬ A.mem y x :=
    lp_mem_asymm_l Z (x := x.val) (y := y.val) h
  have asymmL (x y : L.Domain) (h : L.mem x y) : ¬ L.mem y x :=
    lp_mem_asymm_l Z (x := x.val) (y := y.val) h
  obtain ⟨g, dg, read⟩ := lp_expanded_bounded_encoding_l bounded
  have moved := delta0_image_l (M := C) (N := D) e inj full dg (lp_expanded_diagonal_env_l R θ)
  exact (read A R asymmA (rt_model_ext_l Z.1 tr nx) θ).symm.trans
    (moved.trans (read L Q asymmL (lp_model_zf_l Z (φ := schema) (ρ := ρ)).1 (image_env_l e θ)))

end YesMetaZFC.SetTheory.InnerModel.Neeman
