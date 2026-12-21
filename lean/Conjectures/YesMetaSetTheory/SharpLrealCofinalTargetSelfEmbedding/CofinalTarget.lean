import YesMetaZFC.Model.SetTheory.ProjectEmbedding
import YesMetaZFC.Model.SetTheory.TransitiveImage
import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax

/-! # 相对构造并类的背景嵌入与共尾回嵌 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

private theoremₛ sharp_lx_member_image_l (Z : M.Models ZF) (W : N.Models ZF)
    (f : M.Domain → N.Domain) (elem : Pe_d f) (S x : M.Domain) :
    La_d S x ↔ La_d (f S) (f x) := by
  let ρ : Env M 2 := ⟨Fin.cases S (fun _ => x), fun _ => S⟩
  let φ := la_m (.bound 0 : Term 2) (.bound 1)
  have source : Formula.satisfies ρ φ ↔ La_d S x :=
    la_sat_l (ZF.modelsKP Z) ρ (.bound 0) (.bound 1)
  have target : Formula.satisfies (image_env_l f ρ) φ ↔ La_d (f S) (f x) :=
    la_sat_l (ZF.modelsKP W) (image_env_l f ρ) (.bound 0) (.bound 1)
  exact source.symm.trans ((elem φ (la_m_freeClosed _ _ rfl rfl) ρ).trans target)

/-- 将背景嵌入限制到两侧实际的相对构造并类。 -/
theoremₛ sharp_lx_elementary_l (Z : M.Models ZF) (W : N.Models ZF)
    (f : M.Domain → N.Domain) (elem : Pe_d f) {S : M.Domain}
    (ts : M.TransitiveSet S) :
    ∃ j : (la_model_l S (ZF.models_kpi_l Z)).Domain →
        (la_model_l (f S) (ZF.models_kpi_l W)).Domain,
      Pe_d j ∧ ∀ x, (j x).val = f x.val := by
  let K := ZF.models_kpi_l Z
  let H := ZF.models_kpi_l W
  let L := la_model_l S K
  let ξ : Env M 1 := ⟨fun _ => S, fun _ => S⟩
  have transitive := elem (Formula.isTransitive (.newest : Term 1))
    (Formula.isTransitive_freeClosed _ rfl) ξ
  simp only [Formula.satisfies_isTransitive_iff] at transitive
  have tf : N.TransitiveSet (f S) := transitive.mp ts
  let j (x : L.Domain) : (la_model_l (f S) H).Domain :=
    ⟨f x.val, (sharp_lx_member_image_l Z W f elem S x.val).mp x.property⟩
  refine ⟨j, ?_, fun _ => rfl⟩
  intro n p cp ρ
  let s : Term (n + 1) := .newest
  let p₀ (i : Fin n) : Term (n + 1) := .bound i.succ
  let σ : Env M (n + 1) := (image_env_l (M := L) (N := M) Subtype.val ρ).push S
  have source := la_rel_sat_l K S ts p cp ρ σ s p₀ rfl (fun _ => rfl)
  have target := la_rel_sat_l H (f S) tf p cp (image_env_l j ρ)
    (image_env_l f σ) s p₀ rfl (fun _ => rfl)
  exact source.symm.trans ((elem (la_rel_m p s p₀)
    (la_rel_closed_l p cp s p₀ rfl (fun _ => rfl)) σ).trans target)

/-- 成员满且在序数上共尾的回嵌，在指定种子的实际相对并类上满射。 -/
theoremₛ sharp_lx_cofinal_inclusion_l (Z : M.Models ZF) (W : N.Models ZF)
    (b : N.Domain → M.Domain) (inj : Function.Injective b)
    (full : ∀ a y, M.mem y (b a) ↔ ∃ t, N.mem t a ∧ b t = y)
    (cofinal : ∀ a, M.IsOrdinal a → ∃ t, M.mem a (b t))
    {T : N.Domain} {S : M.Domain} (seed : b T = S) :
    ∃ k : (la_model_l T (ZF.models_kpi_l W)).Domain →
        (la_model_l S (ZF.models_kpi_l Z)).Domain,
      Pe_d k ∧ Function.Surjective k ∧ ∀ x, (k x).val = b x.val := by
  subst S
  let U := la_model_l T (ZF.models_kpi_l W)
  let L := la_model_l (b T) (ZF.models_kpi_l Z)
  have ordinal {a : N.Domain} : N.IsOrdinal a ↔ M.IsOrdinal (b a) :=
    KP.kp_ord_image_l (ZF.modelsKP W) (ZF.modelsKP Z) b inj full
  have image {x : N.Domain} (hx : La_d T x) : La_d (b T) (b x) := by
    obtain ⟨a, P, ⟨oa, lev⟩, hP⟩ := hx
    exact ⟨b a, b P, ⟨ordinal.mp oa, ja_value_image_l b inj full lev⟩,
      (KP.kp_mem_image_l b inj full).mpr hP⟩
  let k (x : U.Domain) : L.Domain := ⟨b x.val, image x.property⟩
  have onto : Function.Surjective k := by
    intro x
    obtain ⟨a, P, ⟨oa, lev⟩, hx⟩ := x.property
    obtain ⟨v, av⟩ := cofinal a oa
    obtain ⟨t, _, eq⟩ := (full v a).mp av
    subst a
    obtain ⟨Q, q⟩ := ja_value_exists_l T (ZF.models_kpi_l W) t
    have eQ : b Q = P := ja_value_unique_l (b T) (ZF.models_kpi_l Z)
      (ja_value_image_l b inj full q) lev
    obtain ⟨y, hy, ey⟩ := (full Q x.val).mp (eQ.symm ▸ hx)
    exact ⟨⟨y, t, Q, ⟨ordinal.mpr oa, q⟩, hy⟩, Subtype.ext ey⟩
  have mem (x y : U.Domain) : U.mem x y ↔ L.mem (k x) (k y) :=
    (KP.kp_mem_image_l b inj full).symm
  exact ⟨k, fun p _ ρ => formula_image_l k onto mem p ρ, onto, fun _ => rfl⟩

/-- 共尾回嵌把种子送回原种子时，背景复合图在整个相对构造并类上给出非平凡自嵌入。 -/
theoremₛ sharp_lx_background_self_l (Z : M.Models ZF) (W : N.Models ZF)
    (f : M.Domain → N.Domain) (elem : Pe_d f)
    (b : N.Domain → M.Domain) (inj : Function.Injective b)
    (full : ∀ a y, M.mem y (b a) ↔ ∃ t, N.mem t a ∧ b t = y)
    (cofinal : ∀ a, M.IsOrdinal a → ∃ t, M.mem a (b t))
    {S : M.Domain} (ts : M.TransitiveSet S)
    (seed : b (f S) = S)
    (moved : ∃ a, M.IsOrdinal a ∧ b (f a) ≠ a) :
    ∃ j : (la_model_l S (ZF.models_kpi_l Z)).Domain →
        (la_model_l S (ZF.models_kpi_l Z)).Domain,
      Pe_d j ∧ (∀ x, (j x).val = b (f x.val)) ∧
        ∃ a, M.IsOrdinal a.val ∧ j a ≠ a := by
  obtain ⟨j, ej, graphj⟩ := sharp_lx_elementary_l Z W f elem ts
  obtain ⟨i, ei, _, graphi⟩ := sharp_lx_cofinal_inclusion_l Z W b inj full cofinal seed
  let L := la_model_l S (ZF.models_kpi_l Z)
  let k (x : L.Domain) : L.Domain := i (j x)
  have graph (x : L.Domain) : (k x).val = b (f x.val) :=
    (graphi (j x)).trans (congrArg b (graphj x))
  obtain ⟨a, oa, ha⟩ := moved
  let a₀ : L.Domain := ⟨a, la_ordinal_l S (ZF.models_kpi_l Z) ts oa⟩
  refine ⟨k, ?_, graph, a₀, oa, fun he => ha ((graph a₀).symm.trans (congrArg Subtype.val he))⟩
  intro n p hp ρ
  exact (ej p hp ρ).trans (ei p hp (image_env_l j ρ))

end YesMetaZFC.SetTheory.InnerModel.Relative
