import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderFirstMissingCutpoint

/-! # 最早缺失片段的实际截取图

构造最早缺失处的截取图本身。更早的原切点在缩短后的图上给出同一个
片段，并且该片段属于原先给定的目标载体。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

private theorem je_fragment_function_l (k : M.Models KP) {ξ X Y F H : M.Domain}
    (fn : Fn0_d X Y F) (fragment : Je_fragment_d ξ F H) :
    ∃ R, Fn0_d X R H := by
  obtain ⟨R, range⟩ := rd_fun_exists_l k .range H H H
  have read (v : M.Domain) : M.mem v R ↔ ∃ x, Rd_entry_d x v H := range v
  obtain ⟨dom, _, unique⟩ := fragment.domain_l k fn
  refine ⟨R, ?_, ?_, ?_⟩
  · intro p pH
    obtain ⟨x, v, pair⟩ := fragment.rows_l pH
    have xv : Rd_entry_d x v H := ⟨p, pair, pH⟩
    exact ⟨x, (dom x).mpr ⟨v, xv⟩, v, (read v).mpr ⟨x, xv⟩, pair⟩
  · intro x xX
    obtain ⟨v, xv⟩ := (dom x).mp xX
    exact ⟨v, (read v).mpr ⟨x, xv⟩, xv⟩
  · exact fun x _ v _ w _ => unique x v w

private theorem je_fragment_full_length_l (ext : Extensional M)
    {lam X Y F : M.Domain} (fn : Fn0_d X Y F)
    (range : ∀ x y, Rd_entry_d x y F → M.MemberSubset y lam) :
    Je_fragment_d lam F F := by
  apply Je_fragment_d.of_entries_l ext
  · intro p pF
    obtain ⟨x, _, y, _, pair⟩ := fn.1 p pF
    exact ⟨x, y, pair⟩
  · intro x z
    constructor
    · intro xz
      exact ⟨z, xz, ra_cut_iff_l.mpr fun t =>
        ⟨fun tz => ⟨tz, range x z xz t tz⟩, And.left⟩⟩
    · rintro ⟨y, xy, cut⟩
      have same : y = z := ext.eq_of_same_members y z fun t =>
        ⟨fun ty => (ra_cut_iff_l.mp cut t).mpr ⟨ty, range x y xy t ty⟩,
          fun tz => ((ra_cut_iff_l.mp cut t).mp tz).1⟩
      exact same ▸ xy

/-- 原图的最早缺失处给出实际截取图，并在所有较早的原切点保留片段。 -/
theorem je_first_missing_fragment_l (k : M.Models KP)
    {S T κ lam P U X Y F : M.Domain}
    (length : M.IsOrdinal lam)
    (map : Fn0_d S T P)
    (imageFn : ∀ f g, Rd_entry_d f g P → Fn0_d κ κ f → Fn0_d lam lam g)
    (fn : Fn0_d X Y F)
    (range : ∀ x y, Rd_entry_d x y F → M.MemberSubset y lam) :
    ∃ α H, M.IsOrdinal α ∧ Je_fragment_d α F H ∧
      ((α = lam ∧ H = F) ∨ Je_cutpoint_d S κ lam P α ∧ ¬ M.mem H U) ∧
      ∀ ξ, M.mem ξ α → Je_cutpoint_d S κ lam P ξ →
        ∃ G, M.mem G U ∧ Je_fragment_d ξ H G := by
  obtain ⟨α, ord, cutoff, earlier⟩ :=
    je_first_missing_cutpoint_l k (U := U) length map imageFn fn
  obtain ⟨H, truncation⟩ := Je_fragment_d.exists_l k fn α
  obtain ⟨_, fnH⟩ := je_fragment_function_l k fn truncation
  refine ⟨α, H, ord, truncation, ?_, ?_⟩
  · rcases cutoff with eq | ⟨hc, G, short, nomem⟩
    · have full : Je_fragment_d α F F := eq.symm ▸ je_fragment_full_length_l k.1 fn range
      exact Or.inl ⟨eq, Je_fragment_d.unique_l k.1 truncation full⟩
    · have eq := Je_fragment_d.unique_l k.1 short truncation
      exact Or.inr ⟨hc, eq ▸ nomem⟩
  · intro ξ ξα hc
    obtain ⟨G, gU, original⟩ := earlier ξ ξα hc
    obtain ⟨R, inner⟩ := Je_fragment_d.exists_l k fnH ξ
    have indirect := Je_fragment_d.nested_l k (ord.transitive ξ ξα) truncation inner
    have eq := Je_fragment_d.unique_l k.1 indirect original
    exact ⟨G, gU, eq ▸ inner⟩

end YesMetaZFC.SetTheory.InnerModel
