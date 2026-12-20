import Conjectures.YesMetaSetTheory.StackingShortUltrapowerFactor.ExtenderFirstFragment
import YesMetaZFC.SetTheory.InnerModel.Separation.Tuple

/-! # 零长度扩张子片段在目标层中的存在

零截取将每个被测集合送到空集。只要目标层含被测域、空集并对有限
rud 运算封闭，就能在该层形成整个实际片段。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

private theorem empty_fragment_in_closed_l (k : M.Models KP) {z D B F U : M.Domain}
    (fn : Fn0_d D B F) (empty : ∀ t, ¬ M.mem t z)
    (closed : Rd_closed_d U) (dU : M.mem D U) (zU : M.mem z U) :
    ∃ H, M.mem H U ∧ Je_fragment_d z F H := by
  obtain ⟨S, sU, pair⟩ := closed.exists_l k .pair zU zU zU
  have one t : M.mem t S ↔ t = z := (pair t).trans ⟨fun h => h.elim id id, Or.inl⟩
  obtain ⟨H, hU, prod⟩ := closed.exists_l k .prod dU sU dU
  refine ⟨H, hU, Je_fragment_d.of_entries_l k.1 ?_ ?_⟩
  · intro p hp
    obtain ⟨x, y, _, _, tag⟩ := (prod p).mp hp
    exact ⟨x, y, tag⟩
  · intro x y
    have entry : Rd_entry_d x y H ↔ M.mem x D ∧ y = z := by
      constructor
      · rintro ⟨p, tag, hp⟩
        obtain ⟨a, b, aD, bS, pair⟩ := (prod p).mp hp
        obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag pair
        exact ⟨aD, (one y).mp bS⟩
      · rintro ⟨xD, eq⟩
        subst y
        obtain ⟨p, tag⟩ := (kp_pair_l k).total x z
        exact ⟨p, tag, (prod p).mpr ⟨x, z, xD, (one z).mpr rfl, tag⟩⟩
    refine entry.trans ⟨?_, ?_⟩
    · rintro ⟨xD, rfl⟩
      obtain ⟨v, _, xv⟩ := fn.2.1 x xD
      exact ⟨v, xv, ra_cut_iff_l.mpr fun t =>
        iff_of_false (empty t) (fun h => empty t h.2)⟩
    · rintro ⟨v, xv, cut⟩
      exact ⟨(fn.bound_l xv).1, k.1.eq_of_same_members y z fun t =>
        iff_of_false (fun hy => empty t (((ra_cut_iff_l.mp cut) t).mp hy).2) (empty t)⟩

/-- 当零片段属于目标层时，最早缺失界或全长截取都具有非空支撑。 -/
theoremₛ je_first_missing_fragment_nonempty_l (k : M.Models KP)
    {S T κ lam P U D B F z : M.Domain}
    (length : M.IsOrdinal lam) (nonempty : ∃ ξ, M.mem ξ lam)
    (map : Fn0_d S T P)
    (imageFn : ∀ f g, Rd_entry_d f g P → Fn0_d κ κ f → Fn0_d lam lam g)
    (fn : Fn0_d D B F)
    (range : ∀ x y, Rd_entry_d x y F → M.MemberSubset y lam)
    (empty : ∀ t, ¬ M.mem t z)
    (closed : Rd_closed_d U) (dU : M.mem D U) (zU : M.mem z U) :
    ∃ α H, M.IsOrdinal α ∧ (∃ ξ, M.mem ξ α) ∧ Je_fragment_d α F H ∧
      ((α = lam ∧ H = F) ∨ Je_cutpoint_d S κ lam P α ∧ ¬ M.mem H U) ∧
      ∀ ξ, M.mem ξ α → Je_cutpoint_d S κ lam P ξ →
        ∃ G, M.mem G U ∧ Je_fragment_d ξ H G := by
  obtain ⟨α, H, ord, fragment, cut, earlier⟩ :=
    je_first_missing_fragment_l k (U := U) length map imageFn fn range
  refine ⟨α, H, ord, ?_, fragment, cut, earlier⟩
  rcases cut with ⟨eq, _⟩ | ⟨_, absent⟩
  · exact eq.symm ▸ nonempty
  · apply Classical.byContradiction
    intro none
    have eq : α = z := k.1.eq_of_same_members α z fun t =>
      iff_of_false (fun ht => none ⟨t, ht⟩) (empty t)
    obtain ⟨H₀, hU, zeroCut⟩ := empty_fragment_in_closed_l k fn empty closed dU zU
    have same := Je_fragment_d.unique_l k.1 zeroCut (eq ▸ fragment)
    exact absent (same ▸ hU)

end YesMetaZFC.SetTheory.InnerModel
