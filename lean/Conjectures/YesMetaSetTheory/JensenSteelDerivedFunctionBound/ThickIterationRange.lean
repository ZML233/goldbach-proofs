import Conjectures.YesMetaSetTheory.JensenSteelDerivedFunctionBound.ThickFilter

/-! # 延伸迭代映射的厚像

Jensen–Steel 4.23(3) 的序数步骤。用实际递增共尾图找到像集聚点的源端切口，
由限制图计算切口的共尾度，再用连续性证明该聚点属于像集。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin
open Definitional.Project Ideal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
variable (Z : M.Models ZF)
include Z

private theoremₛ js_cofinal_graph_prefix_l {j δ θ a b : M.Domain}
    (map : M.IsCofinalOrdinalSequence I j δ θ) (aδ : M.mem a δ)
    (limit : M.IsLimitOrdinal b)
    (below : ∀ x, M.mem x a → ∀ y, M.PairMember I x y j → M.mem y b)
    (cofinal : ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember I x z j ∧ M.mem y z) :
    M.HasCofinalOrdinalSequence I a b := by
  have δord := map.isIncreasing.1.1.1
  have sub : M.MemberSubset a δ := δord.transitive a aδ
  obtainₛ f, cut := ⟪j ↾ a⟫ using I
  have fn := cut.isSetFunctionFromTo map.isSetFunctionFromTo sub
  have ord : M.IsOrdinalValuedSequence I f a :=
    ⟨⟨δord.mem aδ, fn.1, fn.2.1⟩, fun x hx y xy =>
      limit.1.mem (below x hx y ((cut.2 x y).mp xy).2)⟩
  obtainₛ R, range := ⟪ranₛ(f)⟫ using I via fn
  have union : M.IsUnionOf b R := by
    intro y
    constructor
    · intro hy
      obtain ⟨x, z, hx, xz, yz⟩ := cofinal y hy
      exact ⟨z, (range z).mpr ⟨x, (cut.2 x z).mpr ⟨hx, xz⟩⟩, yz⟩
    · rintro ⟨z, hz, yz⟩
      obtain ⟨x, xz⟩ := (range z).mp hz
      obtain ⟨hx, edge⟩ := (cut.2 x z).mp xz
      exact limit.1.transitive z (below x hx z edge) y yz
  refine ⟨f, limit, ⟨ord, ?_⟩, ⟨limit.1, ord, R, range, union⟩, ?_⟩
  · intro x hx y hy xy s t xs yt
    exact map.isIncreasing.2 x (sub x hx) y (sub y hy) xy s t
      ((cut.2 x s).mp xs).2 ((cut.2 y t).mp yt).2
  · exact fun x hx y xy => below x hx y ((cut.2 x y).mp xy).2

/-- The exact image of a τ-club under a cofinal ordinal map is τ-club when
    the map is continuous at the points of the club of cofinality τ. -/
theoremₛ js_tau_club_image_l {j δ θ τ C : M.Domain}
    (map : M.IsCofinalOrdinalSequence I j δ θ) (club : Js_tau_club_d I δ τ C)
    (continuous : ∀ a b, M.mem a C → M.IsCofinality I τ a → M.PairMember I a b j →
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember I x z j ∧ M.mem y z) :
    ∃ D, Js_tau_club_d I θ τ D ∧
      ∀ y, M.mem y D ↔ M.mem y θ ∧ ∃ x, M.mem x C ∧ M.PairMember I x y j := by
  let K := ZF.modelsKP Z
  have δord := map.isIncreasing.1.1.1
  have θord := map.isLimitOrdinal.1
  have fn := map.isSetFunctionFromTo
  obtain ⟨R, range, union⟩ := map.isLimit.2.2
  obtainₛ D, image := ⟪b ∈ θ | ∃ a ∈ C, Formula.satisfies_orderedPairMem_iff(a,b,j)⟫ using I
  have reflect {x y a b} (xa : M.PairMember I x a j) (yb : M.PairMember I y b j)
      (ab : M.mem a b) : M.mem x y := by
    have xδ := fn.input_mem_of_pairMember xa
    have yδ := fn.input_mem_of_pairMember yb
    rcases δord.compare_eq_l Z.1 xδ yδ with eq | xy | yx
    · subst y
      have equal := fn.1.2 x a b xa yb
      subst b
      exact (KP.mem_irrefl_d K a ab).elim
    · exact xy
    · have ba := map.isIncreasing.2 y yδ x xδ yx b a yb xa
      exact (KP.mem_irrefl_d K b ((θord.mem (fn.output_mem_of_pairMember yb)).transitive
        a ab b ba)).elim
  refine ⟨D, ⟨fun b hb => ((image b).mp hb).1, ?_, ?_⟩, image⟩
  · intro b bθ
    obtain ⟨u, hu, bu⟩ := (union b).mp bθ
    obtain ⟨i, iu⟩ := (range u).mp hu
    obtain ⟨x, xC, ix⟩ := club.2.1 i (fn.input_mem_of_pairMember iu)
    obtain ⟨v, vθ, xv⟩ := fn.2.2 x (club.1 x xC)
    have uv := map.isIncreasing.2 i (fn.input_mem_of_pairMember iu) x (club.1 x xC)
      ix u v iu xv
    exact ⟨v, (image v).mpr ⟨vθ, x, xC, xv⟩, (θord.mem vθ).transitive u uv b bu⟩
  · intro b bθ bcf acc
    obtainₛ A, crossing := ⟪x ∈ δ | ∃ z, Formula.satisfies_orderedPairMem_iff(x,z,j) ∧
      (b = z ∨ b ∈ z)⟫ using I
    obtain ⟨v, vR, bv⟩ := (union b).mp bθ
    obtain ⟨i, iv⟩ := (range v).mp vR
    obtain ⟨a, ha, first⟩ := δord.least_eq_l Z.1 (fun x hx => ((crossing x).mp hx).1)
      ⟨i, (crossing i).mpr ⟨fn.input_mem_of_pairMember iv, v, iv, Or.inr bv⟩⟩
    obtain ⟨aδ, u, au, bu⟩ := (crossing a).mp ha
    have noCrossing {x} (xa : M.mem x a) (h : M.mem x A) : False := by
      rcases first x h with eq | ax
      · subst x
        exact KP.mem_irrefl_d K a xa
      · exact KP.mem_irrefl_d K a ((δord.mem aδ).transitive x xa a ax)
    have below {x z} (xa : M.mem x a) (xz : M.PairMember I x z j) : M.mem z b := by
      rcases θord.compare_eq_l Z.1 (fn.output_mem_of_pairMember xz) bθ with eq | zb | bz
      · exact (noCrossing xa ((crossing x).mpr
          ⟨fn.input_mem_of_pairMember xz, z, xz, Or.inl eq.symm⟩)).elim
      · exact zb
      · exact (noCrossing xa ((crossing x).mpr
          ⟨fn.input_mem_of_pairMember xz, z, xz, Or.inr bz⟩)).elim
    have source {y} (yb : M.mem y b) (yD : M.mem y D) :
        ∃ x, M.mem x a ∧ M.mem x C ∧ M.PairMember I x y j := by
      obtain ⟨_, x, xC, xy⟩ := (image y).mp yD
      have yu := bu.elim (fun eq => eq ▸ yb)
        (fun lt => (θord.mem (fn.output_mem_of_pairMember au)).transitive b lt y yb)
      exact ⟨x, reflect xy au yu, xC, xy⟩
    have sourceAcc : Oc_acc_d C a := by
      refine ⟨?_, ?_⟩
      · obtain ⟨y, yb, yD⟩ := acc.1
        obtain ⟨x, xa, xC, _⟩ := source yb yD
        exact ⟨x, xa, xC⟩
      · intro x xa
        obtain ⟨z, _, xz⟩ := fn.2.2 x (δord.transitive a aδ x xa)
        obtain ⟨y, yb, zy, yD⟩ := acc.2 z (below xa xz)
        obtain ⟨t, ta, tC, ty⟩ := source yb yD
        exact ⟨t, ta, reflect xz ty zy, tC⟩
    obtain ⟨_, bseq⟩ := bcf.hasCofinalSequence
    obtain ⟨g, initial⟩ := js_cofinal_graph_prefix_l I Z map aδ bseq.isLimitOrdinal
      (fun _ hx _ edge => below hx edge) (fun y yb => by
        obtain ⟨z, zb, yz, zD⟩ := acc.2 y yb
        obtain ⟨x, xa, _, xz⟩ := source zb zD
        exact ⟨x, z, xa, xz, yz⟩)
    obtain ⟨σ, acf⟩ := ZF.cofinality_exists_l I Z (sourceAcc.limit_l (δord.mem aδ))
    have nond : M.IsCofinalNondecreasingOrdinalSequence I g a b :=
      ⟨initial.isLimitOrdinal, ⟨initial.isIncreasing.1, fun x hx y hy xy s t xs yt =>
        Or.inr (initial.isIncreasing.2 x hx y hy xy s t xs yt)⟩,
        initial.isLimit, fun x hx y xy => initial.value_mem hx xy⟩
    have aτ : M.IsCofinality I τ a := (nond.cofinality_eq_lengthCofinality Z I acf bcf) ▸ acf
    have aC := club.2.2 a aδ aτ sourceAcc
    have exactValue : b = u := by
      rcases bu with eq | bu
      · exact eq
      · obtain ⟨x, y, xa, xy, by'⟩ := continuous a u aC aτ au b bu
        exact (KP.mem_irrefl_d K b ((θord.mem bθ).transitive y (below xa xy) b by')).elim
    exact (image b).mpr ⟨bθ, a, aC, exactValue.symm ▸ au⟩

/-- A continuous strong-thickness witness whose images meet the target
    critical-point condition gives a strong-thickness witness in the full range. -/
theoremₛ js_iteration_range_thick_l {j e X Y δ θ τ sourceAllowed targetAllowed C : M.Domain}
    (map : M.IsCofinalOrdinalSequence I j δ θ)
    (iteration : M.IsSetFunctionFromTo I e X Y)
    (agrees : ∀ a b, M.PairMember I a b j → M.PairMember I a b e)
    (strong : Js_strong_thick_d I δ τ sourceAllowed C)
    (continuous : ∀ a b, M.mem a C → M.IsCofinality I τ a → M.PairMember I a b j →
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember I x z j ∧ M.mem y z)
    (allowed : ∀ a b, M.mem a C → M.mem a sourceAllowed → M.PairMember I a b j →
      M.mem b targetAllowed) :
    ∃ ran, M.IsRangeOf I ran e ∧ Js_thick_d I Y θ τ targetAllowed ran := by
  obtain ⟨D, club, image⟩ := js_tau_club_image_l I Z map strong.1 continuous
  obtainₛ R, range := ⟪ranₛ(e)⟫ using I via iteration
  refine ⟨R, range, ⟨?_, D, ⟨club, ?_⟩, ?_⟩⟩
  · intro b hb
    obtain ⟨a, ab⟩ := (range b).mp hb
    exact iteration.output_mem_of_pairMember ab
  · intro b hb
    obtain ⟨_, a, aC, ab⟩ := (image b).mp hb
    exact allowed a b aC (strong.2 a aC) ab
  · intro b hb
    obtain ⟨_, a, _, ab⟩ := (image b).mp hb
    exact (range b).mpr ⟨a, agrees a b ab⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
