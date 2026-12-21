import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.BlueprintRowImage
import Conjectures.YesMetaSetTheory.SharpEmPureFormulaRowQueries.BlueprintQueryPlace

/-! # 原递增列的有限前缀及原项支撑上的赋值 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (ZM : M.Models ZF) (ZN : N.Models ZF)
  (e : M.Domain → N.Domain) (inj : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)

include ZM ZN inj full

/-- Recover the finite assignment with values in the shared source. The whole
enumeration belongs to the outer model. The exact support determines the domain. -/
theoremₛ bl_row_assignment_image_l
    {ω α X B₀ A o p w v d h n m m' : M.Domain} {θ E H : N.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (ord : M.IsOrdinal α)
    (abc : Ep_alphabet_d α B₀ A o p)
    (word : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZM)) w m A) (word' : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZM)) v m' A)
    (support : Bl_query_support_d (kp_pair_l (ZF.modelsKP ZM)) α p w v d h) (nw : M.mem n ω) (dn : M.mem d n)
    (sub : N.MemberSubset H (e X)) (cover : N.MemberSubset (e ω) θ)
    (en : N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZN)) E θ H) (inc : N.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP ZN)) E θ) :
    ∃ Q s f, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZM)) s n X ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZM)) f Q X ∧
      Bl_query_place_d h s f ∧ Bl_covers_d p w f ∧ Bl_covers_d p v f ∧
      Fn0_d (e n) H (e s) ∧ N.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP ZN)) (e s) (e n) ∧
      Bl_place_d ZN H (e f) ∧ Bl_covers_d (e p) (e w) (e f) ∧ Bl_covers_d (e p) (e v) (e f) := by
  have chart := fn0_function_l (ZF.modelsKP ZM) support.1
  have ordered := support.2.1
  have nω := (image_member_l e inj full).mpr nw
  have nθ : N.MemberSubset (e n) θ := fun x hx => cover x (hw'.transitive (ZF.modelsKP ZN) (e n) nω x hx)
  obtain_dep ⟨P, s₀, _, inside, _, bij, si⟩ :=
    bp_initial_exists_l (kp_pair_l (ZF.modelsKP ZN)) ZN (hw'.members_areOrdinals (ZF.modelsKP ZN) (e n) nω) nθ en inc
  have sH := bij.1.1.mono_target_l (kp_pair_l (ZF.modelsKP ZN)) inside
  obtain_dep ⟨k, s, _, sf₀, kn, ss⟩ :=
    image_finite_function_pull_l ZM ZN e inj full hw hw' nω (sH.mono_target_l (kp_pair_l (ZF.modelsKP ZN)) sub)
  have sf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZM)) s n X := inj kn ▸ sf₀
  have movedS : N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZN)) (e s) (e n) H := ss.symm ▸ sH
  have movedInc : N.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP ZN)) (e s) (e n) := ss.symm ▸ si
  have ordn := hw.members_areOrdinals (ZF.modelsKP ZM) n nw
  have sameIndex {i j a : M.Domain} (ia : Rd_entry_d i a h) (ja : Rd_entry_d j a h) : i = j := by
    have id := chart.input_mem_of_pairMember ia
    have jd := chart.input_mem_of_pairMember ja
    rcases ordered.1.1.1.wellOrder.linear.compare i id j jd with eq | lt | gt
    · exact ZM.1.eq_of_same_members i j eq
    · exact (KP.mem_irrefl_d (ZF.modelsKP ZM) a (ordered.2 i id j jd lt a a ia ja)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP ZM) a (ordered.2 j jd i id gt a a ja ia)).elim
  obtainₛ Q, range := ⟪ranₛ(h)⟫ via chart
  obtainₛ f, ff, spec := ⟪a ∈ Q ↦ x ∈ X | ∃ j, Rd_entry_d(j, a, h) ∧ Rd_entry_d(j, x, s)⟫ using (kp_pair_l (ZF.modelsKP ZM))
  case total =>
    intro a ha
    obtain_dep ⟨j, ja⟩ := (range a).mp ha
    have jn := ordn.transitive d dn j (chart.input_mem_of_pairMember ja)
    obtain_dep ⟨x, _, jx⟩ := sf.2.2 j jn
    exact ⟨x, j, ja, jx⟩
  case unique =>
    intro a _ x y hx hy
    obtain_dep ⟨j, ja, jx⟩ := hx
    obtain_dep ⟨k, ka, ky⟩ := hy
    exact sf.1.2 j x y jx (sameIndex ka ja ▸ ky)
  case bound =>
    rintro _ x _ ⟨_, _, jx⟩
    exact sf.output_mem_of_pairMember jx
  have read (a x : M.Domain) : Rd_entry_d a x f ↔ ∃ j, Rd_entry_d j a h ∧ Rd_entry_d j x s :=
    (spec a x).trans ⟨And.right, fun ⟨j, ja, jx⟩ => ⟨(range a).mpr ⟨j, ja⟩, j, ja, jx⟩⟩
  have place : Bl_query_place_d h s f := by
    intro j a ja x
    exact ⟨fun jx => (read a x).mpr ⟨j, ja, jx⟩,
      fun ax => ((read a x).mp ax).elim fun k hk => sameIndex hk.1 ja ▸ hk.2⟩
  have covered (a : M.Domain) (ha : Bl_uses_d p w a ∨ Bl_uses_d p v a) : ∃ x, Rd_entry_d a x f := by
    obtain_dep ⟨j, ja⟩ := (support.2.2 a).mpr ha
    obtain_dep ⟨x, _, jx⟩ := sf.2.2 j (ordn.transitive d dn j (chart.input_mem_of_pairMember ja))
    exact ⟨x, (read a x).mpr ⟨j, ja, jx⟩⟩
  have entry := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP ZM)) ZN.1
  have movedCover {t q : M.Domain} (tf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZM)) t q A)
      (cov : Bl_covers_d p t f) : Bl_covers_d (e p) (e t) (e f) := by
    rintro a ⟨i, b, ib, ba⟩
    obtain_dep ⟨j, b₀, jb, rfl, rfl⟩ := (image_entries_l e full tf.1.1 i b).mp ib
    rcases (abc.read b₀).mp (tf.output_mem_of_pairMember jb) with ⟨x, _, fixed⟩ | ⟨a₀, _, tag⟩
    · exact (abc.distinct (inj (kpair_injective_l N (image_kpair_l e full fixed) ba).1)).elim
    · have eqa := (kpair_injective_l N (image_kpair_l e full tag) ba).2
      obtain_dep ⟨x, ax⟩ := cov a₀ ⟨j, b₀, jb, tag⟩
      exact ⟨e x, eqa ▸ (entry a₀ x f).mp ax⟩
  have movedF := image_function_l (hEN := ZN.1) (hPN := KP.exists_pair (ZF.modelsKP ZN)) e inj full ff
  have target {a x : N.Domain} (ax : Rd_entry_d a x (e f)) : N.mem x H := by
    obtain_dep ⟨a₀, x₀, ax₀, _, rfl⟩ := (image_entries_l e full ff.1.1 a x).mp ax
    obtain_dep ⟨j, _, jx⟩ := (read a₀ x₀).mp ax₀
    exact movedS.output_mem_of_pairMember ((entry j x₀ s).mp jx)
  have placement : Bl_place_d ZN H (e f) := by
    refine ⟨⟨e Q, ⟨movedF.1, movedF.2.1, fun a ha =>
      (movedF.2.2 a ha).imp (fun _ h => ⟨target h.2, h.2⟩)⟩⟩, ?_⟩
    intro a b x y ab ax by₀
    obtain_dep ⟨a₀, x₀, ax₀, rfl, rfl⟩ := (image_entries_l e full ff.1.1 a x).mp ax
    obtain_dep ⟨b₀, y₀, by₁, rfl, rfl⟩ := (image_entries_l e full ff.1.1 b y).mp by₀
    obtain_dep ⟨j, ja, jx⟩ := (read a₀ x₀).mp ax₀
    obtain_dep ⟨k, kb, ky⟩ := (read b₀ y₀).mp by₁
    have jd := chart.input_mem_of_pairMember ja
    have kd := chart.input_mem_of_pairMember kb
    have ab₀ := (image_member_l e inj full).mp ab
    have jk : M.mem j k := by
      rcases ordered.1.1.1.wellOrder.linear.compare j jd k kd with eq | lt | gt
      · have same := ZM.1.eq_of_same_members j k eq
        have sameName := chart.1.2 j a₀ b₀ ja (same.symm ▸ kb)
        exact (KP.mem_irrefl_d (ZF.modelsKP ZM) b₀ (sameName ▸ ab₀)).elim
      · exact lt
      · have ba := ordered.2 k kd j jd gt b₀ a₀ kb ja
        exact (KP.mem_irrefl_d (ZF.modelsKP ZM) a₀ ((ord.mem (chart.output_mem_of_pairMember ja)).transitive b₀ ba a₀ ab₀)).elim
    exact movedInc.2 (e j) ((image_member_l e inj full).mpr (sf.input_mem_of_pairMember jx))
      (e k) ((image_member_l e inj full).mpr (sf.input_mem_of_pairMember ky))
      ((image_member_l e inj full).mpr jk) (e x₀) (e y₀) ((entry j x₀ s).mp jx) ((entry k y₀ s).mp ky)
  have cw : Bl_covers_d p w f := fun a ha => covered a (Or.inl ha)
  have cv : Bl_covers_d p v f := fun a ha => covered a (Or.inr ha)
  exact ⟨Q, s, f, sf, ff, place, cw, cv, fn0_of_function_l (ZF.modelsKP ZN) movedS, movedInc, placement,
    movedCover word cw, movedCover word' cv⟩

end YesMetaZFC.SetTheory.Internal
