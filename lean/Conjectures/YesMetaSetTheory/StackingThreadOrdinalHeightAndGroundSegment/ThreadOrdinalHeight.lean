import Conjectures.YesMetaSetTheory.StackingThreadOrdinalHeightAndGroundSegment.ThreadOrdinalReadback

/-! # 贯穿直极限中的全栈截点

取任何低于原栈高度的序数，在共尾指标集中找到一个覆盖它的壳。
若某个源壳包含自己的截点，则该截点的规范投影含有所有这些低序数，
并且每个投影成员都来自某个后续壳截点之下。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}}

/-- 识别贯穿极限中的整段原栈序数。每个来源壳中的截点本身都被
    极限投影送到原栈高度。若有这样的截点，原栈高度也属于极限。 -/
theorem stacking_thread_ordinal_height_l (Z : M.Models ZF) {ν B L A p T R Y H P : M.Domain}
    (height : M.IsOrdinal ν) (club : Oc_club_d ν B)
    (index : ∀ i j, Rd_entry_d i j L ↔ M.mem i B ∧ M.mem j B ∧ (i = j ∨ M.mem i j))
    (system : Di_system_d B L A p T R) (limit : Di_limit_d A p T R H Y P)
    (transitive : M.TransitiveSet Y)
    (read : ∀ i x y u v, Rd_entry_d x i p → Rd_entry_d y i p →
      Rd_entry_d x u H → Rd_entry_d y v H → (M.mem u v ↔ Rd_entry_d x y R ∧ x ≠ y))
    (stages : ∀ i, M.mem i B → ∃ X E Q F, Thread_stage_d A p R i X E Q F)
    (moves : Thread_ordinal_moves_d A p R T) :
    M.MemberSubset ν Y ∧
      (∀ i X E Q F x u, Thread_stage_d A p R i X E Q F →
        Rd_entry_d x i F → Rd_entry_d x u H → u = ν) ∧
      ((∃ i X E Q F, Thread_stage_d A p R i X E Q F ∧ M.mem i Q) → M.mem ν Y) := by
  let K := ZF.modelsKP Z
  have fixed {i X E Q F a x u : M.Domain} (hi : M.mem i B) (row : Thread_stage_d A p R i X E Q F)
      (ai : M.mem a i) (xa : Rd_entry_d x a F) (xu : Rd_entry_d x u H) : u = a :=
    stacking_thread_fix_below_l Z height club index system limit transitive read stages moves hi row a x u ai xa xu
  have cover {k X E Q F a : M.Domain} (hk : M.mem k B) (row : Thread_stage_d A p R k X E Q F)
      (ak : M.mem a k) : ∃ y, Rd_entry_d y k p ∧ Rd_entry_d y a F ∧ Rd_entry_d y a H := by
    obtain ⟨y, yX, ya⟩ := row.collapse.onto a (row.below a ak)
    obtain ⟨yA, yk⟩ := (row.carrier y).mp yX
    obtain ⟨u, _, yu⟩ := limit.projection.2.1 y yA
    exact ⟨y, yk, ya, fixed hk row ak ya yu ▸ yu⟩
  have included : M.MemberSubset ν Y := by
    intro a ha
    obtain ⟨k, hk, ak⟩ := club.2 a ha
    obtain ⟨X, E, Q, F, row⟩ := stages k hk
    obtain ⟨y, _, _, ya⟩ := cover hk row ak
    exact (limit.projection.bound_l ya).2
  have image {i X E Q F x u : M.Domain} (row : Thread_stage_d A p R i X E Q F)
      (xiF : Rd_entry_d x i F) (xu : Rd_entry_d x u H) : u = ν := by
    have xi := ((row.carrier x).mp (row.collapse.function.bound_l xiF).1).2
    have hi := (system.index.bound_l xi).2
    apply Z.1.eq_of_same_members u ν
    intro v
    constructor
    · intro vu
      obtain ⟨k, X', E', Q', F', x', y', a, b, hk, ik, row', xx', x'k, x'a, y'b, y'v, ba⟩ :=
        stacking_thread_read_predecessor_l height club index system limit transitive read stages xi xu vu
      have x'κ := (moves ik row row' xx' x'k xiF).2 rfl
      have eqA := (fn0_function_l K row'.collapse.function).1.2 x' a k x'a x'κ
      have bk : M.mem b k := eqA ▸ ba
      have eqV := fixed hk row' bk y'b y'v
      exact eqV.symm ▸ height.transitive k (club.1.1 k hk) b bk
    · intro vν
      obtain ⟨j, hj, vj⟩ := club.2 v vν
      obtain ⟨k, hk, ik, jk⟩ := stacking_thread_later_index_l height club system.order index hi hj
      obtain ⟨X', E', Q', F', row'⟩ := stages k hk
      obtain ⟨x', x'k, xx'⟩ := system.total x i k xi ((index i k).mpr ⟨hi, hk, Or.inr ik⟩)
      have x'κ := (moves ik row row' xx' x'k xiF).2 rfl
      have vk := (height.mem (club.1.1 k hk)).transitive j jk v vj
      obtain ⟨y', y'k, y'v, y'vH⟩ := cover hk row' vk
      obtain ⟨u', _, x'u'⟩ := limit.projection.2.1 x' (system.index.bound_l x'k).1
      have x'u : Rd_entry_d x' u H := (limit.commute_l system xx' xu x'u').symm ▸ x'u'
      exact (read k y' x' v u y'k x'k y'vH x'u).mpr ((row'.mem_iff_l y'v x'κ).mp vk)
  refine ⟨included, fun _ _ _ _ _ _ _ row xi xu => image row xi xu, ?_⟩
  rintro ⟨i, X, E, Q, F, row, iQ⟩
  obtain ⟨x, xX, xi⟩ := row.collapse.onto i iQ
  obtain ⟨u, uY, xu⟩ := limit.projection.2.1 x ((row.carrier x).mp xX).1
  exact image row xi xu ▸ uY

end YesMetaZFC.SetTheory.Ideal
