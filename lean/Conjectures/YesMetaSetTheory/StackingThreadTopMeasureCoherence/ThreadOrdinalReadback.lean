import Conjectures.YesMetaSetTheory.StackingThreadDoddSupportBoundsAndPreimages.ThreadIndexOrder
import YesMetaZFC.Model.SetTheory.DirectedSystem.Predicate

/-! # 贯穿直极限的阶段序数

同侧规范壳用坍塌图读取序数。把极限中的成员移到严格后续的共同
阶段，再用过渡图在原截点以下的不动性，将成员拉回原阶段。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}}

/-- 标号分量的实际坍塌，载体包含指标以下的整段序数。 -/
structure Thread_stage_d (A p R i X E Q F : M.Domain) : Prop where
  carrier : ∀ x, M.mem x X ↔ M.mem x A ∧ Rd_entry_d x i p
  collapse : Wc_iso_d X E Q F
  membership : ∀ x y, M.mem x X → M.mem y X →
    (Rd_entry_d x y E ↔ Rd_entry_d x y R ∧ x ≠ y)
  below : M.MemberSubset i Q

/-- Schimmerling 4.6 的两条序数过渡律。固定指标以下的整段，
    若源壳含有指标本身，则将它送到目标指标。 -/
def Thread_ordinal_moves_d (A p R T : M.Domain) : Prop :=
  ∀ {i j X E Q F X' E' Q' F' x y a}, M.mem i j →
    Thread_stage_d A p R i X E Q F → Thread_stage_d A p R j X' E' Q' F' →
    Rd_entry_d x y T → Rd_entry_d y j p → Rd_entry_d x a F →
    (M.mem a i → Rd_entry_d y a F') ∧ (a = i → Rd_entry_d y j F')

/-- 在真实坍塌载体上读取分量的严格隶属。 -/
theorem Thread_stage_d.mem_iff_l {A p R i X E Q F x y a b : M.Domain}
    (row : Thread_stage_d A p R i X E Q F) (xa : Rd_entry_d x a F) (yb : Rd_entry_d y b F) :
    M.mem a b ↔ Rd_entry_d x y R ∧ x ≠ y := by
  obtain ⟨xX, aQ⟩ := row.collapse.function.bound_l xa
  obtain ⟨yX, bQ⟩ := row.collapse.function.bound_l yb
  exact (row.collapse.member x xX y yX a aQ b bQ xa yb).symm.trans
    (row.membership x y xX yX)

/-- 两个任意的贯穿指标可以同时严格增大。 -/
theorem stacking_thread_later_index_l {ν B L i j : M.Domain}
    (height : M.IsOrdinal ν) (club : Oc_club_d ν B) (order : Di_order_d B L)
    (index : ∀ i j, Rd_entry_d i j L ↔ M.mem i B ∧ M.mem j B ∧ (i = j ∨ M.mem i j))
    (hi : M.mem i B) (hj : M.mem j B) : ∃ k, M.mem k B ∧ M.mem i k ∧ M.mem j k := by
  obtain ⟨l, hl, il, jl⟩ := order.directed i j hi hj
  obtain ⟨k, hk, lk⟩ := club.2 l (club.1.1 l hl)
  have above {s : M.Domain} (sl : Rd_entry_d s l L) : M.mem s k := by
    rcases ((index s l).mp sl).2.2 with eq | sl'
    · exact eq.symm ▸ lk
    · exact (height.mem (club.1.1 k hk)).transitive l lk s sl'
  exact ⟨k, hk, above il, above jl⟩

/-- 直极限中落在一条投影下面的元素，可与该投影一起移到严格后续
    的壳。两者在后续壳中的坍塌值仍满足真实隶属。 -/
theorem stacking_thread_read_predecessor_l {ν B L A p T R Y H P i x u v : M.Domain}
    (height : M.IsOrdinal ν) (club : Oc_club_d ν B)
    (index : ∀ i j, Rd_entry_d i j L ↔ M.mem i B ∧ M.mem j B ∧ (i = j ∨ M.mem i j))
    (system : Di_system_d B L A p T R) (limit : Di_limit_d A p T R H Y P)
    (transitive : M.TransitiveSet Y)
    (read : ∀ i x y u v, Rd_entry_d x i p → Rd_entry_d y i p →
      Rd_entry_d x u H → Rd_entry_d y v H → (M.mem u v ↔ Rd_entry_d x y R ∧ x ≠ y))
    (stages : ∀ i, M.mem i B → ∃ X E Q F, Thread_stage_d A p R i X E Q F)
    (xi : Rd_entry_d x i p) (xu : Rd_entry_d x u H) (vu : M.mem v u) :
    ∃ k X E Q F x' y' a b, M.mem k B ∧ M.mem i k ∧ Thread_stage_d A p R k X E Q F ∧
      Rd_entry_d x x' T ∧ Rd_entry_d x' k p ∧ Rd_entry_d x' a F ∧
      Rd_entry_d y' b F ∧ Rd_entry_d y' v H ∧ M.mem b a := by
  obtain ⟨y, yv⟩ := (limit.range v).mp (transitive u (limit.projection.bound_l xu).2 v vu)
  obtain ⟨j, hj, yj⟩ := system.index.2.1 y (limit.projection.bound_l yv).1
  have hi := (system.index.bound_l xi).2
  obtain ⟨k, hk, ik, jk⟩ := stacking_thread_later_index_l height club system.order index hi hj
  obtain ⟨X, E, Q, F, row⟩ := stages k hk
  obtain ⟨x', x'k, xx'⟩ := system.total x i k xi ((index i k).mpr ⟨hi, hk, Or.inr ik⟩)
  obtain ⟨y', y'k, yy'⟩ := system.total y j k yj ((index j k).mpr ⟨hj, hk, Or.inr jk⟩)
  have x'A := (system.index.bound_l x'k).1
  have y'A := (system.index.bound_l y'k).1
  obtain ⟨a, _, x'a⟩ := row.collapse.function.2.1 x' ((row.carrier x').mpr ⟨x'A, x'k⟩)
  obtain ⟨b, _, y'b⟩ := row.collapse.function.2.1 y' ((row.carrier y').mpr ⟨y'A, y'k⟩)
  obtain ⟨u', _, x'u'⟩ := limit.projection.2.1 x' x'A
  obtain ⟨v', _, y'v'⟩ := limit.projection.2.1 y' y'A
  have x'u : Rd_entry_d x' u H := (limit.commute_l system xx' xu x'u').symm ▸ x'u'
  have y'v : Rd_entry_d y' v H := (limit.commute_l system yy' yv y'v').symm ▸ y'v'
  exact ⟨k, X, E, Q, F, x', y', a, b, hk, ik, row, xx', x'k, x'a, y'b, y'v,
    (row.mem_iff_l y'b x'a).mpr ((read k y' x' v u y'k x'k y'v x'u).mp vu)⟩

/-- 一段传递的壳载体若被后续过渡图逐点固定，极限投影也逐点固定它。 -/
theorem stacking_thread_fix_transitive_l (Z : M.Models ZF)
    {ν B L A p T R Y H P i X E Q F C : M.Domain}
    (height : M.IsOrdinal ν) (club : Oc_club_d ν B)
    (index : ∀ i j, Rd_entry_d i j L ↔ M.mem i B ∧ M.mem j B ∧ (i = j ∨ M.mem i j))
    (system : Di_system_d B L A p T R) (limit : Di_limit_d A p T R H Y P)
    (transitive : M.TransitiveSet Y)
    (read : ∀ i x y u v, Rd_entry_d x i p → Rd_entry_d y i p →
      Rd_entry_d x u H → Rd_entry_d y v H → (M.mem u v ↔ Rd_entry_d x y R ∧ x ≠ y))
    (stages : ∀ i, M.mem i B → ∃ X E Q F, Thread_stage_d A p R i X E Q F)
    (row : Thread_stage_d A p R i X E Q F) (transC : M.TransitiveSet C) (contained : M.MemberSubset C Q)
    (moves : ∀ {j X' E' Q' F' x y a}, M.mem i j → Thread_stage_d A p R j X' E' Q' F' →
      Rd_entry_d x y T → Rd_entry_d y j p → Rd_entry_d x a F → M.mem a C → Rd_entry_d y a F') :
    ∀ a x u, M.mem a C → Rd_entry_d x a F → Rd_entry_d x u H → u = a := by
  let K := ZF.modelsKP Z
  have stageIndex {x a : M.Domain} (xa : Rd_entry_d x a F) : Rd_entry_d x i p :=
    ((row.carrier x).mp (row.collapse.function.bound_l xa).1).2
  have valueEq {a x u : M.Domain} (ai : M.mem a C) (xa : Rd_entry_d x a F)
      (xu : Rd_entry_d x u H)
      (fixed : ∀ b, M.mem b a → ∀ y v, Rd_entry_d y b F → Rd_entry_d y v H → v = b) : u = a := by
    apply Z.1.eq_of_same_members u a
    intro v
    constructor
    · intro vu
      obtain ⟨k, X', E', Q', F', x', y', a', b, hk, ik, row', xx', x'k, x'a', y'b, y'v, ba'⟩ :=
        stacking_thread_read_predecessor_l height club index system limit transitive read stages (stageIndex xa) xu vu
      have x'a := moves ik row' xx' x'k xa ai
      have eqA := (fn0_function_l K row'.collapse.function).1.2 x' a' a x'a' x'a
      have ba : M.mem b a := eqA ▸ ba'
      obtain ⟨y, yX, yb⟩ := row.collapse.onto b (contained b (transC a ai b ba))
      have yA := ((row.carrier y).mp yX).1
      obtain ⟨z, zk, yz⟩ := system.total y i k (stageIndex yb) ((index i k).mpr ⟨(system.index.bound_l (stageIndex yb)).2, hk, Or.inr ik⟩)
      have zb := moves ik row' yz zk yb (transC a ai b ba)
      have same := row'.collapse.injective z (row'.collapse.function.bound_l zb).1 y'
        (row'.collapse.function.bound_l y'b).1 b (row'.collapse.function.bound_l zb).2 zb y'b
      obtain ⟨w, _, yw⟩ := limit.projection.2.1 y yA
      have wv := limit.commute_l system (same ▸ yz) yw y'v
      exact (wv.symm.trans (fixed b ba y w yb yw)).symm ▸ ba
    · intro va
      obtain ⟨y, yX, yv⟩ := row.collapse.onto v (contained v (transC a ai v va))
      obtain ⟨w, _, yw⟩ := limit.projection.2.1 y ((row.carrier y).mp yX).1
      have wu := (read i y x w u (stageIndex yv) (stageIndex xa) yw xu).mpr
        ((row.mem_iff_l yv xa).mp va)
      exact fixed v va y w yv yw ▸ wu
  obtainₛ D, bad := ⟪a ∈ C | ∃ x, ∃ u, rd_entry0_sat_l(x,a,F) ∧ rd_entry0_sat_l(x,u,H) ∧ u ≠ a⟫
  intro a x u ai xa xu
  apply Classical.byContradiction
  intro neq
  obtain ⟨b, bD, minimal⟩ := KP.mem_minimal_exists_d K ⟨a, (bad a).mpr ⟨ai, x, u, xa, xu, neq⟩⟩
  obtain ⟨bi, y, v, yb, yv, ne⟩ := (bad b).mp bD
  apply ne (valueEq bi yb yv ?_)
  intro c cb w t wc wt
  exact Classical.byContradiction fun differs =>
    minimal c ((bad c).mpr ⟨transC b bi c cb, w, t, wc, wt, differs⟩) cb

/-- 直极限的投影在每个壳的指标以下逐点固定序数。 -/
theorem stacking_thread_fix_below_l (Z : M.Models ZF) {ν B L A p T R Y H P i X E Q F : M.Domain}
    (height : M.IsOrdinal ν) (club : Oc_club_d ν B)
    (index : ∀ i j, Rd_entry_d i j L ↔ M.mem i B ∧ M.mem j B ∧ (i = j ∨ M.mem i j))
    (system : Di_system_d B L A p T R) (limit : Di_limit_d A p T R H Y P)
    (transitive : M.TransitiveSet Y)
    (read : ∀ i x y u v, Rd_entry_d x i p → Rd_entry_d y i p →
      Rd_entry_d x u H → Rd_entry_d y v H → (M.mem u v ↔ Rd_entry_d x y R ∧ x ≠ y))
    (stages : ∀ i, M.mem i B → ∃ X E Q F, Thread_stage_d A p R i X E Q F)
    (moves : Thread_ordinal_moves_d A p R T) (hi : M.mem i B)
    (row : Thread_stage_d A p R i X E Q F) :
    ∀ a x u, M.mem a i → Rd_entry_d x a F → Rd_entry_d x u H → u = a :=
  stacking_thread_fix_transitive_l Z height club index system limit transitive read stages row
    (height.mem (club.1.1 i hi)).transitive row.below
    (fun ij row' xy yj xa ai => (moves ij row row' xy yj xa).1 ai)

end YesMetaZFC.SetTheory.Ideal
