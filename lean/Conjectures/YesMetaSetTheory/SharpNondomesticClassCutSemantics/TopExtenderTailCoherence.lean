import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderClassLimit
import Conjectures.YesMetaSetTheory.SharpNondomesticClassCutSemantics.TopExtenderTailRank

/-! # 原顶迭代边在临界点以下的限制

同一个相容锥验证低序数固定及原测度测试的读回。原过渡图在被动截段
上的限制就是初等包含，其定义域由该阶段自己的秩历史决定。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ nd_top_tail_critical_limit_l {ω c d X R N W f κ ν J}
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (tn : M.TransitiveSet N)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J X R) (leg : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X N f)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X f κ ν) : M.IsLimitOrdinal κ := by
  rcases critical.ordinal.classify Z.1 with empty | ⟨p, _, succ⟩ | limit
  · obtain_dep ⟨n, _, hn⟩ := source.omega.1.1
    exact (empty n (source.below n hn)).elim
  · have pp := critical.fixed p succ.predecessor_mem
    have tr := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive tn mx mn leg (n := 2)
      (KP.succ0_m .newest (.bound 1)) (by simp -implicitDefEqProofs)
      (KP.succ0_delta_l ..) ⟨Fin.cases κ (fun _ => p), fun _ => p⟩
      ⟨Fin.cases ν (fun _ => p), fun _ => p⟩ (Fin.cases critical.image (fun _ => pp))
    simp only [KP.succ0_sat_l Z.1] at tr
    exact (critical.moved (Structure.SuccessorOf.eq Z.1 succ (tr.mp succ))).elim
  · exact limit

/-- The actual transition fixes every ordinal below its source critical point.
The same two legs identify the tests accepted at the source and target stages. -/
theoremₛ Nd_top_predicate_history_d.tail_ordinals_and_tests_l
    {ω c₀ α T Q G E C d N W P i j a b c X R c' Y S J f}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α) (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (tn : M.TransitiveSet N) (edge : It_map_d G i j f)
    (ia : Rd_entry_d i a C) (jb : Rd_entry_d j b C)
    (ic : Rd_entry_d i c Q) (jd : Rd_entry_d j c' Q)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' Y S)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω a J X R) (ty : M.TransitiveSet Y) (bY : M.mem b Y) :
    M.IsLimitOrdinal a ∧ (∀ x, M.mem x a → Rd_entry_d x x f) ∧
      ∀ x y, Rd_entry_d x y f → (Nd_top_stage_accept_d E i x ↔ Nd_top_stage_accept_d E j y) := by
  let diagram := h.tree.diagram
  have hi := (h.criticals.1.2.2 i).mpr ⟨a, ia⟩
  have hj := (h.criticals.1.2.2 j).mpr ⟨b, jb⟩
  obtain_dep ⟨ν, _, cofinal, _, critical⟩ := h.critical_sequence_l Z lim cone mn tn
  obtain_dep ⟨r, hr⟩ := (cone.domain i).mp hi
  obtain_dep ⟨s, hs⟩ := (cone.domain j).mp hj
  have left := cone.elementary i r c X R hr ic mx.1
  have right := cone.elementary j s c' Y S hs jd my.1
  have cr := critical i a r c X R ia hr ic mx source.transitive source.cardinal_mem
  have cs := critical j b s c' Y S jb hs jd my ty bY
  have map := diagram.elementary i j f c X R c' Y S edge ic jd mx.1 my.1
  have about := nd_top_tail_critical_limit_l Z mx mn tn source left cr
  refine ⟨about, ?_, ?_⟩
  · intro x xa
    have xb : M.mem x b := by
      rcases diagram.order.forward i j (diagram.map_bound_l Z edge) with eq | lt
      · have ja : Rd_entry_d j a C := eq ▸ ia
        exact h.criticals.1.2.1.2 j a b ja jb ▸ xa
      · have ab := cofinal.isIncreasing.2 i hi j hj lt a b ia jb
        exact cs.ordinal.transitive a ab x xa
    obtain_dep ⟨y, hy, xy⟩ := map.1.1.2.2 x (source.transitive a source.cardinal_mem x xa)
    obtain_dep ⟨z, _, yz⟩ := right.1.1.2.2 y hy
    have xz := cone.commute i j f r s edge hr hs x y z xy yz
    have zx := left.1.1.1.2 x z x xz (cr.fixed x xa)
    exact right.1.2 y x x (zx ▸ yz) (cs.fixed x xb) ▸ xy
  · intro x y xy
    obtain_dep ⟨A, e, V, _, _, queries⟩ := h.limit_predicate_l Z lim cone mn
    obtain_dep ⟨z, _, yz⟩ := right.1.1.2.2 y (map.1.1.output_mem_of_pairMember xy)
    have xz := cone.commute i j f r s edge hr hs x y z xy yz
    exact (queries i r x z hr xz).trans (queries j s y z hs yz).symm

private theoremₛ nd_top_tail_inclusion_l {ω c c' X R Y S f U V}
    (hω : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c c' X Y f)
    (tu : M.TransitiveSet U) (tv : M.TransitiveSet V) (uv : Rd_entry_d U V f)
    (sub : M.MemberSubset U V) (fixed : ∀ x, M.mem x U → Rd_entry_d x x f)
    (nu : Nonempty {x : M.Domain // M.mem x U}) (nv : Nonempty {x : M.Domain // M.mem x V}) :
    Pe_d (M := rt_model_l U nu) (N := rt_model_l V nv)
      (fun x => ⟨x.val, sub x.val x.property⟩) := by
  intro n φ closed ρ
  let η : Env (rt_model_l V nv) n := image_env_l
    (M := rt_model_l U nu) (N := rt_model_l V nv) (fun x => ⟨x.val, sub x.val x.property⟩) ρ
  let ξ : Env M (n+1) := ⟨Fin.cases U (fun i => (ρ.bound i).val), fun _ => U⟩
  let ζ : Env M (n+1) := ⟨Fin.cases V (fun i => (η.bound i).val), fun _ => V⟩
  let args (i : Fin n) : Term (n+1) := .bound i.succ
  have moved := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hω tx ty mx my map (lr_rel_m φ .newest args)
    (lr_rel_closed_l φ closed .newest args rfl (fun _ => rfl)) (lr_rel_delta_l ..) ξ ζ
      (Fin.cases uv (fun i => fixed (ρ.bound i).val (ρ.bound i).property))
  exact (sc_relative_sat_l tu nu φ closed ρ ξ .newest args rfl (fun _ => rfl)).symm.trans
    (moved.trans (sc_relative_sat_l tv nv φ closed η ζ .newest args rfl (fun _ => rfl)))

/-- The rank-cut image of a graph fixing the small enumeration indices is
an elementary inclusion of the original cut into the image cut. -/
theoremₛ Nd_rank_cut_d.tail_inclusion_l {ω c d X R Y S f a b J U V}
    (left : Nd_rank_cut_d X a U) (right : Nd_rank_cut_d Y b V)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω a J X R) (lim : M.IsLimitOrdinal a) (sizes : Sc_rank_size_d (kp_pair_l (ZF.modelsKP Z)) X a)
    (ty : M.TransitiveSet Y) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y f) (uv : Rd_entry_d U V f)
    (ordinals : ∀ x, M.mem x a → Rd_entry_d x x f) :
    ∃ sub : M.MemberSubset U V,
      (∀ x y, M.mem x U → (Rd_entry_d x y f ↔ x = y)) ∧
      ∀ (nu : Nonempty {x : M.Domain // M.mem x U}) (nv : Nonempty {x : M.Domain // M.mem x V}),
        Pe_d (M := rt_model_l U nu) (N := rt_model_l V nv)
          (fun x => ⟨x.val, sub x.val x.property⟩) := by
  have points := (left.tail_points_l Z source lim sizes ty mx my map ordinals).2
  have sub x (hx : M.mem x U) := (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega mx my (points x hx) uv).mp hx
  refine ⟨sub, ?_, ?_⟩
  · intro x y hx
    exact ⟨fun xy => map.1.1.1.2 x x y (points x hx) xy, fun eq => eq ▸ points x hx⟩
  · exact nd_top_tail_inclusion_l Z source.omega source.transitive ty mx my map
      (left.hierarchy.transitive_l source.transitive left.member)
      (right.hierarchy.transitive_l ty right.member) uv sub points

/-- In the original bounded history, the edge restricted to the critical rank cut
is an elementary inclusion and preserves the actual payload tests. -/
theoremₛ Nd_top_predicate_history_d.tail_cut_l
    {ω c₀ α T Q G E C d N W P i j a b c X R c' Y S J f U V}
    (h : Nd_top_predicate_history_d Z ω c₀ α T Q G E C)
    (lim : M.IsLimitOrdinal α) (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω α Q G d N W P)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N W) (tn : M.TransitiveSet N) (edge : It_map_d G i j f)
    (ia : Rd_entry_d i a C) (jb : Rd_entry_d j b C)
    (ic : Rd_entry_d i c Q) (jd : Rd_entry_d j c' Q)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' Y S)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω a J X R) (ty : M.TransitiveSet Y) (bY : M.mem b Y)
    (left : Nd_rank_cut_d X a U) (right : Nd_rank_cut_d Y b V) (sizes : Sc_rank_size_d (kp_pair_l (ZF.modelsKP Z)) X a) :
    ∃ sub : M.MemberSubset U V,
      Rd_entry_d U V f ∧ (∀ x y, M.mem x U → (Rd_entry_d x y f ↔ x = y)) ∧
      (∀ x, M.mem x U → (Nd_top_stage_accept_d E i x ↔ Nd_top_stage_accept_d E j x)) ∧
      ∀ (nu : Nonempty {x : M.Domain // M.mem x U}) (nv : Nonempty {x : M.Domain // M.mem x V}),
        Pe_d (M := rt_model_l U nu) (N := rt_model_l V nv)
          (fun x => ⟨x.val, sub x.val x.property⟩) := by
  obtain_dep ⟨aLimit, ordinals, tests⟩ :=
    h.tail_ordinals_and_tests_l Z lim cone mn tn edge ia jb ic jd mx my source ty bY
  have map := h.tree.diagram.elementary i j f c X R c' Y S edge ic jd mx.1 my.1
  obtain_dep ⟨V', cut', uv⟩ :=
    left.image_l Z h.tree.omega source.transitive ty mx my map (h.critical_image Z edge ia jb)
  have same := cut'.hierarchy.unique_l Z ty cut'.member right.member right.hierarchy
  subst V'
  obtain_dep ⟨sub, rows, elementary⟩ := left.tail_inclusion_l Z right source aLimit sizes ty mx my map uv ordinals
  exact ⟨sub, uv, rows, fun x hx => tests x x ((rows x x hx).mpr rfl), elementary⟩

end YesMetaZFC.SetTheory.LargeCardinal
