import Conjectures.YesMetaSetTheory.SharpHodClosedOrbitCriticalReal.OrbitRankClosure
import YesMetaZFC.SetTheory.CumulativeOrdinalHeight

/-! # 由一段实际图迹得到闭合秩截段上的限制函数

只在同一个覆盖轨道的秩层中核验两端皆为 HOD 对象的图边。取严格轨道上界的最小者，
再对实际 HOD 截段的平方做有界分离。反向由限制函数恢复同一局部图条件。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 一个背景集合在指定秩层的 HOD 坐标上准确读取原映射的图。 -/
noncomputable def HodRankGraphTrace_d (V : M.Domain) (g : M.Domain → M.Domain) : Prop :=
  ∃ T : M.Domain, ∀ x y, M.mem x V → Hod_d x → M.mem y V → Hod_d y →
    (M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y T ↔ y = g x)

/-- 只要求一个背景秩层严格界住原序数轨道，并在该层核验实际图迹。 -/
noncomputable def HodBoundedOrbitGraph_d (κ : M.Domain) (g : M.Domain → M.Domain) : Prop :=
  ∃ β B : M.Domain, V_d (kp_pair_l (ZF.modelsKP Z)) β B ∧
    (∀ n, M.mem (Nat.rec (motive := fun _ => M.Domain) κ (fun _ x => g x) n) β) ∧
    HodRankGraphTrace_d Z B g

private theorem hod_rank_restriction_from_trace_l {α V : M.Domain} {g : M.Domain → M.Domain}
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) α V)
    (closed : ∀ x, M.mem x V → Hod_d x → M.mem (g x) V ∧ Hod_d (g x))
    (trace : HodRankGraphTrace_d Z V g) :
    ∃ X F, (∀ x, M.mem x X ↔ M.mem x V ∧ Hod_d x) ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F X X ∧
      ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y F ↔ M.mem x X ∧ M.mem y X ∧ y = g x := by
  obtain ⟨z, empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  have oz : M.IsOrdinal z := Structure.IsOrdinal.of_no_members empty
  obtain ⟨X, _, cut₀⟩ := ha_cut_l Z false z rank
  have cut (x : M.Domain) : M.mem x X ↔ M.mem x V ∧ Hod_d x :=
    (cut₀ x).trans (and_congr Iff.rfl (hb_ordinal_parameter_l Z oz))
  obtain ⟨T, read⟩ := trace
  obtain ⟨F, res⟩ := res0_exists_l (ZF.modelsKP Z) T X X
  have coordinates {x y : M.Domain} (edge : M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y F) :
      M.mem x X ∧ M.mem y X := by
    obtain ⟨p, code, hp⟩ := edge
    obtain ⟨a, ha, b, hb, ab⟩ := res.2.1 p hp
    obtain ⟨rfl, rfl⟩ := (kp_pair_l (ZF.modelsKP Z)).injective code ab
    exact ⟨ha, hb⟩
  have exactGraph (x y : M.Domain) : M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y F ↔ M.mem x X ∧ M.mem y X ∧ y = g x := by
    constructor
    · intro edge
      obtain ⟨hx, hy⟩ := coordinates edge
      obtain ⟨xV, xH⟩ := (cut x).mp hx
      obtain ⟨yV, yH⟩ := (cut y).mp hy
      exact ⟨hx, hy, (read x y xV xH yV yH).mp ((res.2.2 x hx y hy).mp edge)⟩
    · rintro ⟨hx, hy, eq⟩
      obtain ⟨xV, xH⟩ := (cut x).mp hx
      obtain ⟨yV, yH⟩ := (cut y).mp hy
      exact (res.2.2 x hx y hy).mpr ((read x y xV xH yV yH).mpr eq)
  have total (x : M.Domain) (hx : M.mem x X) : ∃ y, M.mem y X ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y F := by
    obtain ⟨xV, xH⟩ := (cut x).mp hx
    have live := (cut (g x)).mpr (closed x xV xH)
    exact ⟨g x, live, (exactGraph x (g x)).mpr ⟨hx, live, rfl⟩⟩
  have fn : Fn0_d X X F := by
    refine ⟨res.2.1, total, fun x _ y _ w _ xy xw => ?_⟩
    exact ((exactGraph x y).mp xy).2.2.trans ((exactGraph x w).mp xw).2.2.symm
  exact ⟨X, F, cut, fn0_function_l (ZF.modelsKP Z) fn, exactGraph⟩

/-- 对同一个被移动序数，局部图条件恰好等价于存在一个包含它的闭合秩段及精确限制函数。 -/
theorem sharp4HOD_closed_orbit_restriction_iff_l {N : Structure.{v}} (ZN : N.Models ZF)
    (wf : WellFounded M.mem) (f : M.Domain → N.Domain) (elem : Pe_d f)
    (identify : N.Domain → M.Domain)
    (classImage : ∀ x : M.Domain, Hod_d (M := M) x ↔
      ∃ y : N.Domain, Hod_d (M := N) y ∧ identify y = x)
    (membership : ∀ x y : N.Domain, Hod_d (M := N) x → Hod_d (M := N) y →
      (N.mem x y ↔ M.mem (identify x) (identify y)))
    {κ : M.Domain} (ordinal : M.IsOrdinal κ) (moved : identify (f κ) ≠ κ) :
    HodBoundedOrbitGraph_d Z κ (fun x => identify (f x)) ↔
      ∃ α V X F : M.Domain, V_d (kp_pair_l (ZF.modelsKP Z)) α V ∧ M.IsLimitOrdinal α ∧ M.mem κ X ∧
        (∀ x, M.mem x X ↔ M.mem x V ∧ Hod_d x) ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F X X ∧
        ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y F ↔ M.mem x X ∧ M.mem y X ∧ y = identify (f x) := by
  obtain ⟨j, elemJ, _, image, a, aκ, _, movedA⟩ :=
    sharp4HOD_self_embedding_l Z ZN f elem identify classImage membership ordinal moved
  let g (x : M.Domain) := identify (f x)
  let s : Nat → ((hod_model_l Z)).Domain := Nat.rec a (fun _ x => j x)
  let t : Nat → M.Domain := Nat.rec κ (fun _ x => g x)
  have same (n : Nat) : (s n).val = t n := by
    induction n with
    | zero => exact aκ
    | succ n ih =>
      change (j (s n)).val = g (t n)
      exact (image (s n)).trans (congrArg g ih)
  have oa : M.IsOrdinal a.val := aκ.symm ▸ ordinal
  have motion : (∀ n, M.IsOrdinal (s n).val) ∧ ∀ n, M.mem (s n).val (s (n + 1)).val :=
    hod_moved_ordinal_orbit_l Z wf elemJ a oa movedA
  obtain ⟨ord, step⟩ := motion
  constructor
  · intro bounded
    obtain ⟨β, B, rankB, upper, trace⟩ := bounded
    have upperS (n : Nat) : M.mem (s n).val β := by
      rw [same n]
      exact upper n
    obtain ⟨α, V, rank, limit, below, cofinal, closedJ⟩ := hod_closed_rank_of_orbit_l Z wf elemJ s ord
      (fun _ => rfl) step (v_ordinal_l (kp_pair_l (ZF.modelsKP Z)) rankB) upperS
    have sub : M.MemberSubset V B := by
      apply ZF.v_mono_l (kp_pair_l (ZF.modelsKP Z)) Z rank rankB
      intro c ca
      obtain ⟨n, cn⟩ := cofinal c ca
      exact (v_ordinal_l (kp_pair_l (ZF.modelsKP Z)) rankB).transitive (s n).val (upperS n) c cn
    have closed (x : M.Domain) (xV : M.mem x V) (xH : Hod_d x) :
        M.mem (g x) V ∧ Hod_d (g x) := by
      let y : ((hod_model_l Z)).Domain := ⟨x, xH⟩
      have eq : (j y).val = g x := image y
      rw [← eq]
      exact ⟨closedJ y xV, (j y).property⟩
    obtain ⟨T, read⟩ := trace
    have traceV : HodRankGraphTrace_d Z V g :=
      ⟨T, fun x y hx xH hy yH => read x y (sub x hx) xH (sub y hy) yH⟩
    obtain ⟨X, F, cut, fn, exactGraph⟩ := hod_rank_restriction_from_trace_l Z rank closed traceV
    have start : M.mem (s 0).val V := ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP Z)) Z rank (below 0)
    exact ⟨α, V, X, F, rank, limit, (cut κ).mpr ⟨aκ ▸ start, hod_ordinal_l Z ordinal⟩,
      cut, fn, exactGraph⟩
  · rintro ⟨α, V, X, F, rank, _, seed, cut, graph, exactGraph⟩
    have live (n : Nat) : M.mem (t n) X := by
      induction n with
      | zero => exact seed
      | succ n ih =>
        obtain ⟨y, hy, edge⟩ := graph.2.2 (t n) ih
        have eq : y = g (t n) := ((exactGraph (t n) y).mp edge).2.2
        change M.mem (g (t n)) X
        exact eq ▸ hy
    have upper (n : Nat) : M.mem (t n) α :=
      KP.v_ordinal_height_l (ZF.modelsKP Z) rank (same n ▸ ord n) ((cut _).mp (live n)).1
    refine ⟨α, V, rank, upper, F, fun x y hx xH hy yH => ?_⟩
    exact (exactGraph x y).trans ⟨fun h => h.2.2, fun h =>
      ⟨(cut x).mpr ⟨hx, xH⟩, (cut y).mpr ⟨hy, yH⟩, h⟩⟩

end YesMetaZFC.SetTheory.InnerModel
