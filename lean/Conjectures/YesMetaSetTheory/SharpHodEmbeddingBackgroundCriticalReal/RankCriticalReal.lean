import Conjectures.YesMetaSetTheory.SharpHodEmbeddingBackgroundCriticalReal.InternalCode
import YesMetaZFC.SetTheory.DependentChoice
import YesMetaZFC.SetTheory.InnerModel.HOD.Relative

/-! # HOD 秩截段中的临界序列和绝对真值

给定一个保持的秩截段及其实际限制图，在背景 ZF 内迭代该图。
截段的全部局部公式由内部实数读取。有界公式沿截段的成员满包含读回全类。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 利用实际集合图构造内部 ω 长迭代，逐项与外部临界序列对照。 -/
private theorem hod_critical_orbit_graph_l {ω X F : M.Domain} (hw : M.IsOmega ω)
    {j : ((hod_model_l Z)).Domain → ((hod_model_l Z)).Domain} (s : Nat → ((hod_model_l Z)).Domain)
    (next : ∀ n, s (n + 1) = j (s n)) (start : M.mem (s 0).val X)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F X X)
    (same : ∀ x : ((hod_model_l Z)).Domain, M.mem x.val X → M.PairMember (kp_pair_l (ZF.modelsKP Z)) x.val (j x).val F) :
    ∃ G, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω X ∧
      ∀ n a, Num_d n a → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a (s n).val G := by
  obtain ⟨G, graph, first, step⟩ := ZFC.iterate_l (kp_pair_l (ZF.modelsKP Z)) Z hw fn start
  refine ⟨G, graph, ?_⟩
  intro n
  induction n with
  | zero => exact first
  | succ n ih =>
    intro a na
    have aw := num_mem_l Z.1 hw na
    obtain ⟨p, np, succ⟩ := na
    have hit := ih p np
    obtain ⟨y, _, hit'⟩ := graph.2.2 a aw
    have edge := step p a (s n).val y succ hit hit'
    have eq := fn.1.2 (s n).val y (j (s n)).val edge
      (same (s n) (graph.output_mem_of_pairMember hit))
    change M.PairMember (kp_pair_l (ZF.modelsKP Z)) a (s (n + 1)).val G
    rw [next n, ← eq]
    exact hit'

/-- 从背景累积层分离 HOD 截段，并用原集合图生成该截段上的实际临界序列图。 -/
private theorem hod_critical_rank_graph_l {ω α V F : M.Domain}
    (hw : M.IsOmega ω) (rank : V_d (kp_pair_l (ZF.modelsKP Z)) α V)
    {j : ((hod_model_l Z)).Domain → ((hod_model_l Z)).Domain} (s : Nat → ((hod_model_l Z)).Domain)
    (next : ∀ n, s (n + 1) = j (s n)) (start : M.mem (s 0).val V)
    (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F)
    (same : ∀ x : ((hod_model_l Z)).Domain, M.mem x.val V → M.PairMember (kp_pair_l (ZF.modelsKP Z)) x.val (j x).val F)
    (closed : ∀ x : ((hod_model_l Z)).Domain, M.mem x.val V → M.mem (j x).val V) :
    ∃ X G, (∀ x, M.mem x X ↔ M.mem x V ∧ Hod_d x) ∧ M.TransitiveSet X ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω X ∧
      ∀ n a, Num_d n a → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a (s n).val G := by
  obtain ⟨z, empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  have oz : M.IsOrdinal z := Structure.IsOrdinal.of_no_members empty
  obtain ⟨X, _, read⟩ := ha_cut_l Z false z rank
  have cut (x : M.Domain) : M.mem x X ↔ M.mem x V ∧ Hod_d x :=
    (read x).trans (and_congr Iff.rfl (hb_ordinal_parameter_l Z oz))
  have trans : M.TransitiveSet X := by
    intro x hx y hy
    obtain ⟨xV, xH⟩ := (cut x).mp hx
    exact (cut y).mpr ⟨v_transitive_l (kp_pair_l (ZF.modelsKP Z)) rank x xV y hy, hod_transitive_l xH hy⟩
  let lift (x : M.Domain) (hx : M.mem x X) : ((hod_model_l Z)).Domain := ⟨x, ((cut x).mp hx).2⟩
  have cover {x} (hx : M.mem x X) : M.mem (j (lift x hx)).val X :=
    (cut _).mpr ⟨closed _ ((cut x).mp hx).1, (j (lift x hx)).property⟩
  have edge {x} (hx : M.mem x X) : M.PairMember (kp_pair_l (ZF.modelsKP Z)) x (j (lift x hx)).val F :=
    same (lift x hx) ((cut x).mp hx).1
  obtainₛ P, fp, spec := ⟪x ∈ X ↦ y ∈ X | ⟨x, y⟩[_] ∈ F⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total => exact fun x hx => ⟨(j (lift x hx)).val, edge hx⟩
  case bound =>
    intro x y hx hy
    exact (fn.2 x y (j (lift x hx)).val hy (edge hx)).symm ▸ cover hx
  have agrees (x : ((hod_model_l Z)).Domain) (hx : M.mem x.val X) :
      M.PairMember (kp_pair_l (ZF.modelsKP Z)) x.val (j x).val P :=
    (spec x.val (j x).val).mpr ⟨hx, same x ((cut x.val).mp hx).1⟩
  obtain ⟨G, graph, orbit⟩ :=
    hod_critical_orbit_graph_l Z hw s next ((cut (s 0).val).mpr ⟨start, (s 0).property⟩) fp agrees
  exact ⟨X, G, cut, trans, graph, orbit⟩

/-- 保留原限制图的临界点、严格增长和逐项移位，供后续反射层复用同一内部序列图。 -/
theorem sharp4HOD_rank_critical_graph_l {ω α V F : M.Domain}
    (hw : M.IsOmega ω) (rank : V_d (kp_pair_l (ZF.modelsKP Z)) α V) (wf : WellFounded M.mem)
    {j : ((hod_model_l Z)).Domain → ((hod_model_l Z)).Domain} (elem : Pe_d j)
    {m : ((hod_model_l Z)).Domain} (ord : M.IsOrdinal m.val) (moved : j m ≠ m) (mV : M.mem m.val V)
    (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F)
    (same : ∀ x : ((hod_model_l Z)).Domain, M.mem x.val V → M.PairMember (kp_pair_l (ZF.modelsKP Z)) x.val (j x).val F)
    (closed : ∀ x : ((hod_model_l Z)).Domain, M.mem x.val V → M.mem (j x).val V) :
    ∃ (s : Nat → ((hod_model_l Z)).Domain) (X G : M.Domain),
      (∀ b : ((hod_model_l Z)).Domain, M.mem b.val (s 0).val → j b = b) ∧
      (∀ n, M.IsOrdinal (s n).val) ∧ (∀ n, s (n + 1) = j (s n)) ∧
      (∀ m n, m < n → M.mem (s m).val (s n).val) ∧
      (∀ (q : HodCriticalQuery) k, q.truth s k ↔ q.truth s (k + 1)) ∧
      (∀ n, M.mem (s n).val X) ∧ (∀ x, M.mem x X ↔ M.mem x V ∧ Hod_d x) ∧
      M.TransitiveSet X ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω X ∧
      ∀ n a, Num_d n a → Rd_entry_d a (s n).val G := by
  obtain ⟨s, fixed, ordinal, next, increasing, shift⟩ :=
    sharp4HOD_critical_sequence_l Z wf elem ⟨m, ord, moved⟩
  have start : M.mem (s 0).val V := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ordinal 0) ord with eq | less | more
    · exact eq.symm ▸ mV
    · exact v_transitive_l (kp_pair_l (ZF.modelsKP Z)) rank m.val mV (s 0).val less
    · exact (moved (fixed m more)).elim
  obtain ⟨X, G, cut, trans, graph, orbit⟩ := hod_critical_rank_graph_l Z hw rank s next start fn same closed
  have inside (n : Nat) : M.mem (s n).val X := by
    obtain ⟨a, ha⟩ := num_exists_l (ZF.modelsKP Z) n
    exact graph.output_mem_of_pairMember (orbit n a ha)
  exact ⟨s, X, G, fixed, ordinal, next, increasing,
    fun q k => shift q.formula q.closed (fun i => q.indices.get i + k),
    inside, cut, trans, graph, orbit⟩

/-- 有了秩截段上的限制图，可构造临界序列的对象模型实数。
    它对全 HOD 的无界查询按各自的反射条件读回，有界查询由成员满包含自动读回。 -/
theorem sharp4HOD_rank_critical_real_l {ω α V F : M.Domain}
    (hw : M.IsOmega ω) (rank : V_d (kp_pair_l (ZF.modelsKP Z)) α V) (wf : WellFounded M.mem)
    {j : ((hod_model_l Z)).Domain → ((hod_model_l Z)).Domain} (elem : Pe_d j)
    {m : ((hod_model_l Z)).Domain} (ord : M.IsOrdinal m.val) (moved : j m ≠ m) (mV : M.mem m.val V)
    (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F)
    (same : ∀ x : ((hod_model_l Z)).Domain, M.mem x.val V → M.PairMember (kp_pair_l (ZF.modelsKP Z)) x.val (j x).val F)
    (closed : ∀ x : ((hod_model_l Z)).Domain, M.mem x.val V → M.mem (j x).val V) :
    ∃ (s : Nat → ((hod_model_l Z)).Domain) (X G D : M.Domain),
      (∀ n, s (n + 1) = j (s n)) ∧ (∀ n, M.IsOrdinal (s n).val) ∧
      (∀ n, M.mem (s n).val X) ∧ (∀ x, M.mem x X ↔ M.mem x V ∧ Hod_d x) ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G ω X ∧ (∀ n a, Num_d n a → Rd_entry_d a (s n).val G) ∧
      M.MemberSubset D ω ∧
      (∀ q, ∃ b, M.mem b ω ∧ HodCriticalNativeCode_d Z ω q b) ∧
      ∀ (hs : ∀ n, M.mem (s n).val X) (q : HodCriticalQuery) b,
        HodCriticalNativeCode_d Z ω q b →
        let L := rt_model_l X ⟨⟨(s 0).val, hs 0⟩⟩
        let t (n : Nat) : L.Domain := ⟨(s n).val, hs n⟩
        (M.mem b D ↔ q.truth t 0) ∧
        (q.formula.IsDelta0 ∨ (q.truth t 0 ↔ q.truth s 0) →
          (M.mem b D ↔ ∃ p : HodCriticalQuery,
            HodCriticalQuery.decode q.encode = some p ∧ p.truth s 0) ∧
          ∀ k, M.mem b D ↔ q.truth s k) := by
  obtain ⟨s, X, G, _, ordinal, next, _, shift, inside, cut, trans, graph, orbit⟩ :=
    sharp4HOD_rank_critical_graph_l Z hw rank wf elem ord moved mV fn same closed
  let L := rt_model_l X ⟨⟨(s 0).val, inside 0⟩⟩
  let t (n : Nat) : L.Domain := ⟨(s n).val, inside n⟩
  obtain ⟨D, sub, read⟩ := sharp4HOD_local_real_l Z hw t graph orbit
  refine ⟨s, X, G, D, next, ordinal, inside, cut, graph, orbit, sub,
    HodCriticalNativeCode_d.exists_l Z hw, ?_⟩
  intro hs q b code
  have localRead := read q b code
  refine ⟨localRead, ?_⟩
  intro reflect
  have agreement : q.truth t 0 ↔ q.truth s 0 := by
    rcases reflect with bounded | agreed
    · let i (x : L.Domain) : ((hod_model_l Z)).Domain := ⟨x.val, ((cut x.val).mp x.property).2⟩
      have inj : Function.Injective i := fun x y eq => Subtype.ext (congrArg (fun (z : ((hod_model_l Z)).Domain) => z.val) eq)
      have full (x : L.Domain) (y : ((hod_model_l Z)).Domain) :
          ((hod_model_l Z)).mem y (i x) ↔ ∃ z, L.mem z x ∧ i z = y :=
        ⟨fun h => ⟨⟨y.val, trans x.val x.property y.val h⟩, h, Subtype.ext rfl⟩,
          fun ⟨z, hz, eq⟩ => eq ▸ hz⟩
      let ρ : Env L q.indices.length := ⟨fun i => t (q.indices.get i + 0), fun _ => t 0⟩
      exact (delta0_image_l i inj full bounded ρ).trans
        (Formula.closed_env_l q.formula q.closed (funext fun _ => Subtype.ext rfl))
    · exact agreed
  have first := localRead.trans agreement
  have readHost : (∃ p : HodCriticalQuery, HodCriticalQuery.decode q.encode = some p ∧ p.truth s 0) ↔
      q.truth s 0 := by
    constructor
    · rintro ⟨p, hp, truth⟩
      rw [q.decode_encode_l] at hp
      exact (Option.some.inj hp).symm ▸ truth
    · exact fun h => ⟨q, q.decode_encode_l, h⟩
  refine ⟨first.trans readHost.symm, fun k => first.trans ?_⟩
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => exact ih.trans (shift q k)

end YesMetaZFC.SetTheory.InnerModel
