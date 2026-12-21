import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.CriticalPoint
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.HullFormula
import YesMetaZFC.SetTheory.Definitional.Project.ClosedEnv
import YesMetaZFC.Model.SetTheory.EM.FiniteSupport

/-! # 同一组不可分辨元生成的全模型移位

Devlin 第 V 章 2.1 的有限支撑论证。每个元素由一个有限不可分辨元元组
和一条唯一值公式给出。对递增支撑读回公式，得到与选取定义无关的移位；
对实际可构造类使用序数后继移位，得到非平凡初等自嵌入。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

private abbrev OrdinalIndex (M : Structure.{u}) := {a : M.Domain // M.IsOrdinal a}

/-- 原隶属语言的严格递增有限元组具有共同真值。 -/
noncomputable def SharpOrderIndiscernible_d
    (s : {a : M.Domain // M.IsOrdinal a} → N.Domain) : Prop :=
  ∀ {n : Nat} (a b : Fin n → OrdinalIndex M),
    (∀ i k, i.val < k.val → M.mem (a i).val (a k).val) →
    (∀ i k, i.val < k.val → M.mem (b i).val (b k).val) →
    ∀ (φ : Formula 1 n), φ.FreeClosed → ∀ z : N.Domain,
      Formula.satisfies (⟨fun i => s (a i), fun _ => z⟩ : Env N n) φ ↔
        Formula.satisfies (⟨fun i => s (b i), fun _ => z⟩ : Env N n) φ

private theorem sharp_finite_index_bound_l (k : M.Models KP) (base : OrdinalIndex M)
    {n} (a : Fin n → OrdinalIndex M) :
    ∃ b, M.IsOrdinal b ∧ ∀ i, M.mem (a i).val b := by
  induction n with
  | zero => exact ⟨base.val, base.property, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨b, ob, hb⟩ := ih (fun i => a i.succ)
    rcases KP.ordinal_trichotomy_l k (a 0).property ob with eq | low | high
    · obtain ⟨c, oc, step⟩ := KP.ordinal_successor_l k ob
      have first : M.mem (a 0).val c := by
        rw [eq]
        exact step.predecessor_mem
      exact ⟨c, oc, Fin.cases first (fun i =>
        oc.transitive b step.predecessor_mem (a i.succ).val (hb i))⟩
    · exact ⟨b, ob, Fin.cases low hb⟩
    · obtain ⟨c, oc, step⟩ := KP.ordinal_successor_l k (a 0).property
      exact ⟨c, oc, Fin.cases step.predecessor_mem (fun i =>
        oc.transitive (a 0).val step.predecessor_mem (a i.succ).val
          ((a 0).property.transitive b high (a i.succ).val (hb i)))⟩

/-- 任意有限元组通过排序去重与闭公式代换沿同一保序映射搬运。 -/
private theorem sharp_shift_tuple_l (k : M.Models KP) (base : OrdinalIndex M)
    {s : OrdinalIndex M → N.Domain} (ind : SharpOrderIndiscernible_d s)
    (shift : OrdinalIndex M → OrdinalIndex M)
    (monotone : ∀ a b, M.mem a.val b.val → M.mem (shift a).val (shift b).val)
    {n} (a : Fin n → OrdinalIndex M) (φ : Formula 1 n) (closed : φ.FreeClosed)
    (z : N.Domain) :
    Formula.satisfies (⟨fun i => s (a i), fun _ => z⟩ : Env N n) φ ↔
      Formula.satisfies (⟨fun i => s (shift (a i)), fun _ => z⟩ : Env N n) φ := by
  obtain ⟨b, ob, bounded⟩ := sharp_finite_index_bound_l k base a
  let within (i : Fin n) : {x // M.mem x b} := ⟨(a i).val, bounded i⟩
  obtain ⟨support, order, cover⟩ := wt_ordinal_sort_l k.1 ob (List.ofFn within)
  let c (i : Fin support.length) : OrdinalIndex M :=
    ⟨(support.get i).val, ob.mem (support.get i).property⟩
  have position (i : Fin n) : ∃ j, c j = a i := by
    obtain ⟨j, same⟩ := List.mem_iff_get.mp
      ((cover (within i)).mpr (List.mem_ofFn.mpr ⟨i, rfl⟩))
    have sameValue : (support.get j).val = (within i).val :=
      congrArg (fun p : {x // M.mem x b} => p.val) same
    exact ⟨j, Subtype.ext sameValue⟩
  obtain ⟨idx, read⟩ := wt_collect_l position
  have increasing (i j : Fin support.length) (ij : i.val < j.val) :
      M.mem (c i).val (c j).val :=
    (List.pairwise_iff_getElem.mp order) i.val j.val i.isLt j.isLt ij
  let args (i : Fin n) : Term support.length := .bound (idx i)
  let ψ : Formula 1 support.length := φ.bind args
  have hψ : ψ.FreeClosed :=
    (Definitional.Formula.freeClosed_bind_iff_of_closed args (fun _ => rfl) φ).mpr closed
  let source : Env N support.length := ⟨fun i => s (c i), fun _ => z⟩
  let target : Env N support.length := ⟨fun i => s (shift (c i)), fun _ => z⟩
  have lhs : Formula.satisfies source ψ ↔
      Formula.satisfies (⟨fun i => s (a i), fun _ => z⟩ : Env N n) φ :=
    (Formula.satisfies_bind source args φ).trans
      (Formula.closed_env_l φ closed (funext fun i => congrArg s (read i)))
  have rhs : Formula.satisfies target ψ ↔
      Formula.satisfies (⟨fun i => s (shift (a i)), fun _ => z⟩ : Env N n) φ :=
    (Formula.satisfies_bind target args φ).trans
      (Formula.closed_env_l φ closed (funext fun i => congrArg (s ∘ shift) (read i)))
  exact lhs.symm.trans ((ind c (shift ∘ c) increasing
    (fun i j ij => monotone (c i) (c j) (increasing i j ij)) ψ hψ z).trans rhs)

/-- 把唯一值断言写成一条可直接使用不可分辨性的闭公式。 -/
private theorem sharp_unique_schema_formula_l (ext : Extensional N) {n} (d : UnarySchema n) :
    ∃ φ : Formula 1 n, φ.FreeClosed ∧
      ∀ ρ : Env N n, Formula.satisfies ρ φ ↔
        ∃ x, ∀ y, d.denote ρ y ↔ y = x := by
  let args (i : Fin n) : Term (n+2) := .bound i.succ.succ
  let φ : Formula 1 n := .existsE (.conj d.code.erase (.forallE (.imp
    (pred_m d args .newest) (Formula.extensionalEq .newest (.bound 1)))))
  have closed : φ.FreeClosed := ⟨d.code.closed,
    pred_m_freeClosed d args _ (fun _ => rfl) rfl, by simp -implicitDefEqProofs⟩
  refine ⟨φ, closed, fun ρ => ?_⟩
  change Formula.satisfies ρ (.existsE _) ↔ _
  rw [Formula.satisfies_exists_iff]
  apply exists_congr
  intro x
  rw [Formula.satisfies_conj_iff, Formula.satisfies_forall_iff]
  have read (y : N.Domain) :
      Formula.satisfies ((ρ.push x).push y)
        (.imp (pred_m d args .newest) (Formula.extensionalEq .newest (.bound 1))) ↔
        (d.denote ρ y → y = x) := by
    rw [Formula.satisfies_imp_iff]
    exact imp_congr
      ((pred_sat_l N d _ args .newest).trans
        (sharp_schema_env_l d (funext fun _ => rfl) y))
      (Formula.satisfies_extensionalEq_iff_eq ext _ .newest (.bound 1))
  refine (and_congr (UnarySchema.denote_iff d ρ x).symm (forall_congr' read)).trans ?_
  exact ⟨fun ⟨hx, unique⟩ y => ⟨unique y, fun h => h.symm ▸ hx⟩,
    fun h => ⟨(h x).mpr rfl, fun y => (h y).mp⟩⟩

private abbrev SeedDefinition (M : Structure.{u}) :=
  Σ n : Nat, (Fin n → OrdinalIndex M) × UnarySchema n

private noncomputable def sharp_shift_graph_d
    (s : OrdinalIndex M → N.Domain) (shift : OrdinalIndex M → OrdinalIndex M)
    (z x y : N.Domain) : Prop :=
  ∃ d : SeedDefinition M,
    (∀ t, d.2.2.denote ⟨fun i => s (d.2.1 i), fun _ => z⟩ t ↔ t = x) ∧
    (∀ t, d.2.2.denote ⟨fun i => s (shift (d.2.1 i)), fun _ => z⟩ t ↔ t = y)

/-- 将待搬运元组的全部唯一值定义一次绑定，再对共同支撑使用不可分辨性。 -/
private theorem sharp_shift_graph_truth_l (k : M.Models KP) (base : OrdinalIndex M)
    {s : OrdinalIndex M → N.Domain} (ind : SharpOrderIndiscernible_d s)
    (shift : OrdinalIndex M → OrdinalIndex M)
    (monotone : ∀ a b, M.mem a.val b.val → M.mem (shift a).val (shift b).val)
    {n} {z : N.Domain} {x y : Fin n → N.Domain}
    (graphs : ∀ i, sharp_shift_graph_d s shift z (x i) (y i))
    (φ : Formula 1 n) (closed : φ.FreeClosed) :
    Formula.satisfies (⟨x, fun _ => z⟩ : Env N n) φ ↔
      Formula.satisfies (⟨y, fun _ => z⟩ : Env N n) φ := by
  unfold sharp_shift_graph_d at graphs
  obtain ⟨definitions, defines⟩ := wt_collect_l graphs
  let support := (List.ofFn (fun i => List.ofFn (definitions i).2.1)).flatten
  have hit (i : Fin n) (j : Fin (definitions i).1) :
      ∃ p : Fin support.length, support.get p = (definitions i).2.1 j := by
    apply List.mem_iff_get.mp
    exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_ofFn.mpr ⟨j, rfl⟩⟩
  let idx (i : Fin n) (j : Fin (definitions i).1) := Classical.choose (hit i j)
  let body (b : Nat) (p : Fin support.length → Term b) (w : Fin n → Term b) : Formula 1 b :=
    .conj (st_conj_m (fun i => pred_m (definitions i).2.2 (fun j => p (idx i j)) (w i)))
      (φ.bind w)
  let ψ : Formula 1 support.length := st_bind_m n body
  have hψ : ψ.FreeClosed := st_bind_closed_l body (fun _ p w hp hw =>
    ⟨st_conj_closed_l _ (fun i =>
      pred_m_freeClosed (definitions i).2.2 _ (w i) (fun j => hp (idx i j)) (hw i)),
      (Definitional.Formula.freeClosed_bind_iff_of_closed w hw φ).mpr closed⟩)
  have read (values : OrdinalIndex M → N.Domain) (out : Fin n → N.Domain)
      (h : ∀ i t, (definitions i).2.2.denote
        ⟨fun j => values ((definitions i).2.1 j), fun _ => z⟩ t ↔ t = out i) :
      Formula.satisfies (⟨values ∘ support.get, fun _ => z⟩ : Env N support.length) ψ ↔
        Formula.satisfies (⟨out, fun _ => z⟩ : Env N n) φ := by
    have expand : Formula.satisfies (⟨values ∘ support.get, fun _ => z⟩ : Env N support.length) ψ ↔
        ∃ w : Fin n → N.Domain, (∀ i, w i = out i) ∧
          Formula.satisfies (⟨w, fun _ => z⟩ : Env N n) φ := by
      apply st_bind_sat_l
      intro b η p w hp _
      change Formula.satisfies η (.conj _ _) ↔ _
      rw [Formula.satisfies_conj_iff]
      have conjunction := st_conj_sat_l η
        (fun i => pred_m (definitions i).2.2 (fun j => p (idx i j)) (w i))
      change Formula.satisfies η (st_conj_m _) ↔ _ at conjunction
      rw [conjunction]
      refine and_congr (forall_congr' fun i => (pred_sat_l N _ _ _ _).trans ?_) ?_
      · exact (sharp_schema_env_l (definitions i).2.2 (funext fun j =>
          (hp (idx i j)).trans (congrArg values (Classical.choose_spec (hit i j)))) _).trans (h i _)
      · exact (Formula.satisfies_bind η w φ).trans (Formula.closed_env_l φ closed rfl)
    refine expand.trans ?_
    exact ⟨fun ⟨w, same, truth⟩ => funext same ▸ truth, fun truth => ⟨out, fun _ => rfl, truth⟩⟩
  exact (read s x (fun i => (defines i).1)).symm.trans
    ((sharp_shift_tuple_l k base ind shift monotone support.get ψ hψ z).trans
      (read (s ∘ shift) y (fun i => (defines i).2)))

/-- 每个元素由不可分辨元的有限元组唯一确定时，实际保序移位延拓为初等映射。 -/
theoremₛ sharp_indiscernible_embedding_l (k : M.Models KP) (base : {a : M.Domain // M.IsOrdinal a})
    (ext : Extensional N) {s : {a : M.Domain // M.IsOrdinal a} → N.Domain}
    (ind : SharpOrderIndiscernible_d s)
    (generates : ∀ x, SharpDefinableFrom_d (fun y => ∃ i, s i = y) x)
    (shift : {a : M.Domain // M.IsOrdinal a} → {a : M.Domain // M.IsOrdinal a})
    (monotone : ∀ a b, M.mem a.val b.val → M.mem (shift a).val (shift b).val) :
    ∃ j : N.Domain → N.Domain, Pe_d j ∧ ∀ i, j (s i) = s (shift i) := by
  obtain ⟨z⟩ := N.nonempty
  have total (x : N.Domain) : ∃ y, sharp_shift_graph_d s shift z x y := by
    obtain ⟨n, p, d, hp, unique⟩ := generates x
    obtain ⟨a, ha⟩ := wt_collect_l hp
    have source (t : N.Domain) : d.denote ⟨fun i => s (a i), fun _ => z⟩ t ↔ t = x :=
      (sharp_schema_env_l d (funext ha) t).trans (unique t)
    obtain ⟨φ, closed, spec⟩ := sharp_unique_schema_formula_l ext d
    have truth := (spec _).mpr ⟨x, source⟩
    obtain ⟨y, target⟩ := (spec _).mp
      ((sharp_shift_tuple_l k base ind shift monotone a φ closed z).mp truth)
    exact ⟨y, ⟨n, a, d⟩, source, target⟩
  let j (x : N.Domain) := Classical.choose (total x)
  have graph (x : N.Domain) : sharp_shift_graph_d s shift z x (j x) :=
    Classical.choose_spec (total x)
  have elem : Pe_d j := by
    intro n φ closed ρ
    have byGraph := sharp_shift_graph_truth_l k base ind shift monotone
      (x := ρ.bound) (y := fun i => j (ρ.bound i))
      (fun i => graph (ρ.bound i)) φ closed
    let source : Env N n := ⟨ρ.bound, fun _ => z⟩
    let target : Env N n := ⟨fun i => j (ρ.bound i), fun _ => z⟩
    exact (Formula.closed_env_l φ closed (ρ := ρ) (η := source) rfl).trans
      (byGraph.trans
        (Formula.closed_env_l φ closed (ρ := target) (η := image_env_l j ρ) rfl))
  refine ⟨j, elem, fun i => ?_⟩
  let d : UnarySchema 1 := { code := closedₛ Formula.extensionalEq .newest (.bound 1) }
  have seed (a : OrdinalIndex M) (x : N.Domain) :
      d.denote ⟨fun _ => s a, fun _ => z⟩ x ↔ x = s a :=
    (UnarySchema.denote_iff d _ _).trans (Formula.satisfies_extensionalEq_iff_eq ext _ _ _)
  have fixed : sharp_shift_graph_d s shift z (s i) (s (shift i)) :=
    ⟨⟨1, fun _ => i, d⟩, seed i, seed (shift i)⟩
  let φ : Formula 1 2 := Formula.extensionalEq .newest (.bound 1)
  have same := sharp_shift_graph_truth_l k base ind shift monotone
    (x := fun _ : Fin 2 => s i)
    (y := Fin.cases (j (s i)) (fun _ => s (shift i)))
    (Fin.cases (graph (s i)) (fun _ => fixed)) φ (by simp -implicitDefEqProofs [φ])
  exact (Formula.satisfies_extensionalEq_iff_eq ext _ .newest (.bound 1)).mp
    (same.mp ((Formula.satisfies_extensionalEq_iff_eq ext _ .newest (.bound 1)).mpr rfl))

/-- 对实际的 L 使用后继移位。临界点由所得自嵌入恢复。 -/
theoremₛ sharp4L_indiscernible_successor_l (Z : M.Models ZF) (wf : WellFounded M.mem)
    {ω : M.Domain} (hw : M.IsOmega ω)
    (s : {a : M.Domain // M.IsOrdinal a} → (l_model_l (ZF.models_kpi_l Z)).Domain)
    (ind : SharpOrderIndiscernible_d s)
    (increasing : ∀ a b, M.mem a.val b.val → M.mem (s a).val (s b).val)
    (generates : ∀ x, SharpDefinableFrom_d (fun y => ∃ i, s i = y) x) :
    let L := l_model_l (ZF.models_kpi_l Z)
    ∃ j : L.Domain → L.Domain, Pe_d j ∧
      (∀ a b, M.SuccessorOf b.val a.val → j (s a) = s b) ∧
      ∃ κ : L.Domain, M.IsOrdinal κ.val ∧ M.mem κ.val (j κ).val ∧
        ∀ x : L.Domain, M.mem x.val κ.val → j x = x := by
  let k := ZF.modelsKP Z
  let L := l_model_l (ZF.models_kpi_l Z)
  let base : OrdinalIndex M := ⟨ω, hw.isOrdinal k⟩
  let shift (a : OrdinalIndex M) : OrdinalIndex M :=
    ⟨Classical.choose (KP.ordinal_successor_l k a.property),
      (Classical.choose_spec (KP.ordinal_successor_l k a.property)).1⟩
  have next (a : OrdinalIndex M) : M.SuccessorOf (shift a).val a.val :=
    (Classical.choose_spec (KP.ordinal_successor_l k a.property)).2
  have preserve (a b : OrdinalIndex M) (ab : M.mem a.val b.val) :
      M.mem (shift a).val (shift b).val := by
    apply ((next b) (shift a).val).mpr
    rcases KP.ordinal_trichotomy_l k (shift a).property b.property with eq | low | high
    · right
      intro x
      rw [eq]
    · exact Or.inl low
    · rcases ((next a) b.val).mp high with ba | eq
      · exact (KP.mem_irrefl_d k b.val (b.property.transitive a.val ab b.val ba)).elim
      · have same := k.1.eq_of_same_members b.val a.val eq
        have loop : M.mem a.val a.val := by
          simpa only [same] using ab
        exact (KP.mem_irrefl_d k a.val loop).elim
  obtain ⟨j, elem, onSeeds⟩ :=
    sharp_indiscernible_embedding_l k base (l_model_zf_l Z).1 ind generates shift preserve
  have moved : ∃ x : L.Domain, j x ≠ x := by
    refine ⟨s base, fun eq => ?_⟩
    have step := increasing base (shift base) (next base).predecessor_mem
    have same := (onSeeds base).symm.trans eq
    exact KP.mem_irrefl_d k (s base).val (same ▸ step)
  obtain ⟨κ, ord, up, fixed, _⟩ := sharp4L_critical_point_l Z wf elem moved
  refine ⟨j, elem, ?_, κ, ord, up, fixed⟩
  intro a b step
  have eq : (shift a).val = b.val := k.1.eq_of_same_members _ _
    (fun x => ((next a) x).trans (step x).symm)
  exact (onSeeds a).trans (congrArg s (Subtype.ext eq))

end YesMetaZFC.SetTheory.InnerModel
