import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.SkolemHull
import YesMetaZFC.SetTheory.InnerModel.Order.Uniform
import YesMetaZFC.Model.SetTheory.EM.StandardTerm

/-! # Jensen 层中有限参数的唯一值 -/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {N : Structure.{u}}

/-- 由种子中的一个有限元组在原成员语言中唯一确定。 -/
noncomputable def SharpDefinableFrom_d (P : N.Domain → Prop) (x : N.Domain) : Prop :=
  ∃ (n : Nat) (p : Fin n → N.Domain) (φ : UnarySchema n), (∀ i, P (p i)) ∧
    ∀ y, φ.denote ⟨p, fun _ => x⟩ y ↔ y = x

theoremₛ sharp_schema_env_l {n} (φ : UnarySchema n) {ρ η : Env N n} (e : ρ.bound = η.bound)
    (x : N.Domain) : φ.denote ρ x ↔ φ.denote η x :=
  (UnarySchema.denote_iff φ ρ x).trans ((Formula.closed_env_l _ φ.code.closed
    (funext (Fin.cases rfl fun i => congrFun e i))).trans (UnarySchema.denote_iff φ η x).symm)

theoremₛ sharp_seed_definable_l (ext : Extensional N) {P : N.Domain → Prop} {x} (hx : P x) :
    SharpDefinableFrom_d P x := by
  let φ : UnarySchema 1 := { code := closedₛ Formula.extensionalEq .newest (.bound 1) }
  refine ⟨1, fun _ => x, φ, fun _ => hx, ?_⟩
  intro y
  exact (UnarySchema.denote_iff φ _ _).trans (Formula.satisfies_extensionalEq_iff_eq ext _ _ _)

private noncomputable def sharp_min_schema_m {n} (φ : UnarySchema n) : UnarySchema n where
  code := closedₛ[by
    exact ⟨φ.code.closed, ⟨pred_m_freeClosed φ _ _ (fun _ => rfl) rfl,
      binary_pred_closed_l js_less_s.schema Fin.elim0 _ _ (fun i => Fin.elim0 i) rfl rfl⟩⟩]
    .conj φ.code.erase (.forallE (.imp (pred_m φ (fun i => .bound i.succ.succ) .newest)
      (.neg (binary_pred_m js_less_s.schema Fin.elim0 .newest (.bound 1)))))

private theoremₛ sharp_order_slots_l {n} (ψ : BinarySchema 0) (ρ : Env N n) (x y : N.Domain) :
    Formula.satisfies ((ρ.push x).push y) (binary_pred_m ψ Fin.elim0 .newest (.bound 1)) ↔
      ψ.denote ⟨Fin.elim0, ρ.free⟩ y x := by
  let η := (ρ.push x).push y
  have same : (⟨fun i : Fin 0 => (Fin.elim0 i : Term (n+2)).eval η, η.free⟩ : Env N 0) =
      ⟨Fin.elim0, ρ.free⟩ := by
    rw [Env.mk.injEq]
    exact ⟨funext (fun i => Fin.elim0 i), rfl⟩
  have read := binary_pred_sat_l ψ η Fin.elim0 .newest (.bound 1)
  rw [same] at read
  simpa only [η, Definitional.Term.eval_newest, Definitional.Project.Term.eval_bound_one_push,
    Definitional.Project.Term.eval_bound_zero_push] using read

private theoremₛ sharp_min_schema_sat_l {n} (φ : UnarySchema n) (ρ : Env N n) (x : N.Domain) :
    (sharp_min_schema_m φ).denote ρ x ↔
      φ.denote ρ x ∧ ∀ y, φ.denote ρ y → ¬ js_less_s.schema.denote ⟨Fin.elim0, ρ.free⟩ y x := by
  rw [UnarySchema.denote_iff, sharp_min_schema_m, Definitional.ClosedFormula.erase_of_open]
  change Formula.satisfies (ρ.push x) (.conj φ.code.erase _) ↔ _
  rw [Formula.satisfies_conj_iff]
  refine and_congr (UnarySchema.denote_iff φ ρ x).symm ?_
  rw [Formula.satisfies_forall_iff]
  refine forall_congr' fun y => ?_
  rw [Formula.satisfies_imp_iff, Formula.satisfies_neg_iff]
  exact imp_congr ((pred_sat_l N φ _ _ _).trans (sharp_schema_env_l φ (funext fun _ => rfl) y))
    (not_congr (sharp_order_slots_l js_less_s.schema ρ x y))

/-- 用 Jensen 序为每个存在公式在给定层中构造同参数的唯一见证。 -/
theoremₛ sharp_jensen_least_l {M : Structure.{u}} (K : M.Models KPi)
    {α C : M.Domain} (ord : M.IsOrdinal α) (layer : Jh_value_d α C)
    (hn : Nonempty {x // M.mem x C}) {n} (φ : UnarySchema n) (ρ : Env (rt_model_l C hn) n)
    (yes : ∃ x, φ.denote ρ x) :
    ∃ x, φ.denote ρ x ∧ ∃ ψ : UnarySchema n, ∀ y, ψ.denote ρ y ↔ y = x := by
  let k := (KPi.models_iff_l.mp K).1
  obtainₛ s, hs := ⟪succₛ(α)⟫ via k
  obtain_dep ⟨D, hD⟩ := jh_value_exists_l K s
  obtain_dep ⟨Y, _, hY⟩ := jh_definable_l K ord hs layer hD hn φ ρ
  let T := rt_model_l C hn
  have read (x : T.Domain) : M.mem x.val Y ↔ φ.denote ρ x :=
    (hY x.val).trans ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨x.property, hx⟩⟩
  obtain_dep ⟨R, order, _, orderRead⟩ := jh_local_wellorder_l K ord layer
  have inhabited : ∃ y, M.mem y Y := by
    obtain ⟨y, hy⟩ := yes
    exact ⟨y.val, (read y).mpr hy⟩
  obtain_dep ⟨x₀, hxY, least⟩ := order.least Y (fun x hx => ((hY x).mp hx).1) inhabited
  let x : T.Domain := ⟨x₀, ((hY x₀).mp hxY).1⟩
  let env : Env T 0 := ⟨Fin.elim0, ρ.free⟩
  have hx := (read x).mp hxY
  refine ⟨x, hx, sharp_min_schema_m φ, fun y => (sharp_min_schema_sat_l φ ρ y).trans ?_⟩
  constructor
  · rintro ⟨hy, noEarlier⟩
    rcases least y.val ((read y).mpr hy) with eq | before
    · exact Subtype.ext (k.1.eq_of_same_members _ _ eq).symm
    · exact (noEarlier x hx ((orderRead hn env x y).mpr before)).elim
  · rintro rfl
    refine ⟨hx, fun y hy earlier => ?_⟩
    have entry := (orderRead hn env y x).mp earlier
    rcases least y.val ((read y).mpr hy) with eq | before
    · have same : y = x := Subtype.ext (k.1.eq_of_same_members x.val y.val eq).symm
      rw [same] at entry
      exact order.linear.2.1.1 x.val x.property entry
    · exact order.linear.2.1.1 x.val x.property
        (order.linear.2.1.2 x.val x.property y.val y.property x.val x.property before entry)


/-- 有限个已定义参数可同时代入另一条唯一值图式。 -/
theoremₛ sharp_definable_comp_l {P : N.Domain → Prop} {n} (φ : UnarySchema n)
    (ρ : Env N n) (x : N.Domain) (defs : ∀ i, SharpDefinableFrom_d P (ρ.bound i))
    (unique : ∀ y, φ.denote ρ y ↔ y = x) : SharpDefinableFrom_d P x := by
  have present (i : Fin n) : ∃ w : Σ k : Nat, (Fin k → N.Domain) × UnarySchema k,
      (∀ j, P (w.2.1 j)) ∧ ∀ y, w.2.2.denote ⟨w.2.1, fun _ => ρ.bound i⟩ y ↔ y = ρ.bound i := by
    obtain_dep ⟨k, p, ψ, hp, hψ⟩ := defs i
    exact ⟨⟨k, p, ψ⟩, hp, hψ⟩
  obtain_dep ⟨d, spec⟩ := wt_collect_l present
  let all : List N.Domain := (List.ofFn (fun i => List.ofFn (d i).2.1)).flatten
  have hit (i : Fin n) (j : Fin (d i).1) : ∃ k : Fin all.length, all.get k = (d i).2.1 j := by
    apply List.mem_iff_get.mp
    exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_ofFn.mpr ⟨j, rfl⟩⟩
  let idx (i : Fin n) (j : Fin (d i).1) := Classical.choose (hit i j)
  have support (j : Fin all.length) : P (all.get j) := by
    obtain_dep ⟨l, hl, member⟩ := List.mem_flatten.mp (List.get_mem all j)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨k, eq⟩ := List.mem_ofFn.mp member
    exact eq ▸ (spec i).1 k
  let body (b : Nat) (p : Fin (all.length + 1) → Term b) (w : Fin n → Term b) : Formula 1 b :=
    .conj (st_conj_m (fun i => pred_m (d i).2.2 (fun j => p (idx i j).succ) (w i))) (pred_m φ w (p 0))
  have closed : (st_bind_m n body).FreeClosed :=
    st_bind_closed_l body (fun _ p w hp hw => ⟨st_conj_closed_l _
      (fun i => pred_m_freeClosed (d i).2.2 _ (w i) (fun j => hp (idx i j).succ) (hw i)),
      pred_m_freeClosed φ w (p 0) hw (hp 0)⟩)
  let ψ : UnarySchema all.length := { code := closedₛ[closed] st_bind_m n body }
  let η : Env N all.length := ⟨all.get, fun _ => x⟩
  refine ⟨all.length, all.get, ψ, support, ?_⟩
  intro y
  refine (UnarySchema.read_open (st_bind_m n body) closed η y).trans ?_
  have read : Formula.satisfies (η.push y) (st_bind_m n body) ↔
      ∃ w : Fin n → N.Domain, (∀ i, w i = ρ.bound i) ∧ φ.denote ⟨w, ρ.free⟩ y := by
    apply st_bind_sat_l
    intro b τ p w hp _
    change Formula.satisfies τ (.conj _ _) ↔ _
    rw [Formula.satisfies_conj_iff]
    have conjunction := st_conj_sat_l τ (fun i => pred_m (d i).2.2 (fun j => p (idx i j).succ) (w i))
    change Formula.satisfies τ (st_conj_m _) ↔ _ at conjunction
    rw [conjunction]
    refine and_congr (forall_congr' fun i => (pred_sat_l N _ _ _ _).trans ?_) ((pred_sat_l N _ _ _ _).trans ?_)
    · refine (sharp_schema_env_l (d i).2.2 (funext fun j => ?_) _).trans ((spec i).2 _)
      exact (hp (idx i j).succ).trans (Classical.choose_spec (hit i j))
    · rw [hp 0]
      exact sharp_schema_env_l φ rfl y
  refine read.trans ⟨?_, fun hy => ⟨ρ.bound, fun _ => rfl, (unique y).mpr hy⟩⟩
  rintro ⟨w, same, hφ⟩
  exact (unique y).mp ((sharp_schema_env_l φ (funext same) y).mp hφ)

/-- 每个混合种子元组可用两个参数块加一个有限坐标重排表示。 -/
private theoremₛ sharp_split_seeds_l {A B : N.Domain → Prop} {k} (p : Fin k → N.Domain)
    (support : ∀ i, A (p i) ∨ B (p i)) :
    ∃ (n m : Nat) (a : Fin n → N.Domain) (b : Fin m → N.Domain) (f : Fin k → Fin (n+m)),
      (∀ i, A (a i)) ∧ (∀ i, B (b i)) ∧ ∀ i, Fin.addCases a b (f i) = p i := by
  classical
  let l := (List.ofFn p).filter fun x => decide (A x)
  let r := (List.ofFn p).filter fun x => decide (B x)
  have index (i : Fin k) : ∃ j : Fin (l.length + r.length),
      Fin.addCases (motive := fun _ => N.Domain) l.get r.get j = p i := by
    have occurs : p i ∈ List.ofFn p := List.mem_ofFn.mpr ⟨i, rfl⟩
    rcases support i with left | right
    · obtain ⟨j, eq⟩ := List.mem_iff_get.mp
        (show p i ∈ l from List.mem_filter.mpr ⟨occurs, decide_eq_true left⟩)
      exact ⟨j.castAdd r.length, (Fin.addCases_left (motive := fun _ => N.Domain) j).trans eq⟩
    · obtain ⟨j, eq⟩ := List.mem_iff_get.mp
        (show p i ∈ r from List.mem_filter.mpr ⟨occurs, decide_eq_true right⟩)
      exact ⟨j.natAdd l.length, (Fin.addCases_right (motive := fun _ => N.Domain) j).trans eq⟩
  obtain_dep ⟨f, hf⟩ := wt_collect_l index
  exact ⟨l.length, r.length, l.get, r.get, f,
    fun j => of_decide_eq_true (List.mem_filter.mp (List.get_mem l j)).2,
    fun j => of_decide_eq_true (List.mem_filter.mp (List.get_mem r j)).2, hf⟩

theoremₛ sharp_definable_blocks_l (A B : N.Domain → Prop) (x : N.Domain) :
    SharpDefinableFrom_d (fun y => A y ∨ B y) x ↔
      ∃ (n m : Nat) (p : Fin n → N.Domain) (q : Fin m → N.Domain)
        (φ : UnarySchema (n+m)), (∀ i, A (p i)) ∧ (∀ i, B (q i)) ∧
        ∀ y, φ.denote ⟨Fin.addCases p q, fun _ => x⟩ y ↔ y = x := by
  constructor
  · rintro ⟨k, p, φ, support, unique⟩
    obtain_dep ⟨n, m, a, b, f, ha, hb, read⟩ := sharp_split_seeds_l p support
    let args : Fin k → Term (n+m+1) := fun i => .bound (f i).succ
    let body := pred_m φ args .newest
    have closed : body.FreeClosed := pred_m_freeClosed φ args _ (fun _ => rfl) rfl
    let ψ : UnarySchema (n+m) := { code := closedₛ[closed] body }
    refine ⟨n, m, a, b, ψ, ha, hb, fun y => ?_⟩
    exact (UnarySchema.read_open body closed _ y).trans
      ((pred_sat_l N φ _ args _).trans ((sharp_schema_env_l φ (funext read) y).trans (unique y)))
  · rintro ⟨n, m, p, q, φ, hp, hq, unique⟩
    refine ⟨n + m, Fin.addCases p q, φ, ?_, unique⟩
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.addCases_left] using Or.inl (hp j)
    · simpa only [Fin.addCases_right] using Or.inr (hq j)



/-- 空集支点在源成员语言中无参数定义。 -/
noncomputable def sharp_empty_schema_m : UnarySchema 0 where
  code := closedₛ .forallE (.neg (.mem .newest (.bound 1)))

theoremₛ sharp_empty_schema_l {M : Structure.{u}} (ext : Extensional M)
    {C : M.Domain} (tr : M.TransitiveSet C) (hn : Nonempty {x // M.mem x C})
    (d : (rt_model_l C hn).Domain) (empty : ∀ x, ¬ M.mem x d.val)
    (ρ : Env (rt_model_l C hn) 0) (x : (rt_model_l C hn).Domain) :
    sharp_empty_schema_m.denote ρ x ↔ x = d := by
  rw [UnarySchema.denote_iff]
  change Formula.satisfies (ρ.push x) (.forallE (.neg (.mem .newest (.bound 1)))) ↔ _
  rw [Formula.satisfies_forall_iff]
  change (∀ y : (rt_model_l C hn).Domain, ¬ M.mem y.val x.val) ↔ _
  exact ⟨fun h => Subtype.ext (ext.eq_of_same_members _ _
      (fun y => iff_of_false (fun hy => h ⟨y, tr _ x.property _ hy⟩ hy) (empty y))),
    fun e y => e.symm ▸ empty y.val⟩



/-- 将一个无参数可定义对象作为固定实参代入一元图式。 -/
theoremₛ sharp_bind_point_l {n} (φ : UnarySchema (n+1)) (δ : UnarySchema 0)
    (ρ : Env N n) (d : N.Domain)
    (point : ∀ y, δ.denote ⟨Fin.elim0, ρ.free⟩ y ↔ y = d) :
    ∃ ψ : UnarySchema n, ∀ x, ψ.denote ρ x ↔ φ.denote (ρ.push d) x := by
  let terms : Fin (n+1) → Term (n+2) := fin_cases .newest (fun i => .bound i.succ.succ)
  have closed (i : Fin (n+1)) : (terms i).freeSupport = [] := by
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  let body : Formula 1 (n+1) :=
    .existsE (.conj (pred_m δ Fin.elim0 .newest) (pred_m φ terms (.bound 1)))
  have hc : body.FreeClosed := ⟨pred_m_freeClosed δ Fin.elim0 _ (fun i => Fin.elim0 i) rfl,
    pred_m_freeClosed φ terms _ closed rfl⟩
  let ψ : UnarySchema n := { code := closedₛ[hc] body }
  refine ⟨ψ, fun x => ?_⟩
  refine (UnarySchema.read_open body hc ρ x).trans ?_
  change Formula.satisfies (ρ.push x) (.existsE (.conj _ _)) ↔ _
  rw [Formula.satisfies_exists_iff]
  have read (y : N.Domain) :
      Formula.satisfies ((ρ.push x).push y) (.conj (pred_m δ Fin.elim0 .newest)
        (pred_m φ terms (.bound 1))) ↔ y = d ∧ φ.denote (ρ.push y) x := by
    rw [Formula.satisfies_conj_iff]
    refine and_congr ((pred_sat_l N δ _ _ _).trans ?_) ((pred_sat_l N φ _ _ _).trans ?_)
    · exact (sharp_schema_env_l δ (funext fun i => Fin.elim0 i) y).trans (point y)
    · exact sharp_schema_env_l φ (funext (Fin.cases rfl (fun _ => rfl))) x
  exact (exists_congr read).trans
    ⟨fun ⟨y, hy, h⟩ => hy ▸ h, fun h => ⟨d, rfl, h⟩⟩

end YesMetaZFC.SetTheory.InnerModel
