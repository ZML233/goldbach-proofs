import Conjectures.YesMetaSetTheory.SharpLrealCofinalTargetSelfEmbedding.CofinalTarget
import YesMetaZFC.Model.SetTheory.EM.StandardTerm

/-! # 沿同一正规超幂搬运相对类中的命名码位 -/

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

/-- 命名蓝图的顺序为不可分辨元、附加名字、默认名字。 -/
noncomputable def sharp_seed_class_env_l {L : Structure} {n m : Nat}
    (a : Fin n → L.Domain) (r : Fin m → L.Domain) (u₀ : L.Domain) : Env L (n + m + 1) :=
  ⟨Fin.lastCases u₀ (Fin.addCases a r), fun _ => u₀⟩

theorem sharp_seed_class_env_image_l {L T : Structure} (f : L.Domain → T.Domain)
    {n m : Nat} (a : Fin n → L.Domain) (r : Fin m → L.Domain) (u₀ : L.Domain) :
    image_env_l f (sharp_seed_class_env_l a r u₀) =
      sharp_seed_class_env_l (f ∘ a) (f ∘ r) (f u₀) := by
  rw [Env.mk.injEq]
  refine ⟨funext fun i => ?_, rfl⟩
  refine Fin.lastCases (motive := fun q =>
    (image_env_l f (sharp_seed_class_env_l a r u₀)).bound q =
      (sharp_seed_class_env_l (f ∘ a) (f ∘ r) (f u₀)).bound q) ?_ (fun i => ?_) i
  · simp only [image_env_l, sharp_seed_class_env_l, Fin.lastCases_last]
  · refine Fin.addCases (m := n) (n := m) (motive := fun q =>
      (image_env_l f (sharp_seed_class_env_l a r u₀)).bound q.castSucc =
        (sharp_seed_class_env_l (f ∘ a) (f ∘ r) (f u₀)).bound q.castSucc) ?_ ?_ i
    · intro j
      simp only [image_env_l, sharp_seed_class_env_l, Fin.lastCases_castSucc, Fin.addCases_left,
        Function.comp_apply]
    · intro j
      simp only [image_env_l, sharp_seed_class_env_l, Fin.lastCases_castSucc, Fin.addCases_right,
        Function.comp_apply]

/-- 一个原位在指定集合的所有全类递增元组上读取同一公式。 -/
noncomputable def SharpSeedClassUniform_d (Z : M.Models ZF) {S : M.Domain}
    (H V b : M.Domain) {n m : Nat} (φ : Formula 1 (n + m + 1)) :
    (Fin m → (la_model_l S (ZF.models_kpi_l Z)).Domain) →
      (la_model_l S (ZF.models_kpi_l Z)).Domain → Prop :=
  fun r u₀ =>
    ∀ a : Fin n → (la_model_l S (ZF.models_kpi_l Z)).Domain,
      (∀ i, M.mem (a i).val H) → (∀ i j, i < j → M.mem (a i).val (a j).val) →
      (M.mem b V ↔ Formula.satisfies (sharp_seed_class_env_l a r u₀) φ)

private def seed_class_bit_env_l (H S V b u₀ : M.Domain) {m : Nat}
    (r : Fin m → M.Domain) : Env M (m + 5) :=
  ⟨Fin.cases H (Fin.cases S (Fin.cases V (Fin.cases b (Fin.cases u₀ r)))), fun _ => u₀⟩

private def seed_class_bit_coord_m {m n : Nat} (i : Fin n) : Term (m + 5 + n) :=
  .bound ⟨i.val, by omega⟩

private noncomputable def seed_class_bit_slots_m {m n : Nat} :
    Fin (n + m + 1) → Term (m + 5 + n) :=
  Fin.lastCases (lr_shift_l n (.bound 4 : Term (m + 5)))
    (Fin.addCases seed_class_bit_coord_m (fun j => lr_shift_l n (.bound j.succ.succ.succ.succ.succ)))

private noncomputable def seed_class_bit_order_m (m n : Nat) : Formula 1 (m + 5 + n) :=
  st_conj_m fun i : Fin n => st_conj_m fun j : Fin n =>
    if i < j then .mem (seed_class_bit_coord_m i) (seed_class_bit_coord_m j) else .truth

private noncomputable def seed_class_bit_guard_m (m n : Nat) : Formula 1 (m + 5 + n) :=
  .conj (seed_class_bit_order_m m n) (st_conj_m fun i : Fin n =>
    la_m (lr_shift_l n (.bound 1 : Term (m + 5))) (seed_class_bit_coord_m i))

private noncomputable def seed_class_bit_read_m {m n : Nat} (φ : Formula 1 (n + m + 1)) :
    Formula 1 (m + 5 + n) :=
  .iff (.mem (lr_shift_l n (.bound 3 : Term (m + 5))) (lr_shift_l n (.bound 2 : Term (m + 5))))
    (la_rel_m φ (lr_shift_l n (.bound 1 : Term (m + 5))) (seed_class_bit_slots_m (m := m) (n := n)))

private noncomputable def seed_class_bit_m {m n : Nat} (φ : Formula 1 (n + m + 1)) :
    Formula 1 (m + 5) :=
  lr_all_m n .newest (.imp (seed_class_bit_guard_m m n) (seed_class_bit_read_m (m := m) (n := n) φ))

private theorem seed_class_bit_closed_l {m n : Nat} (φ : Formula 1 (n + m + 1))
    (closed : φ.FreeClosed) : (seed_class_bit_m (m := m) (n := n) φ).FreeClosed := by
  have ordered : (seed_class_bit_order_m m n).FreeClosed := by
    unfold seed_class_bit_order_m
    apply st_conj_closed_l
    intro i
    apply st_conj_closed_l
    intro j
    split
    · exact ⟨rfl, rfl⟩
    · trivial
  have belongs : (st_conj_m fun i : Fin n =>
      la_m (lr_shift_l n (.bound 1 : Term (m + 5))) (seed_class_bit_coord_m i)).FreeClosed := by
    apply st_conj_closed_l
    intro i
    exact la_m_freeClosed _ _ (lr_shift_closed_l n (.bound 1 : Term (m + 5))) rfl
  have slots : ∀ i, (seed_class_bit_slots_m (m := m) (n := n) i).freeSupport = [] := by
    intro i
    refine Fin.lastCases (motive := fun q =>
      (seed_class_bit_slots_m (m := m) (n := n) q).freeSupport = []) ?_ (fun q => ?_) i
    · simp only [seed_class_bit_slots_m, Fin.lastCases_last, lr_shift_closed_l] <;> rfl
    · refine Fin.addCases (m := n) (n := m) (motive := fun j =>
        (seed_class_bit_slots_m (m := m) (n := n) j.castSucc).freeSupport = []) ?_ ?_ q
      · intro j
        simp only [seed_class_bit_slots_m, Fin.lastCases_castSucc, Fin.addCases_left] <;> rfl
      · intro j
        simp only [seed_class_bit_slots_m, Fin.lastCases_castSucc, Fin.addCases_right,
          lr_shift_closed_l] <;> rfl
  unfold seed_class_bit_m seed_class_bit_guard_m seed_class_bit_read_m
  apply lr_all_closed_l _ _ _ rfl
  exact ⟨⟨ordered, belongs⟩, ⟨⟨lr_shift_closed_l n (.bound 3 : Term (m + 5)),
    lr_shift_closed_l n (.bound 2 : Term (m + 5))⟩,
    la_rel_closed_l φ closed _ _ (lr_shift_closed_l n (.bound 1 : Term (m + 5))) slots⟩⟩

private theorem seed_class_bit_guard_sat_l {m n : Nat} (Z : M.Models ZF)
    {H S V b u₀ : M.Domain} (r : Fin m → M.Domain) (v : Fin n → M.Domain) :
    Formula.satisfies (lr_env_l (seed_class_bit_env_l H S V b u₀ r) v) (seed_class_bit_guard_m m n) ↔
      (∀ i j, i < j → M.mem (v i) (v j)) ∧ (∀ i, La_d S (v i)) := by
  let ρ := seed_class_bit_env_l H S V b u₀ r
  let σ := lr_env_l ρ v
  have coord (i : Fin n) : (seed_class_bit_coord_m (m := m) i).eval σ = v i :=
    lr_env_bound_l ρ v i
  have source : (lr_shift_l n (.bound 1 : Term (m + 5))).eval σ = S :=
    lr_shift_sat_l ρ v (.bound 1)
  change Formula.satisfies σ (seed_class_bit_guard_m m n) ↔ _
  rw [seed_class_bit_guard_m, Formula.satisfies_conj_iff]
  refine and_congr ?_ ?_
  · change Definitional.Semantics.satisfies Semantics.interpretation σ
      (seed_class_bit_order_m m n) ↔ _
    simp only [seed_class_bit_order_m, st_conj_sat_l]
    constructor
    · intro rows i j lt
      have row := rows i j
      change Formula.satisfies σ
        (if i < j then .mem (seed_class_bit_coord_m i) (seed_class_bit_coord_m j) else .truth) at row
      simpa only [ite_eq_left lt, Formula.satisfies_mem_iff, coord] using row
    · intro increasing i j
      change Formula.satisfies σ
        (if i < j then .mem (seed_class_bit_coord_m i) (seed_class_bit_coord_m j) else .truth)
      by_cases lt : i < j
      · simpa only [ite_eq_left lt, Formula.satisfies_mem_iff, coord] using increasing i j lt
      · simp only [ite_eq_right lt, Formula.satisfies_truth_iff]
  · let tests (i : Fin n) := la_m (lr_shift_l n (.bound 1 : Term (m + 5)))
      (seed_class_bit_coord_m i)
    change Definitional.Semantics.satisfies Semantics.interpretation σ (st_conj_m tests) ↔ _
    rw [st_conj_sat_l]
    apply forall_congr'
    intro i
    change Formula.satisfies σ (la_m (lr_shift_l n (.bound 1 : Term (m + 5)))
      (seed_class_bit_coord_m i)) ↔ La_d S (v i)
    rw [la_sat_l (ZF.modelsKP Z), source, coord]

private theorem seed_class_bit_read_sat_l (Z : M.Models ZF)
    {S H V b : M.Domain} (ts : M.TransitiveSet S)
    {m n : Nat} (φ : Formula 1 (n + m + 1)) (closed : φ.FreeClosed)
    (r : Fin m → (la_model_l S (ZF.models_kpi_l Z)).Domain)
    (u₀ : (la_model_l S (ZF.models_kpi_l Z)).Domain)
    (a : Fin n → (la_model_l S (ZF.models_kpi_l Z)).Domain) :
    Formula.satisfies (lr_env_l (seed_class_bit_env_l H S V b u₀.val (fun i => (r i).val))
      (fun i => (a i).val)) (seed_class_bit_read_m (m := m) (n := n) φ) ↔
      (M.mem b V ↔ Formula.satisfies (sharp_seed_class_env_l a r u₀) φ) := by
  let ρ := seed_class_bit_env_l H S V b u₀.val (fun i => (r i).val)
  let v (i : Fin n) := (a i).val
  let σ := lr_env_l ρ v
  let τ := sharp_seed_class_env_l a r u₀
  have slots (i : Fin (n + m + 1)) :
      (seed_class_bit_slots_m (m := m) (n := n) i).eval σ = (τ.bound i).val := by
    refine Fin.lastCases (motive := fun q =>
      (seed_class_bit_slots_m (m := m) (n := n) q).eval σ = (τ.bound q).val) ?_ (fun q => ?_) i
    · simp only [seed_class_bit_slots_m, τ, sharp_seed_class_env_l, Fin.lastCases_last]
      exact lr_shift_sat_l ρ v (.bound 4)
    · refine Fin.addCases (m := n) (n := m) (motive := fun j =>
        (seed_class_bit_slots_m (m := m) (n := n) j.castSucc).eval σ =
          (τ.bound j.castSucc).val) ?_ ?_ q
      · intro j
        simp only [seed_class_bit_slots_m, τ, sharp_seed_class_env_l, Fin.lastCases_castSucc,
          Fin.addCases_left]
        exact lr_env_bound_l ρ v j
      · intro j
        simp only [seed_class_bit_slots_m, τ, sharp_seed_class_env_l, Fin.lastCases_castSucc,
          Fin.addCases_right]
        exact lr_shift_sat_l ρ v (.bound j.succ.succ.succ.succ.succ)
  have seed : (lr_shift_l n (.bound 1 : Term (m + 5))).eval σ = S :=
    lr_shift_sat_l ρ v (.bound 1)
  have index : (lr_shift_l n (.bound 3 : Term (m + 5))).eval σ = b :=
    lr_shift_sat_l ρ v (.bound 3)
  have code : (lr_shift_l n (.bound 2 : Term (m + 5))).eval σ = V :=
    lr_shift_sat_l ρ v (.bound 2)
  rw [seed_class_bit_read_m, Formula.satisfies_iff_iff]
  exact iff_congr (by rw [Formula.satisfies_mem_iff, index, code])
    (la_rel_sat_l (ZF.models_kpi_l Z) S ts φ closed τ σ _ _ seed slots)

private theorem seed_class_bit_sat_l (Z : M.Models ZF)
    {S H V b : M.Domain} (ts : M.TransitiveSet S)
    {m n : Nat} (φ : Formula 1 (n + m + 1)) (closed : φ.FreeClosed)
    (r : Fin m → (la_model_l S (ZF.models_kpi_l Z)).Domain)
    (u₀ : (la_model_l S (ZF.models_kpi_l Z)).Domain) :
    Formula.satisfies (seed_class_bit_env_l H S V b u₀.val (fun i => (r i).val))
      (seed_class_bit_m (m := m) (n := n) φ) ↔ SharpSeedClassUniform_d Z H V b (m := m) (n := n) φ r u₀ := by
  let ρ := seed_class_bit_env_l H S V b u₀.val (fun i => (r i).val)
  change Formula.satisfies ρ (lr_all_m n .newest
    (.imp (seed_class_bit_guard_m m n) (seed_class_bit_read_m (m := m) (n := n) φ))) ↔ _
  rw [lr_all_sat_l]
  constructor
  · intro h a inside increasing
    let v (i : Fin n) := (a i).val
    have sent := (Formula.satisfies_imp_iff ..).mp (h v inside)
      ((seed_class_bit_guard_sat_l Z (fun i => (r i).val) v).mpr
        ⟨increasing, fun i => (a i).property⟩)
    exact (seed_class_bit_read_sat_l Z ts φ closed r u₀ a).mp sent
  · intro h v inside
    apply (Formula.satisfies_imp_iff ..).mpr
    intro test
    have read := (seed_class_bit_guard_sat_l Z (fun i => (r i).val) v).mp test
    let a (i : Fin n) : (la_model_l S (ZF.models_kpi_l Z)).Domain := ⟨v i, read.2 i⟩
    exact (seed_class_bit_read_sat_l Z ts φ closed r u₀ a).mpr (h a inside read.1)

/-- 真类真值通过背景初等映射和成员满的共尾坍塌。像大集中的新元组
    也由原公式覆盖，且保留固定的原码位与全部名字。 -/
theorem sharp_seed_class_uniform_image_l (Z : M.Models ZF) (W : N.Models ZF)
    (f : M.Domain → N.Domain) (ef : Pe_d (M := M) (N := N) f)
    (i : N.Domain → M.Domain) (inj : Function.Injective i)
    (full : ∀ a y, M.mem y (i a) ↔ ∃ q, N.mem q a ∧ i q = y)
    (cofinal : ∀ a, M.IsOrdinal a → ∃ q, M.mem a (i q))
    {S H V b : M.Domain} (ts : M.TransitiveSet S) (seed : i (f S) = S)
    (fixV : i (f V) = V) (fixb : i (f b) = b)
    {m n : Nat} (φ : Formula 1 (n + m + 1)) (closed : φ.FreeClosed)
    (r : Fin m → (la_model_l S (ZF.models_kpi_l Z)).Domain)
    (u₀ : (la_model_l S (ZF.models_kpi_l Z)).Domain)
    (fixr : ∀ j, i (f (r j).val) = (r j).val) (fixu : i (f u₀.val) = u₀.val)
    (read : SharpSeedClassUniform_d Z H V b (m := m) (n := n) φ r u₀) :
    SharpSeedClassUniform_d Z (i (f H)) V b (m := m) (n := n) φ r u₀ := by
  let L := la_model_l S (ZF.models_kpi_l Z)
  let T := la_model_l (f S) (ZF.models_kpi_l W)
  obtain ⟨g, _, gVal⟩ := sharp_lx_elementary_l Z W f ef ts
  obtain ⟨k, ke, ko, kVal⟩ := sharp_lx_cofinal_inclusion_l Z W i inj full cofinal seed
  let r' : Fin m → T.Domain := g ∘ r
  let u' : T.Domain := g u₀
  have hr (j : Fin m) : k (r' j) = r j :=
    Subtype.ext ((kVal (r' j)).trans ((congrArg i (gVal (r j))).trans (fixr j)))
  have hu : k u' = u₀ :=
    Subtype.ext ((kVal u').trans ((congrArg i (gVal u₀)).trans fixu))
  let σ : Env M (m + 5) := seed_class_bit_env_l H S V b u₀.val (fun j => (r j).val)
  let η : Env N (m + 5) := seed_class_bit_env_l (f H) (f S) (f V) (f b) u'.val (fun j => (r' j).val)
  have env : image_env_l f σ = η := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases (gVal u₀).symm (fun j => (gVal (r j)).symm)))))), (funext fun _ => (gVal u₀).symm)⟩
  let ξ : Env M 1 := ⟨fun _ => S, fun _ => S⟩
  have trans := ef (Formula.isTransitive (.newest : Term 1)) (Formula.isTransitive_freeClosed _ rfl) ξ
  simp only [Formula.satisfies_isTransitive_iff] at trans
  have tf : N.TransitiveSet (f S) := trans.mp ts
  have moved := (ef (seed_class_bit_m (m := m) (n := n) φ)
    (seed_class_bit_closed_l (m := m) (n := n) φ closed) σ).mp
      ((seed_class_bit_sat_l Z ts φ closed r u₀).mpr read)
  rw [env] at moved
  have readQ := (seed_class_bit_sat_l W tf φ closed r' u').mp moved
  intro a inside increasing
  obtain ⟨a', ha⟩ := wt_collect_l (P := fun (j : Fin n) (v : T.Domain) => k v = a j)
    (fun j => ko (a j))
  have vals (j : Fin n) : i (a' j).val = (a j).val := (kVal (a' j)).symm.trans
    (congrArg (fun t : L.Domain => t.val) (ha j))
  have member {x y : N.Domain} : M.mem (i x) (i y) ↔ N.mem x y :=
    KP.kp_mem_image_l i inj full
  have insideQ (j : Fin n) : N.mem (a' j).val (f H) := by
    apply member.mp
    rw [vals j]
    exact inside j
  have incQ (s t : Fin n) (lt : s < t) : N.mem (a' s).val (a' t).val := by
    apply member.mp
    rw [vals s, vals t]
    exact increasing s t lt
  have bit : M.mem b V ↔ N.mem (f b) (f V) := by
    have h := member (x := f b) (y := f V)
    rw [fixb, fixV] at h
    exact h
  have truth := ke φ closed (sharp_seed_class_env_l a' r' u')
  rw [sharp_seed_class_env_image_l, show k ∘ a' = a from funext ha,
    show k ∘ r' = r from funext hr, hu] at truth
  exact bit.trans ((readQ a' insideQ incQ).trans truth)

end YesMetaZFC.SetTheory.InnerModel.Relative
