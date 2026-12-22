import YesMetaZFC.Model.SetTheory.EM.StandardTerm
import YesMetaZFC.Model.SetTheory.LevyReflection.GaifmanTransfer
import YesMetaZFC.Model.SetTheory.Source.ClosureSyntax
import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.NamedPredicate

/-! # 有限实参数的原窗口码位

实参数和实数谓词都由原对象命名。只有序数槽按原次序量化在
不可分辨集合中，使同一码位也约束像中新出现的序数元组。
-/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private def sharp_lr_parameter_layer_env_l {X B : M.Domain}
    {nx : Nonempty {x // M.mem x X}} (tr : M.TransitiveSet X) (bx : M.mem B X)
    {n m : Nat} (a : Fin n → M.Domain) (ax : ∀ i, M.mem (a i) X)
    (r : Fin m → M.Domain) (rb : ∀ i, M.mem (r i) B) : Env (rt_model_l X nx) (n + m) :=
  ⟨Fin.addCases (fun i => ⟨a i, ax i⟩) (fun i => ⟨r i, tr B bx (r i) (rb i)⟩),
    fun _ => ⟨B, bx⟩⟩

/-- 在实际集合层上用原 Baire 集合解释谓词，前段赋序数，后段赋原实参数。 -/
noncomputable def SharpLRWindowParameterTruth_d {X B : M.Domain}
    (tr : M.TransitiveSet X) (bx : M.mem B X)
    {n m : Nat} (a : Fin n → M.Domain) (ax : ∀ i, M.mem (a i) X)
    (r : Fin m → M.Domain) (rb : ∀ i, M.mem (r i) B) (p : LpExpandedFormula (n + m)) : Prop :=
  let N := rt_model_l X ⟨⟨B, bx⟩⟩
  lp_expanded_satisfies_l (fun x : N.Domain => M.mem x.val B)
    (sharp_lr_parameter_layer_env_l tr bx a ax r rb) p

private def param_bit_env_l (X H B D bit : M.Domain) {m : Nat}
    (r : Fin m → M.Domain) : Env M (m + 5) :=
  ⟨Fin.cases X (Fin.cases H (Fin.cases B (Fin.cases D (Fin.cases bit r)))), fun _ => B⟩

private def param_bit_coord_m {m n : Nat} (i : Fin n) : Term (m + 5 + n) :=
  .bound ⟨i.val, by omega⟩

private noncomputable def param_bit_order_m (m n : Nat) : Formula 1 (m + 5 + n) :=
  st_conj_m fun i : Fin n => st_conj_m fun j : Fin n =>
    if i < j then .mem (param_bit_coord_m i) (param_bit_coord_m j) else .truth

private noncomputable def param_bit_slots_m {n m : Nat} : Fin (n + m + 1) → Term (m + 5 + n) :=
  Fin.cases (lr_shift_l n (.bound 2 : Term (m + 5)))
    (Fin.addCases param_bit_coord_m (fun j => lr_shift_l n (.bound j.succ.succ.succ.succ.succ)))

private noncomputable def param_bit_body_m {n m : Nat} (p : LpExpandedFormula (n + m)) :
    Formula 1 (m + 5 + n) :=
  .imp (param_bit_order_m m n)
    (.iff (.mem (lr_shift_l n (.bound 4 : Term (m + 5))) (lr_shift_l n (.bound 3 : Term (m + 5))))
      (lr_rel_m (sharp_named_formula_m p .newest (fun j => .bound j.succ))
        (lr_shift_l n (.newest : Term (m + 5))) (param_bit_slots_m (n := n) (m := m))))

private noncomputable def param_bit_m {n m : Nat} (p : LpExpandedFormula (n + m)) : Formula 1 (m + 5) :=
  lr_all_m n (.bound 1) (param_bit_body_m p)

private theorem param_bit_closed_l {n m : Nat} (p : LpExpandedFormula (n + m))
    (closed : p.FreeClosed) : (param_bit_m p).FreeClosed := by
  have ordered : (param_bit_order_m m n).FreeClosed := by
    unfold param_bit_order_m
    apply st_conj_closed_l
    intro i
    apply st_conj_closed_l
    intro j
    split
    · exact ⟨rfl, rfl⟩
    · trivial
  have slots : ∀ i, (param_bit_slots_m (n := n) (m := m) i).freeSupport = [] := by
    refine Fin.cases (lr_shift_closed_l n (.bound 2 : Term (m + 5))) ?_
    intro i
    refine Fin.addCases (m := n) (n := m)
      (motive := fun j => (param_bit_slots_m (n := n) (m := m) j.succ).freeSupport = []) ?_ ?_ i
    · intro j
      simp only [param_bit_slots_m, Fin.cases_succ, Fin.addCases_left] <;> rfl
    · intro j
      simp only [param_bit_slots_m, Fin.cases_succ, Fin.addCases_right]
      exact lr_shift_closed_l n (.bound j.succ.succ.succ.succ.succ)
  unfold param_bit_m param_bit_body_m
  apply lr_all_closed_l _ _ _ rfl
  exact ⟨ordered, ⟨⟨lr_shift_closed_l n (.bound 4 : Term (m + 5)),
    lr_shift_closed_l n (.bound 3 : Term (m + 5))⟩,
    lr_rel_closed_l _ (sharp_named_formula_closed_l p closed _ _ rfl (fun _ => rfl))
      _ _ (lr_shift_closed_l n (.newest : Term (m + 5))) slots⟩⟩

private theorem param_bit_delta_l {n m : Nat} (p : LpExpandedFormula (n + m)) :
    (param_bit_m p).IsDelta0 := by
  have finite {d k : Nat} (φ : Fin k → Formula 1 d)
      (bounded : ∀ i, (φ i).IsDelta0) : (st_conj_m φ).IsDelta0 := by
    induction k with
    | zero => exact .truth
    | succ k ih => exact .conj (bounded 0) (ih _ (fun i => bounded i.succ))
  have ordered : (param_bit_order_m m n).IsDelta0 := by
    unfold param_bit_order_m
    apply finite
    intro i
    apply finite
    intro j
    split
    · exact .mem _ _
    · exact .truth
  exact lr_all_delta_l _ (.imp ordered (.iff (.mem _ _) (lr_rel_delta_l _ _ _)))

private theorem param_bit_order_sat_l {n m : Nat} (ρ : Env M (m + 5)) (a : Fin n → M.Domain) :
    Formula.satisfies (lr_env_l ρ a) (param_bit_order_m m n) ↔
      ∀ i j, i < j → M.mem (a i) (a j) := by
  let η := lr_env_l ρ a
  have coord (i : Fin n) : (param_bit_coord_m (m := m) i).eval η = a i := lr_env_bound_l ρ a i
  change Definitional.Semantics.satisfies Semantics.interpretation η (param_bit_order_m m n) ↔ _
  simp only [param_bit_order_m, st_conj_sat_l]
  constructor
  · intro rows i j lt
    have row := rows i j
    change Formula.satisfies η
      (if i < j then .mem (param_bit_coord_m i) (param_bit_coord_m j) else .truth) at row
    simpa only [ite_eq_left lt, Formula.satisfies_mem_iff, coord] using row
  · intro ordered i j
    change Formula.satisfies η
      (if i < j then .mem (param_bit_coord_m i) (param_bit_coord_m j) else .truth)
    by_cases lt : i < j
    · simpa only [ite_eq_left lt, Formula.satisfies_mem_iff, coord] using ordered i j lt
    · simp only [ite_eq_right lt, Formula.satisfies_truth_iff]

private theorem param_bit_sat_l (ext : Extensional M) {X H B D bit : M.Domain}
    (tr : M.TransitiveSet X) (sub : M.MemberSubset H X) (bx : M.mem B X)
    {n m : Nat} (r : Fin m → M.Domain) (rb : ∀ i, M.mem (r i) B)
    (p : LpExpandedFormula (n + m)) (closed : p.FreeClosed) :
    Formula.satisfies (param_bit_env_l X H B D bit r) (param_bit_m p) ↔
      ∀ (a : Fin n → M.Domain) (ha : ∀ i, M.mem (a i) H),
        (∀ i j, i < j → M.mem (a i) (a j)) →
        (M.mem bit D ↔ SharpLRWindowParameterTruth_d tr bx a (fun i => sub _ (ha i)) r rb p) := by
  let ρ := param_bit_env_l X H B D bit r
  let nx : Nonempty {x // M.mem x X} := ⟨⟨B, bx⟩⟩
  let N := rt_model_l X nx
  let name : N.Domain := ⟨B, bx⟩
  let φ : Formula 1 (n + m + 1) := sharp_named_formula_m p .newest (fun j => .bound j.succ)
  have cφ := sharp_named_formula_closed_l p closed (.newest : Term (n + m + 1))
    (fun j => .bound j.succ) rfl (fun _ => rfl)
  change Formula.satisfies ρ (lr_all_m n (.bound 1) (param_bit_body_m p)) ↔ _
  rw [lr_all_sat_l]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro ha
  let η := lr_env_l ρ a
  let ordinal (i : Fin n) : N.Domain := ⟨a i, sub _ (ha i)⟩
  let parameter (i : Fin m) : N.Domain := ⟨r i, tr B bx (r i) (rb i)⟩
  let ξ : Env N (n + m) := ⟨Fin.addCases ordinal parameter, fun _ => name⟩
  let u := lr_shift_l n (.newest : Term (m + 5))
  have slots : ∀ i, (param_bit_slots_m (n := n) (m := m) i).eval η = ((ξ.push name).bound i).val := by
    refine Fin.cases (lr_shift_sat_l ρ a (.bound 2 : Term (m + 5))) ?_
    intro i
    refine Fin.addCases (m := n) (n := m) (motive := fun j =>
      (param_bit_slots_m (n := n) (m := m) j.succ).eval η = ((ξ.push name).bound j.succ).val) ?_ ?_ i
    · intro j
      change (Fin.addCases (m := n) (n := m) (motive := fun _ => Term (m + 5 + n))
        param_bit_coord_m (fun k : Fin m => lr_shift_l n (.bound k.succ.succ.succ.succ.succ)) (Fin.castAdd m j)).eval η =
        (ξ.bound (Fin.castAdd m j)).val
      have point : ξ.bound (Fin.castAdd m j) = ordinal j := by
        change Fin.addCases (m := n) (n := m) (motive := fun _ => N.Domain)
          ordinal parameter (Fin.castAdd m j) = ordinal j
        exact Fin.addCases_left (m := n) (n := m) (motive := fun _ => N.Domain)
          (left := ordinal) (right := parameter) j
      rw [point, Fin.addCases_left]
      exact lr_env_bound_l ρ a j
    · intro j
      change (Fin.addCases (m := n) (n := m) (motive := fun _ => Term (m + 5 + n))
        param_bit_coord_m (fun k : Fin m => lr_shift_l n (.bound k.succ.succ.succ.succ.succ)) (Fin.natAdd n j)).eval η =
        (ξ.bound (Fin.natAdd n j)).val
      have point : ξ.bound (Fin.natAdd n j) = parameter j := by
        change Fin.addCases (m := n) (n := m) (motive := fun _ => N.Domain)
          ordinal parameter (Fin.natAdd n j) = parameter j
        exact Fin.addCases_right (m := n) (n := m) (motive := fun _ => N.Domain)
          (left := ordinal) (right := parameter) j
      rw [point, Fin.addCases_right]
      exact lr_shift_sat_l ρ a (.bound j.succ.succ.succ.succ.succ)
  have layerRead := sc_relative_sat_l tr nx φ cφ (ξ.push name) η u (param_bit_slots_m (n := n) (m := m))
    (lr_shift_sat_l ρ a (.newest : Term (m + 5))) slots
  have formulaRead := sharp_named_formula_sat_l (rt_model_ext_l ext tr nx) p closed name
    .newest (fun j => .bound j.succ) (ξ.push name) ξ rfl (fun _ => rfl)
  have bitRead : Formula.satisfies η
      (.mem (lr_shift_l n (.bound 4 : Term (m + 5))) (lr_shift_l n (.bound 3 : Term (m + 5)))) ↔
      M.mem bit D := by
    rw [Formula.satisfies_mem_iff, lr_shift_sat_l, lr_shift_sat_l] <;> rfl
  change Formula.satisfies η (param_bit_body_m p) ↔ _
  rw [param_bit_body_m, Formula.satisfies_imp_iff, Formula.satisfies_iff_iff]
  exact imp_congr (param_bit_order_sat_l ρ a) (iff_congr bitRead (layerRead.trans formulaRead))

/-- 有界初等映射搬运固定实参数的全体有序元组读位，并覆盖实际像中
    新出现的不可分辨元。位编号、位集、参数和实数谓词的名字均固定。 -/
theorem sharp_lr_window_parameter_bit_image_l (ext : Extensional M) (d : M.Domain → M.Domain)
    (delta : ∀ {k : Nat} (φ : Formula 1 k), φ.FreeClosed → φ.IsDelta0 → ∀ ρ : Env M k,
      Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l (M := M) (N := M) d ρ) φ)
    {X H B D bit : M.Domain}
    (tr : M.TransitiveSet X) (tr' : M.TransitiveSet (d X))
    (sub : M.MemberSubset H X) (sub' : M.MemberSubset (d H) (d X))
    (bx : M.mem B X) (bx' : M.mem B (d X))
    (name : d B = B) (code : d D = D) (index : d bit = bit)
    {n m : Nat} (r : Fin m → M.Domain) (rb : ∀ i, M.mem (r i) B) (fixed : ∀ i, d (r i) = r i)
    (p : LpExpandedFormula (n + m)) (closed : p.FreeClosed)
    (read : ∀ (a : Fin n → M.Domain) (ha : ∀ i, M.mem (a i) H),
      (∀ i j, i < j → M.mem (a i) (a j)) →
      (M.mem bit D ↔ SharpLRWindowParameterTruth_d tr bx a (fun i => sub _ (ha i)) r rb p)) :
    ∀ (a : Fin n → M.Domain) (ha : ∀ i, M.mem (a i) (d H)),
      (∀ i j, i < j → M.mem (a i) (a j)) →
      (M.mem bit D ↔ SharpLRWindowParameterTruth_d tr' bx' a (fun i => sub' _ (ha i)) r rb p) := by
  let ρ := param_bit_env_l X H B D bit r
  have eq : image_env_l (M := M) (N := M) d ρ = param_bit_env_l (d X) (d H) B D bit r := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases name (Fin.cases code (Fin.cases index fixed))))),
      funext (fun _ => name)⟩
  have moved := delta (param_bit_m p) (param_bit_closed_l p closed) (param_bit_delta_l p) ρ
  rw [eq] at moved
  exact (param_bit_sat_l ext tr' sub' bx' r rb p closed).mp
    (moved.mp ((param_bit_sat_l ext tr sub bx r rb p closed).mpr read))

end YesMetaZFC.SetTheory.InnerModel.Relative
