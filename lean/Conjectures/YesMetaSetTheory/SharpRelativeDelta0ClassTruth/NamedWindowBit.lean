import YesMetaZFC.Model.SetTheory.EM.StandardTerm
import YesMetaZFC.Model.SetTheory.LevyReflection.GaifmanTransfer
import YesMetaZFC.Model.SetTheory.Source.ClosureSyntax
import Conjectures.YesMetaSetTheory.SharpRelativeEnumerationCofinalCut.NamedPredicate

/-! # 原实数码位的有界窗口读法 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v

/-- 同一个位在窗口中所有递增元组上解释同一个扩充公式。 -/
def Sharp_named_window_bit_d {M : Structure.{u}} {X : M.Domain}
    {nx : Nonempty {x // M.mem x X}} (H a D bit : M.Domain) (ha : M.mem a X)
    {n : Nat} (p : LpExpandedFormula n) : Prop :=
  ∀ g : Fin n → (rt_model_l X nx).Domain, (∀ i, M.mem (g i).val H) →
    (∀ i j, i < j → M.mem (g i).val (g j).val) →
    (M.mem bit D ↔ lp_expanded_satisfies_l
      (fun x : (rt_model_l X nx).Domain => M.mem x.val a)
      ⟨g, fun _ => ⟨a, ha⟩⟩ p)

private def sharp_window_env_l {M : Structure.{u}} (X H a D bit : M.Domain) : Env M 5 :=
  ⟨Fin.cases X (Fin.cases H (Fin.cases a (Fin.cases D (fun _ => bit)))), fun _ => a⟩

private def sharp_window_coord_m {n : Nat} (i : Fin n) : Term (5 + n) :=
  .bound ⟨i.val, by omega⟩

private noncomputable def sharp_window_order_m (n : Nat) : Formula 1 (5 + n) :=
  st_conj_m fun i : Fin n => st_conj_m fun j : Fin n =>
    if i < j then .mem (sharp_window_coord_m i) (sharp_window_coord_m j) else .truth

private noncomputable def sharp_window_body_m {n : Nat} (p : LpExpandedFormula n) :
    Formula 1 (5 + n) :=
  .imp (sharp_window_order_m n)
    (.iff (.mem (lr_shift_l n (.bound 4 : Term 5)) (lr_shift_l n (.bound 3 : Term 5)))
      (lr_rel_m (sharp_named_formula_m p .newest (fun i => .bound i.succ))
        (lr_shift_l n (.newest : Term 5))
        (Fin.cases (lr_shift_l n (.bound 2 : Term 5)) sharp_window_coord_m)))

private noncomputable def sharp_window_bit_m {n : Nat} (p : LpExpandedFormula n) : Formula 1 5 :=
  lr_all_m n (.bound 1) (sharp_window_body_m p)

private theorem sharp_window_order_closed_l (n : Nat) : (sharp_window_order_m n).FreeClosed := by
  unfold sharp_window_order_m
  apply st_conj_closed_l
  intro i
  apply st_conj_closed_l
  intro j
  split
  · exact ⟨rfl, rfl⟩
  · trivial

private theorem sharp_window_bit_closed_l {n : Nat} (p : LpExpandedFormula n)
    (closed : p.FreeClosed) : (sharp_window_bit_m p).FreeClosed := by
  unfold sharp_window_bit_m sharp_window_body_m
  apply lr_all_closed_l _ _ _ rfl
  refine ⟨sharp_window_order_closed_l n, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact lr_shift_closed_l n (.bound 4 : Term 5)
  · exact lr_shift_closed_l n (.bound 3 : Term 5)
  · exact lr_rel_closed_l _ (sharp_named_formula_closed_l p closed _ _ rfl (fun _ => rfl))
      _ _ (lr_shift_closed_l n (.newest : Term 5))
      (Fin.cases (lr_shift_closed_l n (.bound 2 : Term 5)) (fun _ => rfl))

private theorem sharp_window_order_delta_l (n : Nat) : (sharp_window_order_m n).IsDelta0 := by
  have finite {d m : Nat} (φ : Fin m → Formula 1 d)
      (bounded : ∀ i, (φ i).IsDelta0) : (st_conj_m φ).IsDelta0 := by
    induction m with
    | zero => exact .truth
    | succ m ih => exact .conj (bounded 0) (ih _ (fun i => bounded i.succ))
  unfold sharp_window_order_m
  apply finite
  intro i
  apply finite
  intro j
  split
  · exact .mem _ _
  · exact .truth

private theorem sharp_window_bit_delta_l {n : Nat} (p : LpExpandedFormula n) :
    (sharp_window_bit_m p).IsDelta0 :=
  lr_all_delta_l _ (.imp (sharp_window_order_delta_l n)
    (.iff (.mem _ _) (lr_rel_delta_l _ _ _)))

private theorem sharp_window_order_sat_l {M : Structure.{u}} {n : Nat}
    (ρ : Env M 5) (v : Fin n → M.Domain) :
    Formula.satisfies (lr_env_l ρ v) (sharp_window_order_m n) ↔
      ∀ i j, i < j → M.mem (v i) (v j) := by
  let η := lr_env_l ρ v
  have coord (i : Fin n) : (sharp_window_coord_m i).eval η = v i := lr_env_bound_l ρ v i
  change Definitional.Semantics.satisfies Semantics.interpretation η (sharp_window_order_m n) ↔ _
  simp only [sharp_window_order_m, st_conj_sat_l]
  constructor
  · intro h i j lt
    have row := h i j
    change Formula.satisfies η
      (if i < j then .mem (sharp_window_coord_m i) (sharp_window_coord_m j) else .truth) at row
    rw [if_pos lt, Formula.satisfies_mem_iff, coord i, coord j] at row
    exact row
  · intro h i j
    change Formula.satisfies η
      (if i < j then .mem (sharp_window_coord_m i) (sharp_window_coord_m j) else .truth)
    by_cases lt : i < j
    · rw [if_pos lt, Formula.satisfies_mem_iff, coord i, coord j]
      exact h i j lt
    · rw [if_neg lt]
      exact (Formula.satisfies_truth_iff _).mpr trivial

private theorem sharp_window_bit_sat_l {M : Structure.{u}}
    (ext : Extensional M) {X H a D bit : M.Domain}
    (tr : M.TransitiveSet X) (sub : M.MemberSubset H X)
    {nx : Nonempty {x // M.mem x X}} (ha : M.mem a X)
    {n : Nat} (p : LpExpandedFormula n) (closed : p.FreeClosed) :
    Formula.satisfies (sharp_window_env_l X H a D bit) (sharp_window_bit_m p) ↔
      Sharp_named_window_bit_d (nx := nx) H a D bit ha p := by
  let N := rt_model_l X nx
  let name : N.Domain := ⟨a, ha⟩
  let ρ := sharp_window_env_l X H a D bit
  let φ : Formula 1 (n + 1) := sharp_named_formula_m p .newest (fun i => .bound i.succ)
  have cφ := sharp_named_formula_closed_l p closed (.newest : Term (n+1))
    (fun i => .bound i.succ) rfl (fun _ => rfl)
  have body (g : Fin n → N.Domain) :
      Formula.satisfies (lr_env_l ρ (fun i => (g i).val)) (sharp_window_body_m p) ↔
        ((∀ i j, i < j → M.mem (g i).val (g j).val) →
          (M.mem bit D ↔ lp_expanded_satisfies_l (fun x : N.Domain => M.mem x.val a)
            ⟨g, fun _ => name⟩ p)) := by
    let v (i : Fin n) := (g i).val
    let η := lr_env_l ρ v
    let ξ : Env N n := ⟨g, fun _ => name⟩
    let X₀ := lr_shift_l n (.newest : Term 5)
    let w : Fin (n + 1) → Term (5 + n) :=
      Fin.cases (lr_shift_l n (.bound 2 : Term 5)) sharp_window_coord_m
    have slots : ∀ i, (w i).eval η = ((ξ.push name).bound i).val :=
      Fin.cases (lr_shift_sat_l ρ v (.bound 2 : Term 5)) (fun i => lr_env_bound_l ρ v i)
    have layerRead := sc_relative_sat_l tr nx φ cφ (ξ.push name) η X₀ w
      (lr_shift_sat_l ρ v (.newest : Term 5)) slots
    have formulaRead := sharp_named_formula_sat_l (rt_model_ext_l ext tr nx) p closed
      name .newest (fun i => .bound i.succ) (ξ.push name) ξ rfl (fun _ => rfl)
    have bitRead : Formula.satisfies η
        (.mem (lr_shift_l n (.bound 4 : Term 5)) (lr_shift_l n (.bound 3 : Term 5))) ↔
        M.mem bit D := by
      rw [Formula.satisfies_mem_iff, lr_shift_sat_l, lr_shift_sat_l]
      exact Iff.rfl
    change Formula.satisfies η (sharp_window_body_m p) ↔ _
    rw [sharp_window_body_m, Formula.satisfies_imp_iff, Formula.satisfies_iff_iff]
    exact imp_congr (sharp_window_order_sat_l ρ v) (iff_congr bitRead (layerRead.trans formulaRead))
  change Formula.satisfies ρ (lr_all_m n (.bound 1) (sharp_window_body_m p)) ↔ _
  rw [lr_all_sat_l]
  constructor
  · intro h g inH ordered
    exact (body g).mp (h (fun i => (g i).val) inH) ordered
  · intro h v inH
    let g (i : Fin n) : N.Domain := ⟨v i, sub _ (inH i)⟩
    exact (body g).mpr (h g inH)

/-- 搬运同一个带量词的读位查询。目标窗口可以有不属于映射像的成员。 -/
theoremₛ Sharp_named_window_bit_d.image_l {M : Structure.{u}} {N : Structure.{v}}
    (extM : Extensional M) (extN : Extensional N) (f : M.Domain → N.Domain)
    (elem : ∀ {n : Nat} (φ : Formula 1 n), φ.FreeClosed → φ.IsDelta0 → ∀ ρ : Env M n,
      Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l f ρ) φ)
    {X H a D bit : M.Domain} (tr : M.TransitiveSet X) (tr' : N.TransitiveSet (f X))
    (sub : M.MemberSubset H X) (sub' : N.MemberSubset (f H) (f X))
    {nx : Nonempty {x // M.mem x X}} {ny : Nonempty {y // N.mem y (f X)}}
    (ha : M.mem a X) (ha' : N.mem (f a) (f X)) {n : Nat}
    (p : LpExpandedFormula n) (closed : p.FreeClosed)
    (read : Sharp_named_window_bit_d (nx := nx) H a D bit ha p) :
    Sharp_named_window_bit_d (nx := ny) (f H) (f a) (f D) (f bit) ha' p := by
  let ρ := sharp_window_env_l X H a D bit
  have env : image_env_l f ρ = sharp_window_env_l (f X) (f H) (f a) (f D) (f bit) := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))), rfl⟩
  have moved := elem (sharp_window_bit_m p) (sharp_window_bit_closed_l p closed)
    (sharp_window_bit_delta_l p) ρ
  rw [env] at moved
  exact (sharp_window_bit_sat_l extN tr' sub' ha' p closed).mp
    (moved.mp ((sharp_window_bit_sat_l extM tr sub ha p closed).mpr read))

end YesMetaZFC.SetTheory.InnerModel
