import Conjectures.YesMetaSetTheory.SharpDevlinJensenSourceFullL.DevlinRemarkableBits

/-! # 沿真实凝聚映射读取 remarkable 码位 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

variable {A B : M.Domain} {ha : Nonempty {x // M.mem x A}} {hb : Nonempty {x // M.mem x B}}

/-- Read the signed bits on the actual collapsed enumeration. The two pure
    formulas are carried by the inverse collapse to the original model, where
    the regression theorem applies to the lifted coordinates of that same tuple. -/
theoremₛ Sharp_pure_real_d.remarkable_code_of_projected_regression_l
    {ω c R b V real θ G T H a : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω B R V real) (hw : M.IsOmega ω)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c B R) (sub : M.MemberSubset V B) (bB : M.mem b B)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c B b b V)
    (cover : M.MemberSubset ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G θ V)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) G θ)
    (trA : M.TransitiveSet A) (aA : M.mem a A) (empty : ∀ x, ¬ M.mem x a)
    (j : (rt_model_l B hb).Domain → (rt_model_l A ha).Domain) (elem : Pe_d j)
    (mem : ∀ x y : (rt_model_l B hb).Domain, M.mem x.val y.val ↔ M.mem (j x).val (j y).val)
    (tail : ∀ x : (rt_model_l B hb).Domain, M.mem x.val V → M.mem (j x).val H)
    (preserve : Sharp_em_tail_preservation_d Z (ω := ω) (T := T) (nx := ha) H ⟨a, aA⟩) :
    Sharp_remarkable_formula_code_d Z ω T real := by
  intro r n t
  let w := n + 1
  let d := r + w + w
  let head (i : Fin r) : Fin d := (i.castAdd w).castAdd w
  let early (i : Fin w) : Fin d := (i.natAdd r).castAdd w
  let late (i : Fin w) : Fin d := i.natAdd (r + w)
  let first (i : Fin (r + w)) : Fin d := i.castAdd w
  let second : Fin (r + w) → Fin d := Fin.addCases head late
  let bottom : (rt_model_l A ha).Domain := ⟨a, aA⟩
  let default : (rt_model_l B hb).Domain := ⟨b, bB⟩
  have available (i : Fin d) : ∃ x : (rt_model_l B hb).Domain, M.mem x.val V ∧
      ∀ q, Num_d i.val q → Rd_entry_d q x.val G := by
    obtain_dep ⟨q, nq⟩ := num_exists_l (ZF.modelsKP Z) i.val
    obtain_dep ⟨x, hx, row⟩ := en.2.2 q (cover q (num_mem_l Z.1 hw nq))
    exact ⟨⟨x, sub x hx⟩, hx, fun s ns => (num_unique_l Z.1 nq ns) ▸ row⟩
  obtain_dep ⟨p, rows⟩ := wt_collect_l available
  let ρ : Env (rt_model_l B hb) d := ⟨p, fun _ => default⟩
  let η := image_env_l j ρ
  let q := η.bound
  have order (i i' : Fin d) (lt : i.val < i'.val) : M.mem (q i).val (q i').val := by
    obtain_dep ⟨u, nu⟩ := num_exists_l (ZF.modelsKP Z) i.val
    obtain_dep ⟨v, nv⟩ := num_exists_l (ZF.modelsKP Z) i'.val
    have ur := (rows i).2 u nu
    have vr := (rows i').2 v nv
    exact (mem (p i) (p i')).mp (inc.2 u (en.input_mem_of_pairMember ur)
      v (en.input_mem_of_pairMember vr) (num_lt_l Z.1 nu nv lt) _ _ ur vr)
  have firstRead : q ∘ first = Fin.addCases (q ∘ head) (q ∘ early) := by
    funext i
    refine Fin.addCases (motive := fun h => (q ∘ first) h = Fin.addCases (q ∘ head) (q ∘ early) h) ?_ ?_ i
    · intro h
      simp only [first, head, Function.comp_apply, Fin.addCases_left]
    · intro h
      simp only [first, early, Function.comp_apply, Fin.addCases_right]
  have secondRead : q ∘ second = Fin.addCases (q ∘ head) (q ∘ late) := by
    funext i
    refine Fin.addCases (motive := fun h => (q ∘ second) h = Fin.addCases (q ∘ head) (q ∘ late) h) ?_ ?_ i
    · intro h
      simp only [second, Function.comp_apply, Fin.addCases_left]
    · intro h
      simp only [second, late, Function.comp_apply, Fin.addCases_right]
  let below := sharp_term_below_m (kp_pair_l (ZF.modelsKP Z)) t first (early 0)
  let same := sharp_term_same_m (kp_pair_l (ZF.modelsKP Z)) t first second
  have belowClosed : below.FreeClosed :=
    ⟨source_core_closed_l _ (Formula.isEmpty_freeClosed _ rfl),
      st_term_closed_l (kp_pair_l (ZF.modelsKP Z)) t _ _ _ (fun _ => rfl) rfl rfl, rfl, rfl⟩
  have sameClosed : same.FreeClosed :=
    ⟨source_core_closed_l _ (Formula.isEmpty_freeClosed _ rfl),
      st_term_closed_l (kp_pair_l (ZF.modelsKP Z)) t _ _ _ (fun _ => rfl) rfl rfl,
      st_term_closed_l (kp_pair_l (ZF.modelsKP Z)) t _ _ _ (fun _ => rfl) rfl rfl⟩
  have truth (φ : Formula 0 d) (closed : φ.FreeClosed) :
      Sharp_formula_truth_d Z ω real φ ↔ (Definitional.Semantics.satisfies Semantics.interpretation) η φ :=
    (code.formula_truth_l (hn := hb) Z hw src sub bB ind cover en inc φ closed ρ
      (fun i => (rows i).2)).trans ((pure_raise_sat_l φ ρ).symm.trans
        ((elem (pure_raise_m φ) (pure_raise_closed_l φ closed) ρ).trans (pure_raise_sat_l φ η)))
  change Sharp_formula_truth_d Z ω real below → Sharp_formula_truth_d Z ω real same
  intro bit
  let emptyAt (u : (rt_model_l A ha).Domain) := (Definitional.Semantics.satisfies Semantics.interpretation) (η.push u) (source_core_l (Formula.isEmpty .newest))
  let valueAt (s : Fin (r + w) → Fin d) (u x : (rt_model_l A ha).Domain) :=
    (Definitional.Semantics.satisfies Semantics.interpretation) ((η.push u).push x) (st_term_m (kp_pair_l (ZF.modelsKP Z)) t (fun i => .bound (s i).succ.succ) (.bound 1) .newest)
  let ext := rt_model_ext_l Z.1 trA ha
  have readValue (s : Fin (r + w) → Fin d) (u x : (rt_model_l A ha).Domain) :
      valueAt s u x ↔ St_term_native_d (kp_pair_l (ZF.modelsKP Z)) (q ∘ s) u t x :=
    st_term_native_sat_l (kp_pair_l (ZF.modelsKP Z)) ext t ((η.push u).push x) _ _ _
  have premise : ∃ u, emptyAt u ∧ ∃ x : (rt_model_l A ha).Domain, valueAt first u x ∧ M.mem x.val (q (early 0)).val :=
    (truth below belowClosed).mp bit
  obtain_dep ⟨u, emptyU, x, value, small⟩ := premise
  have emptyRead : ∀ y, ¬ (rt_model_l A ha).mem y u :=
    (Formula.satisfies_isEmpty_iff (η.push u) .newest).mp ((source_core_sat_l _ _).mp emptyU)
  have ub : u = bottom := ext.eq_of_same_members u bottom (fun y =>
    iff_of_false (emptyRead y) (empty y.val))
  subst u
  let eval (v : Fin (r + w) → (rt_model_l A ha).Domain) := St_term_native_d (kp_pair_l (ZF.modelsKP Z)) v bottom t x
  have sourceValue : eval (Fin.addCases (q ∘ head) (q ∘ early)) :=
    Eq.mp (congrArg eval firstRead) ((readValue first bottom x).mp value)
  have preserved := @preserve r n (q ∘ head) (q ∘ early) (q ∘ late)
    (fun i => tail _ (rows (head i)).1) (fun i => tail _ (rows (early i)).1)
    (fun i => tail _ (rows (late i)).1)
    (fun i i' lt => order _ _ lt)
    (fun i i' lt => order _ _ (Nat.add_lt_add_left lt r))
    (fun i i' lt => order _ _ (Nat.add_lt_add_left lt (r + w)))
    (fun i i' => order _ _ (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)))
    (fun i i' => order _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt r) (Nat.le_add_right _ _)))
    t x small sourceValue
  have targetValue : eval (q ∘ second) := Eq.mpr (congrArg eval secondRead) preserved
  have result : ∃ e, emptyAt e ∧ ∃ x : (rt_model_l A ha).Domain, valueAt first e x ∧ valueAt second e x :=
    ⟨bottom, emptyU, x, value, (readValue second bottom x).mpr targetValue⟩
  exact (truth same sameClosed).mpr result

end YesMetaZFC.SetTheory.InnerModel
