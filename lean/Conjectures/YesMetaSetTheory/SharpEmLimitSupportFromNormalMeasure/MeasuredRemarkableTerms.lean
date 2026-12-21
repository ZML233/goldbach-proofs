import YesMetaZFC.Model.SetTheory.EM.TailIndependence
import YesMetaZFC.Model.SetTheory.EM.StandardTerm

/-! # 同一正规测度下的标准项回归

标准项保留头部、尾块和基集三个参数段。源公式将默认点放在末槽，
同一弱 Skolem 图读回两个分离尾块上的实际值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private noncomputable def sharp_measured_slots_l {r n m : Nat} : Fin (r + n + m) → Fin (n + (r + m + 1)) :=
  Fin.addCases
    (Fin.addCases (fun i => (i.castAdd m).castSucc.natAdd n) (fun i => i.castAdd (r + m + 1)))
    (fun i => (i.natAdd r).castSucc.natAdd n)

private theoremₛ sharp_measured_slots_read_l {r n m : Nat} (h : Fin r → M.Domain)
    (a : Fin n → M.Domain) (p : Fin m → M.Domain) (u : M.Domain) :
    Fin.addCases a (Pr_values_l h p u) ∘ sharp_measured_slots_l = Fin.addCases (Fin.addCases h a) p := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Function.comp_apply, sharp_measured_slots_l, Fin.addCases_left, Fin.addCases_right,
        Pr_values_l, Fin.lastCases_castSucc]
    · simp only [Function.comp_apply, sharp_measured_slots_l, Fin.addCases_left, Fin.addCases_right]
  · simp only [Function.comp_apply, sharp_measured_slots_l, Fin.addCases_right, Pr_values_l, Fin.lastCases_castSucc]

/-- 若标准项在任一尾块上的实际值低于该块首点，同一弱 Skolem 图在两个尾块上
    都给出该值。基集参数列可以按任意顺序排列并重复使用。 -/
theoremₛ sharp_measured_tail_eval_l {ω κ U H c X R B u C S T D K : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    (sub : M.MemberSubset κ X) (base : M.MemberSubset B X)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X u C S T D K)
    (measure : Nm_measure_d κ U) (hH : M.mem H U)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B u H)
    {r n m : Nat} (h : Fin r → M.Domain) (a b : Fin (n + 1) → M.Domain) (p : Fin m → M.Domain)
    (hh : ∀ i, M.mem (h i) H) (ha : ∀ i, M.mem (a i) H) (hb : ∀ i, M.mem (b i) H)
    (hp : ∀ i, M.mem (p i) B)
    (ih : ∀ i j, i < j → M.mem (h i) (h j))
    (ia : ∀ i j, i < j → M.mem (a i) (a j)) (ib : ∀ i j, i < j → M.mem (b i) (b j))
    (head : ∀ i j, M.mem (h i) (a j)) (sep : ∀ i j, M.mem (a i) (b j))
    (t : Wt_term_m (Fin (r + (n + 1) + m)) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T)) {x : M.Domain}
    (reg : (M.mem x (a 0) ∧ Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) K (Fin.addCases (Fin.addCases h a) p) (St_realize_m (kp_pair_l (ZF.modelsKP Z)) t) x) ∨
      (M.mem x (b 0) ∧ Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) K (Fin.addCases (Fin.addCases h b) p) (St_realize_m (kp_pair_l (ZF.modelsKP Z)) t) x)) :
    Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) K (Fin.addCases (Fin.addCases h a) p) (St_realize_m (kp_pair_l (ZF.modelsKP Z)) t) x ∧
    Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) K (Fin.addCases (Fin.addCases h b) p) (St_realize_m (kp_pair_l (ZF.modelsKP Z)) t) x := by
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1
  let d := n + 1 + (r + m + 1)
  let names (i : Fin (r + (n + 1) + m)) : Term (d + 1) :=
    .bound (sharp_measured_slots_l (r := r) (n := n + 1) (m := m) i).castSucc
  let fallback : Term (d + 1) := .bound (((Fin.last (r + m)).natAdd (n + 1)).castSucc)
  let output : Term (d + 1) := .bound (Fin.last d)
  let ψ := st_term_m (kp_pair_l (ZF.modelsKP Z)) t names fallback output
  let φ := pure_raise_m ψ
  have closed := pure_raise_closed_l ψ (st_term_closed_l (kp_pair_l (ZF.modelsKP Z)) t names fallback output (fun _ => rfl) rfl rfl)
  have HK := measure.ultra.1.1 H hH
  let pv := Pr_values_l h p u
  let px : ∀ i, M.mem (pv i) X := fun i =>
    (Internal.pr_env_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1 h p u (fun j => sub _ (HK _ (hh j)))
      (fun j => base _ (hp j)) weak.point).bound i |>.property
  have read (v : Fin (n + 1) → M.Domain) (hv : ∀ i, M.mem (v i) H) (y : N.Domain) :
      Formula.satisfies (Internal.pr_env_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1 v pv y.val
        (fun i => sub _ (HK _ (hv i))) px y.property) φ ↔
      Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) K (Fin.addCases (Fin.addCases h v) p) (St_realize_m (kp_pair_l (ZF.modelsKP Z)) t) y.val := by
    let ρ := Internal.pr_env_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1 v pv y.val (fun i => sub _ (HK _ (hv i))) px y.property
    have defValue : fallback.eval ρ = (⟨u, weak.point⟩ : N.Domain) := by
      apply Subtype.ext
      simp only [fallback, Definitional.Term.eval, ρ, Internal.pr_env_l, pv, Pr_values_l,
        Fin.lastCases_castSucc, Fin.addCases_right, Fin.lastCases_last]
    have values : (fun i => ((names i).eval ρ).val) =
        Fin.addCases v pv ∘ sharp_measured_slots_l (r := r) (n := n + 1) (m := m) := by
      funext i
      simp only [names, Definitional.Term.eval, ρ, Internal.pr_env_l, Pr_values_l,
        Fin.lastCases_castSucc, Function.comp_apply]
    have outputValue : (output.eval ρ).val = y.val := by
      change Pr_values_l v pv y.val (Fin.last (n + 1 + (r + m + 1))) = y.val
      simp only [Pr_values_l, Fin.lastCases_last]
    have actual := st_term_sat_l (kp_pair_l (ZF.modelsKP Z)) Z hw src.1 ⟨u, weak.point⟩ weak
      (smem_ext_l (kp_pair_l (ZF.modelsKP Z)) src.1 src.2 tr Z.1) t ρ names fallback output defValue
    rw [values, sharp_measured_slots_read_l h v p u, outputValue] at actual
    exact (pure_raise_sat_l ψ ρ).trans actual
  have xX : M.mem x X := reg.elim
    (fun h => tr _ (sub _ (HK _ (ha 0))) _ h.1)
    (fun h => tr _ (sub _ (HK _ (hb 0))) _ h.1)
  obtain_dep ⟨y, ya, yb⟩ := st_tail_independent_l Z hw ord src tr sub base weak.point
    measure.ultra measure.nonprincipal measure.complete measure.normal hH ind φ closed h a b p
    hh ha hb hp ih ia ib head sep (reg.elim
      (fun v => Or.inl ⟨⟨x, xX⟩, v.1, (read a ha ⟨x, xX⟩).mpr v.2⟩)
      (fun v => Or.inr ⟨⟨x, xX⟩, v.1, (read b hb ⟨x, xX⟩).mpr v.2⟩))
  have va := (read a ha y).mp ya
  have vb := (read b hb y).mp yb
  have eq : y.val = x := reg.elim
    (fun v => wt_eval_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 weak.graph.1 _ _ va v.2)
    (fun v => wt_eval_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 weak.graph.1 _ _ vb v.2)
  exact ⟨eq ▸ va, eq ▸ vb⟩

section Native

variable {ω c X R u C S T D K : M.Domain} {nx : Nonempty {x // M.mem x X}}

private theoremₛ sharp_measured_native_eval_l (hw : M.IsOmega ω)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X) (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X u C S T D K)
    {d : Nat} (v : Fin d → ((rt_model_l X nx)).Domain) (t : Wt_term_m (Fin d) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T)) (x : ((rt_model_l X nx)).Domain) :
    St_term_native_d (N := (rt_model_l X nx)) (kp_pair_l (ZF.modelsKP Z)) v ⟨u, weak.point⟩ t x ↔
      Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) K (Subtype.val ∘ v) (St_realize_m (kp_pair_l (ZF.modelsKP Z)) t) x.val := by
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1
  let b : N.Domain := ⟨u, weak.point⟩
  let ρ : Env N (d + 2) := ((⟨v, fun _ => b⟩ : Env N d).push b).push x
  let η : Env ((rt_model_l X nx)) (d + 2) := ⟨ρ.bound, ρ.free⟩
  let args (i : Fin d) : Term (d + 2) := .bound i.succ.succ
  let fallback : Term (d + 2) := .bound (0 : Fin (d + 1)).succ
  let φ : Formula 0 (d + 2) := st_term_m (kp_pair_l (ZF.modelsKP Z)) t args fallback .newest
  have native : Definitional.Semantics.satisfies Semantics.interpretation η φ ↔
      St_term_native_d (N := (rt_model_l X nx)) (kp_pair_l (ZF.modelsKP Z)) v ⟨u, weak.point⟩ t x :=
    st_term_native_sat_l (kp_pair_l (ZF.modelsKP Z)) (rt_model_ext_l Z.1 tr nx) t η args fallback .newest
  have actual : Definitional.Semantics.satisfies Semantics.interpretation ρ φ ↔
      Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) K (Subtype.val ∘ v) (St_realize_m (kp_pair_l (ZF.modelsKP Z)) t) x.val :=
    st_term_sat_l (kp_pair_l (ZF.modelsKP Z)) Z hw src.1 b weak (smem_ext_l (kp_pair_l (ZF.modelsKP Z)) src.1 src.2 tr Z.1) t ρ args fallback .newest rfl
  exact native.symm.trans ((pure_raise_sat_l φ η).symm.trans
    ((smem_formula_l (kp_pair_l (ZF.modelsKP Z)) src nx (pure_raise_m φ) η).trans ((pure_raise_sat_l φ ρ).trans actual)))

/-- 纯 EM 赋值中的头部及两个尾块都取自同一测度一集合。若原项值低于较早
    尾块的首点，较晚尾块的同一标准项取得该值。 -/
theoremₛ sharp_measured_tail_native_l {κ U H B : M.Domain} (hw : M.IsOmega ω) (ord : M.IsOrdinal κ)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X) (sub : M.MemberSubset κ X) (base : M.MemberSubset B X)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X u C S T D K) (measure : Nm_measure_d κ U) (hH : M.mem H U)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B u H)
    {r n : Nat} (h : Fin r → ((rt_model_l X nx)).Domain) (a b : Fin (n + 1) → ((rt_model_l X nx)).Domain)
    (hh : ∀ i, M.mem (h i).val H) (ha : ∀ i, M.mem (a i).val H) (hb : ∀ i, M.mem (b i).val H)
    (ih : ∀ i j, i < j → M.mem (h i).val (h j).val)
    (ia : ∀ i j, i < j → M.mem (a i).val (a j).val) (ib : ∀ i j, i < j → M.mem (b i).val (b j).val)
    (head : ∀ i j, M.mem (h i).val (a j).val) (sep : ∀ i j, M.mem (a i).val (b j).val)
    (t : Wt_term_m (Fin (r + (n + 1))) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T)) {x : ((rt_model_l X nx)).Domain}
    (below : M.mem x.val (a 0).val)
    (value : St_term_native_d (N := (rt_model_l X nx)) (kp_pair_l (ZF.modelsKP Z)) (Fin.addCases h a) ⟨u, weak.point⟩ t x) :
    St_term_native_d (N := (rt_model_l X nx)) (kp_pair_l (ZF.modelsKP Z)) (Fin.addCases h b) ⟨u, weak.point⟩ t x := by
  let p : Fin 0 → M.Domain := Fin.elim0
  have hp (i : Fin 0) : M.mem (p i) B := Fin.elim0 i
  let h₀ : Fin r → M.Domain := Subtype.val ∘ h
  have slots (v : Fin (n + 1) → ((rt_model_l X nx)).Domain) :
      Fin.addCases (m := r + (n + 1)) (n := 0) (motive := fun _ => M.Domain)
        (Fin.addCases (motive := fun _ => M.Domain) h₀ (Subtype.val ∘ v)) p =
      Subtype.val ∘ Fin.addCases (motive := fun _ => ((rt_model_l X nx)).Domain) h v := by
    funext i
    change Fin.addCases (motive := fun _ => M.Domain)
      (Fin.addCases (motive := fun _ => M.Domain) h₀ (Subtype.val ∘ v)) p (i.castAdd 0) =
      (Fin.addCases (motive := fun _ => ((rt_model_l X nx)).Domain) h v i).val
    rw [Fin.addCases_left]
    refine Fin.addCases (m := r) (n := n + 1) (fun j => ?_) (fun j => ?_) i
    · simp only [h₀, Fin.addCases_left]
      rfl
    · simp only [Fin.addCases_right]
      rfl
  have read (v : Fin (n + 1) → ((rt_model_l X nx)).Domain) :=
    sharp_measured_native_eval_l Z (nx := nx) hw src tr weak (Fin.addCases h v) t x
  have va := (read a).mp value
  rw [← slots a] at va
  have replay := sharp_measured_tail_eval_l Z hw ord src tr sub base weak measure hH ind
    (r := r) (n := n) (m := 0) h₀ (Subtype.val ∘ a) (Subtype.val ∘ b) p hh ha hb hp ih ia ib head sep t
    (Or.inl ⟨below, va⟩)
  apply (read b).mpr
  rw [← slots b]
  exact replay.2

end Native
end YesMetaZFC.SetTheory.InnerModel
