import YesMetaZFC.Model.SetTheory.EM.BlueprintTransport
import YesMetaZFC.Model.SetTheory.EM.TailRegression
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.HullUncollapse

/-! # 一般不可分辨坐标的内外真值 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u

/-- 在原隶属语言中比较同一坐标集的两段递增有限元组。 -/
noncomputable def SharpTupleIndiscernible_d {N : Structure.{u}} (H : N.Domain → Prop) : Prop :=
  ∀ {n : Nat} (a b : Fin n → N.Domain),
    (∀ i, H (a i)) → (∀ i, H (b i)) →
    (∀ i j, i < j → N.mem (a i) (a j)) → (∀ i j, i < j → N.mem (b i) (b j)) →
    ∀ (φ : Formula 1 n), φ.FreeClosed → ∀ z : N.Domain,
      Formula.satisfies (⟨a, fun _ => z⟩ : Env N n) φ ↔
        Formula.satisfies (⟨b, fun _ => z⟩ : Env N n) φ

variable {M : Structure.{u}} (Z : M.Models ZF)
variable {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

/-- 实际公式码给出原语言真值，默认空集仅占编译补全的末槽。 -/
theoremₛ sharp_devlin_indiscernible_native_l {ω c R b H : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet C) (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c C R) (bC : M.mem b C)
    (empty : ∀ x, ¬ M.mem x b) (sub : M.MemberSubset H C)
    (ord : ∀ x, M.mem x H → M.IsOrdinal x)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c C b b H) :
    SharpTupleIndiscernible_d (fun x : (rt_model_l C hn).Domain => M.mem x.val H) := by
  obtain_dep ⟨κ, oκ, cut⟩ := KP.ordinal_part_l (ZF.modelsKP Z) tr
  have κC : M.MemberSubset κ C := fun x hx => ((cut x).mp hx).1
  have Hκ : M.MemberSubset H κ := fun x hx => (cut x).mpr ⟨sub x hx, ord x hx⟩
  intro n a a' ha ha' ia ia' φ closed z
  let slot (i : Fin n) : Fin (n + 0 + 1) := (i.castAdd 0).castSucc
  let ψ := φ.rename slot
  have ψc : ψ.FreeClosed := (Definitional.Formula.freeClosed_rename slot _).mpr closed
  let p : Fin 0 → M.Domain := Fin.elim0
  have read (v : Fin n → (rt_model_l C hn).Domain) :
      Formula.satisfies (pr_env_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1 (fun i => (v i).val) p b
        (fun i => (v i).property) (fun i => i.elim0) bC) ψ ↔
      Formula.satisfies (⟨v, fun _ => z⟩ : Env (rt_model_l C hn) n) φ := by
    let η := pr_env_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1 (fun i => (v i).val) p b
      (fun i => (v i).property) (fun i => i.elim0) bC
    let τ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1) n := ⟨v, fun _ => z⟩
    have slots : (Env.reindex η slot).bound = τ.bound := by
      funext i
      apply Subtype.ext
      change Pr_values_l (fun i => (v i).val) p b (slot i) = (v i).val
      simp only [slot, Pr_values_l, Fin.lastCases_castSucc, Fin.addCases_left]
    exact (Formula.satisfies_rename η slot φ).trans
      ((Formula.closed_env_l φ closed slots).trans
        (smem_formula_l (kp_pair_l (ZF.modelsKP Z)) src hn φ ⟨v, fun _ => z⟩).symm)
  have same := Mc_indiscernible_d.standard_l (M := M) Z (R := R)
    hw oκ src.1 κC (fun x hx => (empty x hx).elim) bC Hκ ind ψ ψc
    (fun i => (a i).val) (fun i => (a' i).val) p ha ha' (fun i => i.elim0) ia ia'
  exact (read a).symm.trans (same.trans (read a'))

/-- 把使用补全空集的任意闭公式还原为只使用原坐标的闭公式。 -/
private theoremₛ sharp_devlin_compare_filled_l {N : Structure.{u}}
    (ex : Extensional N) {H : N.Domain → Prop} (ind : SharpTupleIndiscernible_d H)
    {d j : Nat} {x y : Fin d → N.Domain} (hx : ∀ i, H (x i)) (hy : ∀ i, H (y i))
    (ix : ∀ i k, i < k → N.mem (x i) (x k)) (iy : ∀ i k, i < k → N.mem (y i) (y k))
    (bottom : N.Domain) (empty : ∀ u, ¬ N.mem u bottom)
    (φ : Formula 1 j) (closed : φ.FreeClosed) (ρ τ : Env N j)
    (matchSlots : ∀ i, ∃ h : Fin (d + 1),
      Fin.lastCases bottom x h = ρ.bound i ∧ Fin.lastCases bottom y h = τ.bound i) :
    Formula.satisfies ρ φ ↔ Formula.satisfies τ φ := by
  obtain_dep ⟨pick, slots⟩ := wt_collect_l matchSlots
  let whereAt (h : Fin (d + 1)) : Fin (d + 1) := Fin.lastCases 0 Fin.succ h
  let slot (i : Fin j) := whereAt (pick i)
  let body : Formula 1 (d + 1) := .conj (Formula.isEmpty .newest) (φ.rename slot)
  let ψ : Formula 1 d := .existsE body
  have ψc : ψ.FreeClosed :=
    ⟨Formula.isEmpty_freeClosed _ rfl, (Definitional.Formula.freeClosed_rename slot _).mpr closed⟩
  have read (a : Fin d → N.Domain) (η : Env N j)
      (align : ∀ i, Fin.lastCases bottom a (pick i) = η.bound i) :
      Formula.satisfies (⟨a, fun _ => bottom⟩ : Env N d) ψ ↔ Formula.satisfies η φ := by
    let ξ : Env N d := ⟨a, fun _ => bottom⟩
    have equal : (Env.reindex (ξ.push bottom) slot).bound = η.bound := by
      funext i
      refine Eq.trans ?_ (align i)
      change (ξ.push bottom).bound (whereAt (pick i)) = Fin.lastCases bottom a (pick i)
      refine Fin.lastCases (motive := fun h =>
        (ξ.push bottom).bound (whereAt h) = Fin.lastCases bottom a h) ?_ (fun h => ?_) (pick i)
      · simp only [whereAt, Fin.lastCases_last]
        rfl
      · simp only [whereAt, Fin.lastCases_castSucc]
        rfl
    have sat : Formula.satisfies (ξ.push bottom) (φ.rename slot) ↔ Formula.satisfies η φ :=
      (Formula.satisfies_rename (ξ.push bottom) slot φ).trans (Formula.closed_env_l φ closed equal)
    change Formula.satisfies ξ (.existsE body) ↔ _
    rw [Formula.satisfies_exists_iff]
    constructor
    · rintro ⟨w, hit⟩
      obtain ⟨hw, hφ⟩ := (Formula.satisfies_conj_iff (ξ.push w) _ _).mp hit
      have same : w = bottom := ex.eq_of_same_members w bottom (fun a =>
        iff_of_false ((Formula.satisfies_isEmpty_iff (ξ.push w) .newest).mp hw a) (empty a))
      exact sat.mp (same ▸ hφ)
    · intro hit
      exact ⟨bottom, (Formula.satisfies_conj_iff (ξ.push bottom) _ _).mpr
        ⟨(Formula.satisfies_isEmpty_iff (ξ.push bottom) .newest).mpr empty, sat.mpr hit⟩⟩
  exact (read x ρ (fun i => (slots i).1)).symm.trans
    ((ind x y hx hy ix iy ψ ψc bottom).trans (read y τ (fun i => (slots i).2)))

/-- 标准内部 `ω` 下，原语言不可分辨性恢复全部实际公式码的真值比较。 -/
theoremₛ sharp_devlin_indiscernible_internal_l {ω c R b H : M.Domain}
    (hw : M.IsOmega ω) (standard : Omega_std_d ω) (tr : M.TransitiveSet C)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c C R) (bC : M.mem b C) (empty : ∀ x, ¬ M.mem x b)
    (sub : M.MemberSubset H C)
    (ind : SharpTupleIndiscernible_d (fun x : (rt_model_l C hn).Domain => M.mem x.val H)) :
    Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c C b b H := by
  intro a l F r n m p s t ha hnω hm hp hs ht si ti
  obtain_dep ⟨d, nd⟩ := standard n hnω
  let bottom : (rt_model_l C hn).Domain := ⟨b, bC⟩
  obtain_dep ⟨xs, sx, xH⟩ := wt_seq_decode_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) nd (fn0_function_l (ZF.modelsKP Z) hs)
  obtain_dep ⟨ys, sy, yH⟩ := wt_seq_decode_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) nd (fn0_function_l (ZF.modelsKP Z) ht)
  let x (i : Fin d) : (rt_model_l C hn).Domain := ⟨xs i, sub _ (xH i)⟩
  let y (i : Fin d) : (rt_model_l C hn).Domain := ⟨ys i, sub _ (yH i)⟩
  have order {g : Fin d → M.Domain} {v : M.Domain}
      (seq : Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) g v) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) v n)
      (i j : Fin d) (ij : i < j) : M.mem (g i) (g j) := by
    obtain_dep ⟨u, hu⟩ := num_exists_l (ZF.modelsKP Z) i.val
    obtain_dep ⟨w, hw'⟩ := num_exists_l (ZF.modelsKP Z) j.val
    exact inc.2 u (num_lt_l Z.1 hu nd i.isLt) w (num_lt_l Z.1 hw' nd j.isLt)
      (num_lt_l Z.1 hu hw' ij) _ _
      ((seq.entries u _).mpr ⟨i, hu, rfl⟩) ((seq.entries w _).mpr ⟨j, hw', rfl⟩)
  let xFill : Fin (d + 1) → (rt_model_l C hn).Domain := Fin.lastCases (motive := fun _ => (rt_model_l C hn).Domain) bottom x
  let yFill : Fin (d + 1) → (rt_model_l C hn).Domain := Fin.lastCases (motive := fun _ => (rt_model_l C hn).Domain) bottom y
  let V (u v : M.Domain) : Prop := ∃ i : Fin (d + 1),
    (xFill i).val = u ∧ (yFill i).val = v
  have last (f : Fin d → (rt_model_l C hn).Domain) :
      Fin.lastCases (motive := fun _ => (rt_model_l C hn).Domain) bottom f (Fin.last d) = bottom :=
    Fin.lastCases_last (motive := fun _ => (rt_model_l C hn).Domain) (last := bottom) (cast := f)
  have cast (f : Fin d → (rt_model_l C hn).Domain) (i : Fin d) :
      Fin.lastCases (motive := fun _ => (rt_model_l C hn).Domain) bottom f i.castSucc = f i :=
    Fin.lastCases_castSucc (motive := fun _ => (rt_model_l C hn).Domain) (last := bottom) (cast := f) i
  let val (u : (rt_model_l C hn).Domain) : M.Domain := u.val
  have atDefault : V b b := ⟨Fin.last d, congrArg val (last x), congrArg val (last y)⟩
  have param i u v (iu : Rd_entry_d i u s) (iv : Rd_entry_d i v t) : V u v := by
    obtain_dep ⟨j, nj, eq⟩ := (sx.entries i u).mp iu
    obtain_dep ⟨j', nj', eq'⟩ := (sy.entries i v).mp iv
    have same : j' = j := Fin.ext (num_injective_l (ZF.modelsKP Z) nj' nj)
    subst j'
    refine ⟨j.castSucc, ?_, ?_⟩
    · exact (congrArg val (cast x j)).trans eq
    · exact (congrArg val (cast y j)).trans eq'
  have compare {j : Nat} (φ : Formula 1 j) (cl : φ.FreeClosed)
      (ρ τ : Env (rt_model_l C hn) j) (agree : ∀ i, V (ρ.bound i).val (τ.bound i).val) :
      Formula.satisfies ρ φ ↔ Formula.satisfies τ φ := by
    refine sharp_devlin_compare_filled_l (rt_model_ext_l Z.1 tr hn)
      (H := fun w : (rt_model_l C hn).Domain => M.mem w.val H) ind (x := x) (y := y)
      (fun i => xH i) (fun i => yH i) (order (g := xs) sx si) (order (g := ys) sy ti)
      bottom (fun u => empty u.val) φ cl ρ τ ?_
    intro i
    obtain ⟨h, hx, hy⟩ := agree i
    exact ⟨h, Subtype.ext hx, Subtype.ext hy⟩
  let sf := fn0_function_l (ZF.modelsKP Z) (hs.mono_target_l sub)
  let tf := fn0_function_l (ZF.modelsKP Z) (ht.mono_target_l sub)
  obtain_dep ⟨v, sv, _⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ω := ω) sf bC
  obtain_dep ⟨w, tw, _⟩ := senv_fill_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (ω := ω) tf bC
  obtain_dep ⟨j, jr⟩ := standard r (hw.transitive (ZF.modelsKP Z) l ha.2.1.1 r ha.2.2)
  have equiv : Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a v ↔ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a w :=
    ssat_fill_elementary_l Z src src tr tr (nc := hn) (nx := hn)
      (V := V) compare ha jr nd sf tf sv tw bC bC atDefault param
  let pf := fn0_function_l (ZF.modelsKP Z) hp
  have noIndex (i : M.Domain) (hi : M.mem i m) : False := by
    obtain_dep ⟨j, hj, _⟩ := pf.2.2 i hi
    exact empty j hj
  have params {g : M.Domain} : Fs_tail_d (kp_pair_l (ZF.modelsKP Z)) n m g p := ⟨pf.1.1, fun i j =>
    ⟨fun edge => (noIndex i (pf.input_mem_of_pairMember edge)).elim,
      fun edge => (noIndex i edge.1).elim⟩⟩
  have cutS : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) s s n := ⟨sf.1.1, fun i j =>
    ⟨fun edge => ⟨sf.input_mem_of_pairMember edge, edge⟩, And.right⟩⟩
  have cutT : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) t t n := ⟨tf.1.1, fun i j =>
    ⟨fun edge => ⟨tf.input_mem_of_pairMember edge, edge⟩, And.right⟩⟩
  have add : M.IsOrdinalAddition (kp_pair_l (ZF.modelsKP Z)) n n m := (ZF.ordinalAddition_zero_iff Z (kp_pair_l (ZF.modelsKP Z)) noIndex).mpr rfl
  exact (mc_truth_decode_l (kp_pair_l (ZF.modelsKP Z)) Z hw hm pf hnω add sf cutS params sv).trans
    (equiv.trans (mc_truth_decode_l (kp_pair_l (ZF.modelsKP Z)) Z hw hm pf hnω add tf cutT params tw).symm)

end YesMetaZFC.SetTheory.InnerModel
