import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.PureFormulaDiagram
import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.EMLimitSupport

/-! # 尾实数中的 Devlin remarkable 蕴涵 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M N : Structure.{u}} {𝒞 : OrderedPairConvention}

section Formulas
variable (I : 𝒞.Interpretation M) {ω T : M.Domain} {d k : Nat}

private noncomputable def sharp_term_binders_m (t : Wt_term_m (Fin k) (St_label_m I ω T))
    (input : Fin k → Fin d) : Formula 0 (d + 1 + 1) :=
  st_term_m I t (fun i => .bound (input i).succ.succ) (.bound 1) .newest

private theoremₛ sharp_term_binders_closed_l (t : Wt_term_m (Fin k) (St_label_m I ω T))
    (input : Fin k → Fin d) : (sharp_term_binders_m I t input).FreeClosed :=
  st_term_closed_l I t _ _ _ (fun _ => rfl) rfl rfl

private theoremₛ sharp_term_binders_sat_l (ext : Extensional N) (ρ : Env N d) (e x : N.Domain)
    (t : Wt_term_m (Fin k) (St_label_m I ω T)) (input : Fin k → Fin d) :
    Definitional.Semantics.satisfies Semantics.interpretation ((ρ.push e).push x)
      (sharp_term_binders_m I t input) ↔ St_term_native_d I (ρ.bound ∘ input) e t x :=
  st_term_native_sat_l I ext t ((ρ.push e).push x) _ _ _

/-- 以原隶属语言表达标准项的值低于首尾坐标。默认点由空集公式界定。 -/
noncomputable def sharp_term_below_m (t : Wt_term_m (Fin k) (St_label_m I ω T))
    (input : Fin k → Fin d) (bound : Fin d) : Formula 0 d :=
  .existsE (.conj (source_core_l (Formula.isEmpty .newest))
    (.existsE (.conj (sharp_term_binders_m I t input) (.mem .newest (.bound bound.succ.succ)))))

/-- 在同一个原隶属语言环境中，两个不同坐标选择给出相同的项值。 -/
noncomputable def sharp_term_same_m (t : Wt_term_m (Fin k) (St_label_m I ω T))
    (input other : Fin k → Fin d) : Formula 0 d :=
  .existsE (.conj (source_core_l (Formula.isEmpty .newest))
    (.existsE (.conj (sharp_term_binders_m I t input) (sharp_term_binders_m I t other))))

private theoremₛ sharp_term_below_closed_l (t : Wt_term_m (Fin k) (St_label_m I ω T))
    (input : Fin k → Fin d) (bound : Fin d) : (sharp_term_below_m I t input bound).FreeClosed :=
  ⟨source_core_closed_l _ (Formula.isEmpty_freeClosed _ rfl), sharp_term_binders_closed_l I t input, rfl, rfl⟩

private theoremₛ sharp_term_same_closed_l (t : Wt_term_m (Fin k) (St_label_m I ω T))
    (input other : Fin k → Fin d) : (sharp_term_same_m I t input other).FreeClosed :=
  ⟨source_core_closed_l _ (Formula.isEmpty_freeClosed _ rfl),
    sharp_term_binders_closed_l I t input, sharp_term_binders_closed_l I t other⟩

private theoremₛ sharp_empty_default_l (ext : Extensional N) (ρ : Env N d) (u e : N.Domain)
    (empty : ∀ x, ¬ N.mem x u) :
    Definitional.Semantics.satisfies Semantics.interpretation (ρ.push e)
      (source_core_l (Formula.isEmpty .newest)) ↔ e = u := by
  refine (source_core_sat_l _ _).trans ((Formula.satisfies_isEmpty_iff (ρ.push e) .newest).trans ?_)
  change (∀ x, ¬ N.mem x e) ↔ e = u
  exact ⟨fun h => ext.eq_of_same_members e u (fun x =>
    ⟨fun hx => (h x hx).elim, fun hx => (empty x hx).elim⟩), fun h => h.symm ▸ empty⟩

private theoremₛ sharp_term_below_sat_l (ext : Extensional N) (ρ : Env N d) (u : N.Domain)
    (empty : ∀ x, ¬ N.mem x u) (t : Wt_term_m (Fin k) (St_label_m I ω T))
    (input : Fin k → Fin d) (bound : Fin d) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (sharp_term_below_m I t input bound) ↔
      ∃ x, St_term_native_d I (ρ.bound ∘ input) u t x ∧ N.mem x (ρ.bound bound) := by
  change (∃ e : N.Domain, Definitional.Semantics.satisfies Semantics.interpretation (ρ.push e)
    (source_core_l (Formula.isEmpty .newest)) ∧ ∃ x : N.Domain,
    Definitional.Semantics.satisfies Semantics.interpretation ((ρ.push e).push x)
      (sharp_term_binders_m I t input) ∧ N.mem x (ρ.bound bound)) ↔ _
  constructor
  · rintro ⟨e, he, x, xvalue, hx⟩
    have same : e = u := (sharp_empty_default_l ext ρ u e empty).mp he
    subst e
    exact ⟨x, (sharp_term_binders_sat_l I ext ρ u x t input).mp xvalue, hx⟩
  · rintro ⟨x, xvalue, hx⟩
    exact ⟨u, (sharp_empty_default_l ext ρ u u empty).mpr rfl, x,
      (sharp_term_binders_sat_l I ext ρ u x t input).mpr xvalue, hx⟩

private theoremₛ sharp_term_same_sat_l (ext : Extensional N) (ρ : Env N d) (u : N.Domain)
    (empty : ∀ x, ¬ N.mem x u) (t : Wt_term_m (Fin k) (St_label_m I ω T))
    (input other : Fin k → Fin d) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (sharp_term_same_m I t input other) ↔
      ∃ x, St_term_native_d I (ρ.bound ∘ input) u t x ∧ St_term_native_d I (ρ.bound ∘ other) u t x := by
  change (∃ e : N.Domain, Definitional.Semantics.satisfies Semantics.interpretation (ρ.push e)
    (source_core_l (Formula.isEmpty .newest)) ∧ ∃ x : N.Domain,
    Definitional.Semantics.satisfies Semantics.interpretation ((ρ.push e).push x)
      (sharp_term_binders_m I t input) ∧ Definitional.Semantics.satisfies Semantics.interpretation
        ((ρ.push e).push x) (sharp_term_binders_m I t other)) ↔ _
  constructor
  · rintro ⟨e, he, x, left, right⟩
    have same : e = u := (sharp_empty_default_l ext ρ u e empty).mp he
    subst e
    exact ⟨x, (sharp_term_binders_sat_l I ext ρ u x t input).mp left,
      (sharp_term_binders_sat_l I ext ρ u x t other).mp right⟩
  · rintro ⟨x, left, right⟩
    exact ⟨u, (sharp_empty_default_l ext ρ u u empty).mpr rfl, x,
      (sharp_term_binders_sat_l I ext ρ u x t input).mpr left,
      (sharp_term_binders_sat_l I ext ρ u x t other).mpr right⟩

end Formulas

variable (Z : M.Models ZF)
variable {X : M.Domain} {hn : Nonempty {x // M.mem x X}}

/-- 编译两个原隶属公式并使用实际尾序列读取其自然数位。
    原项低于首尾坐标的码位蕴涵两段尾部求值相等的码位。 -/
theoremₛ sharp_remarkable_real_bits_l {ω c R u H D θ E T : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H D) (hw : M.IsOmega ω) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (tr : M.TransitiveSet X) (sub : M.MemberSubset H X) (uX : M.mem u X)
    (empty : ∀ x, ¬ M.mem x u) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X u u H)
    (cover : M.MemberSubset ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
    (remarkable : SharpRemarkable_d (kp_pair_l (ZF.modelsKP Z)) ω T (fun x : ((rt_model_l X hn)).Domain => M.mem x.val H))
    {r n d : Nat} (ρ : Env ((rt_model_l X hn)) d)
    (read : ∀ (i : Fin d) j, Num_d i.val j → Rd_entry_d j (ρ.bound i).val E)
    (head : Fin r → Fin d) (first second : Fin (n + 1) → Fin d)
    (headLow : ∀ i, (head i).val < (first 0).val)
    (firstInc : ∀ i j : Fin (n + 1), i.val < j.val → (first i).val < (first j).val)
    (secondInc : ∀ i j : Fin (n + 1), i.val < j.val → (second i).val < (second j).val)
    (separate : ∀ i j, (first i).val < (second j).val)
    (defaultLow : M.mem u (ρ.bound (first 0)).val)
    (t : Wt_term_m (Fin (r + (n + 1))) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T)) :
    ∃ v w, M.mem v ω ∧ M.mem w ω ∧
      Sharp_formula_bit_d (kp_pair_l (ZF.modelsKP Z)) ω (sharp_term_below_m (kp_pair_l (ZF.modelsKP Z)) t (Fin.addCases head first) (first 0)) v ∧
      Sharp_formula_bit_d (kp_pair_l (ZF.modelsKP Z)) ω (sharp_term_same_m (kp_pair_l (ZF.modelsKP Z)) t (Fin.addCases head first) (Fin.addCases head second)) w ∧
      (M.mem v D → M.mem w D) := by
  let ext := rt_model_ext_l Z.1 tr hn
  let b : ((rt_model_l X hn)).Domain := ⟨u, uX⟩
  have bEmpty (x : ((rt_model_l X hn)).Domain) : ¬ ((rt_model_l X hn)).mem x b := empty x.val
  have inH (i : Fin d) : M.mem (ρ.bound i).val H := by
    obtain_dep ⟨j, hj⟩ := num_exists_l (ZF.modelsKP Z) i.val
    exact en.output_mem_of_pairMember (read i j hj)
  have order (i j : Fin d) (ij : i.val < j.val) : ((rt_model_l X hn)).mem (ρ.bound i) (ρ.bound j) := by
    obtain_dep ⟨p, hp⟩ := num_exists_l (ZF.modelsKP Z) i.val
    obtain_dep ⟨q, hq⟩ := num_exists_l (ZF.modelsKP Z) j.val
    have ip := read i p hp
    have jq := read j q hq
    exact inc.2 p (en.input_mem_of_pairMember ip) q (en.input_mem_of_pairMember jq)
      (num_lt_l Z.1 hp hq ij) _ _ ip jq
  let A : Fin (r + (n + 1)) → Fin d := Fin.addCases head first
  let B : Fin (r + (n + 1)) → Fin d := Fin.addCases head second
  have Aread : ρ.bound ∘ A = Fin.addCases (ρ.bound ∘ head) (ρ.bound ∘ first) := by
    funext i
    refine Fin.addCases (motive := fun j =>
      (ρ.bound ∘ A) j = Fin.addCases (ρ.bound ∘ head) (ρ.bound ∘ first) j) ?_ ?_ i
    · intro j
      simp only [A, Function.comp_apply, Fin.addCases_left]
    · intro j
      simp only [A, Function.comp_apply, Fin.addCases_right]
  have Bread : ρ.bound ∘ B = Fin.addCases (ρ.bound ∘ head) (ρ.bound ∘ second) := by
    funext i
    refine Fin.addCases (motive := fun j =>
      (ρ.bound ∘ B) j = Fin.addCases (ρ.bound ∘ head) (ρ.bound ∘ second) j) ?_ ?_ i
    · intro j
      simp only [B, Function.comp_apply, Fin.addCases_left]
    · intro j
      simp only [B, Function.comp_apply, Fin.addCases_right]
  obtain_dep ⟨v, vω, vcode, vread⟩ := code.compile_prefix_l Z hw source sub uX ind cover en inc
    (sharp_term_below_m (kp_pair_l (ZF.modelsKP Z)) t A (first 0)) (sharp_term_below_closed_l (kp_pair_l (ZF.modelsKP Z)) t A (first 0)) ρ read
  obtain_dep ⟨w, wω, wcode, wread⟩ := code.compile_prefix_l Z hw source sub uX ind cover en inc
    (sharp_term_same_m (kp_pair_l (ZF.modelsKP Z)) t A B) (sharp_term_same_closed_l (kp_pair_l (ZF.modelsKP Z)) t A B) ρ read
  refine ⟨v, w, vω, wω, vcode, wcode, fun hv => ?_⟩
  obtain_dep ⟨x, xvalue, xlow⟩ := (sharp_term_below_sat_l (kp_pair_l (ZF.modelsKP Z)) ext ρ b bEmpty t A (first 0)).mp (vread.mp hv)
  have sourceValue : St_term_native_d (kp_pair_l (ZF.modelsKP Z)) (Fin.addCases (ρ.bound ∘ head) (ρ.bound ∘ first)) b t x :=
    Aread ▸ xvalue
  have moved := @remarkable r n (ρ.bound ∘ head) (ρ.bound ∘ first) (ρ.bound ∘ second) t
    (fun i => inH (first i)) (fun i => inH (second i))
    (fun i j ij => order (first i) (first j) (firstInc i j ij))
    (fun i j ij => order (second i) (second j) (secondInc i j ij))
    (fun i j => order (first i) (second j) (separate i j))
    (fun i => order (head i) (first 0) (headLow i)) b x defaultLow xlow sourceValue
  have targetValue : St_term_native_d (kp_pair_l (ZF.modelsKP Z)) (ρ.bound ∘ B) b t x := Bread.symm ▸ moved.1
  exact wread.mpr ((sharp_term_same_sat_l (kp_pair_l (ZF.modelsKP Z)) ext ρ b bEmpty t A B).mpr ⟨x, xvalue, targetValue⟩)

private abbrev sharp_remarkable_first_m (r k : Nat) : Fin (r + k) → Fin (r + k + k) :=
  fun i => i.castAdd k

private abbrev sharp_remarkable_second_m (r k : Nat) : Fin (r + k) → Fin (r + k + k) :=
  Fin.addCases (fun i => (i.castAdd k).castAdd k) (fun i => i.natAdd (r + k))

/-- Devlin V.2.4 uses the two signed pure formulas on a single increasing tuple
    consisting of the head and two disjoint tails. -/
noncomputable def Sharp_remarkable_formula_code_d (ω T real : M.Domain) : Prop :=
  ∀ {r n : Nat} (t : Wt_term_m (Fin (r + (n + 1))) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T)),
    let first := sharp_remarkable_first_m r (n + 1)
    let second := sharp_remarkable_second_m r (n + 1)
    Sharp_formula_truth_d Z ω real
      (sharp_term_below_m (kp_pair_l (ZF.modelsKP Z)) t first (first ((0 : Fin (n + 1)).natAdd r))) →
    Sharp_formula_truth_d Z ω real (sharp_term_same_m (kp_pair_l (ZF.modelsKP Z)) t first second)

/-- Decode the ordinary remarkable implication on the original two blocks. All
    parameters occurring in the term are source indiscernibles. -/
theoremₛ Sharp_pure_real_d.tail_preservation_of_remarkable_code_l
    {ω c R B H D κ θ E T : M.Domain}
    (code : Sharp_pure_real_d (kp_pair_l (ZF.modelsKP Z)) ω X R H D)
    (remarkable : Sharp_remarkable_formula_code_d Z ω T D)
    (hw : M.IsOmega ω) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
    (sub : M.MemberSubset H X) (bX : M.mem B X) (empty : ∀ x, ¬ M.mem x B)
    (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H) (ord : M.IsOrdinal κ)
    (cap : M.MemberSubset H κ) (κX : M.MemberSubset κ X)
    (cover : M.MemberSubset ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ) :
    Sharp_em_tail_preservation_d Z (ω := ω) (T := T) (nx := hn) H ⟨B, bX⟩ := by
  intro r n head early late hh ha hb ih ia ib before after t x low eval
  let b : ((rt_model_l X hn)).Domain := ⟨B, bX⟩
  let k := n + 1
  let first := sharp_remarkable_first_m r k
  let second := sharp_remarkable_second_m r k
  let z := first ((0 : Fin k).natAdd r)
  let front : Fin (r + k) → ((rt_model_l X hn)).Domain := Fin.addCases head early
  let whole : Fin (r + k + k) → ((rt_model_l X hn)).Domain := Fin.addCases front late
  let ρ : Env ((rt_model_l X hn)) (r + k + k) := ⟨whole, fun _ => b⟩
  have frontIn (i : Fin (r + k)) : M.mem (front i).val H := by
    refine Fin.addCases (motive := fun j => M.mem (front j).val H) ?_ ?_ i
    · intro j
      simpa only [front, Fin.addCases_left] using hh j
    · intro j
      simpa only [front, Fin.addCases_right] using ha j
  have inH (i : Fin (r + k + k)) : M.mem (whole i).val H := by
    refine Fin.addCases (motive := fun j => M.mem (whole j).val H) ?_ ?_ i
    · intro j
      simpa only [whole, Fin.addCases_left] using frontIn j
    · intro j
      simpa only [whole, Fin.addCases_right] using hb j
  have cross (i : Fin (r + k)) (j : Fin k) : M.mem (front i).val (late j).val := by
    refine Fin.addCases (motive := fun p => M.mem (front p).val (late j).val) ?_ ?_ i
    · intro p
      have edge := (ord.mem (cap _ (hb j))).transitive _ (after 0 j) _ (before p 0)
      simpa only [front, Fin.addCases_left] using edge
    · intro p
      simpa only [front, Fin.addCases_right] using after p j
  have increasing : ∀ i j, i < j → M.mem (whole i).val (whole j).val :=
    sharp_em_join_order_l (α := X) (h := front) (t := late)
      (sharp_em_join_order_l (α := X) (h := head) (t := early) ih ia before) ib cross
  have readFirst : ρ.bound ∘ first = front := by
    funext i
    simp only [ρ, whole, first, sharp_remarkable_first_m, Function.comp_apply, Fin.addCases_left]
  have readSecond : ρ.bound ∘ second = Fin.addCases head late := by
    funext i
    refine Fin.addCases (motive := fun j => (ρ.bound ∘ second) j = Fin.addCases head late j) ?_ ?_ i
    · intro j
      simp only [ρ, whole, front, second, sharp_remarkable_second_m, Function.comp_apply, Fin.addCases_left]
    · intro j
      simp only [ρ, whole, second, sharp_remarkable_second_m, Function.comp_apply, Fin.addCases_right]
  have readZ : ρ.bound z = early 0 := by
    simp only [z, ρ, whole, front, first, sharp_remarkable_first_m, Fin.addCases_left, Fin.addCases_right]
  have ext := rt_model_ext_l Z.1 tr hn
  have bEmpty (y : ((rt_model_l X hn)).Domain) : ¬ ((rt_model_l X hn)).mem y b := empty y.val
  have read (φ : Formula 0 (r + k + k)) (closed : φ.FreeClosed) :=
    code.formula_truth_on_tuple_l (hn := hn) Z hw source sub bX ind ord cap κX
      (fun i hi => (empty i hi).elim) cover en inc φ closed whole inH increasing b
  have below : Definitional.Semantics.satisfies Semantics.interpretation ρ (sharp_term_below_m (kp_pair_l (ZF.modelsKP Z)) t first z) :=
    (sharp_term_below_sat_l (kp_pair_l (ZF.modelsKP Z)) ext ρ b bEmpty t first z).mpr
      ⟨x, readFirst.symm ▸ eval, readZ.symm ▸ low⟩
  have bit := (read _ (sharp_term_below_closed_l (kp_pair_l (ZF.modelsKP Z)) t first z)).mpr below
  have bit' := remarkable t bit
  have both := (read _ (sharp_term_same_closed_l (kp_pair_l (ZF.modelsKP Z)) t first second)).mp bit'
  obtain_dep ⟨y, left, right⟩ := (sharp_term_same_sat_l (kp_pair_l (ZF.modelsKP Z)) ext ρ b bEmpty t first second).mp both
  have same := sharp_term_unique_l front b t (readFirst ▸ left) eval
  have lateValue : St_term_native_d (kp_pair_l (ZF.modelsKP Z)) (Fin.addCases head late) b t y :=
    Eq.mp (congrArg (fun inputs => St_term_native_d (kp_pair_l (ZF.modelsKP Z)) inputs b t y) readSecond) right
  exact Eq.mp (congrArg (fun value => St_term_native_d (kp_pair_l (ZF.modelsKP Z)) (Fin.addCases head late) b t value)
    same) lateValue

end YesMetaZFC.SetTheory.InnerModel
