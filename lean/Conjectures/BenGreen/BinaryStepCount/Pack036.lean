import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Conjectures.BenGreen.BinaryStepCount.Pack028
import Conjectures.BenGreen.BinaryStepCount.Pack030
import Conjectures.BenGreen.BinaryStepCount.Pack033

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/HalfActionRow.lean
section
open scoped BigOperators
namespace Green17
open Classical

abbrev HalfSymbol (S : Type*) := Bool × S

 
def halfActionRow {S : Type*} : (t : ℕ) → (Fin t → HalfSymbol S) → Option S
  | 0, _ => none
  | t+1, a => if (a 0).1 then halfActionRow t (fun j => a j.succ) else some (a 0).2

noncomputable def halfSymbolMass {S : Type*} (w : S → ℝ) (a : HalfSymbol S) : ℝ :=
  (1/2) * w a.2

noncomputable def halfOutputMass {S : Type*} (w : S → ℝ) (k : ℝ) : Option S → ℝ
  | none => k
  | some a => (1-k) * w a

theorem halfSymbolMass_total {S : Type*} [Fintype S]
    (w : S → ℝ) (h1 : ∑ a, w a = 1) : ∑ a : HalfSymbol S, halfSymbolMass w a = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [halfSymbolMass, ← Finset.mul_sum, h1, mul_one]
  norm_num

theorem halfRowWeight_total {S : Type*} [Fintype S] (w : S → ℝ) (h1 : ∑ a, w a = 1)
    (t : ℕ) : ∑ a : Fin t → HalfSymbol S, ∏ j, halfSymbolMass w (a j) = 1 :=
  wordProductMass_total (fun (_ : Fin t) => halfSymbolMass w) (fun _ => halfSymbolMass_total w h1)

theorem halfActionRow_mass {S : Type*} [Fintype S] [DecidableEq S]
    (w : S → ℝ) (h1 : ∑ a, w a = 1) (t : ℕ) (o : Option S) :
    (∑ a : Fin t → HalfSymbol S,
      if halfActionRow t a = o then ∏ j, halfSymbolMass w (a j) else 0) =
    halfOutputMass w ((1/2)^t) o := by
  induction t with
  | zero => cases o <;> simp [halfActionRow,halfOutputMass]
  | succ t ih =>
    let G (a : HalfSymbol S × (Fin t → HalfSymbol S)) : ℝ :=
      if (if a.1.1 then halfActionRow t a.2 else some a.1.2) = o then
        halfSymbolMass w a.1 * ∏ j, halfSymbolMass w (a.2 j) else 0
    rw [Fintype.sum_equiv (actionWordConsEquiv _ t) _ G (fun a => by
      rw [Fin.prod_univ_succ]
      change _ = if (if (a 0).1 then halfActionRow t (fun j => a j.succ)
        else some (a 0).2) = o then _ else 0
      rw [halfActionRow]
      by_cases he : (if (a 0).1 then halfActionRow t (fun j => a j.succ) else some (a 0).2) = o <;> simp only [he, ite_true, ite_false] <;> rfl)]
    rw [Fintype.sum_prod_type]
    have hk (b : HalfSymbol S) :
        (∑ a : Fin t → HalfSymbol S, G (b,a)) =
        halfSymbolMass w b *
          (if b.1 then halfOutputMass w ((1/2)^t) o
           else if some b.2 = o then 1 else 0) := by
      cases h : b.1
      · by_cases he : some b.2 = o
        · simp only [G, h, Bool.false_eq_true, ite_false, he, ite_true, ← Finset.mul_sum,
            halfRowWeight_total w h1, mul_one]
        · simp [G,h,he]
      · simp only [G,h,ite_true]
        rw [← ih, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : halfActionRow t x = o <;> simp [hx]
    simp only [hk]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false, halfSymbolMass]
    have hrec :
        (∑ a, (1/2 : ℝ) * w a * halfOutputMass w ((1/2)^t) o) =
          (1/2) * halfOutputMass w ((1/2)^t) o := by
      simp [← Finset.sum_mul, ← Finset.mul_sum, h1]
    rw [hrec]
    cases o with
    | none => simp [halfOutputMass,pow_succ,mul_comm]
    | some a =>
      simp only [Option.some.injEq, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, halfOutputMass,pow_succ]
      ring

end Green17
end

-- Green17/HalfActionWord.lean
section
open scoped BigOperators
namespace Green17
open Classical

abbrev HalfAction (I S : Type*) := I → HalfSymbol S

noncomputable def halfActionMass {I S : Type*} [Fintype I]
    (w : I → S → ℝ) (a : HalfAction I S) : ℝ :=
  ∏ i, halfSymbolMass (w i) (a i)

def halfActionOutput {I S : Type*} {t : ℕ}
    (actions : Fin t → HalfAction I S) : I → Option S :=
  fun i => halfActionRow t (fun j => actions j i)

theorem halfActionMass_total {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (h1 : ∀ i, ∑ a, w i a = 1) :
    ∑ a : HalfAction I S, halfActionMass w a = 1 := by
  unfold halfActionMass
  exact wordProductMass_total _ (fun i => halfSymbolMass_total (w i) (h1 i))

theorem halfActionMass_nonneg {I S : Type*} [Fintype I]
    (w : I → S → ℝ) (hw : ∀ i a, 0 ≤ w i a) (a : HalfAction I S) :
    0 ≤ halfActionMass w a :=
  Finset.prod_nonneg fun i _ => mul_nonneg (by norm_num) (hw i (a i).2)

def actionTranspose (I Z : Type*) (t : ℕ) :
    (Fin t → I → Z) ≃ (I → Fin t → Z) where
  toFun a i j := a j i
  invFun a j i := a i j
  left_inv _ := rfl
  right_inv _ := rfl

theorem halfActionOutput_expectation {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S]
    (w : I → S → ℝ) (h1 : ∀ i, ∑ a, w i a = 1) (t : ℕ) (F : (I → Option S) → ℝ) :
    (∑ a : Fin t → HalfAction I S, (∏ j, halfActionMass w (a j)) * F (halfActionOutput a)) =
      ∑ o : I → Option S, (∏ i, halfOutputMass (w i) ((1/2)^t) (o i)) * F o := by
  let H (rows : I → Fin t → HalfSymbol S) :=
    (∏ i, ∏ j, halfSymbolMass (w i) (rows i j)) * F (fun i => halfActionRow t (rows i))
  rw [Fintype.sum_equiv (actionTranspose I (HalfSymbol S) t) _ H (fun a => by
      dsimp [H, actionTranspose, halfActionMass, halfActionOutput]
      rw [Finset.prod_comm]
      rfl)]
  unfold H
  rw [productWord_sum_pushforward (fun _ : I => halfActionRow t)
    (fun (i : I) (row : Fin t → HalfSymbol S) => ∏ j, halfSymbolMass (w i) (row j)) F]
  simp only [halfActionRow_mass _ (h1 _) _ _]

end Green17
end

-- Green17/ColoredTailRow.lean
section
open scoped BigOperators
namespace Green17
open Classical

abbrev ColoredTail (S : Type*) := Bool × (Bool × S)

noncomputable def coloredTailMass {S : Type*} (w : S → ℝ) (p : ℝ)
    (a : ColoredTail S) : ℝ :=
  (1/2) * ((if a.2.1 then p else 1-p) * w a.2.2)

def coloredTailApply {S : Type*} (side : Bool) (o : Option S)
    (a : ColoredTail S) : Option S :=
  match o with
  | some x => some x
  | none => if a.1 = side ∧ a.2.1 = true then none else some a.2.2

theorem coloredTailMass_total {S : Type*} [Fintype S] (w : S → ℝ) (p : ℝ)
    (h1 : ∑ a, w a = 1) : ∑ a : ColoredTail S, coloredTailMass w p a = 1 := by
  simp [coloredTailMass,Fintype.sum_prod_type, ← Finset.mul_sum,h1]

theorem coloredTailApply_none_mass {S : Type*} [Fintype S] [DecidableEq S]
    (w : S → ℝ) (p : ℝ) (h1 : ∑ a, w a = 1) (side : Bool) (o : Option S) :
    (∑ a : ColoredTail S, if coloredTailApply side none a = o then coloredTailMass w p a else 0) =
    halfOutputMass w (p/2) o := by
  cases side <;> cases o <;>
    simp [Fintype.sum_prod_type,coloredTailApply,coloredTailMass,
      ← Finset.mul_sum, h1, halfOutputMass] <;> ring

theorem coloredTailApply_mass {S : Type*} [Fintype S] [DecidableEq S]
    (w : S → ℝ) (q p : ℝ) (h1 : ∑ a, w a = 1) (side : Bool) (z : Option S) :
    (∑ a : Option S × ColoredTail S, if coloredTailApply side a.1 a.2 = z then
      halfOutputMass w q a.1 * coloredTailMass w p a.2 else 0) =
      halfOutputMass w (q*(p/2)) z := by
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  have hnone : (∑ a : ColoredTail S, if coloredTailApply side none a = z then
      halfOutputMass w q none * coloredTailMass w p a else 0) =
      q * halfOutputMass w (p/2) z := by
    rw [← coloredTailApply_none_mass w p h1 side, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    split <;> simp [halfOutputMass, *]
  rw [hnone]
  have hsome (x : S) :
      (∑ a : ColoredTail S, if coloredTailApply side (some x) a = z then
        halfOutputMass w q (some x) * coloredTailMass w p a else 0) =
      if some x = z then (1-q)*w x else 0 := by
    by_cases h : some x = z
    · simp [coloredTailApply,h,halfOutputMass,← Finset.mul_sum,coloredTailMass_total w p h1]
    · simp [coloredTailApply,h]
  simp_rw [hsome]
  cases z with
  | none => simp [halfOutputMass]
  | some z =>
    simp only [halfOutputMass, Option.some.injEq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

end Green17
end

-- Green17/HalfActionRestriction.lean
section
open scoped BigOperators
namespace Green17
open Classical

def optionOutsideLetter {S : Type*} (o : Option S) (h : ¬o.isNone = true) : S :=
  match o with
  | none => False.elim (h rfl)
  | some a => a

theorem optionOutsideLetter_of_some {S : Type*} {o : Option S} {a : S}
    (h : ¬o.isNone = true) (e : o = some a) : optionOutsideLetter o h = a := by
  subst o
  rfl

def restrictionAsOption {I S : Type*} (a : BernoulliRestriction I S) : I → Option S :=
  fun i => if h : a.1 i = true then none else some (a.2 ⟨i,h⟩)

def optionAsRestriction {I S : Type*} (o : I → Option S) : BernoulliRestriction I S :=
  ⟨fun i => (o i).isNone, fun i => optionOutsideLetter (o i.val) i.property⟩

theorem restrictionAsOption_optionAsRestriction {I S : Type*} (o : I → Option S) :
    restrictionAsOption (optionAsRestriction o) = o := by
  funext i
  cases h : o i with
  | none => simp [restrictionAsOption,optionAsRestriction,h]
  | some z =>
    have hn : ¬(o i).isNone = true := by simp [h]
    change (if hq : (o i).isNone = true then none else some (optionOutsideLetter (o i) hq)) = some z
    rw [dite_eq_right hn]
    exact congrArg some (optionOutsideLetter_of_some hn h)

theorem restrictionAsOption_injective {I S : Type*} :
    Function.Injective (restrictionAsOption (I := I) (S := S)) := by
  rintro ⟨b,z⟩ ⟨c,y⟩ H
  have hbc : b = c := by
    funext i
    have h := congrArg Option.isNone (congrFun H i)
    cases hb : b i <;> cases hc : c i <;> simp_all [restrictionAsOption]
  subst c
  have hzy : z = y := by
    funext i
    have h := congrFun H i.val
    simpa [restrictionAsOption,i.property] using h
  subst y
  rfl

def optionRestrictionEquiv (I S : Type*) : (I → Option S) ≃ BernoulliRestriction I S where
  toFun := optionAsRestriction
  invFun := restrictionAsOption
  left_inv := restrictionAsOption_optionAsRestriction
  right_inv _ := restrictionAsOption_injective (restrictionAsOption_optionAsRestriction _)

theorem halfOutputMass_restrictionAsOption {I S : Type*}
    [Fintype I] [DecidableEq I] (w : I → S → ℝ) (k : ℝ) (a : BernoulliRestriction I S) :
    (∏ i, halfOutputMass (w i) k (restrictionAsOption a i)) =
      bernoulliRestrictionMass k w a := by
  let E := Equiv.sumCompl (fun i : I => a.1 i = true)
  let v (i : I) := if h : a.1 i = true then 1 else w i (a.2 ⟨i,h⟩)
  have H : (∏ i, v i) = ∏ j : {i : I // ¬a.1 i = true}, w j.val (a.2 j) := by
    rw [Fintype.prod_equiv E.symm _ (fun j => v (E j)) (fun i => by simp), Fintype.prod_sum_type]
    have h₁ (i : {i : I // a.1 i = true}) : v (E (Sum.inl i)) = 1 := by
      simp [v,E,i.property]
    have h₂ (i : {i : I // ¬a.1 i = true}) : v (E (Sum.inr i)) = w i.val (a.2 i) := by
      simp [v,E,i.property]
    simp only [h₁,h₂,Finset.prod_const_one,one_mul]
  rw [bernoulliRestrictionMass, ← H, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : a.1 i = true <;> simp [restrictionAsOption,halfOutputMass,v,h]

theorem halfAction_restriction_expectation {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (w : I → S → ℝ) (h1 : ∀ i, ∑ a, w i a = 1) (t : ℕ)
    (F : BernoulliRestriction I S → ℝ) :
    (∑ a : Fin t → HalfAction I S, (∏ j, halfActionMass w (a j)) *
      F (optionAsRestriction (halfActionOutput a))) =
      ∑ r : BernoulliRestriction I S, bernoulliRestrictionMass ((1/2)^t) w r * F r := by
  rw [halfActionOutput_expectation w h1 t (fun o => F (optionAsRestriction o))]
  apply Fintype.sum_equiv (optionRestrictionEquiv I S)
  intro o
  change (∏ i, halfOutputMass (w i) ((1/2)^t) (o i)) * F (optionAsRestriction o) =
    bernoulliRestrictionMass ((1/2)^t) w (optionAsRestriction o) * F (optionAsRestriction o)
  rw [← halfOutputMass_restrictionAsOption, restrictionAsOption_optionAsRestriction]

end Green17
end

-- Green17/ActiveActionMarginal.lean
section
open scoped BigOperators
namespace Green17

theorem productWord_sum_marginal {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] (p : I → Prop) [DecidablePred p]
    (u : I → A → ℝ) (h1 : ∀ i, ∑ a, u i a = 1) (F : ({i // p i} → A) → ℝ) :
    (∑ a : I → A, (∏ i, u i (a i)) * F (fun i => a i.val)) =
      ∑ b : {i // p i} → A, (∏ i, u i.val (b i)) * F b := by
  let e := Equiv.sumCompl p
  let T := (wordReindex e).symm.trans (Equiv.sumArrowEquivProdArrow {i // p i} {i // ¬p i} A)
  let G (bc : ({i // p i} → A) × ({i // ¬p i} → A)) :=
    ((∏ i, u i.val (bc.1 i)) * (∏ i, u i.val (bc.2 i))) * F bc.1
  have hprod (a : I → A) :
      (∏ i, u i (a i)) = ∏ j : {i // p i} ⊕ {i // ¬p i}, u (e j) (a (e j)) := by
    exact Fintype.prod_equiv e.symm _ _ (fun i => by simp)
  rw [Fintype.sum_equiv T _ G (fun a => by
    rw [hprod, Fintype.prod_sum_type]
    rfl), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  have hmass := wordProductMass_total (fun i : {i // ¬p i} => u i.val) (fun i => h1 i.val)
  calc
    _ = ((∏ i : {i // p i}, u i.val (b i)) * F b) *
        ∑ c : {i // ¬p i} → A, ∏ i, u i.val (c i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      unfold G
      ring
    _ = _ := by rw [hmass, mul_one]

theorem halfAction_sum_active_marginal {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (p : I → Prop) [DecidablePred p]
    (w : I → S → ℝ) (h1 : ∀ i, ∑ a, w i a = 1) (F : HalfAction {i // p i} S → ℝ) :
    (∑ a : HalfAction I S, halfActionMass w a * F (fun i => a i.val)) =
      ∑ b : HalfAction {i // p i} S, halfActionMass (fun i => w i.val) b * F b :=
  productWord_sum_marginal p (fun i => halfSymbolMass (w i))
    (fun i => halfSymbolMass_total (w i) (h1 i)) F

 
theorem halfAction_good_active_mass {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (p : I → Prop) [DecidablePred p]
    (w : I → S → ℝ) (h1 : ∀ i, ∑ a, w i a = 1)
    (Good : HalfAction {i // p i} S → Prop) [DecidablePred Good] :
    (∑ a : HalfAction I S, if Good (fun i => a i.val) then halfActionMass w a else 0) =
      ∑ b : HalfAction {i // p i} S, if Good b then halfActionMass (fun i => w i.val) b else 0 := by
  convert halfAction_sum_active_marginal p w h1 (fun b => if Good b then 1 else 0) using 1
  · apply Finset.sum_congr rfl
    intro a _
    split <;> simp [*]
  · apply Finset.sum_congr rfl
    intro a _
    split <;> simp [*]

end Green17
end

-- Green17/ColoredTailWord.lean
section
open scoped BigOperators
namespace Green17
open Classical

def pairWordEquiv (I A B : Type*) : ((I → A) × (I → B)) ≃ (I → A × B) where
  toFun xy i := (xy.1 i,xy.2 i)
  invFun z := (fun i => (z i).1,fun i => (z i).2)
  left_inv _ := rfl
  right_inv z := funext fun i => Prod.eta _

theorem coloredTailWord_outcome_expectation {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (w : I → S → ℝ) (h1 : ∀ i, ∑ x, w i x = 1) (q p : ℝ) (side : Bool)
    (F : (I → Option S) → ℝ) :
    (∑ o : I → Option S, (∏ i, halfOutputMass (w i) q (o i)) *
      (∑ b : I → ColoredTail S, (∏ i, coloredTailMass (w i) p (b i)) *
        F (fun i => coloredTailApply side (o i) (b i)))) =
      ∑ r : I → Option S, (∏ i, halfOutputMass (w i) (q*(p/2)) (r i)) * F r := by
  let G (a : I → Option S × ColoredTail S) :=
    (∏ i, halfOutputMass (w i) q (a i).1 * coloredTailMass (w i) p (a i).2) *
      F (fun i => coloredTailApply side (a i).1 (a i).2)
  let H (a : (I → Option S) × (I → ColoredTail S)) :=
    ((∏ i, halfOutputMass (w i) q (a.1 i)) * (∏ i, coloredTailMass (w i) p (a.2 i))) *
      F (fun i => coloredTailApply side (a.1 i) (a.2 i))
  calc
    _ = ∑ a, H a := by
      rw [Fintype.sum_prod_type]
      simp only [H, Finset.mul_sum, mul_assoc]
    _ = ∑ a, G a := by
      apply Fintype.sum_equiv (pairWordEquiv I _ _)
      intro a
      dsimp only [H,G,pairWordEquiv,Equiv.coe_fn_mk]
      rw [Finset.prod_mul_distrib]
    _ = _ := by
      unfold G
      rw [productWord_sum_pushforward
        (fun (_ : I) (a : Option S × ColoredTail S) => coloredTailApply side a.1 a.2)
        (fun (i : I) (a : Option S × ColoredTail S) =>
          halfOutputMass (w i) q a.1 * coloredTailMass (w i) p a.2) F]
      simp only [coloredTailApply_mass _ _ _ (h1 _) _ _]

theorem coloredTail_after_history_expectation {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (w : I → S → ℝ) (h1 : ∀ i, ∑ x, w i x = 1) (t : ℕ) (p : ℝ) (side : Bool)
    (F : BernoulliRestriction I S → ℝ) :
    (∑ a : Fin t → HalfAction I S, (∏ j, halfActionMass w (a j)) *
      (∑ b : I → ColoredTail S, (∏ i, coloredTailMass (w i) p (b i)) *
        F (optionAsRestriction (fun i => coloredTailApply side (halfActionOutput a i) (b i))))) =
      ∑ r : BernoulliRestriction I S, bernoulliRestrictionMass ((1/2)^t*(p/2)) w r * F r := by
  rw [halfActionOutput_expectation w h1 t
    (fun o => ∑ b : I → ColoredTail S, (∏ i, coloredTailMass (w i) p (b i)) *
      F (optionAsRestriction (fun i => coloredTailApply side (o i) (b i))))]
  rw [coloredTailWord_outcome_expectation w h1 _ p side (fun r => F (optionAsRestriction r))]
  apply Fintype.sum_equiv (optionRestrictionEquiv I S)
  intro o
  change (∏ i, halfOutputMass (w i) ((1/2)^t*(p/2)) (o i)) * F (optionAsRestriction o) =
    bernoulliRestrictionMass ((1/2)^t*(p/2)) w (optionAsRestriction o) * F (optionAsRestriction o)
  rw [← halfOutputMass_restrictionAsOption, restrictionAsOption_optionAsRestriction]

end Green17
end

-- Green17/HalfActionTracking.lean
section
open scoped BigOperators
namespace Green17

def halfRemember {I S : Type*} (o : I → Option S) (a : HalfAction I S) :
    I → Option S :=
  fun i => match o i with
    | some z => some z
    | none => if (a i).1 then none else some (a i).2

def halfRun {I S : Type*} : (t : ℕ) →
    (I → Option S) → (Fin t → HalfAction I S) → I → Option S
  | 0, o, _ => o
  | t+1, o, a => halfRun t (halfRemember o (a 0)) (fun j => a j.succ)

theorem halfRun_eq {I S : Type*} (t : ℕ) (o : I → Option S)
    (a : Fin t → HalfAction I S) (i : I) :
    halfRun t o a i = (o i).or (halfActionOutput a i) := by
  induction t generalizing o with
  | zero => cases h : o i <;> simp [halfRun,halfActionOutput,halfActionRow,h]
  | succ t ih =>
    rw [halfRun,ih]
    cases h : o i <;> cases hb : (a 0 i).1 <;>
      simp [halfRemember,halfActionOutput,halfActionRow,h,hb]

theorem halfRun_initial {I S : Type*} (t : ℕ) (a : Fin t → HalfAction I S) :
    halfRun t (fun _ => none) a = halfActionOutput a := by
  funext i
  simp [halfRun_eq]

def actionWalk {State Z : Type*} (step : State → Z → State) :
    (t : ℕ) → State → (Fin t → Z) → State
  | 0, s, _ => s
  | t+1, s, a => actionWalk step t (step s (a 0)) (fun j => a j.succ)

theorem actionWalk_tracking_of_firstStop {I S State : Type*}
    (step : State → HalfAction I S → State) (stop : State → Prop)
    (good : State → HalfAction I S → Prop) (track : State → I → Option S)
    (ht : ∀ s a, ¬stop s → good s a → track (step s a) = halfRemember (track s) a)
    (t : ℕ) (s : State) (a : Fin t → HalfAction I S)
    (ha : isFirstStopOnWord step stop good t s a) :
    track (actionWalk step t s a) = halfRun t (track s) a := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    obtain ⟨h1,h2,h3⟩ := ha
    rw [actionWalk, halfRun, ih _ _ h3, ht s (a 0) h1 h2]

theorem actionWalk_terminal_of_firstStop {State Z : Type*}
    (step : State → Z → State) (stop : State → Prop) (good : State → Z → Prop)
    (Inv : State → Prop) (hg : ∀ s z, Inv s → ¬stop s → good s z → Inv (step s z))
    (t : ℕ) (s : State) (hs : Inv s) (a : Fin t → Z)
    (ha : isFirstStopOnWord step stop good t s a) :
    Inv (actionWalk step t s a) ∧ stop (actionWalk step t s a) := by
  induction t generalizing s with
  | zero => exact ⟨hs,ha⟩
  | succ t ih =>
    obtain ⟨h1,h2,h3⟩ := ha
    exact ih _ (hg s (a 0) hs h1 h2) _ h3

end Green17
end

-- Green17/HalfActionPartition.lean
section
open scoped BigOperators
namespace Green17

def boolKeptFinset {I : Type*} [Fintype I] (b : I → Bool) : Finset I :=
  Finset.univ.filter fun i => b i = true

@[simp] theorem mem_boolKeptFinset {I : Type*} [Fintype I] (b : I → Bool) (i : I) :
    i ∈ boolKeptFinset b ↔ b i = true := by simp [boolKeptFinset]

def boolKeptEquiv (I : Type*) [Fintype I] [DecidableEq I] : (I → Bool) ≃ Finset I where
  toFun := boolKeptFinset
  invFun m i := decide (i ∈ m)
  left_inv b := by funext i; cases h : b i <;> simp [h]
  right_inv m := by ext i; simp

abbrev FinsetRestriction (I S : Type*) := Σ m : Finset I, {i : I // i ∉ m} → S

def asFinsetRestriction {I S : Type*} [Fintype I]
    (r : BernoulliRestriction I S) : FinsetRestriction I S :=
  ⟨boolKeptFinset r.1,
    fun i => r.2 ⟨i.val,fun hi => i.property ((mem_boolKeptFinset r.1 i.val).2 hi)⟩⟩

theorem bernoulliHalf_finset_expectation {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (w : I → S → ℝ) (F : FinsetRestriction I S → ℝ) :
    (∑ r : BernoulliRestriction I S, bernoulliRestrictionMass (1/2) w r *
      F (asFinsetRestriction r)) =
      ∑ m : Finset I, (Fintype.card (Finset I) : ℝ)⁻¹ *
        ∑ z : {i : I // i ∉ m} → S, outsideWeight m w z * F ⟨m,z⟩ := by
  rw [Fintype.sum_sigma]
  apply Fintype.sum_equiv (boolKeptEquiv I)
  intro b
  let E : {i : I // ¬b i = true} ≃ {i : I // i ∉ boolKeptFinset b} :=
    Equiv.subtypeEquivRight (fun i => not_congr (mem_boolKeptFinset b i).symm)
  let W (z : {i : I // i ∉ boolKeptFinset b} → S) :=
    outsideWeight (boolKeptFinset b) w z * F ⟨boolKeptFinset b,z⟩
  change _ = (Fintype.card (Finset I) : ℝ)⁻¹ * ∑ z, W z
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (wordReindex (S := S) E)
  intro z
  have hconst : (∏ i : I, if b i then (1/2 : ℝ) else 1-1/2) =
      (Fintype.card (Finset I) : ℝ)⁻¹ := by
    simp_rw [show (1 : ℝ)-1/2 = 1/2 by norm_num, ite_self]
    simp [Fintype.card_finset, Nat.cast_pow, one_div]
  have hprod : outsideWeight (boolKeptFinset b) w (wordReindex E z) =
      ∏ i : {i : I // ¬b i = true}, w i.val (z i) :=
    wordReindex_prod E (fun i => w i.val) z
  have he : asFinsetRestriction (⟨b,z⟩ : BernoulliRestriction I S) =
    ⟨boolKeptFinset b, wordReindex E z⟩ := rfl
  simp only [W, bernoulliRestrictionMass, hconst, hprod, he, mul_assoc]

theorem bernoulliHalf_agreement_expectation {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (s : Finset I) (w : I → S → ℝ) (F : FinsetRestriction I S → ℝ) :
    (∑ r : BernoulliRestriction I S, bernoulliRestrictionMass (1/2) w r *
      F (asFinsetRestriction r)) =
      ∑ t : Finset I, (Fintype.card (Finset I) : ℝ)⁻¹ *
        ∑ z : {i : I // i ∉ agreementMask s t} → S,
          outsideWeight (agreementMask s t) w z * F ⟨agreementMask s t,z⟩ := by
  rw [bernoulliHalf_finset_expectation]
  exact (agreementMask_uniform s (fun m => (Fintype.card (Finset I) : ℝ)⁻¹ *
    ∑ z : {i : I // i ∉ m} → S, outsideWeight m w z * F ⟨m,z⟩)).symm

end Green17
end

-- Green17/UncoloredTailWord.lean
section
open scoped BigOperators
namespace Green17
open Classical

theorem halfOutputMass_total {S : Type*} [Fintype S]
    (w : S → ℝ) (p : ℝ) (h1 : ∑ s, w s = 1) :
    ∑ a : Option S, halfOutputMass w p a = 1 := by
  rw [Fintype.sum_option]
  simp [halfOutputMass,← Finset.mul_sum,h1]

theorem halfOutputMass_or {S : Type*} [Fintype S] [DecidableEq S]
    (w : S → ℝ) (p q : ℝ) (h1 : ∑ s, w s = 1) (z : Option S) :
    (∑ a : Option S × Option S,
      if a.1.or a.2 = z then halfOutputMass w p a.1 * halfOutputMass w q a.2 else 0) =
      halfOutputMass w (p*q) z := by
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  have hnone : (∑ b : Option S, if (none : Option S).or b = z then
      halfOutputMass w p none * halfOutputMass w q b else 0) =
      p * halfOutputMass w q z := by
    have h (b : Option S) : (none : Option S).or b = b := rfl
    simp only [h,halfOutputMass,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [hnone]
  have hsome (x : S) :
      (∑ b : Option S, if (some x).or b = z then halfOutputMass w p (some x)*halfOutputMass w q b else 0) =
      if some x = z then (1-p)*w x else 0 := by
    have hs (b : Option S) : (some x).or b = some x := rfl
    by_cases h : some x = z
    · simp only [hs,ite_eq_left h,← Finset.mul_sum,halfOutputMass_total w q h1,mul_one]
      rfl
    · simp only [hs,h,ite_false,Finset.sum_const_zero]
  simp_rw [hsome]
  cases z <;> simp [halfOutputMass] <;> ring

theorem uncoloredTailWord_expectation {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (w : I → S → ℝ) (h1 : ∀ i, ∑ x, w i x = 1) (p q : ℝ)
    (F : (I → Option S) → ℝ) :
    (∑ o : I → Option S, (∏ i, halfOutputMass (w i) p (o i)) *
      (∑ b : I → Option S, (∏ i, halfOutputMass (w i) q (b i)) *
        F (fun i => (o i).or (b i)))) =
      ∑ r : I → Option S, (∏ i, halfOutputMass (w i) (p*q) (r i)) * F r := by
  let G (a : I → Option S × Option S) :=
    (∏ i, halfOutputMass (w i) p (a i).1 * halfOutputMass (w i) q (a i).2) *
      F (fun i => (a i).1.or (a i).2)
  let H (a : (I → Option S) × (I → Option S)) :=
    ((∏ i, halfOutputMass (w i) p (a.1 i)) * (∏ i, halfOutputMass (w i) q (a.2 i))) *
      F (fun i => (a.1 i).or (a.2 i))
  calc
    _ = ∑ a, H a := by
      rw [Fintype.sum_prod_type]
      simp only [H, Finset.mul_sum, mul_assoc]
    _ = ∑ a, G a := by
      apply Fintype.sum_equiv (pairWordEquiv I _ _)
      intro a
      dsimp only [H,G,pairWordEquiv,Equiv.coe_fn_mk]
      rw [Finset.prod_mul_distrib]
    _ = _ := by
      unfold G
      rw [productWord_sum_pushforward
        (fun (_ : I) (a : Option S × Option S) => a.1.or a.2)
        (fun (i : I) (a : Option S × Option S) =>
          halfOutputMass (w i) p a.1 * halfOutputMass (w i) q a.2) F]
      simp only [halfOutputMass_or _ _ _ (h1 _) _]

theorem uncoloredTail_after_history_expectation {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (w : I → S → ℝ) (h1 : ∀ i, ∑ x, w i x = 1) (t : ℕ) (p : ℝ)
    (F : BernoulliRestriction I S → ℝ) :
    (∑ a : Fin t → HalfAction I S, (∏ j, halfActionMass w (a j)) *
      (∑ b : I → Option S, (∏ i, halfOutputMass (w i) p (b i)) *
        F (optionAsRestriction (fun i => (halfActionOutput a i).or (b i))))) =
      ∑ r : BernoulliRestriction I S, bernoulliRestrictionMass ((1/2)^t*p) w r * F r := by
  rw [halfActionOutput_expectation w h1 t
    (fun o => ∑ b : I → Option S, (∏ i, halfOutputMass (w i) p (b i)) *
      F (optionAsRestriction (fun i => (o i).or (b i))))]
  rw [uncoloredTailWord_expectation w h1 _ p (fun r => F (optionAsRestriction r))]
  apply Fintype.sum_equiv (optionRestrictionEquiv I S)
  intro o
  change (∏ i, halfOutputMass (w i) ((1/2)^t*p) (o i)) * F (optionAsRestriction o) =
    bernoulliRestrictionMass ((1/2)^t*p) w (optionAsRestriction o) * F (optionAsRestriction o)
  rw [← halfOutputMass_restrictionAsOption, restrictionAsOption_optionAsRestriction]

end Green17
end

-- Green17/HalfActionSwapStep.lean
section
open scoped BigOperators
namespace Green17
open Classical

def oneHalfRestriction {I S : Type*} (a : HalfAction I S) : BernoulliRestriction I S :=
  optionAsRestriction (fun i => if (a i).1 then none else some (a i).2)

theorem oneHalfRestriction_expectation {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] (w : I → S → ℝ) (h1 : ∀ i, ∑ a, w i a = 1)
    (F : BernoulliRestriction I S → ℝ) :
    (∑ a : HalfAction I S, halfActionMass w a * F (oneHalfRestriction a)) =
      ∑ r : BernoulliRestriction I S, bernoulliRestrictionMass (1/2) w r * F r := by
  have H := halfAction_restriction_expectation w h1 1 F
  have h (a : Fin 1 → HalfAction I S) :
      optionAsRestriction (halfActionOutput a) = oneHalfRestriction (a default) := by
    congr 1
  simp only [Fintype.prod_unique, h, pow_one] at H
  rw [← H]
  symm
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (HalfAction I S)) _ _ (fun _ => rfl)

 
def isGoodKeptHalfStep {I S : Type} [Fintype I] [Fintype S] [DecidableEq I]
    (s : Finset I) (w : I → S → ℝ) (f G : (I → S) → ℂ) (r : ℕ) (C γ : ℝ)
    (R : FinsetRestriction I S) : Prop :=
  let m := R.1
  let w' : ↥m → S → ℝ := fun i => w i.1
  let f' := sliceMask m R.2 f
  ∃ G' : (↥m → S) → ℂ,
    MaskRankLE (r+1) (pullMask m s) G' ∧
    (γ^2/8)*wordL2Energy w f/(C+γ^2/4+1) ≤ wordL2Energy w' f' ∧
    swapResidualPotential w f G C + γ^2/4 ≤ swapResidualPotential w' f' G' C ∧
    wordL2Energy w' (fun x => f' x-G' x) ≤ wordL2Energy w' f'

theorem isGoodKeptHalfStep_agreement {I S : Type} [Fintype I] [Fintype S] [DecidableEq I]
    (s t : Finset I) (w : I → S → ℝ) (f G : (I → S) → ℂ) (r : ℕ) (C γ : ℝ)
    (z : {i : I // i ∉ agreementMask s t} → S) :
    isGoodKeptHalfStep s w f G r C γ ⟨agreementMask s t,z⟩ ↔
      isGoodFrozenStep s t w f G r C γ z :=
  Iff.rfl

theorem swap_good_halfAction_mass {I S : Type} [Fintype I] [Fintype S]
    [DecidableEq I] [DecidableEq S]
    (s : Finset I) (w : I → S → ℝ) (f G : (I → S) → ℂ) (r : ℕ)
    (C γ B : ℝ) (hw : ∀ i a, 0 < w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (hC : 0 < C) (hγ : 0 < γ) (hB : 0 < B) (hf : ∀ x, ‖f x‖ ≤ B)
    (hfE : 0 < wordL2Energy w f) (hr : MaskRankLE r s G)
    (hD : wordL2Energy w (fun x => f x-G x) ≤ wordL2Energy w f)
    (hbig : γ*wordL2Energy w f ≤ √(wordSwapEnergy w (fun x => f x-G x) (fun x => f x-G x))) :
    (γ^2/2)*((γ^2/8)*wordL2Energy w f/((C+γ^2/4+1)*B^2)) ≤
      ∑ a : HalfAction I S,
        if isGoodKeptHalfStep s w f G r C γ (asFinsetRestriction (oneHalfRestriction a))
        then halfActionMass w a else 0 := by
  let F (R : FinsetRestriction I S) := if isGoodKeptHalfStep s w f G r C γ R then (1:ℝ) else 0
  have h₁ := oneHalfRestriction_expectation w hw₁ (fun R => F (asFinsetRestriction R))
  rw [bernoulliHalf_agreement_expectation s w F] at h₁
  have hrw (v : ℝ) (R : FinsetRestriction I S) :
      v * F R = if isGoodKeptHalfStep s w f G r C γ R then v else 0 := by
    unfold F
    split <;> simp
  simp only [hrw,isGoodKeptHalfStep_agreement] at h₁
  rw [h₁]
  exact swap_iteration_success_mass s w f G r C γ B hw hw₁ hC hγ hB hf hfE hr hD hbig

end Green17
end

-- Green17/ActiveSliceComposition.lean
section
open scoped BigOperators
namespace Green17

abbrev HalfActive {I S : Type*} (o : I → Option S) := {i : I // (o i).isNone = true}

def halfActiveAction {I S : Type*} (o : I → Option S) (a : HalfAction I S) :
    HalfAction (HalfActive o) S := fun i => a i.val

def halfActiveOutcome {I S : Type*} [Fintype I]
    (o : I → Option S) (a : HalfAction I S) : FinsetRestriction (HalfActive o) S :=
  asFinsetRestriction (oneHalfRestriction (halfActiveAction o a))

theorem halfRemember_isNone {I S : Type*} (o : I → Option S) (a : HalfAction I S) (i : I) :
    (halfRemember o a i).isNone = true ↔ (o i).isNone = true ∧ (a i).1 = true := by
  cases h : o i <;> cases hb : (a i).1 <;> simp [halfRemember,h,hb]

theorem halfActiveOutcome_mem {I S : Type*} [Fintype I]
    (o : I → Option S) (a : HalfAction I S) (i : HalfActive o) :
    i ∈ (halfActiveOutcome o a).1 ↔ (a i.val).1 = true := by
  change i ∈ boolKeptFinset _ ↔ _
  rw [mem_boolKeptFinset]
  change (if (a i.val).1 then (none : Option S) else some (a i.val).2).isNone = true ↔ _
  cases h : (a i.val).1 <;> simp

def halfActiveStepEquiv {I S : Type*} [Fintype I]
    (o : I → Option S) (a : HalfAction I S) :
    ↥(halfActiveOutcome o a).1 ≃ HalfActive (halfRemember o a) where
  toFun x := ⟨x.val.val, (halfRemember_isNone o a x.val.val).2
    ⟨x.val.property,(halfActiveOutcome_mem o a x.val).1 x.property⟩⟩
  invFun x := ⟨⟨x.val, ((halfRemember_isNone o a x.val).1 x.property).1⟩,
    (halfActiveOutcome_mem o a _).2 ((halfRemember_isNone o a x.val).1 x.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem halfActiveOutcome_letter {I S : Type*} [Fintype I]
    (o : I → Option S) (a : HalfAction I S)
    (i : {i : HalfActive o // i ∉ (halfActiveOutcome o a).1}) :
    (halfActiveOutcome o a).2 i = (a i.val.val).2 := by
  have h : (a i.val.val).1 ≠ true := fun ht => i.property ((halfActiveOutcome_mem o a _).2 ht)
  apply optionOutsideLetter_of_some
  change (if (a i.val.val).1 then (none : Option S) else some (a i.val.val).2) = _
  rw [ite_eq_right h]

def halfActiveSlice {I S : Type*} (o : I → Option S)
    (f : (I → S) → ℂ) : (HalfActive o → S) → ℂ :=
  maskSlice (fun i => (o i).isNone = true) f (optionAsRestriction o).2

theorem halfActiveSlice_step {I S : Type*} [Fintype I] [DecidableEq I]
    (o : I → Option S) (a : HalfAction I S) (f : (I → S) → ℂ)
    (x : HalfActive (halfRemember o a) → S) :
    sliceMask (halfActiveOutcome o a).1 (halfActiveOutcome o a).2 (halfActiveSlice o f)
      ((wordReindex (halfActiveStepEquiv o a)).symm x) =
      halfActiveSlice (halfRemember o a) f x := by
  unfold halfActiveSlice maskSlice sliceMask
  apply congrArg f
  funext i
  cases ho : o i with
  | some z =>
    have hw : halfRemember o a i = some z := by simp [halfRemember,ho]
    have hol : ¬(o i).isNone = true := by simp [ho]
    have hwr : ¬(halfRemember o a i).isNone = true := by simp [hw]
    rw [dite_eq_right hol,dite_eq_right hwr]
    exact (optionOutsideLetter_of_some hol ho).trans (optionOutsideLetter_of_some hwr hw).symm
  | none =>
    have hol : (o i).isNone = true := by simp [ho]
    rw [dite_eq_left hol]
    let j : HalfActive o := ⟨i,hol⟩
    change (if h : j ∈ (halfActiveOutcome o a).1 then _ else (halfActiveOutcome o a).2 ⟨j,h⟩) = _
    by_cases hb : (a i).1 = true
    · have hm : j ∈ (halfActiveOutcome o a).1 := (halfActiveOutcome_mem o a j).2 hb
      have hr : (halfRemember o a i).isNone = true := (halfRemember_isNone o a i).2 ⟨hol,hb⟩
      rw [dite_eq_left hm,dite_eq_left hr]
      rfl
    · have hm : j ∉ (halfActiveOutcome o a).1 := fun h => hb ((halfActiveOutcome_mem o a j).1 h)
      have hr : ¬(halfRemember o a i).isNone = true := fun h => hb ((halfRemember_isNone o a i).1 h).2
      have hh : halfRemember o a i = some (a i).2 := by simp [halfRemember,ho,hb]
      rw [dite_eq_right hm,dite_eq_right hr]
      exact (halfActiveOutcome_letter o a ⟨j,hm⟩).trans (optionOutsideLetter_of_some hr hh).symm

end Green17
end

-- Green17/OptionTailComposition.lean
section
open scoped BigOperators
namespace Green17

def optionMerge {I S : Type*} (o b : I → Option S) : I → Option S :=
  fun i => (o i).or (b i)

def optionTailOnActive {I S : Type*} (o b : I → Option S) :
    HalfActive o → Option S := fun i => b i.val

theorem optionMerge_isNone {I S : Type*} (o b : I → Option S) (i : I) :
    (optionMerge o b i).isNone = true ↔ (o i).isNone = true ∧ (b i).isNone = true := by
  cases ho : o i <;> simp [optionMerge,ho]

def optionMergeEquiv {I S : Type*} (o b : I → Option S) :
    HalfActive (optionTailOnActive o b) ≃ HalfActive (optionMerge o b) where
  toFun j := ⟨j.val.val,(optionMerge_isNone o b j.val.val).2 ⟨j.val.property,j.property⟩⟩
  invFun j := ⟨⟨j.val,((optionMerge_isNone o b j.val).1 j.property).1⟩,
    ((optionMerge_isNone o b j.val).1 j.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem halfActiveSlice_optionMerge {I S : Type*}
    (o b : I → Option S) (f : (I → S) → ℂ) (x : HalfActive (optionMerge o b) → S) :
    halfActiveSlice (optionTailOnActive o b) (halfActiveSlice o f)
      ((wordReindex (optionMergeEquiv o b)).symm x) = halfActiveSlice (optionMerge o b) f x := by
  unfold halfActiveSlice maskSlice
  apply congrArg f
  funext i
  cases ho : o i with
  | some z =>
    have hw : optionMerge o b i = some z := by simp [optionMerge,ho]
    have hol : ¬(o i).isNone = true := by simp [ho]
    have hwr : ¬(optionMerge o b i).isNone = true := by simp [hw]
    rw [dite_eq_right hol,dite_eq_right hwr]
    exact (optionOutsideLetter_of_some hol ho).trans (optionOutsideLetter_of_some hwr hw).symm
  | none =>
    have hol : (o i).isNone = true := by simp [ho]
    rw [dite_eq_left hol]
    have hb : optionMerge o b i = b i := by simp [optionMerge,ho]
    by_cases hm : (b i).isNone = true
    · have hr : (optionMerge o b i).isNone = true := by rwa [hb]
      change (if h : (b i).isNone = true then _ else _) = _
      rw [dite_eq_left hm,dite_eq_left hr]
      rfl
    · have hr : ¬(optionMerge o b i).isNone = true := by rwa [hb]
      change (if h : (b i).isNone = true then _ else _) = _
      rw [dite_eq_right hm,dite_eq_right hr]
      cases hs : b i with
      | none => exact (hm (by simp [hs])).elim
      | some z =>
        exact (optionOutsideLetter_of_some hm hs).trans
          (optionOutsideLetter_of_some hr (hb.trans hs)).symm

noncomputable def optionWordOverlapSq {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (w : I → S → ℝ) (f : (I → S) → ℂ)
    (o : I → Option S) : ℝ :=
  wordProductOverlapSq (fun i : HalfActive o => w i.val) (halfActiveSlice o f)

theorem optionWordOverlapSq_merge {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (w : I → S → ℝ) (f : (I → S) → ℂ)
    (o b : I → Option S) :
    optionWordOverlapSq w f (optionMerge o b) =
      optionWordOverlapSq (fun i : HalfActive o => w i.val) (halfActiveSlice o f) (optionTailOnActive o b) := by
  let e := optionMergeEquiv o b
  have hr (x : HalfActive (optionMerge o b) → S) :=
    halfActiveSlice_optionMerge o b f x
  unfold optionWordOverlapSq
  rw [← funext hr]
  exact wordProductOverlapSq_reindex e (fun i => w i.val.val)
    (halfActiveSlice (optionTailOnActive o b) (halfActiveSlice o f))

theorem bernoulliMaskOverlapSq_eq_optionSum {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (k : ℝ)
    (w : I → S → ℝ) (f : (I → S) → ℂ) :
    bernoulliMaskOverlapSq k w f =
      ∑ o : I → Option S, (∏ i, halfOutputMass (w i) k (o i)) *
        optionWordOverlapSq w f o := by
  classical
  rw [bernoulliMaskOverlapSq_eq_restrictionSum]
  symm
  apply Fintype.sum_equiv (optionRestrictionEquiv I S)
  intro o
  have H := halfOutputMass_restrictionAsOption w k (optionAsRestriction o)
  rw [restrictionAsOption_optionAsRestriction] at H
  rw [H]
  rfl

theorem optionMerge_expectedOverlapSq {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (k : ℝ)
    (w : I → S → ℝ) (f : (I → S) → ℂ) (o : I → Option S)
    (h1 : ∀ i, ∑ x, w i x = 1) :
    (∑ b : I → Option S, (∏ i, halfOutputMass (w i) k (b i)) *
       optionWordOverlapSq w f (optionMerge o b)) =
      bernoulliMaskOverlapSq k (fun i : HalfActive o => w i.val) (halfActiveSlice o f) := by
  simp_rw [optionWordOverlapSq_merge]
  rw [bernoulliMaskOverlapSq_eq_optionSum]
  exact productWord_sum_marginal (fun i => (o i).isNone = true) (fun i => halfOutputMass (w i) k)
    (fun i => halfOutputMass_total (w i) k (h1 i)) _

end Green17
end

-- Green17/BlockTailComposition.lean
section
open scoped BigOperators
namespace Green17

def blockTailOption {I S : Type*} [DecidableEq I] (m : Finset I)
    (a : {i : I // i ∉ m} → S) (b : ↥m → Option S) : I → Option S :=
  fun i => if h : i ∈ m then b ⟨i,h⟩ else some (a ⟨i,h⟩)

theorem blockTailOption_isNone {I S : Type*} [DecidableEq I] (m : Finset I)
    (a : {i : I // i ∉ m} → S) (b : ↥m → Option S) (i : I) :
    (blockTailOption m a b i).isNone = true ↔ ∃ h : i ∈ m, (b ⟨i,h⟩).isNone = true := by
  by_cases h : i ∈ m <;> simp [blockTailOption,h]

def blockTailEquiv {I S : Type*} [DecidableEq I] (m : Finset I)
    (a : {i : I // i ∉ m} → S) (b : ↥m → Option S) :
    HalfActive b ≃ HalfActive (blockTailOption m a b) where
  toFun i := ⟨i.val.val,(blockTailOption_isNone m a b i.val.val).2 ⟨i.val.property,i.property⟩⟩
  invFun i := ⟨⟨i.val,((blockTailOption_isNone m a b i.val).1 i.property).choose⟩,
    ((blockTailOption_isNone m a b i.val).1 i.property).choose_spec⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem halfActiveSlice_blockTail {I S : Type*} [DecidableEq I]
    (m : Finset I) (a : {i : I // i ∉ m} → S) (b : ↥m → Option S)
    (f : (I → S) → ℂ) (x : HalfActive (blockTailOption m a b) → S) :
    halfActiveSlice b (sliceMask m a f) ((wordReindex (blockTailEquiv m a b)).symm x) =
      halfActiveSlice (blockTailOption m a b) f x := by
  unfold halfActiveSlice maskSlice sliceMask
  apply congrArg f
  funext i
  change (if h : i ∈ m then _ else a ⟨i,h⟩) =
    if h : (blockTailOption m a b i).isNone = true then x ⟨i,h⟩ else _
  by_cases hi : i ∈ m
  · rw [dite_eq_left hi]
    let j : ↥m := ⟨i,hi⟩
    have hV : blockTailOption m a b i = b j := by simp [blockTailOption,hi,j]
    change (if h : (b j).isNone = true then _ else _) = _
    by_cases hj : (b j).isNone = true
    · have hP : (blockTailOption m a b i).isNone = true := by rwa [hV]
      rw [dite_eq_left hj,dite_eq_left hP]
      rfl
    · have hP : ¬(blockTailOption m a b i).isNone = true := by rwa [hV]
      rw [dite_eq_right hj,dite_eq_right hP]
      cases hs : b j with
      | none => exact (hj (by simp [hs])).elim
      | some z =>
        exact (optionOutsideLetter_of_some hj hs).trans
          (optionOutsideLetter_of_some hP (hV.trans hs)).symm
  · have hv : blockTailOption m a b i = some (a ⟨i,hi⟩) := by simp [blockTailOption,hi]
    have hP : ¬(blockTailOption m a b i).isNone = true := by simp [hv]
    rw [dite_eq_right hi,dite_eq_right hP]
    exact (optionOutsideLetter_of_some hP hv).symm

theorem optionWordOverlapSq_blockTail {I S : Type*}
    [Fintype I] [DecidableEq I] [Fintype S] (w : I → S → ℝ) (f : (I → S) → ℂ)
    (m : Finset I) (a : {i : I // i ∉ m} → S) (b : ↥m → Option S) :
    optionWordOverlapSq w f (blockTailOption m a b) =
      optionWordOverlapSq (fun i : ↥m => w i.val) (sliceMask m a f) b := by
  let e := blockTailEquiv m a b
  have hr (x : HalfActive (blockTailOption m a b) → S) := halfActiveSlice_blockTail m a b f x
  unfold optionWordOverlapSq
  rw [← funext hr]
  exact wordProductOverlapSq_reindex e (fun i => w i.val.val) (halfActiveSlice b (sliceMask m a f))

end Green17
end

-- Green17/BlockTailLaw.lean
section
open scoped BigOperators
namespace Green17
open Classical

theorem productWord_sum_split {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (m : Finset I) (w : I → A → ℝ) (F : (I → A) → ℝ) :
    (∑ z : I → A, (∏ i, w i (z i)) * F z) =
      ∑ a : {i : I // i ∉ m} → A, (∏ i, w i.val (a i)) *
        ∑ b : ↥m → A, (∏ i, w i.val (b i)) * F ((maskWords m).symm (b,a)) := by
  let H (p : ({i : I // i ∉ m} → A) × (↥m → A)) :=
    ((∏ i, w i.val (p.1 i)) * (∏ i, w i.val (p.2 i))) * F ((maskWords m).symm (p.2,p.1))
  calc
    _ = ∑ p, H p := by
      apply Fintype.sum_equiv ((maskWords m).trans (Equiv.prodComm _ _))
      intro z
      change _ = ((∏ i : {i : I // i ∉ m}, w i.val ((maskWords m z).2 i)) *
        (∏ i : ↥m, w i.val ((maskWords m z).1 i))) *
          F ((maskWords m).symm ((maskWords m z).1,(maskWords m z).2))
      have hz : ((maskWords m z).1,(maskWords m z).2) = maskWords m z := rfl
      rw [hz,Equiv.symm_apply_apply,mul_comm (∏ i : {i : I // i ∉ m}, _),
        maskWords_product_weight m w z]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [H,Finset.mul_sum,mul_assoc]

noncomputable def biasedSymbolMass {S : Type*} (w : S → ℝ) (p : ℝ)
    (a : Bool × S) : ℝ := (if a.1 then p else 1-p)*w a.2

def symbolOption {S : Type*} (a : Bool × S) : Option S :=
  if a.1 then none else some a.2

theorem biasedSymbolMass_total {S : Type*} [Fintype S]
    (w : S → ℝ) (p : ℝ) (h1 : ∑ x, w x = 1) : ∑ b, biasedSymbolMass w p b = 1 := by
  simp [biasedSymbolMass,Fintype.sum_prod_type,← Finset.mul_sum,h1]

theorem biasedSymbolMass_letter {S : Type*} [Fintype S] [DecidableEq S]
    (w : S → ℝ) (p : ℝ) (x : S) :
    (∑ b : Bool × S, if b.2 = x then biasedSymbolMass w p b else 0) = w x := by
  simp [biasedSymbolMass,Fintype.sum_prod_type]
  ring

theorem biasedSymbolMass_option {S : Type*} [Fintype S] [DecidableEq S]
    (w : S → ℝ) (p : ℝ) (h1 : ∑ x, w x = 1) (a : Option S) :
    (∑ b : Bool × S, if symbolOption b = a then biasedSymbolMass w p b else 0) =
      halfOutputMass w p a := by
  cases a <;> simp [biasedSymbolMass,symbolOption,Fintype.sum_prod_type,halfOutputMass,
    ← Finset.mul_sum,h1]

def blockOptionOfSymbols {I S : Type*} [DecidableEq I] (m : Finset I)
    (z : I → Bool × S) : I → Option S :=
  fun i => if i ∈ m then symbolOption (z i) else some (z i).2

theorem blockOptionOfSymbols_maskWords {I S : Type*} [DecidableEq I] (m : Finset I)
    (a : {i : I // i ∉ m} → Bool × S) (b : ↥m → Bool × S) :
    blockOptionOfSymbols m ((maskWords m).symm (b,a)) =
      blockTailOption m (fun i => (a i).2) (fun i => symbolOption (b i)) := by
  funext i
  by_cases hi : i ∈ m <;> simp [blockOptionOfSymbols,blockTailOption,maskWords,hi]

theorem blockTail_symbols_expectation {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S]
    (m : Finset I) (w : I → S → ℝ) (p : ℝ) (h1 : ∀ i, ∑ x, w i x = 1)
    (F : (I → Option S) → ℝ) :
    (∑ z : I → Bool × S, (∏ i, biasedSymbolMass (w i) p (z i)) * F (blockOptionOfSymbols m z)) =
      ∑ a : {i : I // i ∉ m} → S, outsideWeight m w a *
        ∑ b : ↥m → Option S, (∏ i, halfOutputMass (w i.val) p (b i)) *
          F (blockTailOption m a b) := by
  rw [productWord_sum_split m (fun i => biasedSymbolMass (w i) p) (fun z => F (blockOptionOfSymbols m z))]
  simp_rw [blockOptionOfSymbols_maskWords]
  have hInside (a : {i : I // i ∉ m} → S) :
      (∑ b : ↥m → Bool × S, (∏ i, biasedSymbolMass (w i.val) p (b i)) *
        F (blockTailOption m a (fun i => symbolOption (b i)))) =
        ∑ b : ↥m → Option S, (∏ i, halfOutputMass (w i.val) p (b i)) * F (blockTailOption m a b) := by
    rw [productWord_sum_pushforward (fun _ : ↥m => symbolOption)
      (fun i => biasedSymbolMass (w i.val) p) (fun b => F (blockTailOption m a b))]
    simp only [biasedSymbolMass_option _ _ (h1 _)]
  simp_rw [hInside]
  rw [productWord_sum_pushforward (fun (_ : {i : I // i ∉ m}) (a : Bool × S) => a.2)
    (fun i => biasedSymbolMass (w i.val) p) (fun a =>
      ∑ b : ↥m → Option S, (∏ i, halfOutputMass (w i.val) p (b i)) * F (blockTailOption m a b))]
  simp only [biasedSymbolMass_letter,outsideWeight]

theorem blockTail_symbols_expectedOverlap {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] (m : Finset I) (w : I → S → ℝ) (f : (I → S) → ℂ)
    (p : ℝ) (h1 : ∀ i, ∑ x, w i x = 1) :
    (∑ z : I → Bool × S, (∏ i, biasedSymbolMass (w i) p (z i)) *
      optionWordOverlapSq w f (blockOptionOfSymbols m z)) =
      ∑ a : {i : I // i ∉ m} → S, outsideWeight m w a *
        bernoulliMaskOverlapSq p (fun i : ↥m => w i.val) (sliceMask m a f) := by
  rw [blockTail_symbols_expectation m w p h1 (optionWordOverlapSq w f)]
  simp_rw [optionWordOverlapSq_blockTail,bernoulliMaskOverlapSq_eq_optionSum]

end Green17
end
