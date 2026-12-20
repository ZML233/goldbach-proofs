import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Conjectures.BenGreen.BinaryStepCount.Pack018
import Conjectures.BenGreen.BinaryStepCount.Pack028
import Conjectures.BenGreen.BinaryStepCount.Pack036

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/TernaryRestrictionPairLaw.lean
section
open scoped BigOperators
namespace Green17
namespace TernaryRestrictionPairLaw
open Classical

abbrev Letter := Fin 3
abbrev Source := Bool × Bool × (Letter × Letter)

noncomputable def noiseKeep (ρ : ℝ) : ℝ := (1-ρ)/(1-ρ/2)

 
noncomputable def sourceMass (ρ : ℝ) (a : Source) : ℝ :=
  bernoulliBitMass ρ a.1 * (1/2) *
    (if a.1 then ternaryNoiseWeight a.2.2.1 * ternaryNoiseWeight a.2.2.2
      else if a.2.2.1 = a.2.2.2 then ternaryNoiseWeight a.2.2.1 else 0)

def outcome (a : Source) : Option (Letter × Letter) :=
  if a.1 && a.2.1 then none else some a.2.2

noncomputable def exteriorPairMass (ρ : ℝ) (a : Letter × Letter) : ℝ :=
  ternaryNoiseWeight a.1 * ternaryNoiseKernel (noiseKeep ρ) a.1 a.2

noncomputable def outcomeMass (ρ : ℝ) (a : Option (Letter × Letter)) : ℝ :=
  match a with
  | none => ρ/2
  | some xy => (1-ρ/2)*exteriorPairMass ρ xy

theorem noiseKeep_mem (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    0 < noiseKeep ρ ∧ noiseKeep ρ < 1 := by
  unfold noiseKeep
  have hden : 0 < 1-ρ/2 := by linarith
  exact ⟨div_pos (sub_pos.mpr hρ1) hden,(div_lt_one hden).mpr (by linarith)⟩

theorem ternaryNoiseKernel_total (θ : ℝ) (a : Letter) :
    (∑ b : Letter, ternaryNoiseKernel θ a b) = 1 := by
  fin_cases a <;> norm_num [Fin.sum_univ_three,ternaryNoiseKernel,ternaryNoiseWeight] <;> ring

theorem ternaryNoiseKernel_stationary (θ : ℝ) (b : Letter) :
    (∑ a : Letter, ternaryNoiseWeight a * ternaryNoiseKernel θ a b) = ternaryNoiseWeight b := by
  fin_cases b <;> norm_num [Fin.sum_univ_three,ternaryNoiseKernel,ternaryNoiseWeight] <;> ring

theorem exteriorPairMass_total (ρ : ℝ) : ∑ a, exteriorPairMass ρ a = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [exteriorPairMass, ← Finset.mul_sum,ternaryNoiseKernel_total,mul_one]
  norm_num [Fin.sum_univ_three,ternaryNoiseWeight]

theorem exteriorPairMass_nonneg (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (a : Letter × Letter) :
    0 ≤ exteriorPairMass ρ a := by
  have h := noiseKeep_mem ρ hρ hρ1
  unfold exteriorPairMass ternaryNoiseKernel
  refine mul_nonneg (by norm_num [ternaryNoiseWeight]) (add_nonneg ?_ ?_)
  · split <;> first | exact h.1.le | exact le_rfl
  · exact mul_nonneg (sub_nonneg.mpr h.2.le) (by norm_num [ternaryNoiseWeight])

 
theorem source_pushforward (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (o : Option (Letter × Letter)) :
    (∑ a : Source, if outcome a = o then sourceMass ρ a else 0) = outcomeMass ρ o := by
  have hden : 2-ρ ≠ 0 := ne_of_gt (by linarith)
  simp only [Fintype.sum_prod_type]
  cases o with
  | none =>
    norm_num [outcome,sourceMass,outcomeMass,bernoulliBitMass,ternaryNoiseWeight,
      Fin.sum_univ_three]
    ring
  | some xy =>
    rcases xy with ⟨x,y⟩
    fin_cases x <;> fin_cases y <;>
      norm_num [outcome,sourceMass,outcomeMass,bernoulliBitMass,ternaryNoiseWeight,
        exteriorPairMass,noiseKeep,ternaryNoiseKernel,Fin.sum_univ_three] <;>
      field_simp [hden] <;> ring

 
theorem sourceWord_expectation {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (F : (I → Option (Letter × Letter)) → ℝ) :
    (∑ a : I → Source, (∏ i, sourceMass ρ (a i)) * F (fun i => outcome (a i))) =
      ∑ o : I → Option (Letter × Letter), (∏ i, outcomeMass ρ (o i)) * F o := by
  rw [productWord_sum_pushforward (fun _ : I => outcome) (fun _ => sourceMass ρ) F]
  simp only [source_pushforward ρ hρ hρ1]

 
theorem outcomeWord_factor {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (b : BernoulliRestriction I (Letter × Letter)) :
    (∏ i, outcomeMass ρ (restrictionAsOption b i)) =
      bernoulliWordMass (ρ/2) b.1 * ∏ i : {i : I // ¬b.1 i = true}, exteriorPairMass ρ (b.2 i) := by
  let w : I → Letter × Letter → ℝ := fun _ => exteriorPairMass ρ
  have h (i : I) (o : Option (Letter × Letter)) :
      outcomeMass ρ o = halfOutputMass (w i) (ρ/2) o := by cases o <;> rfl
  calc
    _ = ∏ i, halfOutputMass (w i) (ρ/2) (restrictionAsOption b i) :=
      Finset.prod_congr rfl fun i _ => h i _
    _ = bernoulliRestrictionMass (ρ/2) w b := halfOutputMass_restrictionAsOption w (ρ/2) b
    _ = _ := rfl

theorem sourceWord_conditional_expectation {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (F : BernoulliRestriction I (Letter × Letter) → ℝ) :
    (∑ a : I → Source, (∏ i, sourceMass ρ (a i)) *
      F (optionAsRestriction (fun i => outcome (a i)))) =
      ∑ b : BernoulliRestriction I (Letter × Letter), bernoulliWordMass (ρ/2) b.1 *
        (∏ i : {i : I // ¬b.1 i = true}, exteriorPairMass ρ (b.2 i)) * F b := by
  rw [sourceWord_expectation ρ hρ hρ1 (fun o => F (optionAsRestriction o))]
  apply Fintype.sum_equiv (optionRestrictionEquiv I (Letter × Letter))
  intro o
  rw [← outcomeWord_factor]
  change _ = (∏ i, outcomeMass ρ (restrictionAsOption (optionAsRestriction o) i)) *
    F (optionAsRestriction o)
  rw [restrictionAsOption_optionAsRestriction]

 
def exteriorWordsEquiv (I : Type*) (m : I → Bool) :
    (({i : I // ¬m i = true} → Letter) × ({i : I // ¬m i = true} → Letter)) ≃
      ({i : I // ¬m i = true} → Letter × Letter) where
  toFun xy i := (xy.1 i,xy.2 i)
  invFun xy := (fun i => (xy i).1,fun i => (xy i).2)
  left_inv _ := rfl
  right_inv _ := funext fun _ => Prod.eta _

theorem sourceWord_split_expectation {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (F : BernoulliRestriction I (Letter × Letter) → ℝ) :
    (∑ a : I → Source, (∏ i, sourceMass ρ (a i)) *
      F (optionAsRestriction (fun i => outcome (a i)))) =
      ∑ m : I → Bool, bernoulliWordMass (ρ/2) m *
        ∑ x : {i : I // ¬m i = true} → Letter, ∑ y : {i : I // ¬m i = true} → Letter,
          ((∏ i, ternaryNoiseWeight (x i)) *
            ∏ i, ternaryNoiseKernel (noiseKeep ρ) (x i) (y i)) *
            F ⟨m,fun i => (x i,y i)⟩ := by
  rw [sourceWord_conditional_expectation ρ hρ hρ1,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro m _
  conv_lhs => simp only [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Fintype.sum_prod_type
    (fun xy : ({i : I // ¬m i = true} → Letter) × ({i : I // ¬m i = true} → Letter) =>
      ((∏ i, ternaryNoiseWeight (xy.1 i)) *
        ∏ i, ternaryNoiseKernel (noiseKeep ρ) (xy.1 i) (xy.2 i)) *
        F ⟨m,fun i => (xy.1 i,xy.2 i)⟩)]
  symm
  apply Fintype.sum_equiv (exteriorWordsEquiv I m)
  intro b
  simp only [exteriorWordsEquiv,Equiv.coe_fn_mk,exteriorPairMass,Finset.prod_mul_distrib]

end TernaryRestrictionPairLaw
end Green17
end

-- Green17/TernaryLatentRestrictionLaw.lean
section
open scoped BigOperators
namespace Green17.TernaryRestrictionPairLaw
open Classical

abbrev Latent := Bool × Bool × (Letter × Letter × Letter)

def latentSource (a : Latent) : Source :=
  (a.1, a.2.1, if a.1 then a.2.2.2 else (a.2.2.1, a.2.2.1))

noncomputable def latentMass (ρ : ℝ) (a : Latent) : ℝ :=
  bernoulliBitMass ρ a.1 * (1/2) *
    (ternaryNoiseWeight a.2.2.1 *
      (ternaryNoiseWeight a.2.2.2.1 * ternaryNoiseWeight a.2.2.2.2))

set_option maxHeartbeats 3000000 in
theorem latentSource_pushforward (ρ : ℝ) (o : Source) :
    (∑ a, if latentSource a = o then latentMass ρ a else 0) = sourceMass ρ o := by
  obtain ⟨b,c,x,y⟩ := o
  cases b <;> cases c <;> fin_cases x <;> fin_cases y <;>
    norm_num [Fintype.sum_prod_type,Fin.sum_univ_three,latentMass,latentSource,sourceMass,
      ternaryNoiseWeight,bernoulliBitMass, Prod.mk.injEq] <;> ring

 
theorem latentWord_expectation {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (F : BernoulliRestriction I (Letter × Letter) → ℝ) :
    (∑ a : I → Latent, (∏ i, latentMass ρ (a i)) *
      F (optionAsRestriction (fun i => outcome (latentSource (a i))))) =
      ∑ a : I → Source, (∏ i, sourceMass ρ (a i)) *
        F (optionAsRestriction (fun i => outcome (a i))) := by
  rw [productWord_sum_pushforward (fun _ : I => latentSource) (fun _ => latentMass ρ)
    (fun a : I → Source => F (optionAsRestriction (fun i => outcome (a i))))]
  simp only [latentSource_pushforward]

abbrev LatentWords (I : Type*) :=
  (I → Bool) × (I → Bool) × ((I → Letter) × (I → Letter) × (I → Letter))

def latentWordsEquiv (I : Type*) : LatentWords I ≃ (I → Latent) where
  toFun a i := (a.1 i,a.2.1 i,a.2.2.1 i,a.2.2.2.1 i,a.2.2.2.2 i)
  invFun a := (fun i => (a i).1,fun i => (a i).2.1,fun i => (a i).2.2.1,
    fun i => (a i).2.2.2.1,fun i => (a i).2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

 
theorem latentWord_independent_expectation {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : ℝ) (F : BernoulliRestriction I (Letter × Letter) → ℝ) :
    (∑ p : I → Bool, ∑ c : I → Bool, ∑ z : I → Letter, ∑ x : I → Letter, ∑ y : I → Letter,
      (bernoulliWordMass ρ p * (1/2 : ℝ) ^ Fintype.card I *
        ((∏ i, ternaryNoiseWeight (z i)) *
          ((∏ i, ternaryNoiseWeight (x i)) * (∏ i, ternaryNoiseWeight (y i))))) *
        F (optionAsRestriction (fun i => if p i && c i then none
          else some (if p i then (x i,y i) else (z i,z i))))) =
      ∑ a : I → Source, (∏ i, sourceMass ρ (a i)) *
        F (optionAsRestriction (fun i => outcome (a i))) := by
  rw [← latentWord_expectation]
  let G : LatentWords I → ℝ := fun a =>
    (bernoulliWordMass ρ a.1 * (1/2 : ℝ) ^ Fintype.card I *
      ((∏ i, ternaryNoiseWeight (a.2.2.1 i)) *
        ((∏ i, ternaryNoiseWeight (a.2.2.2.1 i)) * (∏ i, ternaryNoiseWeight (a.2.2.2.2 i))))) *
      F (optionAsRestriction (fun i => if a.1 i && a.2.1 i then none
        else some (if a.1 i then (a.2.2.2.1 i,a.2.2.2.2 i) else (a.2.2.1 i,a.2.2.1 i))))
  calc
    _ = ∑ a, G a := by simp only [G, LatentWords, Fintype.sum_prod_type]
    _ = _ := by
      apply Fintype.sum_equiv (latentWordsEquiv I)
      intro a
      simp only [G,latentWordsEquiv, Equiv.coe_fn_mk, outcome,latentSource,
        latentMass,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,bernoulliWordMass]; rfl

 
theorem latentWord_section_compose {I : Type*} (p c : I → Bool)
    (z x y : I → Letter) :
    let m : I → Bool := fun i => p i && c i
    let X := maskComposeOutside (fun i => p i = true) (fun i => m i = true)
      (fun i => z i.val) (fun i => x i.val.val)
    let Y := maskComposeOutside (fun i => p i = true) (fun i => m i = true)
      (fun i => z i.val) (fun i => y i.val.val)
    optionAsRestriction (fun i => if p i && c i then none
      else some (if p i then (x i,y i) else (z i,z i))) = ⟨m,fun i => (X i,Y i)⟩ := by
  dsimp only
  apply (optionRestrictionEquiv I (Letter × Letter)).symm.injective
  change restrictionAsOption (optionAsRestriction _) = restrictionAsOption _
  rw [restrictionAsOption_optionAsRestriction]
  funext i
  cases hp : p i <;> cases hc : c i <;> simp [hp,hc,restrictionAsOption,maskComposeOutside]

end Green17.TernaryRestrictionPairLaw
end

-- Green17/TernaryLatentEvent.lean
section
open scoped BigOperators
namespace Green17.TernaryRestrictionPairLaw
open Classical

noncomputable def uniformWord {I : Type*} [Fintype I] (z : I → Letter) : ℝ :=
  ∏ i, ternaryNoiseWeight (z i)

theorem uniformWord_nonneg {I : Type*} [Fintype I] (z : I → Letter) :
    0 ≤ uniformWord z := Finset.prod_nonneg fun i _ => by norm_num [ternaryNoiseWeight]

theorem uniformWord_total (I : Type*) [Fintype I] [DecidableEq I] : ∑ z : I → Letter, uniformWord z = 1 := by
  unfold uniformWord
  rw [← Fintype.prod_sum (fun _ : I => ternaryNoiseWeight)]
  simp [ternaryNoiseWeight]

theorem uniformWord_restrict {I : Type*} [Fintype I] [DecidableEq I] (r : I → Prop) [DecidablePred r]
    (F : ({i : I // r i} → Letter) → ℝ) :
    (∑ w : I → Letter, uniformWord w * F (fun i => w i.val)) =
      ∑ w : {i : I // r i} → Letter, uniformWord w * F w := by
  let e := Equiv.piEquivPiSubtypeProd r (fun _ => Letter)
  calc
    _ = ∑ ab : ({i : I // r i} → Letter) × ({i : I // ¬r i} → Letter),
        (uniformWord ab.1 * uniformWord ab.2) * F ab.1 := by
      apply Fintype.sum_equiv e
      intro w
      change uniformWord w * F _ = (uniformWord (fun i : {i : I // r i} => w i.val) *
        uniformWord (fun i : {i : I // ¬r i} => w i.val)) * F _
      rw [show uniformWord w = uniformWord (fun i : {i : I // r i} => w i.val) *
        uniformWord (fun i : {i : I // ¬r i} => w i.val) from
        (Fintype.prod_subtype_mul_prod_subtype r (fun i => ternaryNoiseWeight (w i))).symm]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      simp only [mul_right_comm (uniformWord a)]
      rw [← Finset.mul_sum, uniformWord_total {i : I // ¬r i}, mul_one]

theorem fairCoinWord_total {I : Type*} [Fintype I] [DecidableEq I] :
    (∑ _c : I → Bool, (1/2 : ℝ) ^ Fintype.card I) = 1 := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool]
  push_cast
  rw [← mul_pow]
  norm_num

section
variable {I : Type*} [Fintype I] [DecidableEq I]

def childMask (p c : I → Bool) : I → Bool := fun i => p i && c i

abbrev OldExterior (p : I → Bool) := {i : I // ¬p i = true} → Letter
abbrev ChildFill (p c : I → Bool) :=
  {i : {j : I // p j = true} // ¬childMask p c i.val = true} → Letter

def childPair (p c : I → Bool) (z : OldExterior p) (x y : ChildFill p c) :
    BernoulliRestriction I (Letter × Letter) :=
  ⟨childMask p c,fun i =>
    (maskComposeOutside (fun i => p i = true) (fun i => childMask p c i = true) z x i,
     maskComposeOutside (fun i => p i = true) (fun i => childMask p c i = true) z y i)⟩

 
theorem uniformWord_childFill {p c : I → Bool} (F : ChildFill p c → ℝ) :
    (∑ w : I → Letter, uniformWord w * F (fun i => w i.val.val)) =
      ∑ w : ChildFill p c, uniformWord w * F w := by
  refine (uniformWord_restrict (fun i => p i = true)
    (fun w => F (fun i => w i.val))).trans ?_
  exact uniformWord_restrict (fun i : {j : I // p j = true} => ¬childMask p c i.val = true) F

theorem uniformWord_childFill_two {p c : I → Bool} (F : ChildFill p c → ChildFill p c → ℝ) :
    (∑ x : I → Letter, uniformWord x * ∑ y : I → Letter, uniformWord y *
      F (fun i => x i.val.val) (fun i => y i.val.val)) =
        ∑ x : ChildFill p c, uniformWord x * ∑ y : ChildFill p c, uniformWord y * F x y := by
  let G (x : ChildFill p c) := ∑ y : I → Letter, uniformWord y * F x (fun i => y i.val.val)
  change (∑ x : I → Letter, uniformWord x * G (fun i => x i.val.val)) = _
  rw [uniformWord_childFill (p := p) (c := c) G]
  apply Finset.sum_congr rfl
  intro x _
  exact congrArg (uniformWord x * ·) (uniformWord_childFill (p := p) (c := c) (F x))

set_option maxHeartbeats 1000000 in

 
theorem latentWord_dependent_expectation (ρ : ℝ)
    (F : BernoulliRestriction I (Letter × Letter) → ℝ) :
    (∑ p : I → Bool, bernoulliWordMass ρ p *
      ∑ c : I → Bool, (1/2 : ℝ)^Fintype.card I *
        ∑ z : OldExterior p, uniformWord z *
          ∑ x : ChildFill p c, uniformWord x *
            ∑ y : ChildFill p c, uniformWord y * F (childPair p c z x y)) =
      ∑ a : I → Source, (∏ i, sourceMass ρ (a i)) *
        F (optionAsRestriction (fun i => outcome (a i))) := by
  rw [← latentWord_independent_expectation]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  let W := bernoulliWordMass ρ p * (1/2 : ℝ)^Fintype.card I
  rw [← mul_assoc]
  change W * _ = _
  have hev (z : OldExterior p) := (uniformWord_childFill_two (p := p) (c := c)
    (fun x y => F (childPair p c z x y))).symm
  simp only [hev]
  let H (z : OldExterior p) := ∑ x : I → Letter, uniformWord x * ∑ y : I → Letter, uniformWord y *
        F (childPair p c z (fun i => x i.val.val) (fun i => y i.val.val))
  change W * (∑ z : OldExterior p, uniformWord z * H z) = _
  rw [← uniformWord_restrict (fun i => ¬p i = true) H]
  simp only [H, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [show childPair p c (fun i => z i.val) (fun i => x i.val.val)
      (fun i => y i.val.val) = _ from (latentWord_section_compose p c z x y).symm]
  simp only [W,uniformWord]
  ring

 
theorem latentWord_event_lower (ρ k : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (G : ∀ p : I → Bool, OldExterior p → Prop)
    (E : BernoulliRestriction I (Letter × Letter) → Prop)
    (h : ∀ p c z, G p z → k ≤ ∑ x : ChildFill p c, uniformWord x *
      ∑ y : ChildFill p c, uniformWord y * (if E (childPair p c z x y) then 1 else 0)) :
    k * (∑ p : I → Bool, bernoulliWordMass ρ p *
      ∑ z : OldExterior p, uniformWord z * (if G p z then 1 else 0)) ≤
      ∑ a : I → Source, (∏ i, sourceMass ρ (a i)) *
        (if E (optionAsRestriction (fun i => outcome (a i))) then 1 else 0) := by
  change _ ≤ ∑ a : I → Source, (∏ i, sourceMass ρ (a i)) *
    (fun b => if E b then (1 : ℝ) else 0) (optionAsRestriction (fun i => outcome (a i)))
  rw [← latentWord_dependent_expectation ρ (fun b => if E b then (1 : ℝ) else 0)]
  let A (p : I → Bool) := ∑ z : OldExterior p, uniformWord z * (if G p z then (1 : ℝ) else 0)
  change k * (∑ p : I → Bool, bernoulliWordMass ρ p * A p) ≤ _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun i _ => by
    cases hi : p i <;> simp [bernoulliBitMass,hρ,sub_nonneg.mpr hρ1]))
  calc
    k * A p = ∑ _c : I → Bool, (1/2 : ℝ)^Fintype.card I * (k * A p) := by
      rw [← Finset.sum_mul, fairCoinWord_total, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro c _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [show k * A p = ∑ z : OldExterior p, uniformWord z *
          (k * (if G p z then (1 : ℝ) else 0)) by
        simp only [A,Finset.mul_sum,mul_left_comm k]]
      apply Finset.sum_le_sum
      intro z _
      apply mul_le_mul_of_nonneg_left _ (uniformWord_nonneg z)
      by_cases hz : G p z
      · simpa only [hz,ite_true,mul_one] using h p c z hz
      · simp only [hz,ite_false,mul_zero]
        exact Finset.sum_nonneg fun x _ => mul_nonneg (uniformWord_nonneg x)
          (Finset.sum_nonneg fun y _ => mul_nonneg (uniformWord_nonneg y) (by split <;> norm_num))

end
end Green17.TernaryRestrictionPairLaw
end
