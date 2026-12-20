import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleGysinDiv
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleLiftBaseMonic

/- UnitDDefs -/
section
/-! Continuous coefficient functionals on one-variable overconvergent principal parts. -/
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin.Poles

open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] (p : Poles A)

def cf (a : Option A) (n : ℕ) : Coeff A →ₗ[ℂ_[2]] ℂ_[2] where
  toFun x := (x a).val (fun _ => n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def constPP (A : Type) : Coeff A := embed _ _ (BaseD.embed0 A 1)

omit [Fintype A] in
theorem ext_cf {x y : Coeff A} (h : ∀ a n, cf a n x = cf a n y) : x = y := by
  funext a
  apply Subtype.ext
  funext u
  have he : u = fun _ => u () := by funext i; cases i; rfl
  rw [he]
  exact h a _

omit [Fintype A] in
theorem cf_embed (a : Option A) (n : ℕ) (f : Poly (Option A) Unit) :
    cf a n (embed _ _ f) = (f a).coeff (Finsupp.single () n) := by
  change (f a).coeff (expn (fun _ : Unit => n)) = _
  congr 1
  apply Finsupp.ext
  intro i
  cases i
  simp [expn_at]

omit [Fintype A] in
theorem cf_const_none (n : ℕ) : cf none n (constPP A) = if n = 0 then 1 else 0 := by
  rw [constPP,cf_embed]
  simp [BaseD.embed0,coeff_one,eq_comm]

omit [Fintype A] in
theorem cf_const_some (a : A) (n : ℕ) : cf (some a) n (constPP A) = 0 := by
  rw [constPP,cf_embed]
  simp [BaseD.embed0]

theorem norm_cf_insert (r : Radius) (y : Stage (Option A) Unit r) (a : Option A) (n : ℕ) :
    ‖cf a n (insert r y)‖ ≤ ‖y‖ := by
  let u := fun _ : Unit => n
  have he : 1 ≤ r.r^(2*total u) := one_le_pow₀ r.hi.le
  refine (le_mul_of_one_le_right (norm_nonneg _) he).trans ?_
  exact (WeightedC0.term_le_norm (y a) u).trans (norm_le_pi_norm _ a)

private theorem regular_cf (a : Option A) (n : ℕ) :
    Regular ((cf a n).smulRight (constPP A)) := by
  apply regular_of_holds
  intro r
  let v := enter r (BaseD.embed0 A (1 : Pol 2 Unit))
  refine ⟨r,‖v‖,fun y => ⟨(cf a n (insert r y)) • v,map_smul _ _ _,?_⟩⟩
  rw [norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_cf_insert r y a n) (norm_nonneg v)

theorem cf_regular (F : Module.End ℂ_[2] (Coeff A)) (hF : Regular F)
    (a b : Option A) (n m : ℕ) (z : ℂ_[2])
    (h : ∀ f : Poly (Option A) Unit, cf a n (F (embed _ _ f)) = z * cf b m (embed _ _ f))
    (x : Coeff A) : cf a n (F x) = z * cf b m x := by
  have he := ((regular_cf a n).comp hF).ext ((regular_cf b m).smul z) (by
    intro i u
    rw [LinearMap.comp_apply,LinearMap.smulRight_apply,LinearMap.smul_apply,
      LinearMap.smulRight_apply,smul_smul,h])
  have ht := congrArg (cf none 0) (DFunLike.congr_fun he x)
  simpa only [LinearMap.comp_apply,LinearMap.smulRight_apply,LinearMap.smul_apply,
    map_smul,smul_eq_mul,cf_const_none,ite_true,mul_one] using ht

end ChowlaAndTwinPrimeOverFqT.Pole.Gysin.Poles
end
end

/- UnitDConstants -/
section
/-! Differentiation in the principal part coordinates, including its constants. -/
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin.Poles

open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] (p : Poles A)

theorem cf_der_none (x : Coeff A) (n : ℕ) :
    cf none n ((R () p).der () x) = (↑(n+1 : ℕ) : ℂ_[2]) * cf none (n+1) x := by
  refine cf_regular _ (pp_der_regular _ _ _ _) _ _ _ _ _ ?_ x
  intro f
  rw [pp_der_embed,cf_embed,cf_embed]
  change (ppD () A () f none).coeff _ = _
  rw [ppD_none,coeff_pderiv,Finsupp.single_eq_same,← Finsupp.single_add,Nat.cast_add,
    Nat.cast_one,mul_comm]

theorem cf_der_some (x : Coeff A) (a : A) (n : ℕ) :
    cf (some a) (n+1) ((R () p).der () x) =
      -(↑(n+1 : ℕ) : ℂ_[2]) * cf (some a) n x := by
  refine cf_regular _ (pp_der_regular _ _ _ _) _ _ _ _ _ ?_ x
  intro f
  rw [pp_der_embed,cf_embed,cf_embed]
  change (ppD () A () f (some a)).coeff _ = _
  rw [ppD_some,coeff_neg,Nat.add_comm n 1,Finsupp.single_add,coeff_X_mul,coeff_pderiv,
    Finsupp.single_eq_same,add_comm (Finsupp.single () n),coeff_X_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem cf_der_some_zero (x : Coeff A) (a : A) :
    cf (some a) 0 ((R () p).der () x) = 0 := by
  suffices cf (some a) 0 ((R () p).der () x) = 0 * cf (some a) 0 x by simpa using this
  refine cf_regular _ (pp_der_regular _ _ _ _) _ _ _ _ _ ?_ x
  intro f
  rw [pp_der_embed,cf_embed]
  change (ppD () A () f (some a)).coeff _ = _
  rw [ppD_some,coeff_neg,coeff_X_mul']
  simp

theorem constants (x : Coeff A) (hx : (R () p).der () x = 0) :
    ∃ z : ℂ_[2], x = z • embed (Option A) Unit (BaseD.embed0 A 1) := by
  refine ⟨cf none 0 x,?_⟩
  change x = _ • constPP A
  refine ext_cf fun a n => ?_
  rw [map_smul,smul_eq_mul]
  cases a with
  | none =>
    rw [cf_const_none]
    cases n with
    | zero => simp
    | succ n =>
      have h := (p.cf_der_none x n).symm
      rw [hx,map_zero] at h
      simpa using (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Nat.succ_ne_zero n)
  | some a =>
    rw [cf_const_some,mul_zero]
    have h := (p.cf_der_some x a n).symm
    rw [hx,map_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero n))

end ChowlaAndTwinPrimeOverFqT.Pole.Gysin.Poles
end
end

/- UnitDGauss -/
section
/-!
# Small coefficients and the overconvergent norm

Only finitely many terms can obstruct a prescribed strict bound as the radius
decreases to one. We retain two powers of the radius for use by multiplication.
-/
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin.Poles

open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] (p : Poles A)

def IsTiny (x : Coeff A) : Prop := ∀ a n, ‖cf a n x‖ < 1

theorem tiny_of_holds {r : Radius} {x : Coeff A} {c : ℝ}
    (h : Holds r x c) (hc : c < 1) : IsTiny x := by
  obtain ⟨y,rfl,hy⟩ := h
  exact fun a n => (norm_cf_insert r y a n).trans_lt (hy.trans_lt hc)

private theorem near_one {c : ℝ} (hc : c < 1) (k : ℕ) :
    ∀ᶠ t : ℝ in 𝓝[>] 1, c * t ^ k < 1 := by
  have h : Tendsto (fun t : ℝ => c * t ^ k) (𝓝[>] 1) (𝓝 (c * 1 ^ k)) :=
    (show Continuous (fun t : ℝ => c * t ^ k) by fun_prop).continuousWithinAt
  rw [one_pow,mul_one] at h
  exact h.eventually (gt_mem_nhds hc)

theorem IsTiny.holds {x : Coeff A} (hx : IsTiny x) :
    ∃ (r : Radius) (c : ℝ), r.r^2*c < 1 ∧ Holds r x c := by
  obtain ⟨r,y,rfl⟩ := stage_exists x
  have hgood : ∀ᶠ t : ℝ in 𝓝[>] 1, ∀ a : Option A,
      ∀ u ∈ {u : Index Unit | 1/2 ≤ ‖y a u‖ * r.r^(2*total u)},
        ‖y a u‖ * t ^ (2*total u + 3) < 1 := by
    refine eventually_all.mpr fun a => ?_
    have hfin : {u : Index Unit | 1/2 ≤ ‖y a u‖ * r.r^(2*total u)}.Finite :=
      WeightedC0.finite_ge_of_tendsto_zero (y a) (by norm_num : (0:ℝ) < 1/2)
    refine (eventually_all_finite hfin).mpr fun u _ => near_one ?_ _
    have he : u = fun _ => u () := by funext i; cases i; rfl
    rw [he]
    exact hx a _
  have hu : ∀ᶠ t : ℝ in 𝓝[>] 1, t < r.r := (tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id).eventually (gt_mem_nhds r.hi)
  have hl : ∀ᶠ t : ℝ in 𝓝[>] 1, 1 < t := self_mem_nhdsWithin
  obtain ⟨s,hs,hs',ht,he⟩ :=
    (hl.and (hu.and ((near_one (by norm_num : (1:ℝ)/2 < 1) 3).and hgood))).exists
  have hpos : 0 < s := zero_lt_one.trans hs
  have hp : 0 < s^3 := pow_pos hpos _
  have hle : (⟨s,hs⟩ : Radius).r ≤ r.r := hs'.le
  refine ⟨⟨s,hs⟩,(s^3)⁻¹,?_,squeezeStage _ _ hle y,rfl,?_⟩
  · change s^2 * (s^3)⁻¹ < 1
    rw [← div_eq_mul_inv,div_lt_iff₀ hp,one_mul]
    exact pow_lt_pow_right₀ hs (by norm_num)
  have hc := (inv_pos.mpr hp).le
  refine (pi_norm_le_iff_of_nonneg hc).mpr fun a => (WeightedC0.norm_le_iff hc).mpr fun u => ?_
  change ‖y a u‖ * s ^ (2 * total u) ≤ (s^3)⁻¹
  rw [← one_div,le_div_iff₀ hp]
  by_cases h : 1/2 ≤ ‖y a u‖ * r.r^(2*total u)
  · rw [mul_assoc,← pow_add]
    exact (he a u h).le
  have hh := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hs'.le (2*total u))
    (norm_nonneg (y a u))).trans (le_of_not_ge h)
  exact (mul_le_mul_of_nonneg_right hh hp.le).trans ht.le

theorem finite_large (x : Coeff A) (a : Option A) : {n | 1 ≤ ‖cf a n x‖}.Finite := by
  obtain ⟨r,y,rfl⟩ := stage_exists x
  have h := WeightedC0.finite_ge_of_tendsto_zero (y a) zero_lt_one
  have hi : Function.Injective (fun n : ℕ => fun _ : Unit => n) := fun _ _ e => congrFun e ()
  refine (h.preimage hi.injOn).subset ?_
  intro n hn
  change 1 ≤ ‖cf a n (insert r y)‖ at hn
  exact hn.trans (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ r.hi.le))

theorem approx_tiny (x : Coeff A) :
    ∃ f : Poly (Option A) Unit, IsTiny (x - embed _ _ f) := by
  let S (a : Option A) := (finite_large x a).toFinset
  let f (a : Option A) : Pol 2 Unit :=
    ∑ n ∈ S a, monomial (Finsupp.single () n) (cf a n x)
  refine ⟨f,fun a n => ?_⟩
  have he : (f a).coeff (Finsupp.single () n) = if n ∈ S a then cf a n x else 0 := by
    unfold f
    rw [coeff_sum]
    simp [coeff_monomial]
  rw [map_sub,cf_embed,he]
  by_cases hn : n ∈ S a
  · simp [hn]
  have ht : ¬ 1 ≤ ‖cf a n x‖ := by simpa [S] using hn
  simpa [hn] using lt_of_not_ge ht

end ChowlaAndTwinPrimeOverFqT.Pole.Gysin.Poles
end
end

/- UnitDDivided -/
section
/-!
# Divided derivatives in the two types of coordinates

After dividing the k-th derivative by k!, each nonzero entry of its matrix
is a binomial coefficient up to sign, even in residue characteristic two.
-/
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin.Poles

open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] (p : Poles A)

theorem cf_pow_none (x : Coeff A) (k n : ℕ) :
    cf none n (((R () p).der () ^ k) x) =
      (↑((n+k).descFactorial k) : ℂ_[2]) * cf none (n+k) x := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,p.cf_der_none,ih,Nat.descFactorial_succ,
      show n + k.succ - k = n + 1 by omega,show n + 1 + k = n + k.succ by omega,
      Nat.cast_mul,mul_assoc]

theorem cf_pow_some (x : Coeff A) (a : A) (k n : ℕ) :
    cf (some a) (n+k) (((R () p).der () ^ k) x) =
      (-1 : ℂ_[2])^k * ↑((n+k).descFactorial k) * cf (some a) n x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,Nat.add_succ,p.cf_der_some,ih,
      Nat.succ_descFactorial_succ,Nat.cast_mul,pow_succ]
    ring

theorem cf_pow_some_lt (x : Coeff A) (a : A) {k n : ℕ} (hn : n < k) :
    cf (some a) n (((R () p).der () ^ k) x) = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp]
    cases n with
    | zero => exact p.cf_der_some_zero _ _
    | succ n => rw [p.cf_der_some,ih (by omega),mul_zero]

private theorem divided_norm {b z : ℂ_[2]} (hb : 1 ≤ ‖b‖) (hz : ‖z‖ < 1)
    (n k : ℕ) (u : ℂ_[2]) (hu : ‖u‖ = 1) :
    ‖((k.factorial : ℂ_[2]) * b)⁻¹ * (u * ↑(n.descFactorial k) * z)‖ < 1 := by
  have hf : (k.factorial : ℂ_[2]) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  have he : ((k.factorial : ℂ_[2]) * b)⁻¹ * (u * (k.factorial * (n.choose k : ℂ_[2])) * z) =
      u * (↑(n.choose k) * z) / b := by
    rw [mul_inv_rev,div_eq_mul_inv]
    calc
      _ = u * (↑(n.choose k) * z) * b⁻¹ * ((k.factorial : ℂ_[2])⁻¹ * k.factorial) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hf,mul_one]
  rw [he,norm_div,norm_mul,hu,one_mul,norm_mul,div_lt_iff₀ (zero_lt_one.trans_le hb),one_mul]
  exact ((mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans_lt
    hz).trans_le hb

theorem tiny_divided (x : Coeff A) (k : ℕ) (hk : 1 ≤ ‖cf none k x‖)
    (hg : ∀ n, k < n → ‖cf none n x‖ < 1) (hs : ∀ a n, ‖cf (some a) n x‖ < 1) :
    IsTiny (((k.factorial : ℂ_[2]) * cf none k x)⁻¹ • ((R () p).der () ^ k) x - constPP A) := by
  intro a n
  rw [map_sub,map_smul,smul_eq_mul]
  cases a with
  | none =>
    rw [cf_const_none,p.cf_pow_none]
    by_cases hn : n = 0
    · subst n
      have hf : (k.factorial : ℂ_[2]) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      have hb : cf none k x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hk)
      rw [Nat.zero_add,Nat.descFactorial_eq_factorial_mul_choose,Nat.choose_self,mul_one,
        inv_mul_cancel₀ (mul_ne_zero hf hb)]
      simp
    rw [ite_eq_right_iff.mpr (fun h => (hn h).elim),sub_zero]
    simpa only [one_mul] using divided_norm hk (hg (n+k) (by omega)) (n+k) k 1 norm_one
  | some a =>
    rw [cf_const_some,sub_zero]
    rcases lt_or_ge n k with hn|hn
    · rw [p.cf_pow_some_lt x a hn,mul_zero,norm_zero]
      exact zero_lt_one
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [p.cf_pow_some]
    exact divided_norm hk (hs a m) (m+k) k _ (by simp)

end ChowlaAndTwinPrimeOverFqT.Pole.Gysin.Poles
end
end

/- UnitDNormalize -/
section
/-!
# Normalization of nonzero univariate overconvergent principal parts

After an initial scaling, at least one coefficient has norm at least one.
Multiplication by a pole factor and by its inverse both preserve smallness.
Clearing the poles of a finite approximation thus leaves a regular coefficient
of norm at least one, with all polar coefficients small. The divided derivative
at the last such regular index gives the required constant modulo small terms.
-/
noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.Gysin.Poles

open TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Affine
open Dwork Finset MvPolynomial Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] (p : Poles A)

private theorem tiny_gen (a : Option A) {x : Coeff A} (hx : IsTiny x) :
    IsTiny (p.gen () a x) := by
  obtain ⟨r,c,hc,h⟩ := hx.holds
  exact tiny_of_holds (p.gen_bound () a h) hc

theorem tiny_factor (a : A) (x : Coeff A) :
    IsTiny ((R () p).mul (p.factor () a) x) ↔ IsTiny x := by
  constructor
  · intro h
    have he := p.tiny_gen (some a) h
    rw [gen,p.inv_mul] at he
    exact he
  intro h b n
  rw [factor,map_sub,LinearMap.sub_apply,GD.Base.mul_C,map_sub,map_smul,smul_eq_mul,sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (p.tiny_gen none h b n) ?_)
  rw [norm_neg,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (p.unit a)).trans_lt (h b n)

private theorem tiny_all (s : Finset A) (x : Coeff A) :
    IsTiny ((R () p).mul (∏ a ∈ s, p.factor () a) x) ↔ IsTiny x := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,GD.Base.mul_one]
  | @insert a s ha ih => rw [prod_insert ha,← GD.Base.mul_mul,p.tiny_factor,ih]

theorem tiny_cuts (m : ℕ) (x : Coeff A) :
    IsTiny ((R () p).mul ((BaseD.cuts () p.val)^m) x) ↔ IsTiny x := by
  induction m with
  | zero => rw [pow_zero,GD.Base.mul_one]
  | succ m ih =>
    rw [pow_succ',← GD.Base.mul_mul]
    exact (p.tiny_all univ _).trans ih

omit [Fintype A] in
theorem exists_not_tiny (x : Coeff A) (hx : x ≠ 0) : ∃ z : ℂ_[2], ¬ IsTiny (z • x) := by
  have he : ∃ a n, cf a n x ≠ 0 := by
    by_contra! h
    exact hx (ext_cf fun a n => by rw [h,map_zero])
  obtain ⟨a,n,hn⟩ := he
  refine ⟨(cf a n x)⁻¹,fun h => ?_⟩
  have ht := h a n
  rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hn,norm_one] at ht
  exact lt_irrefl _ ht

private theorem clear_polar (x : Coeff A) (hx : ¬ IsTiny x) :
    ∃ P : Pol 2 Unit, ¬ IsTiny ((R () p).mul P x) ∧
      ∀ a n, ‖cf (some a) n ((R () p).mul P x)‖ < 1 := by
  obtain ⟨f,hf⟩ := approx_tiny x
  obtain ⟨m,hm⟩ := tame_family f
  let P := BaseD.cuts () p.val ^ (m+1)
  refine ⟨P,mt (p.tiny_cuts (m+1) x).mp hx,fun a n => ?_⟩
  have he := (p.tiny_cuts (m+1) _).mpr hf (some a) n
  have hc : (ppPoly () p.val).mul P f (some a) = 0 := pp_clear () p.val hm a
  change ‖cf (some a) n ((R () p).mul P (x - embed _ _ f))‖ < 1 at he
  rw [map_sub,map_sub,R,pp_mul_embed,cf_embed,hc] at he
  simpa [R] using he

private theorem last_large (x : Coeff A) (hx : ¬ IsTiny x)
    (hs : ∀ a n, ‖cf (some a) n x‖ < 1) :
    ∃ k, 1 ≤ ‖cf none k x‖ ∧ ∀ n, k < n → ‖cf none n x‖ < 1 := by
  let S := (finite_large x none).toFinset
  have hS : S.Nonempty := by
    by_contra h
    refine hx fun a n => ?_
    cases a with
    | none =>
      exact lt_of_not_ge fun he => h ⟨n,by simpa [S] using he⟩
    | some a => exact hs a n
  refine ⟨S.max' hS,by simpa [S] using S.max'_mem hS,fun n hn => ?_⟩
  exact lt_of_not_ge fun he => (not_le.mpr hn) (S.le_max' n (by simpa [S] using he))

theorem normalize (x : Coeff A) (hx : x ≠ 0) :
    ∃ (P : Pol 2 Unit) (k : ℕ) (z : ℂ_[2]) (r : Radius) (c : ℝ),
      r.r^2*c < 1 ∧ Holds r (z • (((R () p).der () ^ k) ((R () p).mul P x)) -
        embed (Option A) Unit (BaseD.embed0 A 1)) c := by
  obtain ⟨u,hu⟩ := exists_not_tiny x hx
  obtain ⟨P,hP,hs⟩ := p.clear_polar _ hu
  obtain ⟨k,hk,hg⟩ := last_large _ hP hs
  have h := p.tiny_divided _ k hk hg hs
  let z : ℂ_[2] := ((k.factorial : ℂ_[2]) * cf none k ((R () p).mul P (u • x)))⁻¹
  change IsTiny (z • (((R () p).der () ^ k) ((R () p).mul P (u • x))) - constPP A) at h
  rw [map_smul,map_smul,smul_smul] at h
  exact ⟨P,k,z*u,h.holds⟩

end ChowlaAndTwinPrimeOverFqT.Pole.Gysin.Poles
end
end
