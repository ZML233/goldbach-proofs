import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

noncomputable section

section -- Place



namespace OAI.NumberTheory.RankCircuits

scoped instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
abbrev Cp (p : Nat.Primes) := PadicComplex p.val

variable (K : Type*) [Field K]

abbrev Arch := K →+* ℂ
abbrev FinEmb (p : Nat.Primes) := K →+* Cp p
abbrev FinPlace := Σ p, FinEmb K p

end OAI.NumberTheory.RankCircuits

end

section -- Height




namespace OAI.NumberTheory.RankCircuits

variable {K : Type*} [Field K]

inductive Place (K : Type*) [Field K]
  | arch (σ : Arch K)
  | fin (e : FinPlace K)

def Place.abs : Place K → AbsoluteValue K ℝ
  | .arch σ => (NormedField.toAbsoluteValue ℂ).comp σ.injective
  | .fin e => (NormedField.toAbsoluteValue _).comp e.2.injective

@[simp] theorem Place.arch_abs (σ : Arch K) (x : K) :
    (Place.arch σ).abs x = ‖σ x‖ := rfl
@[simp] theorem Place.fin_abs (e : FinPlace K) (x : K) :
    (Place.fin e).abs x = ‖e.2 x‖ := rfl

variable [NumberField K]

/-- Sum over places normalized by degree. -/
def psum (f : Place K → ℝ) : ℝ :=
  (∑ᶠ v, f v) / Module.finrank ℚ K

/-- Absolute logarithmic height. -/
def ht (x : K) : ℝ := psum (fun v => Real.posLog (v.abs x))

end OAI.NumberTheory.RankCircuits

end

section -- Frobenius




namespace OAI.NumberTheory.RankCircuits

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

/-- Unramified at p. -/
def Unram (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : Prop :=
  ¬ (p.val : ℤ) ∣ discr K

def IsInertia (v : FinEmb K p) (σ : Gal(K/ℚ)) : Prop :=
  ∀ x, ‖v x‖ ≤ 1 → ‖v (σ x) - v x‖ < 1

def IsFrobenius (v : FinEmb K p) (σ : Gal(K/ℚ)) : Prop :=
  ∀ x, ‖v x‖ ≤ 1 → ‖v (σ x) - v x ^ p.val‖ < 1

/-- A lift of Frobenius in the Galois case. -/
def frobeniusAt (v : FinEmb K p) : Gal(K/ℚ) :=
  Classical.epsilon (IsFrobenius v)

/-- Local contribution to log-root discriminant. -/
def diffLog (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : ℝ :=
  -Real.log ‖(discr K : Cp p)‖ / finrank ℚ K

end OAI.NumberTheory.RankCircuits

end

section -- MultiplicationBounds


/-! Multiplicative bounds obtained by comparing one factor with (1). -/


namespace OAI.OrderedMultiplication

variable {M : Type*} [MonoidWithZero M] [Preorder M] {a b : M}

theorem mul_le_one_of_nonneg_right [MulPosMono M]
    (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb₀ ha).trans hb

theorem mul_lt_one_of_left_lt [PosMulMono M]
    (ha₀ : 0 ≤ a) (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  (mul_le_of_le_one_right ha₀ hb).trans_lt ha

theorem mul_lt_one_of_right_lt [MulPosMono M]
    (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b < 1) : a * b < 1 :=
  (mul_le_of_le_one_left hb₀ ha).trans_lt hb

end OAI.OrderedMultiplication

end

section -- Basic





namespace OAI.NumberTheory.RankCircuits

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}


lemma cp_norm_rat (p : Nat.Primes) (x : ℚ) :
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by
  simpa using norm_algebraMap (Cp p) (x : Padic p.val)

lemma cp_norm_nat (p : Nat.Primes) (x : ℕ) :
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by simpa using cp_norm_rat p x

lemma cp_norm_int (p : Nat.Primes) (x : ℤ) :
    ‖(x : Cp p)‖ = ‖(x : Padic p.val)‖ := by simpa using cp_norm_rat p x

lemma cp_norm_p (p : Nat.Primes) : ‖(p.val : Cp p)‖ = (p.val : ℝ)⁻¹ :=
  (cp_norm_nat ..).trans Padic.norm_p

lemma cp_norm_nat_lt {x : ℕ} : ‖(x : Cp p)‖ < 1 ↔ p.val ∣ x := by
  rw [cp_norm_nat, lt_iff_le_and_ne]
  have h : ‖(x : Padic p.val)‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p:=p.val) x
  simp [Padic.norm_natCast_eq_one_iff, p.prop.coprime_iff_not_dvd, h]

lemma cp_norm_nat_unit {x : ℕ} : ‖(x : Cp p)‖ = 1 ↔ ¬ p.val ∣ x := by
  rw [cp_norm_nat, Padic.norm_natCast_eq_one_iff, p.prop.coprime_iff_not_dvd]

lemma cp_norm_int_unit {x : ℤ} : ‖(x : Cp p)‖ = 1 ↔ ¬ (p.val : ℤ) ∣ x := by
  rw [cp_norm_int, Padic.norm_intCast_eq_one_iff,
    isCoprime_comm, (Nat.prime_iff_prime_int.mp p.prop).coprime_iff_not_dvd]


def cpInt (p : Nat.Primes) : ValuationSubring (Cp p) :=
  { carrier := {x | ‖x‖ ≤ 1},
    zero_mem' := by simp,
    one_mem' := by simp, add_mem' := by
      intro x y hx hy
      exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy),
    mul_mem' := by
      intro x y hx hy
      have hx' : ‖x‖ ≤ 1 := hx
      have hy' : ‖y‖ ≤ 1 := hy
      show ‖x * y‖ ≤ 1
      rw [norm_mul]
      nlinarith [norm_nonneg x, norm_nonneg y],
    neg_mem' := by intro x hx; simpa using hx,
    mem_or_inv_mem' := by
      intro x
      show ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
      rw [norm_inv]
      exact (le_total ‖x‖ 1).imp_right inv_le_one_of_one_le₀ }


omit [NumberField K] in
lemma finEmb_norm_le_one (v : FinEmb K p) (x : 𝓞 K) : ‖v x‖ ≤ 1 := by

  have h : IsIntegral (cpInt p) (v x) :=
    IsIntegral.map_of_comp_eq (Int.castRingHom _) v (Subsingleton.elim ..) x.property
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [← hy]
  exact y.2

lemma rat_integer {x : ℚ} (hx : ∀ p : Nat.Primes, ‖(x : Cp p)‖ ≤ 1) :
    ∃ z : ℤ, (z : ℚ) = x := by
  suffices x.den = 1 from ⟨_, by simpa [this] using (Rat.den_mul_eq_num x).symm⟩
  by_contra ne
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd ne
  let p : Nat.Primes := ⟨q,hq⟩
  have hn : ¬ q ∣ x.num.natAbs := hq.coprime_iff_not_dvd.mp
    (x.reduced.symm.of_dvd_left hd)
  have eq := congrArg (fun z : ℚ => ‖(z : Cp p)‖) (Rat.den_mul_eq_num x)
  push_cast at eq
  have : ‖(x.num : Cp p)‖ = 1 := cp_norm_int_unit.mpr (by rw [← Int.dvd_natAbs]; exact_mod_cast hn)
  rw [norm_mul, this] at eq
  exact ne_of_lt (OAI.OrderedMultiplication.mul_lt_one_of_left_lt (norm_nonneg _) (cp_norm_nat_lt.mpr hd) (hx p)) eq

open Polynomial


lemma integral_of_fin {x : K} (hx : ∀ (p : Nat.Primes) (v : FinEmb K p), ‖v x‖ ≤ 1) :
    IsIntegral ℤ x := by
  classical
  have hm := minpoly.monic (IsIntegral.of_finite ℚ x)
  suffices minpoly ℚ x ∈ lifts (algebraMap ℤ ℚ) by
    obtain ⟨P,hP⟩ := (mem_lifts _).mp this
    refine ⟨P, monic_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ) (hP.symm ▸ hm), ?_⟩
    show aeval x P = 0
    rw [← aeval_map_algebraMap ℚ, hP, minpoly.aeval]
  rw [lifts_iff_coeff_lifts]
  intro n
  apply rat_integer
  intro p
  let R := cpInt p
  suffices h : (minpoly ℚ x).map (algebraMap ℚ (Cp p)) ∈ lifts (algebraMap R (Cp p)) by
    obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts _).mp h n
    rw [coeff_map, eq_ratCast] at hc
    rw [← hc]
    exact c.2
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (hm.map _)]
  apply Multiset.prod_induction _ _ (fun _ _ => mul_mem) (one_mem _)
  intro b hb
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hb
  have : z ∈ (minpoly ℚ x).rootSet (Cp p) := by simpa [rootSet_def] using hz
  rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly] at this
  obtain ⟨v,rfl⟩ := this
  exact ⟨X - C (⟨_,hx p v⟩ : R), by simp⟩

open Filter

def finPlaces (K : Type*) [Field K] [NumberField K] (s : Finset Nat.Primes) :
    Finset (FinPlace K) := s.sigma fun _ => Finset.univ

@[simp] lemma mem_finPlaces (s : Finset Nat.Primes) (v : FinPlace K) :
    v ∈ finPlaces K s ↔ v.1 ∈ s := by simp [finPlaces]

lemma cofinite_finPlace (P : FinPlace K → Prop) :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ p in cofinite, ∀ v, P ⟨p,v⟩ := by
  rw [eventually_cofinite, eventually_cofinite]
  constructor
  · intro h
    apply (h.image Sigma.fst).subset
    intro p hp
    obtain ⟨v,hv⟩ := not_forall.mp hp
    exact ⟨⟨p,v⟩,hv,rfl⟩
  · intro h
    apply (finPlaces K h.toFinset).finite_toSet.subset
    rintro ⟨p,v⟩ hp
    simp
    exact ⟨v,hp⟩

lemma cofinite_place (P : Place K → Prop) :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ v in cofinite, P (.fin v) := by
  constructor
  · exact fun h => Function.Injective.tendsto_cofinite (f := Place.fin)
      (fun _ _ => Place.fin.inj) |>.eventually h
  rw [eventually_cofinite, eventually_cofinite]
  intro h
  apply ((Set.finite_range Place.arch).union (h.image Place.fin)).subset
  rintro (σ|v) hv
  · exact .inl ⟨σ,rfl⟩
  · exact .inr ⟨v,hv,rfl⟩


lemma integral_multiple (x : K) :
    ∃ n : ℤ, n ≠ 0 ∧ IsIntegral ℤ ((n : K) * x) := by
  have h := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (IsIntegral.of_finite ℚ x).isAlgebraic
  simpa [zsmul_eq_mul] using h.exists_integral_multiple

lemma cofinite_nat_unit {n : ℕ} (hn : n ≠ 0) :
    ∀ᶠ p in cofinite, ‖(n : Cp p)‖ = 1 := by
  have h : ∀ᶠ p in cofinite, p ∉ n.primeFactors := by
    simp only [eventually_cofinite, not_not]; exact n.primeFactors.finite_toSet
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually h] with p hp
  exact cp_norm_nat_unit.mpr fun h => hp (Nat.mem_primeFactors.mpr ⟨p.prop,h,hn⟩)

lemma cofinite_abs_le_one (x : K) :
    ∀ᶠ v : Place K in cofinite, v.abs x ≤ 1 := by
  obtain ⟨n, hn, hi⟩ := integral_multiple x
  rw [cofinite_place, cofinite_finPlace]
  filter_upwards [cofinite_nat_unit (Int.natAbs_ne_zero.mpr hn)] with p hp v
  have hu : ‖(n : Cp p)‖ = 1 := by
    rw [cp_norm_int_unit, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    exact cp_norm_nat_unit.mp hp
  have h : ‖v (n*x)‖ ≤ 1 := finEmb_norm_le_one v ⟨_, hi⟩
  simpa [hu, norm_mul] using h

lemma cofinite_abs_eq_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abs x = 1 := by
  filter_upwards [cofinite_abs_le_one x, cofinite_abs_le_one x⁻¹] with v h hi
  exact h.antisymm (by rwa [map_inv₀, inv_le_one₀ (v.abs.pos hx)] at hi)


lemma cofinite_log (x : K) :
    ∀ᶠ v : Place K in cofinite, Real.log (v.abs x) = 0 := by
  by_cases h : x = 0
  · simp [h]
  filter_upwards [cofinite_abs_eq_one h] with v hv
  simp [hv]

variable {f g : Place K → ℝ}

lemma psum_add (hf : ∀ᶠ v in cofinite, f v = 0) (hg : ∀ᶠ v in cofinite, g v = 0) :
    psum (fun v => f v + g v) = psum f + psum g := by
  rw [psum, finsum_add_distrib hf hg, add_div]; rfl

lemma psum_nonneg (hf : ∀ v, 0 ≤ f v) : 0 ≤ psum f :=
  div_nonneg (finsum_nonneg hf) (by positivity)

lemma psum_mono (hf : ∀ᶠ v in cofinite, f v = 0) (hg : ∀ᶠ v in cofinite, g v = 0)
    (h : ∀ v, f v ≤ g v) : psum f ≤ psum g := by
  rw [psum, psum, ← sub_nonneg, ← sub_div, ← finsum_sub_distrib hg hf]
  exact psum_nonneg (f := fun v => g v - f v) fun v => sub_nonneg.mpr (h v)


lemma psum_finite_basic (s : Finset (FinPlace K))
    (hf : ∀ v, v ∉ s → f (.fin v) = 0) :
    psum f = ((∑ σ, f (.arch σ)) + ∑ v ∈ s, f (.fin v)) / finrank ℚ K := by
  let a : Arch K ↪ Place K := ⟨_, fun _ _ => Place.arch.inj⟩
  let b : FinPlace K ↪ Place K := ⟨_, fun _ _ => Place.fin.inj⟩
  have hd : Disjoint (Finset.univ.map a) (s.map b) := by
    simp [Finset.disjoint_left, a, b]
  rw [psum, finsum_eq_sum_of_support_subset f
      (s := Finset.disjUnion _ _ hd),
    Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
  · rfl
  · rintro (σ|v) h
    · simp only [Finset.mem_coe, Finset.mem_disjUnion]
      left
      exact Finset.mem_map.mpr ⟨σ, Finset.mem_univ _, rfl⟩
    · have hv : v ∈ s := by_contradiction fun h' => h (hf v h')
      simp only [Finset.mem_coe, Finset.mem_disjUnion]
      right
      exact Finset.mem_map.mpr ⟨v, by simpa using hv, rfl⟩

lemma psum_finite (s : Finset Nat.Primes)
    (hf : ∀ p, p ∉ s → ∀ v, f (.fin ⟨p,v⟩) = 0) :
    psum f = ((∑ σ, f (.arch σ)) + ∑ p ∈ s, ∑ v, f (.fin ⟨p,v⟩)) / finrank ℚ K := by
  rw [psum_finite_basic (finPlaces K s), Finset.sum_sigma']
  · rfl
  · intro v hv; exact hf _ (by simpa using hv) _

end OAI.NumberTheory.RankCircuits

end

section -- Weak




namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

omit [NumberField K] in
section

lemma cp_p_lt (p : Nat.Primes) : ‖(p.val : Cp p)‖ < 1 := cp_norm_nat_lt.mpr dvd_rfl

abbrev FinPlace.av (v : FinPlace K) : AbsoluteValue K ℝ := (Place.fin v).abs

lemma FinPlace.nontriv (v : FinPlace K) : v.av.IsNontrivial := by
  have h : v.av v.1.val < 1 := by simpa [av] using cp_p_lt v.1
  exact ⟨_, fun hz => by
    have hz' := congrArg v.2 hz
    simp [v.1.prop.ne_zero] at hz', h.ne⟩

lemma FinPlace.prime_eq {v w : FinPlace K} (h : v.av.IsEquiv w.av) : v.1 = w.1 := by
  have h : w.av v.1.val < 1 := h.lt_one_iff.mp (by simp [av, cp_p_lt])
  rw [av, Place.fin_abs, map_natCast, cp_norm_nat_lt] at h
  exact Subtype.ext (((Nat.prime_dvd_prime_iff_eq w.1.prop v.1.prop).mp h).symm)


lemma FinPlace.av_eq {v w : FinPlace K} (h : v.av.IsEquiv w.av) : v.av = w.av := by
  have h' := prime_eq h
  obtain ⟨c, _, hc⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have e := congrFun hc (v.1.val : K)
  simp only [av, Place.fin_abs, map_natCast] at e
  rw [h'] at e
  have hp : 0 < ‖(w.1.val : Cp w.1)‖ := norm_pos_iff.mpr (by exact_mod_cast w.1.prop.ne_zero)
  have : c = 1 := by
    apply mul_right_cancel₀ (Real.log_neg hp (cp_p_lt _)).ne
    rw [← Real.log_rpow hp, e, one_mul]
  subst c
  ext x; simpa using congrFun hc x

lemma weak_basic (s : Finset (FinPlace K)) (b : s → K)
    (hb : ∀ v w : s, v.val.av = w.val.av → b v = b w)
    (r : s → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ x, ∀ v, v.val.av (x - b v) < r v := by
  let f (v : s) := v.val.av
  let g := fun v => Set.rangeFactorization f v
  let S := Set.range f
  let X := (u : S) → WithAbs u.val
  let U : Set X := ⋂ v, {x | dist (x (g v)) (WithAbs.toAbs _ (b v)) < r v}
  have ho : IsOpen U := isOpen_iInter_of_finite fun _ =>
    isOpen_lt ((continuous_apply _).dist continuous_const) continuous_const
  have hg : Function.Surjective g := Set.rangeFactorization_surjective
  have hx : U.Nonempty := by
    choose j hj using hg
    refine ⟨fun u => WithAbs.toAbs _ (b (j u)), Set.mem_iInter.mpr fun v => ?_⟩
    rw [Set.mem_ofPred_eq]
    beta_reduce
    rw [hb (j (g v)) v (congrArg Subtype.val (hj (g v))), dist_self]
    exact hr _
  have hd : DenseRange (algebraMap K X) := AbsoluteValue.denseRange_algebraMap_pi
    (by rintro ⟨_,v,rfl⟩; exact FinPlace.nontriv _)
    (by rintro ⟨_,v,rfl⟩ ⟨_,w,rfl⟩ hn he; exact hn (Subtype.ext (FinPlace.av_eq he)))
  obtain ⟨x,hx⟩ := hd.exists_mem_open ho hx
  refine ⟨x, fun v => ?_⟩
  have h := Set.mem_iInter.mp hx v
  rw [Set.mem_ofPred_eq, dist_eq_norm_sub] at h
  exact h

end

lemma cp_norm_int_le_one (p : Nat.Primes) (z : ℤ) : ‖(z : Cp p)‖ ≤ 1 :=
  cp_norm_int .. ▸ Padic.norm_int_le_one _

lemma cp_norm_int_lt (p : Nat.Primes) (z : ℤ) : ‖(z : Cp p)‖ < 1 ↔ (p.val : ℤ) ∣ z := by
  rw [lt_iff_le_and_ne, eq_true (cp_norm_int_le_one _ _), true_and, ne_eq, cp_norm_int_unit, not_not]

def finRad (s : Finset Nat.Primes) : ℤ := ∏ q ∈ s, q.val

lemma finRad_ne (s : Finset Nat.Primes) : finRad s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun q _ => by exact_mod_cast q.prop.ne_zero

lemma p_dvd_rad (s : Finset Nat.Primes) : (p.val : ℤ) ∣ finRad s ↔ p ∈ s := by
  rw [finRad, (Nat.prime_iff_prime_int.mp p.prop).dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,hq,h⟩
    have : p = q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp (by exact_mod_cast h))
    rwa [this]
  · exact fun h => ⟨p,h,dvd_rfl⟩

omit [NumberField K] in
lemma FinPlace.int_le (v : FinPlace K) (z : ℤ) : v.av z ≤ 1 := by simp [av, cp_norm_int_le_one]

omit [NumberField K] in
lemma FinPlace.ultra (v : FinPlace K) (x y : K) : v.av (x + y) ≤ max (v.av x) (v.av y) := by
  simp only [av, Place.fin_abs, map_add]
  exact IsUltrametricDist.norm_add_le_max ..

open Topology

lemma exists_rad_pow (s : Finset Nat.Primes) (r : FinPlace K → ℝ) (hr : ∀ v, 0 < r v) (x : K) :
    ∃ n : ℕ, ∀ v : FinPlace K, v.1 ∈ s → v.av (↑(finRad s ^ n : ℤ) * x) < r v := by
  suffices h : ∀ᶠ n : ℕ in atTop, ∀ v ∈ finPlaces K s, v.av (↑(finRad s ^ n : ℤ) * x) < r v by
    simpa only [mem_finPlaces] using h.exists
  rw [eventually_all_finset]
  intro v hv
  have h : v.av (finRad s) < 1 := by
    rw [FinPlace.av, Place.fin_abs, map_intCast, cp_norm_int_lt, p_dvd_rad]
    exact (mem_finPlaces ..).mp hv
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (v.av.nonneg _) h).mul_const (v.av x)
  rw [zero_mul] at t
  simpa only [map_mul, Int.cast_pow, map_pow] using t.eventually_lt_const (hr v)

lemma out_finset {α : Type*} {P : α → Prop} (h : ∀ᶠ a in cofinite, P a) :
    ∃ s : Finset α, ∀ a, a ∉ s → P a := by
  rw [eventually_cofinite] at h
  exact ⟨h.toFinset, by simp⟩

lemma cofinite_av_le (x : K) : ∀ᶠ v : FinPlace K in cofinite, v.av x ≤ 1 :=
  (cofinite_place _).mp (cofinite_abs_le_one x)

/-- Clear denominators outside s with arbitrary precision on s. -/
lemma clear_outside (s : Finset Nat.Primes) (x : K) (r : FinPlace K → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ z : ℤ, (∀ p ∈ s, ‖(z : Cp p)‖ = 1) ∧
      (∀ v : FinPlace K, v.1 ∈ s → v.av (z * x - x) < r v) ∧
      (∀ v : FinPlace K, v.1 ∉ s → v.av (z * x) ≤ 1) := by
  classical
  obtain ⟨S,hS⟩ := out_finset ((cofinite_finPlace _).mp (cofinite_av_le x))
  let t := S \ s
  obtain ⟨n, hn⟩ := exists_rad_pow s r hr x
  obtain ⟨m, hm⟩ := exists_rad_pow t (fun _ => 1) (by simp) x
  have h : IsCoprime (finRad s) (finRad t) :=
    IsCoprime.prod_left fun p hp =>
      (Nat.prime_iff_prime_int.mp p.prop).coprime_iff_not_dvd.mpr (by simp [p_dvd_rad,t,hp])
  obtain ⟨a,b,e⟩ : IsCoprime (finRad s^(n+1)) (finRad t^m) := h.pow
  refine ⟨b * finRad t^m, ?_, ?_, ?_⟩
  · intro p hp
    rw [cp_norm_int_unit]
    intro hd
    apply (Nat.prime_iff_prime_int.mp p.prop).not_dvd_one
    rw [← e, pow_succ]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ((p_dvd_rad _).mpr hp) _) _) hd
  · intro v hv
    have hz : b * finRad t ^ m = 1 + (-a * finRad s) * finRad s^n := by linear_combination e
    rw [hz, Int.cast_add, Int.cast_one, add_mul, one_mul, add_sub_cancel_left,
      Int.cast_mul, mul_assoc, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (v.av.nonneg _) (v.int_le _)) (hn v hv)
  · intro v hv
    by_cases h : v.1 ∈ S
    · rw [Int.cast_mul, mul_assoc, map_mul]
      exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (v.int_le _) (v.av.nonneg _) (hm v (Finset.mem_sdiff.mpr ⟨h,hv⟩)).le
    · rw [map_mul]
      exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (v.int_le _) (v.av.nonneg _) (hS _ h _)

lemma clear_p (x : K) (hx : ∀ v : FinEmb K p, ‖v x‖ ≤ 1) :
    ∃ z : ℤ, ‖(z : Cp p)‖ = 1 ∧ IsIntegral ℤ (z * x) := by
  obtain ⟨z,hz,_,hh⟩ := clear_outside {p} x (fun _ => 1) (by simp)
  have hu := hz p (by simp)
  refine ⟨z,hu,integral_of_fin fun q w => ?_⟩
  by_cases h : q = p
  · subst q; simpa [norm_mul, hu] using hx w
  · exact hh ⟨q,w⟩ (by simpa)


lemma weak_finite (s : Finset Nat.Primes) (b : FinPlace K → K)
    (hb : ∀ v w : FinPlace K, v.1 ∈ s → w.1 ∈ s → v.av = w.av → b v = b w)
    (r : FinPlace K → ℝ) (hr : ∀ v, 0 < r v) :
    ∃ x, (∀ v : FinPlace K, v.1 ∈ s → v.av (x - b v) < r v) ∧
      ∀ v : FinPlace K, v.1 ∉ s → v.av x ≤ 1 := by
  obtain ⟨x,hx⟩ := weak_basic (finPlaces K s) (fun v => b v) (fun v w =>
    hb _ _ ((mem_finPlaces ..).mp v.prop) ((mem_finPlaces ..).mp w.prop)) (fun v => r v)
    (fun _ => hr _)
  obtain ⟨z,_,h,hh⟩ := clear_outside s x r hr
  refine ⟨z * x, fun v hv => ?_, hh⟩
  rw [← sub_add_sub_cancel (z * x) x]
  exact lt_of_le_of_lt (v.ultra ..) (max_lt (h v hv) (hx ⟨v,(mem_finPlaces ..).mpr hv⟩))

lemma weak_fin (b : FinPlace K → K)
    (hb : ∀ v w : FinPlace K, v.av = w.av → b v = b w)
    (r : FinPlace K → ℝ) (hr : ∀ v, 0 < r v)
    (hc : ∀ᶠ v in cofinite, b v = 0 ∧ r v = 1) :
    ∃ x, ∀ v, v.av (x - b v) ≤ r v := by
  obtain ⟨s,hs⟩ := out_finset ((cofinite_finPlace _).mp hc)
  obtain ⟨x,h,h'⟩ := weak_finite s b (fun v w _ _ => hb v w) r hr
  refine ⟨x, fun v => ?_⟩
  by_cases hv : v.1 ∈ s
  · exact (h v hv).le
  · have hv' : b v = 0 ∧ r v = 1 := hs _ hv _
    simpa [hv'.1,hv'.2] using h' v hv

abbrev padAV (v : FinEmb K p) : AbsoluteValue K ℝ := FinPlace.av ⟨p,v⟩

lemma weak_int (b : FinEmb K p → K) (hb : ∀ v w, padAV v = padAV w → b v = b w)
    (h : ∀ v : FinEmb K p, ‖v (b v)‖ ≤ 1) (r : FinEmb K p → ℝ) (hr : ∀ v : FinEmb K p, 0 < r v) :
    ∃ x : 𝓞 K, ∀ v : FinEmb K p, ‖v x - v (b v)‖ < r v := by
  classical
  let t (v : FinPlace K) := if hv : v.1 = p then b (hv ▸ v.2) else 0
  let s (v : FinPlace K) := if hv : v.1 = p then min (r (hv ▸ v.2)) 1 else 1
  obtain ⟨x,hx,hx'⟩ := weak_finite {p} t (by
    rintro ⟨q,v⟩ ⟨u,w⟩ hq hu he
    simp at hq hu
    subst q u
    simpa [t] using hb v w he) s (by intro v; unfold s; split <;> simp [hr])
  have hv (v : FinEmb K p) : ‖v x - v (b v)‖ < r v ∧ ‖v x - v (b v)‖ < 1 := by
    simpa [FinPlace.av,t,s] using hx ⟨p,v⟩ (by simp)
  refine ⟨⟨x,integral_of_fin fun q w => ?_⟩, fun v => (hv v).1⟩
  by_cases hq : q = p
  · subst q
    rw [← sub_add_cancel (w x) (w (b w))]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hv w).2.le (h w))
  · exact hx' ⟨_,w⟩ (by simpa)

lemma weak_single (v : FinEmb K p) (x : K) (hx : ‖v x‖ ≤ 1)
    (r : FinEmb K p → ℝ) (hr : ∀ w, 0 < r w) :
    ∃ y : 𝓞 K, (∀ w : FinEmb K p, padAV w = padAV v → ‖w y - w x‖ < r w) ∧
      ∀ w : FinEmb K p, padAV w ≠ padAV v → ‖w y‖ < r w := by
  classical
  obtain ⟨y,hy⟩ := weak_int (fun w => if padAV w = padAV v then x else 0)
    (by intros _ _ h; rw [h]) (by
      intro w; split
      · rename_i h
        change padAV w x ≤ 1; rw [h]; exact hx
      · simp) r hr
  exact ⟨y, (by intros w h; simpa [h] using hy w), by intros w h; simpa [h] using hy w⟩

end OAI.NumberTheory.RankCircuits

end

section -- Residue


/-! # Residue fields for finite embeddings -/



namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

open IsLocalRing

abbrev cpRes (p : Nat.Primes) := ResidueField (cpInt p)
abbrev cpRed (p : Nat.Primes) := residue (cpInt p)


lemma cpRed_zero (x : cpInt p) : cpRed p x = 0 ↔ ‖(x : Cp p)‖ < 1 := by
  rw [residue_eq_zero_iff, ← not_iff_not, notMem_maximalIdeal, not_lt]
  constructor
  · rintro ⟨u,rfl⟩
    let y : cpInt p := ↑(u⁻¹)
    calc
      (1:ℝ) = ‖(↑((↑u : cpInt p) * y) : Cp p)‖ := by simp [y]
      _ ≤ _ := by
        change ‖(↑(↑u : cpInt p) : Cp p) * y‖ ≤ _
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) y.prop
  · intro hx
    refine isUnit_iff_exists_inv.mpr ⟨⟨(x : Cp p)⁻¹, ?_⟩, Subtype.ext ?_⟩
    · show ‖_‖ ≤ 1; rw [norm_inv]
      exact inv_le_one_of_one_le₀ hx
    · exact mul_inv_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans_le hx))

lemma cpRed_eq (x y : cpInt p) : cpRed p x = cpRed p y ↔ ‖(x : Cp p) - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, cpRed_zero]; rfl

scoped instance cpResChar (p : Nat.Primes) : CharP (cpRes p) p.val := by
  rw [CharP.charP_iff_prime_eq_zero p.prop, ← map_natCast (cpRed p), cpRed_zero]
  simpa using cp_p_lt p


def cpIntEmb (v : FinEmb K p) : 𝓞 K →+* cpInt p :=
  (v.comp (algebraMap _ _)).codRestrict _ (finEmb_norm_le_one v)

def cpResEmb (v : FinEmb K p) : 𝓞 K →+* cpRes p := (cpRed p).comp (cpIntEmb v)

def padCenter (v : FinEmb K p) : Ideal (𝓞 K) := RingHom.ker (cpResEmb v)

omit [NumberField K] in
section
lemma mem_padCenter (v : FinEmb K p) (x : 𝓞 K) : x ∈ padCenter v ↔ ‖v x‖ < 1 :=
  cpRed_zero (cpIntEmb v x)

lemma cpResEmb_eq (v : FinEmb K p) (x y : 𝓞 K) :
    cpResEmb v x = cpResEmb v y ↔ ‖v x - v y‖ < 1 :=
  cpRed_eq _ _

end

def padBase (p : Nat.Primes) : Ideal ℤ := Ideal.span {(p.val : ℤ)}

lemma padBase_ne (p : Nat.Primes) : padBase p ≠ ⊥ := by simp [padBase, p.prop.ne_zero]


scoped instance (p : Nat.Primes) : (padBase p).IsMaximal := by
  apply Ideal.IsPrime.isMaximal _ (padBase_ne p)
  have h := Nat.prime_iff_prime_int.mp p.prop
  exact (Ideal.span_singleton_prime h.ne_zero).mpr h

omit [NumberField K] in
scoped instance (v : FinEmb K p) : (padCenter v).LiesOver (padBase p) :=
  ⟨by
    ext x
    simp [padBase, Ideal.mem_span_singleton, mem_padCenter, cp_norm_int_lt]⟩

lemma padCenter_ne (v : FinEmb K p) : padCenter v ≠ ⊥ :=
  Ideal.ne_bot_of_liesOver_of_ne_bot (padBase_ne p) _

scoped instance (v : FinEmb K p) : (padCenter v).IsMaximal :=
  Ideal.IsPrime.isMaximal (RingHom.ker_isPrime _) (padCenter_ne v)

lemma padCenter_eq {v w : FinEmb K p} : padCenter v = padCenter w ↔ padAV v = padAV w := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨y,hy,hy'⟩ := weak_single w 1 (by simp) (fun _ => 1) (by simp)
    have hm : y ∈ padCenter w := h ▸ (mem_padCenter v y).mpr (hy' v hn)
    have a : cpResEmb w y = cpResEmb w 1 := (cpResEmb_eq ..).mpr (hy w rfl)
    have b : cpResEmb w y = 0 := hm
    simp [a] at b
  · intro h; ext x; rw [mem_padCenter, mem_padCenter]
    exact iff_of_eq (congrArg (fun (u : AbsoluteValue K ℝ) => u x < 1) h)


lemma padCongr_norm {v w : FinEmb K p} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x : 𝓞 K, ‖w x - v x ^ n‖ < 1) : padAV w = padAV v := by
  rw [← padCenter_eq]; ext x
  have e : cpResEmb w x = cpResEmb v x ^ n := by
    rw [← map_pow, cpResEmb, cpResEmb, RingHom.comp_apply, RingHom.comp_apply, cpRed_eq]
    change ‖w x - v (↑(x ^ n) : K)‖ < 1
    simpa using h x
  change cpResEmb w x = 0 ↔ cpResEmb v x = 0
  simp [e,hn]

lemma padCongr_ext {v w : FinEmb K p} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x : 𝓞 K, ‖w x - v x ^ n‖ < 1)
    (x : K) (hx : ‖v x‖ ≤ 1) :
    ‖w x - v x ^ n‖ < 1 := by
  have e := padCongr_norm hn h
  obtain ⟨y,hy,_⟩ := weak_single v x hx (fun _ => 1) (by simp)
  let a : cpInt p := ⟨v x,hx⟩
  let b : cpInt p := ⟨w x, show padAV w x ≤ 1 by rw [e]; exact hx⟩
  have h₁ := (cpRed_eq (cpIntEmb v y) a).mpr (hy v rfl)
  have h₂ := (cpRed_eq (cpIntEmb w y) b).mpr (hy w e)
  apply (cpRed_eq b (a^n)).mp
  rw [map_pow, ← h₁, ← h₂, ← map_pow, cpRed_eq]
  exact h y

end OAI.NumberTheory.RankCircuits

end

section -- Inertia




namespace OAI.NumberTheory.RankCircuits

open NumberField Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

abbrev padTwist (v : FinEmb K p) (σ : Gal(K/ℚ)) : FinEmb K p := v.comp σ

abbrev padInertia (v : FinEmb K p) : Subgroup Gal(K/ℚ) :=
  Ideal.inertia _ (padCenter v)

abbrev padE (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :=
  (padBase p).ramificationIdxIn (𝓞 K)
abbrev padF (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :=
  (padBase p).inertiaDegIn (𝓞 K)

lemma padBase_card (p : Nat.Primes) : Nat.card (ℤ ⧸ padBase p) = p.val :=
  (Nat.card_congr (Int.quotientSpanNatEquivZMod p.val).toEquiv).trans (by simp [Nat.card_eq_fintype_card])


lemma padAV_smul_pow (v : FinEmb K p) (σ : Gal(K/ℚ)) (n : ℕ) (hn : n ≠ 0) :
    (∀ x : 𝓞 K, σ • x - x^n ∈ padCenter v) ↔ (∀ x, ‖v x‖ ≤ 1 → ‖v (σ x) - v x ^ n‖ < 1) := by
  simp only [mem_padCenter]
  change (∀ x : 𝓞 K, ‖v (σ x - (x:K)^n)‖ < 1) ↔ _
  simp only [map_sub, map_pow]
  constructor
  · intro h; exact padCongr_ext (w := padTwist v σ) hn h
  · intro h x; exact h x (finEmb_norm_le_one ..)

lemma mem_padInertia (v : FinEmb K p) (σ : Gal(K/ℚ)) :
    σ ∈ padInertia v ↔ IsInertia v σ := by
  change (∀ x : 𝓞 K, σ • x - x ∈ padCenter v) ↔ _
  unfold IsInertia
  simpa only [pow_one] using padAV_smul_pow v σ 1 one_ne_zero


lemma pad_isFrob (v : FinEmb K p) (σ : Gal(K/ℚ)) :
    IsFrobenius v σ ↔ IsArithFrobAt ℤ σ (padCenter v) := by
  unfold IsArithFrobAt AlgHom.IsArithFrobAt
  rw [← Ideal.over_def _ (padBase p), padBase_card]
  exact (padAV_smul_pow v σ _ p.prop.ne_zero).symm

scoped instance (v : FinEmb K p) : Finite (𝓞 K ⧸ padCenter v) :=
  Ring.HasFiniteQuotients.finiteQuotient (padCenter_ne v)

lemma IsFrobenius.av {v : FinEmb K p} {σ} (h : IsFrobenius v σ) :
    padAV (padTwist v σ) = padAV v :=
  padCongr_norm p.prop.ne_zero fun x => h _ (finEmb_norm_le_one v x)

variable [IsGalois ℚ K]

lemma card_padInertia (v : FinEmb K p) : Nat.card (padInertia v) = padE K p :=
  Ideal.card_inertia_eq_ramificationIdxIn _ _


lemma unram_iff_padE : Unram K p ↔ padE K p = 1 := by
  rw [Unram, not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.mp p.prop),
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  change (∀ P : Ideal (𝓞 K), ∀ [P.IsPrime], P.LiesOver (padBase p) → _) ↔ _
  constructor
  · intro h
    obtain ⟨v⟩ := (inferInstance : Nonempty (FinEmb K p))
    exact (Ideal.ramificationIdxIn_eq_ramificationIdx _ (padCenter v) Gal(K/ℚ)).trans
      (h _ inferInstance)
  · intro h P _ _
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (padBase p) P Gal(K/ℚ)]; exact h

lemma unram_iff_inertia (v : FinEmb K p) :
    Unram K p ↔ ∀ σ, IsInertia v σ → σ = 1 := by
  rw [unram_iff_padE, ← card_padInertia v, Subgroup.card_eq_one, Subgroup.eq_bot_iff_forall]
  simp only [mem_padInertia]

lemma pad_frob_spec (v : FinEmb K p) : IsFrobenius v (frobeniusAt v) := by
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) (padCenter v)
  exact Classical.epsilon_spec ⟨σ,(pad_isFrob ..).mpr hσ⟩


lemma pad_frob_unique (h : Unram K p) {v : FinEmb K p} {σ} (hσ : IsFrobenius v σ) :
    σ = frobeniusAt v := by
  rw [← mul_inv_eq_one]
  apply (unram_iff_inertia v).mp h
  apply (mem_padInertia ..).mp
  exact IsArithFrobAt.mul_inv_mem_inertia ((pad_isFrob ..).mp hσ)
    ((pad_isFrob ..).mp (pad_frob_spec v))



lemma pad_frob_iter (v : FinEmb K p) (n : ℕ) (x : 𝓞 K) :
    Ideal.Quotient.mk (padCenter v) (frobeniusAt v ^ n • x) =
      Ideal.Quotient.mk (padCenter v) x ^ p.val ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (frobeniusAt v), mul_smul, pow_succ, pow_mul, ← ih, ← map_pow,
      Ideal.Quotient.eq]
    exact (padAV_smul_pow _ _ _ p.prop.ne_zero).mpr (pad_frob_spec v) _



lemma padF_pos : 0 < padF K p := Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero Gal(K/ℚ))

lemma padE_pos : 0 < padE K p := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (FinEmb K p))
  rw [← card_padInertia v]
  exact Nat.card_pos

lemma padCenter_card (v : FinEmb K p) :
    Nat.card (𝓞 K ⧸ padCenter v) = p.val ^ padF K p := by
  unfold padF
  rw [Ideal.inertiaDegIn_eq_inertiaDeg _ (padCenter v) Gal(K/ℚ), ← padBase_card p]
  exact (Ideal.cardQuot_pow_inertiaDeg (padBase p) (padCenter v)).symm

open Polynomial

lemma powFixed_bound {R : Type*} [Field R] (q : ℕ) (hq : 1 < q)
    (h : ∀ x : R, x^q=x) : Finite R ∧ Nat.card R ≤ q := by
  classical
  let f : R[X] := X^q-X
  have hcover (x : R) : x ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots (X_pow_sub_X_ne_zero hq)]
    simp [IsRoot.def,h]
  let : Fintype R := ⟨_,hcover⟩
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact le_trans (Multiset.toFinset_card_le _) ((card_roots' f).trans
    (natDegree_X_pow_sub_X hq).le)


lemma Unram.orderOf_frobeniusAt (h : Unram K p) (v : FinEmb K p) :
    orderOf (frobeniusAt v) = padF K p := by
  let := Ideal.Quotient.field (padCenter v)
  apply le_antisymm
  · apply orderOf_le_of_pow_eq_one padF_pos
    apply (unram_iff_inertia v).mp h
    apply (mem_padInertia ..).mp
    intro x
    change _ ∈ padCenter v
    rw [← Ideal.Quotient.eq, pad_frob_iter, ← padCenter_card v]
    let := Fintype.ofFinite (𝓞 K ⧸ padCenter v)
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card _
  · rw [← Nat.pow_le_pow_iff_right p.prop.one_lt, ← padCenter_card v]
    refine (powFixed_bound _ (one_lt_pow₀ p.prop.one_lt (orderOf_pos _).ne') ?_).2
    intro x
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← pad_frob_iter, pow_orderOf_eq_one, one_smul]

end OAI.NumberTheory.RankCircuits

end

section -- Product




namespace OAI.NumberTheory.RankCircuits

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

open Filter Real

lemma prod_embeddings (F : Type*) [Field F] [CharZero F] [IsAlgClosed F] (x : K) :
    ∏ v : K →+* F, v x = (Algebra.norm ℚ x : F) := by
  rw [← eq_ratCast (algebraMap ℚ F), Algebra.norm_eq_prod_embeddings]
  exact (RingHom.equivRatAlgHom K F).prod_comp fun v => v x

lemma sum_log_norm_embeddings (F : Type*) [NormedField F] [CharZero F] [IsAlgClosed F] (x : K) :
    ∑ v : K →+* F, log ‖v x‖ = log ‖(Algebra.norm ℚ x : F)‖ := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← prod_embeddings, norm_prod, log_prod]
  exact fun v _ => norm_ne_zero_iff.mpr ((map_ne_zero v).mpr hx)


private def adel (x : ℚ) : ℝ := log |(x:ℝ)| + ∑ᶠ p, log ‖(x:Cp p)‖

lemma cofinite_rat_log (x : ℚ) : ∀ᶠ p in cofinite, log ‖(x : Cp p)‖ = 0 := by
  filter_upwards [(cofinite_finPlace _).mp ((cofinite_place _).mp (cofinite_log x))]
    with p hp
  simpa [Algebra.algebraMap_eq_smul_one] using hp (Rat.castHom _)

private lemma adel_mul {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    adel (x*y) = adel x + adel y := by
  have h p : log ‖((x*y:ℚ):Cp p)‖ = log ‖(x:Cp p)‖ + log ‖(y:Cp p)‖ := by
    rw [Rat.cast_mul, norm_mul, log_mul] <;> simp [hx,hy]
  simp only [adel, h, finsum_add_distrib (cofinite_rat_log x) (cofinite_rat_log y)]
  rw [Rat.cast_mul, abs_mul, log_mul] <;> try simp [hx,hy]
  ring

private lemma adel_nat (n : ℕ) : adel n = 0 := by
  induction n using Nat.recOnMul with
  | zero | one => simp [adel]
  | prime q hq =>
    simp only [adel, Rat.cast_natCast]
    rw [finsum_eq_single _ ⟨q,hq⟩]
    · rw [cp_norm_p (p:=⟨q,hq⟩)]
      simp
    · intro p hp
      rw [cp_norm_nat_unit.mpr, log_one]
      exact fun h => hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop hq).mp h))
  | mul a b ha hb =>
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;> simp_all [adel_mul]

private lemma adel_int (n : ℤ) : adel n = 0 := by
  cases n with
  | ofNat k => simpa using adel_nat k
  | negSucc k =>
    have h (x : ℚ) : adel (-x) = adel x := by simp [adel]
    change adel (↑(- (k+1 : ℕ) : ℤ)) = 0
    rw [Int.cast_neg, h, Int.cast_natCast, adel_nat]

lemma rat_product_formula (x : ℚ) : log |(x:ℝ)| + ∑ᶠ p, log ‖(x:Cp p)‖ = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := adel_mul (by exact_mod_cast x.den_ne_zero) hx (x := x.den)
  rw [x.den_mul_eq_num, adel_nat, adel_int, zero_add] at h
  exact h.symm

lemma psum_split {f : Place K → ℝ} (hf : ∀ᶠ v in cofinite, f v = 0) :
    psum f = ((∑ σ, f (.arch σ)) + ∑ᶠ p, ∑ v, f (.fin ⟨p,v⟩)) / finrank ℚ K := by
  rw [cofinite_place, cofinite_finPlace, eventually_cofinite] at hf
  have h p (hp : p ∉ hf.toFinset) : ∀ v, f (.fin ⟨p,v⟩) = 0 := by simpa using hp
  rw [psum_finite hf.toFinset h, finsum_eq_sum_of_support_subset _ (s := hf.toFinset)]
  intro p hp
  exact by_contradiction fun hn => hp (Finset.sum_eq_zero fun v _ => h p hn v)

lemma psum_log (x : K) : psum (fun v => log (v.abs x)) = 0 := by
  rw [psum_split (cofinite_log x)]
  -- Retain the two absolute-value rewrites so the kernel need not reduce p-adic norms.
  simp -implicitDefEqProofs only [Place.arch_abs, Place.fin_abs, sum_log_norm_embeddings]
  rw [Complex.norm_ratCast, rat_product_formula, zero_div]

lemma finsum_log (x : K) : ∑ᶠ v : Place K, log (v.abs x) = 0 := by
  simpa [psum, Module.finrank_pos.ne'] using psum_log x

end OAI.NumberTheory.RankCircuits

end

section -- Split


/-! # Arbitrarily large completely split primes by the product formula -/



namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

open Real Topology IntermediateField

lemma exists_integral_primitive (K : Type*) [Field K] [NumberField K] :
    ∃ t : 𝓞 K, (t : K) ≠ 0 ∧ ℚ⟮(t : K)⟯ = ⊤ := by
  obtain ⟨a,ha⟩ := Field.exists_primitive_element ℚ K
  by_cases h : a = 0
  · exact ⟨1, by simp, top_unique (ha ▸ adjoin_simple_le_iff.mpr (h ▸ zero_mem _))⟩
  obtain ⟨n,hn,hi⟩ := integral_multiple a
  have hn' : (n : K) ≠ 0 := by exact_mod_cast hn
  refine ⟨⟨_,hi⟩, mul_ne_zero hn' h, ?_⟩
  change ℚ⟮(n : K) * a⟯ = ⊤
  apply top_unique
  rw [← ha, adjoin_simple_le_iff]
  simpa only [mul_div_cancel_left₀ a hn'] using div_mem (mem_adjoin_simple_self ℚ ((n:K)*a)) (intCast_mem _ n)

lemma center_of_large (x : 𝓞 K) (h : ∀ σ : Arch K, 1 < ‖σ x‖) :
    ∃ (p : Nat.Primes) (v : FinEmb K p), ‖v x‖ < 1 := by
  by_contra! hn
  have hz := psum_log (x : K)
  rw [psum_finite ∅] at hz
  · rw [Finset.sum_empty, add_zero] at hz
    exact (div_pos (Finset.sum_pos (fun σ _ => log_pos (h σ)) Finset.univ_nonempty) (Nat.cast_pos.mpr (finrank_pos (R := ℚ) (M := K)))).ne' hz
  · intro p _ v
    simp only [Place.fin_abs, (finEmb_norm_le_one v x).antisymm (hn p v), log_one]

lemma center_outside (t : 𝓞 K) (ht : (t : K) ≠ 0) (s : Finset Nat.Primes) :
    ∃ (p : Nat.Primes), p ∉ s ∧ ∃ (v : FinEmb K p) (m : ℤ), cpResEmb v ((m:𝓞 K) * t) = 1 := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ σ : Arch K, 2 < n * ‖σ (finRad s * t)‖ := by
    rw [eventually_all]
    intro σ
    have hp : 0 < ‖σ (finRad s * t)‖ :=
      norm_pos_iff.mpr ((map_ne_zero σ).mpr (mul_ne_zero (by exact_mod_cast finRad_ne s) ht))
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const hp).eventually (eventually_gt_atTop _)
  obtain ⟨n,hn⟩ := h.exists
  let m := (n : ℤ) * finRad s
  obtain ⟨p,v,hv⟩ := center_of_large ((m:𝓞 K) * t - 1) (by
    intro σ
    change 1 < ‖σ ((m : K) * t - 1)‖
    rw [map_sub, map_one]
    apply lt_of_lt_of_le _ (norm_sub_norm_le ..)
    simp only [m, Int.cast_mul, Int.cast_natCast, mul_assoc, norm_one]
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    linarith [hn σ])
  have hz : cpResEmb v ((m:𝓞 K) * t - 1) = 0 := (mem_padCenter ..).mpr hv
  rw [map_sub, map_one, sub_eq_zero] at hz
  refine ⟨p, fun hp => ?_, v,m,hz⟩
  have h : (p.val : ℤ) ∣ m := dvd_mul_of_dvd_right ((p_dvd_rad _).mpr hp) _
  have : (m : cpRes p) = 0 := CharP.intCast_eq_zero_iff _ p.val m |>.mpr h
  simp [this] at hz

lemma cofinite_prime_gt (n : ℕ) : ∀ᶠ p : Nat.Primes in cofinite, n < p.val := by
  have h : ∀ᶠ m in cofinite, n < m := by simp [eventually_cofinite]; exact Set.finite_Iic _
  exact Subtype.val_injective.tendsto_cofinite.eventually h

lemma exists_frob_trivial (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] (n : ℕ) :
    ∃ p : Nat.Primes, n < p.val ∧ ∃ v : FinEmb K p, frobeniusAt v = 1 := by
  obtain ⟨t,hne,ht⟩ := exists_integral_primitive K
  have h : ∀ᶠ p in cofinite, ∀ (σ : Gal(K/ℚ)) (v : FinEmb K p),
      cpResEmb v (σ • t) = cpResEmb v t → σ = 1 := by
    rw [eventually_all]
    intro σ
    by_cases e : σ t = t
    · have h := (Field.primitive_element_iff_algHom_eq_of_eval ℚ K (Normal.splits inferInstance)
          (t : K) σ.toAlgHom).mp ht (1 : K →ₐ[ℚ] K) e
      have : σ = 1 := by ext x; exact DFunLike.congr_fun h x
      simp [this]
    · have h := cofinite_abs_eq_one (sub_ne_zero.mpr e)
      rw [cofinite_place, cofinite_finPlace] at h
      filter_upwards [h] with p hp v he
      exfalso; apply (cpResEmb_eq _ _ _ |>.mp he).ne
      exact (map_sub v _ _) ▸ hp v
  obtain ⟨s,hs⟩ := out_finset ((cofinite_prime_gt n).and h)
  obtain ⟨p,hp,v,m,hm⟩ := center_outside t hne s
  refine ⟨p,(hs p hp).1,v,(hs p hp).2 _ v ?_⟩
  let x := (m : 𝓞 K) * t
  have he : cpResEmb v (frobeniusAt v • x - x ^ p.val) = 0 :=
    (padAV_smul_pow _ _ _ p.prop.ne_zero).mpr (pad_frob_spec v) x
  rw [map_sub, sub_eq_zero, map_pow, hm, one_pow] at he
  have em : frobeniusAt v • (m : 𝓞 K) = (m : 𝓞 K) := map_intCast (MulSemiringAction.toAlgHom ℤ _ (frobeniusAt v)) m
  simp only [x, smul_mul', em, map_mul, map_intCast] at he hm
  exact mul_left_cancel₀ (left_ne_zero_of_mul (hm ▸ one_ne_zero)) (he.trans hm.symm)


lemma exists_split_galois (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] (n : ℕ) :
    ∃ p : Nat.Primes, n < p.val ∧ ∃ (v : FinEmb K p) (ρ : 𝓞 K →+* ZMod p.val),
      ∀ x : 𝓞 K, ‖v x - (ρ x).val‖ < 1 := by
  obtain ⟨p,hp,v,hv⟩ := exists_frob_trivial K n
  let k := 𝓞 K ⧸ padCenter v
  let : Field k := Ideal.Quotient.field _
  let : Fintype k := Fintype.ofFinite _
  let q : 𝓞 K →+* k := Ideal.Quotient.mk _
  have : CharP k p.val := by
    rw [CharP.charP_iff_prime_eq_zero p.prop, ← map_natCast q]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    simpa [mem_padCenter] using cp_p_lt p
  have hcard : Nat.card k = p.val := by
    apply le_antisymm
    · refine (powFixed_bound _ p.prop.one_lt ?_).2
      intro y
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
      simpa [hv] using (pad_frob_iter v 1 x).symm
    · rw [padCenter_card v]
      exact Nat.le_self_pow padF_pos.ne' _
  let e := ZMod.ringEquiv k (n := p.val) (by simpa [Nat.card_eq_fintype_card] using hcard)

  let ρ := e.symm.toRingHom.comp q
  refine ⟨p,hp,v,ρ,fun x => ?_⟩
  have he : q x = q (ρ x).val := by
    apply e.symm.injective
    rw [map_natCast, map_natCast, ZMod.natCast_zmod_val]
    rfl
  generalize (ρ x).val = r at he ⊢
  have hr : ((r : 𝓞 K) : K) = r := map_natCast (algebraMap _ _) _
  have h := (mem_padCenter ..).mp (Ideal.Quotient.eq.mp he)
  change ‖v (↑x - ((r : 𝓞 K) : K))‖ < 1 at h
  rwa [hr,map_sub,map_natCast] at h

lemma pad_exists_split (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    ∃ p : Nat.Primes, n < p.val ∧ ∃ (v : FinEmb K p) (ρ : 𝓞 K →+* ZMod p.val),
      ∀ x : 𝓞 K, ‖v x - (ρ x).val‖ < 1 := by
  let L := ↥(normalClosure ℚ K ℂ)
  let a : K →ₐ[ℚ] L := (normalClosure.algHomEquiv ..).symm (IsAlgClosed.lift ..)
  let b : 𝓞 K →+* 𝓞 L := (a.toRingHom.comp (algebraMap _ _)).codRestrict _ (fun x =>
    x.prop.map (a.restrictScalars ℤ))
  have : NumberField L := { }
  have h : IsNormalClosure ℚ K L :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  have : Normal ℚ L := h.normal
  have : IsGalois ℚ L := by constructor
  obtain ⟨p,hp,v,ρ,h⟩ := exists_split_galois L n
  exact ⟨p,hp,v.comp a.toRingHom,ρ.comp b,fun x => h (b x)⟩

end OAI.NumberTheory.RankCircuits

end

namespace Conjectures.Goldbach

theorem BsdClosurePlacePadExistsSplit : (by classical exact ∀ (K : Type*) [Field K] [NumberField K] (n : ℕ), ∃ p : Nat.Primes, n < p.val ∧ ∃ (v : Conjectures.Bsd.SeedPlace.FinEmb K p) (ρ : NumberField.RingOfIntegers K →+* ZMod p.val), ∀ x : NumberField.RingOfIntegers K, ‖v x - (ρ x).val‖ < 1) := by
  classical
  intro K _ _ n
  obtain ⟨p, hp, v, ρ, h⟩ := OAI.NumberTheory.RankCircuits.pad_exists_split K n
  exact ⟨p, hp, v, ρ, h⟩

end Conjectures.Goldbach

end

