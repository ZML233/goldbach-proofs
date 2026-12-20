import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Common

noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry
namespace Paired

/- The root-avoidance argument works on the finite grid a + p k, with a fixed
   and p an arbitrarily large prime. Within a simple residue class Newton
   iteration gives one polynomial in k modulo p^(c+1). An integer root has
   size O(p^c), so interpolation at fixed nodes makes this relation exact. -/
namespace RootAvoid
open Polynomial

private abbrev Bi := Polynomial (Polynomial ℤ)
private abbrev Fr := FractionRing (Polynomial ℤ)

private def base {R : Type} [CommRing R] (x : R) : ℤ[X] →+* R :=
  eval₂RingHom (Int.castRingHom R) x

private def val₂ {R : Type} [CommRing R] (f : Bi) (x y : R) : R :=
  f.eval₂ (base x) y

private lemma map_base {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (x : R) :
    g.comp (base x) = base (g x) := by
  apply Polynomial.ringHom_ext <;> simp [base]

private lemma map_val₂ {R S : Type} [CommRing R] [CommRing S]
    (g : R →+* S) (f : Bi) (x y : R) :
    g (val₂ f x y) = val₂ f (g x) (g y) := by
  rw [val₂, hom_eval₂, map_base, val₂]

private lemma base_int (x : ℤ) : base x = evalRingHom x := by
  apply Polynomial.ringHom_ext <;> simp [base]

private lemma eval_int (f : Bi) (x y : ℤ) :
    val₂ f x y = (f.map (evalRingHom x)).eval y := by
  rw [val₂, base_int, eval₂_eq_eval_map]

private lemma integral_root {f : Bi} (hf : f.Monic) (n : ℕ)
    (z : ℚ) (hz : (f.map (eval₂RingHom (Int.castRingHom ℚ) (n : ℚ))).eval z = 0) :
    ∃ y : ℤ, val₂ f (n : ℤ) y = 0 := by
  have hq : val₂ f (n : ℚ) z = 0 := by
    rwa [val₂, base, eval₂_eq_eval_map]
  have ha : aeval z (f.map (evalRingHom (n : ℤ))) = 0 := by
    rw [aeval_def, eval₂_map, ← base_int, map_base]
    simpa only [val₂, map_natCast] using hq
  obtain ⟨y, rfl, _⟩ := exists_integer_of_is_root_of_monic (hf.map _) ha
  refine ⟨y, ?_⟩
  apply (IsFractionRing.injective ℤ ℚ)
  rw [map_val₂, map_natCast, map_zero]
  exact hq

private def grid {R : Type} [CommRing R] (f : Bi) (a p : ℕ) (q : R[X]) : R[X] :=
  val₂ f (Polynomial.C (a : R) + Polynomial.C (p : R) * X) q

private lemma eval_grid {R : Type} [CommRing R] (f : Bi) (a p k : ℕ) (q : R[X]) :
    (grid f a p q).eval (k : R) = val₂ f ((a + p * k : ℕ) : R) (q.eval (k : R)) := by
  unfold grid
  rw [← coe_evalRingHom, map_val₂]
  simp

private lemma grid_ne {f : Bi} (hf : f.Monic) (hi : Irreducible f)
    (hd : 2 ≤ f.natDegree) (a p : ℕ) (hp : 0 < p) (q : ℚ[X]) : grid f a p q ≠ 0 := by
  let e := algebraMap ℤ[X] Fr
  let g := eval₂RingHom (algebraMap ℚ Fr) ((e X - a) / p)
  have hmap : base (e X) = e := by
    apply Polynomial.ringHom_ext
    · intro x
      simp [base]
    · simp [base]
  have ht : g (Polynomial.C (a : ℚ) + Polynomial.C (p : ℚ) * X) = e X := by
    have hn : (p : Fr) ≠ 0 := by exact_mod_cast hp.ne'
    simp [g]
    field_simp
    ring
  have hi' : Irreducible (f.map e) :=
    (hf.irreducible_iff_irreducible_map_fraction_map (K := Fr)).mp hi
  have hd' : (f.map e).natDegree ≠ 1 := by
    rw [hf.natDegree_map]
    omega
  intro h
  apply hi'.not_isRoot_of_natDegree_ne_one hd' (x := g q)
  have hg := congrArg g h
  rw [grid, map_val₂, ht, map_zero, val₂, hmap, eval₂_eq_eval_map] at hg
  exact hg

private def disc (f : Bi) : ℤ[X] := f.resultant f.derivative

private lemma disc_ne {f : Bi} (hf : f.Monic) (hi : Irreducible f) : disc f ≠ 0 := by
  let e := algebraMap ℤ[X] Fr
  have hi' : Irreducible (f.map e) :=
    (hf.irreducible_iff_irreducible_map_fraction_map (K := Fr)).mp hi
  have h := resultant_ne_zero _ _ hi'.separable
  rw [derivative_map, natDegree_map_eq_of_injective (IsFractionRing.injective ℤ[X] Fr),
    natDegree_map_eq_of_injective (IsFractionRing.injective ℤ[X] Fr), resultant_map_map] at h
  intro he
  apply h
  rw [show f.resultant f.derivative = 0 from he, map_zero]

private def cost (f : Bi) (d : ℕ) : ℕ :=
  f.support.sup fun i => (f.coeff i).natDegree + i * d

private def allowance (f : Bi) : ℕ → ℕ
  | 0 => 0
  | i + 1 => max (allowance f i) (cost f (allowance f i))

private lemma coeff_degree {R : Type} [CommRing R] [Nontrivial R]
    (h : ℤ[X]) (a p : ℕ) :
    (base (Polynomial.C (a : R) + Polynomial.C (p : R) * X) h).natDegree ≤ h.natDegree := by
  let q := Polynomial.C (a : R) + Polynomial.C (p : R) * X
  have hq : q.natDegree ≤ 1 := by
    exact (natDegree_add_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans (by simp)))
  have heq : base q h = (h.map (Int.castRingHom R)).comp q := by
    rw [comp, eval₂_map]
    change eval₂ (Int.castRingHom R[X]) q h = _
    rw [RingHom.ext_int (Int.castRingHom R[X]) (Polynomial.C.comp (Int.castRingHom R))]
  change (base q h).natDegree ≤ _
  rw [heq]
  exact natDegree_comp_le.trans ((Nat.mul_le_mul natDegree_map_le hq).trans (by simp))

private lemma grid_degree {R : Type} [CommRing R] [Nontrivial R] (f : Bi)
    (a p : ℕ) {q : R[X]} {d : ℕ} (hq : q.natDegree ≤ d) :
    (grid f a p q).natDegree ≤ cost f d := by
  rw [grid, val₂, eval₂_eq_sum, Polynomial.sum]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  refine natDegree_mul_le.trans ?_
  have hq' : (q ^ i).natDegree ≤ i * d := natDegree_pow_le.trans (Nat.mul_le_mul_left _ hq)
  exact (Nat.add_le_add (coeff_degree (R := R) (f.coeff i) a p) hq').trans
    (Finset.le_sup (f := fun j => (f.coeff j).natDegree + j * d) hi)

private lemma growth (h : ℤ[X]) (a : ℕ) (s : Finset ℕ) :
    ∃ M : ℤ, ∀ p : ℕ, 0 < p → ∀ k ∈ s,
      |h.eval ((a + p * k : ℕ) : ℤ)| ≤ M * (p : ℤ) ^ h.natDegree := by
  let b := a + s.sup id
  refine ⟨∑ i ∈ Finset.range (h.natDegree + 1), |h.coeff i| * (b : ℤ) ^ i, ?_⟩
  intro p hp k hk
  have hpk : a + p * k ≤ b * p := by
    have hk' : k ≤ s.sup id := Finset.le_sup (f := id) hk
    unfold b
    rw [add_mul, mul_comm p k]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right a hp) (Nat.mul_le_mul_right p hk')
  have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow, abs_of_nonneg (Int.natCast_nonneg _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc
    _ ≤ ((b : ℤ) * p) ^ i := by exact_mod_cast Nat.pow_le_pow_left hpk i
    _ = _ := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hp' (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (by positivity)

private lemma mod_base (h : ℤ[X]) (a p k : ℕ) :
    ((h.eval ((a + p * k : ℕ) : ℤ) : ℤ) : ZMod p) = base (a : ZMod p) h := by
  change (Int.castRingHom (ZMod p)) (evalRingHom _ h) = _
  rw [← base_int, ← RingHom.comp_apply, map_base]
  simp

private lemma mod_val₂ (f : Bi) (a p k : ℕ) (y : ℤ) :
    ((val₂ f ((a + p * k : ℕ) : ℤ) y : ℤ) : ZMod p) = val₂ f (a : ZMod p) (y : ZMod p) := by
  change (Int.castRingHom (ZMod p)) _ = _
  rw [map_val₂]
  simp

private lemma simple {f : Bi} {a p : ℕ} {r : ZMod p} (hf : 2 ≤ f.natDegree)
    (hg : base (a : ZMod p) (disc f) ≠ 0) (hr : val₂ f (a : ZMod p) r = 0) :
    val₂ f.derivative (a : ZMod p) r ≠ 0 := by
  obtain ⟨u, v, _, _, h⟩ := exists_mul_add_mul_eq_C_resultant f f.derivative
    le_rfl le_rfl (Or.inl (by omega))
  intro h'
  have h₁ := congrArg (eval₂RingHom (base (a : ZMod p)) r) h
  unfold val₂ at hr h'
  rw [map_add, map_mul, map_mul] at h₁
  simp only [coe_eval₂RingHom, hr, h', zero_mul, add_zero, eval₂_C] at h₁
  exact hg h₁.symm

private lemma improve (f : ℤ[X]) (y z u p : ℤ) (i : ℕ)
    (hy : f.eval y = 0) (hu : p ∣ 1 - u * f.derivative.eval y) (hz : p ^ (i + 1) ∣ z - y) :
    p ^ (i + 2) ∣ z - u * f.eval z - y := by
  obtain ⟨v, hv⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add y (z - y)
  rw [show y + (z - y) = z by ring, hy, add_zero] at hv
  have h₂ : p ^ (i + 2) ∣ (z - y) ^ 2 := by
    refine (pow_dvd_pow p (show i + 2 ≤ (i + 1) * 2 by omega)).trans ?_
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd hz 2
  rw [show z - u * f.eval z - y =
      (z - y) * (1 - u * f.derivative.eval y) - (u*v)*(z-y)^2 by rw [← hv]; ring]
  exact dvd_sub (by rw [pow_succ]; exact mul_dvd_mul hz hu) (dvd_mul_of_dvd_right h₂ _)

/-- A fixed inverse modulo p is enough at every step. -/
private lemma approx {f : Bi} {a p : ℕ} [Fact p.Prime] {r : ZMod p}
    {s : Finset ℕ} {y : ℕ → ℤ}
    (hu : val₂ f.derivative (a : ZMod p) r ≠ 0)
    (hc : ∀ k ∈ s, (y k : ZMod p) = r)
    (hy : ∀ k ∈ s, val₂ f ((a + p*k : ℕ) : ℤ) (y k) = 0)
    (i : ℕ) :
    ∃ P : ℤ[X], P.natDegree ≤ allowance f i ∧
      ∀ k ∈ s, (p : ℤ) ^ (i+1) ∣ P.eval (k : ℤ) - y k := by
  induction i with
  | zero =>
    refine ⟨Polynomial.C (r.val : ℤ), by rw [natDegree_C]; exact Nat.zero_le _, ?_⟩
    intro k hk
    rw [eval_C, pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [hc k hk]
  | succ i ih =>
    obtain ⟨P, hd, hP⟩ := ih
    let u : ℤ := ((val₂ f.derivative (a : ZMod p) r)⁻¹.val : ℕ)
    refine ⟨P - Polynomial.C u * grid f a p P, ?_, ?_⟩
    · rw [allowance]
      exact (natDegree_sub_le _ _).trans (max_le_max hd
        ((natDegree_C_mul_le _ _).trans (grid_degree f a p hd)))
    intro k hk
    rw [eval_sub, eval_mul, eval_C, eval_grid, eval_int]
    refine improve _ _ _ _ _ i ((eval_int f _ _).symm.trans (hy k hk)) ?_ (hP k hk)
    rw [derivative_map, ← eval_int, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_sub, Int.cast_one, Int.cast_mul, mod_val₂, hc k hk]
    simp [u, hu]

private def fit (I : Finset ℕ) (y : ℕ → ℤ) : ℚ[X] :=
  Lagrange.interpolate I (fun i => (i : ℚ)) (fun i => (y i : ℚ))

private lemma inj_nodes (I : Finset ℕ) : Set.InjOn (fun i : ℕ => (i : ℚ)) I :=
  (Nat.cast_injective (R := ℚ)).injOn

private lemma fit_eval {I : Finset ℕ} {P : ℤ[X]} (hd : P.natDegree < I.card) (k : ℕ) :
    (fit I (fun i => P.eval (i : ℤ))).eval (k : ℚ) = (P.eval (k : ℤ) : ℤ) := by
  have hdeg : (P.map (Int.castRingHom ℚ)).degree < (I.card : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast natDegree_map_le.trans_lt hd)
  have he (i : ℕ) : (P.map (Int.castRingHom ℚ)).eval (i : ℚ) = (P.eval (i : ℤ) : ℤ) := by
    rw [← eval₂_eq_eval_map]
    simp
  rw [fit, ← Lagrange.eq_interpolate_of_eval_eq _ (inj_nodes I) hdeg (fun i _ => he i), he]

private lemma clear_fit (I : Finset ℕ) (k : ℕ) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ b : ℕ → ℤ, ∀ y : ℕ → ℤ,
      (m : ℚ) * (fit I y).eval (k : ℚ) = ((∑ i ∈ I, b i * y i : ℤ) : ℚ) := by
  let g := fun i : ℕ => (Lagrange.basis I (fun j => (j : ℚ)) i).eval (k : ℚ)
  obtain ⟨⟨m, hm⟩, hg⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) I g
  have hc : ∀ i ∈ I, ∃ b : ℤ, (b : ℚ) = (m : ℚ) * g i := by
    intro i hi
    obtain ⟨b, hb⟩ := hg i hi
    exact ⟨b, by simpa [zsmul_eq_mul] using hb⟩
  choose! b hb using hc
  refine ⟨m, nonZeroDivisors.ne_zero hm, b, ?_⟩
  intro y
  rw [fit, Lagrange.interpolate_apply, eval_finsetSum, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [eval_mul, eval_C, Int.cast_mul, hb i hi]
  unfold g
  ring

private def defect (I : Finset ℕ) (k : ℕ) (m : ℤ) (b y : ℕ → ℤ) : ℤ :=
  m * y k - ∑ i ∈ I, b i * y i

private lemma defect_bound {I : Finset ℕ} {k : ℕ} {m B : ℤ} {b y : ℕ → ℤ}
    (hk : |y k| ≤ B) (hi : ∀ i ∈ I, |y i| ≤ B) :
    |defect I k m b y| ≤ (|m| + ∑ i ∈ I, |b i|) * B := by
  rw [defect, add_mul, Finset.sum_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i h => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hi i h) (abs_nonneg _)

private def near (p c : ℕ) (M : ℤ) (P : ℤ[X]) (y : ℕ → ℤ) (k : ℕ) : Prop :=
  |y k| ≤ M * (p : ℤ) ^ c ∧ (p : ℤ) ^ (c+1) ∣ P.eval (k : ℤ) - y k

private lemma at_node (I : Finset ℕ) (k c : ℕ) (M : ℤ) :
    ∀ᶠ p : ℕ in atTop, ∀ (P : ℤ[X]) (y : ℕ → ℤ), P.natDegree < I.card →
      near p c M P y k → (∀ i ∈ I, near p c M P y i) →
      (fit I y).eval (k : ℚ) = (y k : ℚ) := by
  obtain ⟨m, hm, b, hb⟩ := clear_fit I k
  let A := (|m| + ∑ i ∈ I, |b i|) * M
  filter_upwards [eventually_gt_atTop A.natAbs] with p hp
  intro P y hd hk hI
  let z : ℕ → ℤ := fun i => P.eval (i : ℤ)
  have he : defect I k m b z = 0 := by
    rw [defect, sub_eq_zero]
    apply (Int.cast_injective (α := ℚ))
    rw [Int.cast_mul, ← hb]
    exact congrArg (fun x : ℚ => (m : ℚ) * x) (fit_eval hd k).symm
  have hh : (p : ℤ) ^ (c+1) ∣ defect I k m b z - defect I k m b y := by
    rw [defect, defect, sub_sub_sub_comm, ← mul_sub, ← Finset.sum_sub_distrib]
    refine dvd_sub (dvd_mul_of_dvd_right hk.2 _) (Finset.dvd_sum fun i hi => ?_)
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (hI i hi).2 _
  rw [he, zero_sub, dvd_neg] at hh
  have h₁ : (0 : ℤ) < p := by omega
  have h₂ : A < (p : ℤ) := by omega
  have hsmall : |defect I k m b y| < (p : ℤ) ^ (c+1) := by
    refine (defect_bound hk.1 (fun i hi => (hI i hi).1)).trans_lt ?_
    rw [← mul_assoc, pow_succ']
    exact mul_lt_mul_of_pos_right h₂ (pow_pos h₁ c)
  have hzero := Int.eq_zero_of_abs_lt_dvd hh hsmall
  rw [defect, sub_eq_zero] at hzero
  apply mul_left_cancel₀ (show (m : ℚ) ≠ 0 by exact_mod_cast hm)
  rw [hb, ← hzero, Int.cast_mul]

private lemma exact_fit (s : Finset ℕ) (c D : ℕ) (M : ℤ) :
    ∀ᶠ p : ℕ in atTop, ∀ A ⊆ s, D < A.card →
      ∀ (P : ℤ[X]) (y : ℕ → ℤ), P.natDegree ≤ D → (∀ i ∈ A, near p c M P y i) →
      ∃ Q : ℚ[X], Q.natDegree ≤ D ∧ ∀ k ∈ A, Q.eval (k : ℚ) = (y k : ℚ) := by
  have all : ∀ᶠ p : ℕ in atTop, ∀ I ∈ s.powerset, ∀ k ∈ s,
      ∀ (P : ℤ[X]) (y : ℕ → ℤ), P.natDegree < I.card →
      near p c M P y k → (∀ i ∈ I, near p c M P y i) →
      (fit I y).eval (k : ℚ) = (y k : ℚ) := by
    exact (eventually_all_finset _).mpr fun I _ =>
      (eventually_all_finset _).mpr fun k _ => at_node I k c M
  filter_upwards [all] with p hp
  intro A hA hD P y hd hn
  obtain ⟨I, hI, hcard⟩ := Finset.exists_subset_card_eq (show D + 1 ≤ A.card from hD)
  refine ⟨fit I y, ?_, fun k hk =>
    hp I (Finset.mem_powerset.mpr (hI.trans hA)) k (hA hk) P y (by omega)
      (hn k hk) (fun i hi => hn i (hI hi))⟩
  by_cases h : fit I y = 0
  · simp [h]
  have hl : (fit I y).degree < (I.card : WithBot ℕ) :=
    Lagrange.degree_interpolate_lt _ (inj_nodes I)
  have := (natDegree_lt_iff_degree_lt h).mpr hl
  omega

private def cdeg (f : Bi) := (f.coeff 0).natDegree

private def cap (f : Bi) := allowance f (cdeg f + 1)

private def canFit (s : Finset ℕ) (p c D : ℕ) (M : ℤ) :=
  ∀ A ⊆ s, D < A.card →
    ∀ (P : ℤ[X]) (y : ℕ → ℤ), P.natDegree ≤ D → (∀ i ∈ A, near p c M P y i) →
    ∃ Q : ℚ[X], Q.natDegree ≤ D ∧ ∀ k ∈ A, Q.eval (k : ℚ) = (y k : ℚ)

private lemma class_size {f : Bi} (hf : f.Monic) (hi : Irreducible f)
    (hd : 2 ≤ f.natDegree) {a p : ℕ} [Fact p.Prime] {M : ℤ} {s A : Finset ℕ}
    {r : ZMod p} {y : ℕ → ℤ}
    (hu : val₂ f.derivative (a : ZMod p) r ≠ 0)
    (hc : ∀ k ∈ A, (y k : ZMod p) = r)
    (hy : ∀ k ∈ A, val₂ f ((a + p*k : ℕ) : ℤ) (y k) = 0)
    (hb : ∀ k ∈ A, |y k| ≤ M * (p : ℤ) ^ cdeg f)
    (hA : A ⊆ s) (hfit : canFit s p (cdeg f) (allowance f (cdeg f)) M) :
    A.card ≤ cap f := by
  have hp : p.Prime := Fact.out
  by_contra! h
  have hl : allowance f (cdeg f) < A.card :=
    lt_of_le_of_lt (le_max_left _ _) (by simpa only [cap, allowance] using h)
  obtain ⟨P, hP, hp₁⟩ := approx hu hc hy (cdeg f)
  obtain ⟨Q, hQ, hq₁⟩ := hfit A hA hl P y hP fun k hk => ⟨hb k hk, hp₁ k hk⟩
  have hdeg : (grid f a p Q).natDegree < A.card := by
    exact (grid_degree f a p hQ).trans_lt ((le_max_right _ _).trans_lt
      (by simpa only [cap, allowance] using h))
  have hn := grid_ne hf hi hd a p hp.pos Q
  apply hn
  refine eq_zero_of_degree_lt_of_eval_index_eq_zero A (inj_nodes A)
    ((natDegree_lt_iff_degree_lt hn).mp hdeg) fun k hk => ?_
  rw [eval_grid, hq₁ k hk]
  have h' := congrArg (Int.castRingHom ℚ) (hy k hk)
  rw [map_val₂, map_natCast, map_zero] at h'
  exact h'

private lemma y_bound {f : Bi} {a p k : ℕ} {y : ℤ}
    (h₀ : base (a : ZMod p) (f.coeff 0) ≠ 0)
    (hy : val₂ f ((a + p*k : ℕ) : ℤ) y = 0) :
    |y| ≤ |(f.coeff 0).eval ((a + p*k : ℕ) : ℤ)| := by
  have hz : (f.coeff 0).eval ((a + p*k : ℕ) : ℤ) ≠ 0 := by
    intro he
    apply h₀
    rw [← mod_base _ _ _ k, he, Int.cast_zero]
  rw [eval_int] at hy
  have hd := Polynomial.IsRoot.dvd_coeff_zero hy
  rw [coeff_map, coe_evalRingHom] at hd
  exact Int.le_abs_of_dvd hz ((abs_dvd _ _).mpr hd)

private lemma image_bound {f : Bi} (hf : f.Monic) {a p : ℕ} [Fact p.Prime]
    (A : Finset ℕ) (y : ℕ → ℤ)
    (hy : ∀ k ∈ A, val₂ f ((a + p*k : ℕ) : ℤ) (y k) = 0) :
    (A.image fun k => (y k : ZMod p)).card ≤ f.natDegree := by
  let g := f.map (base (a : ZMod p))
  have hg : g.Monic := hf.map _
  rw [← hf.natDegree_map (base (a : ZMod p))]
  apply card_le_degree_of_subset_roots
  intro r hr
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
  rw [mem_roots hg.ne_zero, IsRoot, ← eval₂_eq_eval_map]
  change val₂ f _ _ = 0
  rw [← mod_val₂ _ a p k, hy k hk, Int.cast_zero]

private def bad (f : Bi) (s : Finset ℕ) (a p : ℕ) : Finset ℕ := by
  classical
  exact s.filter fun k => ∃ y : ℤ, val₂ f ((a + p*k : ℕ) : ℤ) y = 0

private lemma good_mod {h : ℤ[X]} {a : ℕ} (hz : h.eval (a : ℤ) ≠ 0) :
    ∀ᶠ p : ℕ in atTop, base (a : ZMod p) h ≠ 0 := by
  filter_upwards [eventually_gt_atTop (h.eval (a : ℤ)).natAbs] with p hp
  intro he
  have hh := (mod_base h a p 0).trans he
  rw [mul_zero, add_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
  exact hp.not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero hh hz)

private lemma count_bad {f : Bi} {a : ℕ} (hf : f.Monic) (hi : Irreducible f)
    (hd : 2 ≤ f.natDegree) (hs : (disc f).eval (a : ℤ) ≠ 0)
    (hz : (f.coeff 0).eval (a : ℤ) ≠ 0) (s : Finset ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → (bad f s a p).card ≤ f.natDegree * cap f := by
  classical
  obtain ⟨M, hM⟩ := growth (f.coeff 0) a s
  filter_upwards [good_mod hs, good_mod hz,
    exact_fit s (cdeg f) (allowance f (cdeg f)) M] with p hdisc h₀ hfit
  intro hp
  have : Fact p.Prime := ⟨hp⟩
  let A := bad f s a p
  have hA : A ⊆ s := Finset.filter_subset _ _
  have hroots : ∀ k ∈ A, ∃ y : ℤ, val₂ f ((a + p*k : ℕ) : ℤ) y = 0 :=
    fun _ hk => (Finset.mem_filter.mp hk).2
  choose! y hy using hroots
  let col := fun k => (y k : ZMod p)
  have hclass : ∀ r ∈ A.image col, (A.filter (fun k => col k = r)).card ≤ cap f := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr
    have hroot : val₂ f (a : ZMod p) (col j) = 0 := by
      rw [show col j = (y j : ZMod p) from rfl, ← mod_val₂ _ a p j, hy j hj, Int.cast_zero]
    refine class_size (y := y) hf hi hd (simple hd hdisc hroot) ?_ ?_ ?_ ?_ hfit
    · exact fun k hk => (Finset.mem_filter.mp hk).2
    · exact fun k hk => hy k (Finset.mem_filter.mp hk).1
    · intro k hk
      have hk' := (Finset.mem_filter.mp hk).1
      exact (y_bound h₀ (hy k hk')).trans (hM p hp.pos k (hA hk'))
    · exact (Finset.filter_subset _ _).trans hA
  calc
    A.card = ∑ r ∈ A.image col, (A.filter fun k => col k = r).card :=
      Finset.card_eq_sum_card_image col A
    _ ≤ ∑ _r ∈ A.image col, cap f := Finset.sum_le_sum hclass
    _ = (A.image col).card * cap f := by simp
    _ ≤ f.natDegree * cap f := Nat.mul_le_mul_right _ (image_bound hf A y hy)

private lemma center (S : Finset Bi)
    (hS : ∀ f ∈ S, f.Monic ∧ Irreducible f ∧ 2 ≤ f.natDegree) :
    ∃ a : ℕ, ∀ f ∈ S, (disc f).eval (a : ℤ) ≠ 0 ∧ (f.coeff 0).eval (a : ℤ) ≠ 0 := by
  apply Filter.Eventually.exists (f := (cofinite : Filter ℕ))
  refine (eventually_all_finset _).mpr fun f h => ?_
  obtain ⟨hm, hi, hd⟩ := hS f h
  have h₀ : f.coeff 0 ≠ 0 := by
    simpa only [IsRoot, coeff_zero_eq_eval_zero] using
      (hi.not_isRoot_of_natDegree_ne_one (show f.natDegree ≠ 1 by omega) (x := 0))
  exact (Nat.cast_injective (R := ℤ)).tendsto_cofinite.eventually
    ((eventually_eval_ne_zero_cofinite (disc_ne hm hi)).and (eventually_eval_ne_zero_cofinite h₀))

private lemma pick (S : Finset Bi)
    (hS : ∀ f ∈ S, f.Monic ∧ Irreducible f ∧ 2 ≤ f.natDegree) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∀ f ∈ S, ∀ y : ℤ, val₂ f (n : ℤ) y ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := center S hS
  let T := ∑ f ∈ S, f.natDegree * cap f
  let s := Finset.Icc 1 (T+1)
  have hb : ∀ᶠ p : ℕ in atTop, ∀ f ∈ S,
      p.Prime → (bad f s a p).card ≤ f.natDegree * cap f := by
    refine (eventually_all_finset _).mpr fun f hf => ?_
    obtain ⟨hm, hi, hd⟩ := hS f hf
    exact count_bad hm hi hd (ha f hf).1 (ha f hf).2 s
  obtain ⟨B, hB⟩ := eventually_atTop.1 (hb.and (eventually_gt_atTop N))
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes B
  obtain ⟨hcnt, hN⟩ := hB p hp
  let U := S.biUnion (fun f => bad f s a p)
  have hcard : U.card < s.card := calc
    U.card ≤ ∑ f ∈ S, (bad f s a p).card := Finset.card_biUnion_le
    _ ≤ T := Finset.sum_le_sum fun f hf => hcnt f hf hp'
    _ < s.card := by simp [s, Nat.card_Icc]
  obtain ⟨k, hk, hkU⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hk' : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  refine ⟨a + p*k, hN.trans_le ((Nat.le_mul_of_pos_right p hk').trans
    (Nat.le_add_left _ _)), ?_⟩
  intro f hf y hy
  apply hkU
  exact Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_filter.mpr ⟨hk, y, hy⟩⟩

end RootAvoid

theorem avoid_roots (S : Finset (Polynomial (Polynomial ℤ)))
    (hS : ∀ p ∈ S, p.Monic ∧ Irreducible p ∧ 2 ≤ p.natDegree) :
    ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∀ p ∈ S, ∀ z : ℚ,
      (p.map (Polynomial.eval₂RingHom (Int.castRingHom ℚ) (n : ℚ))).eval z ≠ 0 := by
  intro N
  obtain ⟨n, hn, h⟩ := RootAvoid.pick S hS N
  refine ⟨n, hn, ?_⟩
  intro f hf z hz
  obtain ⟨y, hy⟩ := RootAvoid.integral_root (hS f hf).1 n z hz
  exact h f hf y hy

end Paired
