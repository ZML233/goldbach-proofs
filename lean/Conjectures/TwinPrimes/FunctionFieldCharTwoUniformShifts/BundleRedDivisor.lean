import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRedBasic

/- RedDivisor -/
section
/-! A uniform divisor estimate in a fixed finite field. -/

namespace ChowlaAndTwinPrimeOverFqT

open Filter UniqueFactorizationMonoid
open scoped Classical Polynomial

variable {F : Type} [Field F]

private lemma degree_sum_factors {h : F[X]} (hh : h ≠ 0) :
    ((normalizedFactors h).map Polynomial.natDegree).sum = h.natDegree := by
  rw [← Polynomial.natDegree_multiset_prod_of_monic _ (fun _ hmem =>
    monic_of_mem_normalizedFactors hmem), prod_normalizedFactors_eq hh,
    Polynomial.natDegree_normalize]

private lemma large_count (s : Multiset F[X]) (P : F[X] → Prop) [DecidablePred P]
    (k : ℕ) (hk : ∀ p ∈ s, P p → k ≤ p.natDegree) :
    (s.filter P).card * k ≤ (s.map Polynomial.natDegree).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons p s ih =>
    have hp := hk p (Multiset.mem_cons_self ..)
    have ih' := ih (fun q hq => hk q (Multiset.mem_cons_of_mem hq))
    rw [Multiset.map_cons, Multiset.sum_cons]
    by_cases ht : P p
    · rw [Multiset.filter_cons_of_pos _ ht, Multiset.card_cons, Nat.succ_mul]
      exact (add_le_add ih' (hp ht)).trans_eq (Nat.add_comm ..)
    · rw [Multiset.filter_cons_of_neg _ ht]
      exact ih'.trans (Nat.le_add_left _ _)

lemma normalizedFactors_card_le {h : F[X]} (hh : h ≠ 0) :
    (normalizedFactors h).card ≤ h.natDegree := by
  have ht := large_count (normalizedFactors h) (fun _ => True) 1 (by
    intro p hp _
    exact primes_natDegree_pos ⟨p, mem_primes_of_mem_normalizedFactors hp⟩)
  simpa [degree_sum_factors hh] using ht

variable [Finite F]

private noncomputable def smallMonic (F : Type) [Field F] [Finite F] (k : ℕ) :=
  (Finset.range k).biUnion fun i => (monicOfDegree_finite (F := F) i).toFinset

private lemma count_by_parts (n k : ℕ) {h : F[X]} (hh : h ≠ 0) (hn : h.natDegree ≤ n) :
    ∃ m : ℕ, m*k ≤ n ∧
      (monicDivisors h).card ≤ (n+1)^(smallMonic F k).card * 2^m := by
  let S := smallMonic F k
  let big := fun p : F[X] => p ∉ S
  let B := (normalizedFactors h).filter big
  have hB : B.card * k ≤ n := by
    refine (large_count _ big k ?_).trans ((degree_sum_factors hh).le.trans hn)
    intro p hp hs
    by_contra! he
    apply hs
    exact Finset.mem_biUnion.mpr ⟨p.natDegree, Finset.mem_range.mpr he,
      by rw [Set.Finite.mem_toFinset]; exact ⟨monic_of_mem_normalizedFactors hp,rfl⟩⟩
  refine ⟨B.card, hB, ?_⟩
  have hsub (d : ↥(monicDivisors h)) : normalizedFactors d.val ≤ normalizedFactors h :=
    let hd := (mem_monicDivisors hh).mp d.property
    (dvd_iff_normalizedFactors_le_normalizedFactors hd.1.ne_zero hh).mp hd.2
  let code : ↥(monicDivisors h) → (↥S → Fin (n+1)) × ↥(B.powerset.toFinset) := fun d =>
    ⟨fun p => ⟨(normalizedFactors d.val).count p.val, Nat.lt_succ_of_le <|
      (Multiset.count_le_card _ _).trans ((Multiset.card_le_card (hsub d)).trans
        ((normalizedFactors_card_le hh).trans hn))⟩,
     ⟨(normalizedFactors d.val).filter big, Multiset.mem_toFinset.mpr
       (Multiset.mem_powerset.mpr (Multiset.filter_le_filter big (hsub d)))⟩⟩
  have hi : Function.Injective code := by
    intro d e hde
    have eq : normalizedFactors d.val = normalizedFactors e.val := by
      apply Multiset.ext.mpr
      intro p
      by_cases hp : p ∈ S
      · exact congrArg Fin.val (congrFun (congrArg Prod.fst hde) ⟨p,hp⟩)
      · have ht : (normalizedFactors d.val).filter big = (normalizedFactors e.val).filter big :=
          congrArg Subtype.val (congrArg Prod.snd hde)
        simpa [Multiset.count_filter,big,hp] using congrArg (Multiset.count p) ht
    have hd := ((mem_monicDivisors hh).mp d.property).1
    have he := ((mem_monicDivisors hh).mp e.property).1
    have hprod := congrArg Multiset.prod eq
    rw [prod_normalizedFactors_eq hd.ne_zero, hd.normalize_eq_self,
      prod_normalizedFactors_eq he.ne_zero, he.normalize_eq_self] at hprod
    exact Subtype.ext hprod
  have ht := Fintype.card_le_of_injective code hi
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, Fintype.card_coe] at ht
  exact ht.trans (Nat.mul_le_mul_left _ ((Multiset.toFinset_card_le _).trans_eq
    (Multiset.card_powerset B)))

private lemma poly_growth (m : ℕ) {b : ℝ} (hb : 1 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ((n+1:ℕ):ℝ)^m ≤ C*b^n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) m hb).bound zero_lt_one)
  have hb0 := zero_lt_one.trans hb
  refine ⟨b + (N:ℝ)^m, by positivity, fun n => ?_⟩
  by_cases hn : N ≤ n+1
  · have h := hN (n+1) hn
    rw [Real.norm_of_nonneg (by positivity), one_mul,
        Real.norm_of_nonneg (by positivity), pow_succ, mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
  · refine (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (le_of_not_ge hn)) m).trans ?_
    exact (le_add_of_nonneg_left hb0.le).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb.le))

/-- A large-degree factor can occur only a bounded number of times.
The finitely many small-degree factors cost a fixed power of the degree. -/
theorem monicDivisors_bound (F : Type) [Field F] [Finite F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (h : F[X]), h ≠ 0 → h.natDegree ≤ n →
      ((monicDivisors h).card : ℝ) ≤ C * (Nat.card F : ℝ) ^ (ε * (n : ℝ)) := by
  let q : ℝ := Nat.card F
  have hq : 1 < q := by dsimp [q]; exact_mod_cast (Finite.one_lt_card : 1 < Nat.card F)
  let b := q^(ε/2)
  have hb : 1 < b := Real.one_lt_rpow hq (by positivity)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2:ℝ) hb
  obtain ⟨C,hC,hpoly⟩ := poly_growth (smallMonic F k).card hb
  refine ⟨C,hC, fun n h hh hn => ?_⟩
  obtain ⟨m,hm,hd⟩ := count_by_parts n k hh hn
  have hpow : (2:ℝ)^m ≤ b^n := by
    refine (pow_le_pow_left₀ (by norm_num) hk.le m).trans ?_
    rw [← pow_mul, mul_comm k]
    exact pow_le_pow_right₀ hb.le hm
  have hcast := Nat.cast_le (α := ℝ) |>.mpr hd
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hcast
  refine hcast.trans ((mul_le_mul (hpoly n) hpow (by positivity) (by positivity)).trans_eq ?_)
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [mul_assoc, ← mul_pow]
  change C * (q^(ε/2) * q^(ε/2)) ^ n = C * q^(ε * n)
  rw [← Real.rpow_add hq0, add_halves, Real.rpow_mul_natCast hq0.le]

end ChowlaAndTwinPrimeOverFqT
end

/- RedEuler -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/SymmetricVaughan.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Reorganized for the pinned compiler and library, with bounds uniform in the shift.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Filter Submonoid UniqueFactorizationMonoid
open scoped Classical Polynomial



/-! ## §4. Monic factorization equivalence and general Euler-product theorem -/

section EulerProduct

section MonicFactorization

variable {F : Type*} [Field F]

/-- Monic polynomials in `F[X]` correspond bijectively to finitely supported exponent vectors
`primes F →₀ ℕ`. -/
noncomputable def monicEquivFinsupp : {m : F[X] // m.Monic} ≃ (primes F →₀ ℕ) where
  toFun m :=
    Finsupp.onFinset ((normalizedFactors m.1).toFinset.subtype (· ∈ primes F))
      (fun P ↦ (normalizedFactors m.1).count (P : F[X]))
      (fun P hP ↦ by
        rw [Finset.mem_subtype, Multiset.mem_toFinset]
        exact Multiset.count_ne_zero.mp hP)
  invFun e :=
    ⟨e.prod fun P k ↦ (P : F[X]) ^ k,
      Polynomial.monic_prod_of_monic _ _ fun P _ ↦ P.2.1.pow (e P)⟩
  left_inv m := by
    apply Subtype.ext
    dsimp only
    set s : Finset (primes F) := (normalizedFactors m.1).toFinset.subtype (· ∈ primes F)
    have hsub : (Finsupp.onFinset s (fun P ↦ (normalizedFactors m.1).count (P : F[X]))
        (fun P hP ↦ by
          rw [Finset.mem_subtype, Multiset.mem_toFinset]
          exact Multiset.count_ne_zero.mp hP)).support ⊆ s :=
      Finsupp.support_onFinset_subset
    rw [Finsupp.prod_of_support_subset _ hsub _ (fun P _ ↦ pow_zero _)]
    simp only [Finsupp.onFinset_apply]
    have hmem : ∀ p ∈ (normalizedFactors m.1).toFinset, p ∈ primes F := fun p hp ↦
      mem_primes_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hp)
    rw [Finset.prod_subtype_eq_prod_filter (fun p ↦ p ^ (normalizedFactors m.1).count p),
      Finset.filter_true_of_mem hmem, ← Finset.prod_multiset_count,
      prod_normalizedFactors_eq m.2.ne_zero, m.2.normalize_eq_self]
  right_inv e := by
    ext Q
    dsimp only
    simp only [Finsupp.onFinset_apply]
    have hnf : ∀ s : Finset (primes F),
        normalizedFactors (∏ P ∈ s, (P : F[X]) ^ e P) =
          ∑ P ∈ s, Multiset.replicate (e P) (P : F[X]) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert P s hP ih =>
        have hPne : (P : F[X]) ^ e P ≠ 0 := (P.2.1.pow (e P)).ne_zero
        have hsne : (∏ Q ∈ s, (Q : F[X]) ^ e Q) ≠ 0 :=
          (Polynomial.monic_prod_of_monic _ _ fun Q _ ↦ Q.2.1.pow (e Q)).ne_zero
        rw [Finset.prod_insert hP, Finset.sum_insert hP,
          normalizedFactors_mul hPne hsne, ih, normalizedFactors_pow,
          normalizedFactors_irreducible P.2.2, P.2.1.normalize_eq_self]
        simp [Multiset.nsmul_singleton]
    rw [Finsupp.prod, hnf e.support, Multiset.count_sum']
    have hterm : ∀ P ∈ e.support,
        Multiset.count (Q : F[X]) (Multiset.replicate (e P) (P : F[X])) =
          if P = Q then e P else 0 := by
      intro P _
      rw [Multiset.count_replicate]
      by_cases hPQ : P = Q
      · subst hPQ; simp
      · have hval : (P : F[X]) ≠ (Q : F[X]) := fun h ↦ hPQ (Subtype.ext h)
        simp [hPQ, hval]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hQ : Q ∈ e.support
    · simp [hQ]
    · simp [hQ, Finsupp.notMem_support_iff.mp hQ]

/-- Pairs of finitely supported functions `ι →₀ ℕ` correspond bijectively to `ι →₀ (ℕ × ℕ)`. -/
noncomputable def finsuppProdEquiv (ι : Type*) :
    ((ι →₀ ℕ) × (ι →₀ ℕ)) ≃ (ι →₀ (ℕ × ℕ)) where
  toFun p :=
    Finsupp.onFinset (p.1.support ∪ p.2.support) (fun i ↦ (p.1 i, p.2 i)) fun i hi ↦ by
      rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
      by_contra h
      push Not at h
      exact hi (Prod.ext h.1 h.2)
  invFun e := (e.mapRange Prod.fst rfl, e.mapRange Prod.snd rfl)
  left_inv := fun ⟨e₁, e₂⟩ ↦ by
    apply Prod.ext <;> (ext i; simp)
  right_inv e := by
    ext i <;> simp

/-- Pairs of monic polynomials correspond bijectively to `primes F →₀ (ℕ × ℕ)`. -/
noncomputable def monicProdEquivFinsupp :
    ({m : F[X] // m.Monic} × {m : F[X] // m.Monic}) ≃ (primes F →₀ (ℕ × ℕ)) :=
  (monicEquivFinsupp.prodCongr monicEquivFinsupp).trans (finsuppProdEquiv (primes F))

lemma monicEquivFinsupp_symm_apply (e : primes F →₀ ℕ) :
    (monicEquivFinsupp.symm e).1 = e.prod fun P k ↦ (P : F[X]) ^ k := rfl

lemma monicEquivFinsupp_symm_natDegree (e : primes F →₀ ℕ) :
    (monicEquivFinsupp.symm e).1.natDegree = e.sum fun P k ↦ k * (P : F[X]).natDegree := by
  rw [monicEquivFinsupp_symm_apply, Finsupp.prod, Finsupp.sum,
    Polynomial.natDegree_prod_of_monic _ _ (fun P _ ↦ P.2.1.pow (e P))]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Polynomial.natDegree_pow]

end MonicFactorization

section GeneralEulerProduct

variable {ι α : Type*} [Zero α]

/-- Product of local factors `φ i (e i)` over `i ∈ e.support`. -/
noncomputable def finsuppProd (φ : ι → α → ℝ) (e : ι →₀ α) : ℝ :=
  e.prod fun i a ↦ φ i a

lemma finsuppProd_zero (φ : ι → α → ℝ) : finsuppProd φ (0 : ι →₀ α) = 1 := by
  simp [finsuppProd]

lemma finsuppProd_eq_prod_of_support_subset {φ : ι → α → ℝ} (h0 : ∀ i, φ i 0 = 1)
    {e : ι →₀ α} {S : Finset ι} (hS : e.support ⊆ S) :
    finsuppProd φ e = ∏ i ∈ S, φ i (e i) :=
  Finsupp.prod_of_support_subset e hS (fun i a ↦ φ i a) (fun i _ ↦ h0 i)

lemma abs_finsuppProd_eq_prod_of_support_subset {φ : ι → α → ℝ} (h0 : ∀ i, φ i 0 = 1)
    {e : ι →₀ α} {S : Finset ι} (hS : e.support ⊆ S) :
    |finsuppProd φ e| = ∏ i ∈ S, |φ i (e i)| := by
  rw [finsuppProd_eq_prod_of_support_subset h0 hS, Finset.abs_prod]

/-- **General absolute summability for Euler products** on `ι →₀ α`:
if `φ i 0 = 1`, each local series `∑' a, |φ i a|` converges, and `∑' i, ((∑' a, |φ i a|) - 1)`
converges, then `∑' e : ι →₀ α, |∏_i φ i (e i)|` converges and is bounded by
`exp (∑' i, ((∑' a, |φ i a|) - 1))`. -/
lemma summable_abs_finsuppProd {φ : ι → α → ℝ}
    (h0 : ∀ i, φ i 0 = 1)
    (habs : ∀ i, Summable fun a : α ↦ |φ i a|)
    (htail : Summable fun i : ι ↦ (∑' a : α, |φ i a|) - 1) :
    Summable (fun e : ι →₀ α ↦ |finsuppProd φ e|) := by
  have hge1 : ∀ i : ι, 1 ≤ ∑' a : α, |φ i a| := fun i ↦ by
    have h1 : |φ i 0| ≤ ∑' a : α, |φ i a| :=
      (habs i).le_tsum 0 (fun _ _ ↦ abs_nonneg _)
    simpa [h0 i] using h1
  refine summable_of_sum_le
    (c := Real.exp (∑' i : ι, ((∑' a : α, |φ i a|) - 1)))
    (fun _ ↦ abs_nonneg _) fun T ↦ ?_
  set S : Finset ι := T.biUnion Finsupp.support
  set B : S → Finset α := fun i ↦ T.image fun e ↦ e i.1
  let PType := ∀ i : S, {a : α // a ∈ B i}
  let f : {e // e ∈ T} → PType := fun e i ↦
    ⟨e.1 i.1, Finset.mem_image_of_mem (fun e' : ι →₀ α ↦ e' i.1) e.2⟩
  have hf_inj : Function.Injective f := by
    intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
    apply Subtype.ext
    ext j
    by_cases hj : j ∈ S
    · have := congrArg (fun g : PType ↦ (g ⟨j, hj⟩).1) hEq
      exact this
    · have hj1 : j ∉ e₁.support := fun h ↦ hj (Finset.mem_biUnion.mpr ⟨e₁, he₁, h⟩)
      have hj2 : j ∉ e₂.support := fun h ↦ hj (Finset.mem_biUnion.mpr ⟨e₂, he₂, h⟩)
      rw [Finsupp.notMem_support_iff.mp hj1, Finsupp.notMem_support_iff.mp hj2]
  have hsum_eq : ∑ e ∈ T, |finsuppProd φ e| =
      ∑ e ∈ T.attach, ∏ i : S, |φ i.1 (f e i).1| := by
    rw [← Finset.sum_attach T (fun e ↦ |finsuppProd φ e|)]
    refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
    have hsub : e.support ⊆ S := Finset.subset_biUnion_of_mem Finsupp.support he
    rw [abs_finsuppProd_eq_prod_of_support_subset h0 hsub, ← Finset.prod_coe_sort S]
  rw [hsum_eq]
  have hle_univ : ∑ e ∈ T.attach, ∏ i : S, |φ i.1 (f e i).1| ≤
      ∑ g : PType, ∏ i : S, |φ i.1 (g i).1| := by
    rw [← Finset.sum_image (f := fun g : PType ↦ ∏ i : S, |φ i.1 (g i).1|) (g := f)
      (fun _ _ _ _ h ↦ hf_inj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
  have hprod_sum : ∑ g : PType, ∏ i : S, |φ i.1 (g i).1| =
      ∏ i : S, ∑ a ∈ B i, |φ i.1 a| := by
    rw [← Fintype.prod_sum (fun (i : S) (a : {a : α // a ∈ B i}) ↦ |φ i.1 a.1|)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact Finset.sum_coe_sort (B i) (fun a ↦ |φ i.1 a|)
  have hle_A : ∏ i : S, ∑ a ∈ B i, |φ i.1 a| ≤ ∏ i ∈ S, ∑' a : α, |φ i a| := by
    rw [← Finset.prod_coe_sort S (fun i ↦ ∑' a : α, |φ i a|)]
    exact Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (fun i _ ↦ (habs i.1).sum_le_tsum (B i) (fun _ _ ↦ abs_nonneg _))
  have hle_exp : ∏ i ∈ S, ∑' a : α, |φ i a| ≤
      Real.exp (∑ i ∈ S, ((∑' a : α, |φ i a|) - 1)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun i _ ↦ by linarith [hge1 i]) fun i _ ↦ ?_
    have := Real.add_one_le_exp ((∑' a : α, |φ i a|) - 1)
    linarith
  have hexp_le : Real.exp (∑ i ∈ S, ((∑' a : α, |φ i a|) - 1)) ≤
      Real.exp (∑' i : ι, ((∑' a : α, |φ i a|) - 1)) :=
    Real.exp_le_exp.mpr (htail.sum_le_tsum S fun i _ ↦ by linarith [hge1 i])
  exact hle_univ.trans (hprod_sum ▸ hle_A.trans (hle_exp.trans hexp_le))

/-- Partial Euler product over a finite set `S : Finset ι`. -/
lemma tsum_finsuppProd_subtype_support_subset {φ : ι → α → ℝ}
    (h0 : ∀ i, φ i 0 = 1)
    (habs : ∀ i, Summable fun a : α ↦ |φ i a|)
    (htail : Summable fun i : ι ↦ (∑' a : α, |φ i a|) - 1)
    (S : Finset ι) :
    ∑' e : {e : ι →₀ α // e.support ⊆ S}, finsuppProd φ e.1 =
      ∏ i ∈ S, ∑' a : α, φ i a := by
  have hsum_all : Summable (fun e : ι →₀ α ↦ finsuppProd φ e) :=
    (summable_abs_finsuppProd h0 habs htail).of_abs
  induction S using Finset.induction_on with
  | empty =>
    let _huniq : Unique {e : ι →₀ α // e.support ⊆ ∅} :=
      { default := ⟨0, by simp⟩
        uniq := fun ⟨e, he⟩ ↦ Subtype.ext (Finsupp.support_eq_empty.mp (Finset.subset_empty.mp he)) }
    rw [Finset.prod_empty, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
    exact finsuppProd_zero φ
  | insert q S hq ih =>
    let eEquiv : {e : ι →₀ α // e.support ⊆ insert q S} ≃
        α × {e : ι →₀ α // e.support ⊆ S} :=
      { toFun := fun ⟨e, he⟩ ↦
          (e q, ⟨e.erase q, by
            intro i hi
            rw [Finsupp.mem_support_iff, Finsupp.erase_apply] at hi
            split_ifs at hi with hiq
            · exact absurd rfl hi
            · exact (Finset.mem_insert.mp (he (Finsupp.mem_support_iff.mpr hi))).resolve_left hiq⟩)
        invFun := fun ⟨a, ⟨e', he'⟩⟩ ↦
          ⟨e'.update q a, by
            intro i hi
            rw [Finsupp.mem_support_iff, Finsupp.update_apply] at hi
            split_ifs at hi with hiq
            · subst hiq; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (he' (Finsupp.mem_support_iff.mpr hi))⟩
        left_inv := fun ⟨e, _⟩ ↦ by
          apply Subtype.ext
          ext i
          simp only [Finsupp.update_apply, Finsupp.erase_apply]
          split_ifs with h <;> simp [h]
        right_inv := fun ⟨a, ⟨e', he'⟩⟩ ↦ by
          apply Prod.ext
          · simp [Finsupp.update_apply]
          · apply Subtype.ext
            ext i
            simp only [Finsupp.erase_apply, Finsupp.update_apply]
            split_ifs with h
            · subst h
              exact (Finsupp.notMem_support_iff.mp (fun hmem ↦ hq (he' hmem))).symm
            · rfl }
    have hfactor : ∀ p : α × {e : ι →₀ α // e.support ⊆ S},
        finsuppProd φ (eEquiv.symm p).1 = φ q p.1 * finsuppProd φ p.2.1 := by
      rintro ⟨a, ⟨e', he'⟩⟩
      change finsuppProd φ (e'.update q a) = φ q a * finsuppProd φ e'
      have hsub1 : (e'.update q a).support ⊆ insert q S := (eEquiv.symm ⟨a, ⟨e', he'⟩⟩).2
      rw [finsuppProd_eq_prod_of_support_subset h0 hsub1, Finset.prod_insert hq,
        Finsupp.update_apply, finsuppProd_eq_prod_of_support_subset h0 he']
      simp only [↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hiq : i ≠ q := fun h ↦ hq (h ▸ hi)
      simp only [Finsupp.update_apply, hiq, ↓reduceIte]
    have hsum_ins : Summable fun e : {e : ι →₀ α // e.support ⊆ insert q S} ↦ finsuppProd φ e.1 :=
      hsum_all.subtype _
    have hsum_prod : Summable fun p : α × {e : ι →₀ α // e.support ⊆ S} ↦
        φ q p.1 * finsuppProd φ p.2.1 := by
      have h1 : Summable fun p : α × {e : ι →₀ α // e.support ⊆ S} ↦
          finsuppProd φ (eEquiv.symm p).1 := hsum_ins.comp_injective eEquiv.symm.injective
      exact h1.congr fun p ↦ hfactor p
    have hsum_q : Summable fun a : α ↦ φ q a := (habs q).of_abs
    have hsum_S : Summable fun e' : {e : ι →₀ α // e.support ⊆ S} ↦ finsuppProd φ e'.1 :=
      hsum_all.subtype _
    calc ∑' e : {e : ι →₀ α // e.support ⊆ insert q S}, finsuppProd φ e.1
        = ∑' p : α × {e : ι →₀ α // e.support ⊆ S}, finsuppProd φ (eEquiv.symm p).1 :=
          (Equiv.tsum_eq eEquiv.symm _).symm
      _ = ∑' p : α × {e : ι →₀ α // e.support ⊆ S}, φ q p.1 * finsuppProd φ p.2.1 :=
          tsum_congr hfactor
      _ = (∑' a : α, φ q a) * (∑' e' : {e : ι →₀ α // e.support ⊆ S}, finsuppProd φ e'.1) :=
          (hsum_q.tsum_mul_tsum hsum_S hsum_prod).symm
      _ = (∑' a : α, φ q a) * ∏ i ∈ S, ∑' a : α, φ i a := by rw [ih]
      _ = ∏ i ∈ insert q S, ∑' a : α, φ i a := (Finset.prod_insert (f := fun i ↦ ∑' a : α, φ i a) hq).symm

lemma abs_tsum_le_tsum_abs {β : Type*} {f : β → ℝ} (hf : Summable fun x ↦ |f x|) :
    |∑' x, f x| ≤ ∑' x, |f x| := by
  have h1 : Summable fun x ↦ ‖f x‖ := hf.congr fun x ↦ (Real.norm_eq_abs (f x)).symm
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm h1

lemma tsum_subtype_eq_tsum_indicator' {β : Type*} {f : β → ℝ} (hf : Summable f) (S : Set β) :
    ∑' x : S, f x.1 = ∑' x : β, S.indicator f x :=
  ((hasSum_subtype_iff_indicator (s := S) (f := f)).mp (hf.subtype (· ∈ S)).hasSum).tsum_eq.symm

lemma tsum_subtype_le_tsum_of_nonneg {β : Type*} {f : β → ℝ} (hf : Summable f)
    (hnn : ∀ x, 0 ≤ f x) (S : Set β) :
    ∑' x : S, f x.1 ≤ ∑' x, f x := by
  rw [tsum_subtype_eq_tsum_indicator' hf S]
  exact Summable.tsum_le_tsum (fun x ↦ by by_cases hx : x ∈ S <;> simp [hx, hnn x])
    (hf.indicator S) hf

/-- **General Euler-product convergence theorem**:
`∏' i, (∑' a, φ i a) = ∑' e : ι →₀ α, ∏_i φ i (e i)`. -/
lemma hasProd_finsuppProd {φ : ι → α → ℝ}
    (h0 : ∀ i, φ i 0 = 1)
    (habs : ∀ i, Summable fun a : α ↦ |φ i a|)
    (htail : Summable fun i : ι ↦ (∑' a : α, |φ i a|) - 1) :
    HasProd (fun i : ι ↦ ∑' a : α, φ i a) (∑' e : ι →₀ α, finsuppProd φ e) := by
  have hsum_abs : Summable (fun e : ι →₀ α ↦ |finsuppProd φ e|) :=
    summable_abs_finsuppProd h0 habs htail
  have hsum : Summable (fun e : ι →₀ α ↦ finsuppProd φ e) := hsum_abs.of_abs
  rw [HasProd, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hsum_abs.hasSum ε hε
  refine ⟨T.biUnion Finsupp.support, fun S hS ↦ ?_⟩
  rw [← tsum_finsuppProd_subtype_support_subset h0 habs htail S]
  set A : Set (ι →₀ α) := {e | e.support ⊆ S}
  set Ac : Set (ι →₀ α) := Aᶜ
  set Tset : Set (ι →₀ α) := (T : Set (ι →₀ α))
  set Tc : Set (ι →₀ α) := Tsetᶜ
  have hsplit := hsum.tsum_subtype_add_tsum_subtype_compl A
  rw [Real.dist_eq]
  have hdiff : (∑' e : A, finsuppProd φ e.1) - (∑' e : ι →₀ α, finsuppProd φ e) =
      -(∑' e : Ac, finsuppProd φ e.1) := by linarith
  change |(∑' e : A, finsuppProd φ e.1) - (∑' e : ι →₀ α, finsuppProd φ e)| < ε
  rw [hdiff, abs_neg]
  have hle1 : |∑' e : Ac, finsuppProd φ e.1| ≤ ∑' e : Ac, |finsuppProd φ e.1| :=
    abs_tsum_le_tsum_abs (hsum_abs.subtype (· ∈ Ac))
  have hsubT : Tset ⊆ A := fun e he ↦
    (Finset.subset_biUnion_of_mem Finsupp.support (Finset.mem_coe.mp he)).trans hS
  have hsubAc : Ac ⊆ Tc := Set.compl_subset_compl.mpr hsubT
  have hle2 : ∑' e : Ac, |finsuppProd φ e.1| ≤ ∑' e : Tc, |finsuppProd φ e.1| := by
    rw [tsum_subtype_eq_tsum_indicator' hsum_abs Ac, tsum_subtype_eq_tsum_indicator' hsum_abs Tc]
    exact Summable.tsum_le_tsum
      (fun e ↦ Set.indicator_le_indicator_of_subset hsubAc (fun _ ↦ abs_nonneg _) e)
      (hsum_abs.indicator Ac) (hsum_abs.indicator Tc)
  have hsplit_abs := hsum_abs.tsum_subtype_add_tsum_subtype_compl Tset
  have hT_eq : ∑' e : Tset, |finsuppProd φ e.1| = ∑ e ∈ T, |finsuppProd φ e| := by
    rw [tsum_fintype]
    exact Finset.sum_coe_sort T (fun e ↦ |finsuppProd φ e|)
  have hrem_eq : ∑' e : Tc, |finsuppProd φ e.1| =
      (∑' e : ι →₀ α, |finsuppProd φ e|) - ∑ e ∈ T, |finsuppProd φ e| := by
    linarith
  have hlt : (∑' e : ι →₀ α, |finsuppProd φ e|) - ∑ e ∈ T, |finsuppProd φ e| < ε := by
    have hdist := hT T le_rfl
    rw [Real.dist_eq] at hdist
    have hnonneg : 0 ≤ (∑' e : ι →₀ α, |finsuppProd φ e|) - ∑ e ∈ T, |finsuppProd φ e| := by
      linarith [hsum_abs.sum_le_tsum T (fun _ _ ↦ abs_nonneg _)]
    have habs_eq : |(∑ e ∈ T, |finsuppProd φ e|) - (∑' e : ι →₀ α, |finsuppProd φ e|)| =
        (∑' e : ι →₀ α, |finsuppProd φ e|) - ∑ e ∈ T, |finsuppProd φ e| := by
      rw [abs_sub_comm, abs_of_nonneg hnonneg]
    linarith
  linarith

lemma tsum_finsuppProd_eq_tprod {φ : ι → α → ℝ}
    (h0 : ∀ i, φ i 0 = 1)
    (habs : ∀ i, Summable fun a : α ↦ |φ i a|)
    (htail : Summable fun i : ι ↦ (∑' a : α, |φ i a|) - 1) :
    ∑' e : ι →₀ α, finsuppProd φ e = ∏' i : ι, ∑' a : α, φ i a :=
  (hasProd_finsuppProd h0 habs htail).tprod_eq.symm

end GeneralEulerProduct

section DegreeFiberAndTail

variable {F : Type*} [Field F] [Finite F]

/-- Grouping a `tsum` over monic polynomials by degree `d : ℕ`. -/
lemma summable_and_tsum_monicPoly_by_degree {f : F[X] → ℝ}
    (hf : Summable fun m : {m : F[X] // m.Monic} ↦ f m.1) :
    Summable (fun d : ℕ ↦ ∑ m ∈ (monicOfDegree_finite (F := F) d).toFinset, f m) ∧
    (∑' d : ℕ, ∑ m ∈ (monicOfDegree_finite (F := F) d).toFinset, f m) =
      ∑' m : {m : F[X] // m.Monic}, f m.1 := by
  let e : (Σ d : ℕ, {m : {m : F[X] // m.Monic} // m.1.natDegree = d}) ≃
      {m : F[X] // m.Monic} :=
    Equiv.sigmaFiberEquiv (fun m : {m : F[X] // m.Monic} ↦ m.1.natDegree)
  have hsig : Summable fun p : Σ d : ℕ, {m : {m : F[X] // m.Monic} // m.1.natDegree = d} ↦
      f (e p).1 := hf.comp_injective e.injective
  have hfiber : ∀ d : ℕ,
      (∑' m : {m : {m : F[X] // m.Monic} // m.1.natDegree = d}, f m.1.1) =
        ∑ m ∈ (monicOfDegree_finite (F := F) d).toFinset, f m := by
    intro d
    let e_d : {m : {m : F[X] // m.Monic} // m.1.natDegree = d} ≃
        {m : F[X] // m ∈ (monicOfDegree_finite (F := F) d).toFinset} :=
      { toFun := fun ⟨⟨m, hm⟩, hd⟩ ↦ ⟨m, (monicOfDegree_finite d).mem_toFinset.mpr ⟨hm, hd⟩⟩
        invFun := fun ⟨m, hm⟩ ↦
          let hm' := (monicOfDegree_finite d).mem_toFinset.mp hm
          ⟨⟨m, hm'.1⟩, hm'.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    let : Fintype {m : {m : F[X] // m.Monic} // m.1.natDegree = d} :=
      Fintype.ofEquiv _ e_d.symm
    rw [tsum_fintype]
    calc ∑ m : {m : {m : F[X] // m.Monic} // m.1.natDegree = d}, f m.1.1
        = ∑ m : {m : F[X] // m ∈ (monicOfDegree_finite (F := F) d).toFinset}, f m.1 :=
          Fintype.sum_equiv e_d _ _ (fun _ ↦ rfl)
      _ = ∑ m ∈ (monicOfDegree_finite (F := F) d).toFinset, f m :=
          Finset.sum_coe_sort _ f
  have hsum_deg : Summable fun d : ℕ ↦
      ∑' m : {m : {m : F[X] // m.Monic} // m.1.natDegree = d}, f m.1.1 :=
    hsig.sigma
  have htsum_eq : (∑' d : ℕ, ∑' m : {m : {m : F[X] // m.Monic} // m.1.natDegree = d}, f m.1.1) =
      ∑' m : {m : F[X] // m.Monic}, f m.1 := by
    change (∑' (d : ℕ) (m : {m : {m : F[X] // m.Monic} // m.1.natDegree = d}),
        f (e ⟨d, m⟩).1) = _
    rw [← hsig.tsum_sigma' hsig.sigma_factor]
    exact Equiv.tsum_eq e (fun m ↦ f m.1)
  refine ⟨hsum_deg.congr hfiber, ?_⟩
  rw [← htsum_eq]
  exact tsum_congr (fun d ↦ (hfiber d).symm)

/-- Grouping a `tsum` over pairs of monic polynomials by degree pair `(d₁, d₂) : ℕ × ℕ`. -/
lemma summable_and_tsum_monicPoly_prod_by_degree {f : F[X] → F[X] → ℝ}
    (hf : Summable fun p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic} ↦ f p.1.1 p.2.1) :
    Summable (fun d : ℕ × ℕ ↦
      ∑ m₁ ∈ (monicOfDegree_finite (F := F) d.1).toFinset,
        ∑ m₂ ∈ (monicOfDegree_finite (F := F) d.2).toFinset, f m₁ m₂) ∧
    (∑' d : ℕ × ℕ,
      ∑ m₁ ∈ (monicOfDegree_finite (F := F) d.1).toFinset,
        ∑ m₂ ∈ (monicOfDegree_finite (F := F) d.2).toFinset, f m₁ m₂) =
      ∑' p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic}, f p.1.1 p.2.1 := by
  let deg : {m : F[X] // m.Monic} × {m : F[X] // m.Monic} → ℕ × ℕ :=
    fun p ↦ (p.1.1.natDegree, p.2.1.natDegree)
  let e : (Σ d : ℕ × ℕ, {p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic} // deg p = d}) ≃
      {m : F[X] // m.Monic} × {m : F[X] // m.Monic} :=
    Equiv.sigmaFiberEquiv deg
  have hsig : Summable fun q :
      Σ d : ℕ × ℕ, {p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic} // deg p = d} ↦
      f (e q).1.1 (e q).2.1 := hf.comp_injective e.injective
  have hfiber : ∀ d : ℕ × ℕ,
      (∑' p : {p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic} // deg p = d},
        f p.1.1.1 p.1.2.1) =
        ∑ m₁ ∈ (monicOfDegree_finite (F := F) d.1).toFinset,
          ∑ m₂ ∈ (monicOfDegree_finite (F := F) d.2).toFinset, f m₁ m₂ := by
    intro d
    let e_d : {p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic} // deg p = d} ≃
        {p : F[X] × F[X] // p ∈ (monicOfDegree_finite (F := F) d.1).toFinset ×ˢ
          (monicOfDegree_finite (F := F) d.2).toFinset} :=
      { toFun := fun ⟨⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩, hd⟩ ↦
          ⟨(m₁, m₂), Finset.mem_product.mpr
            ⟨(monicOfDegree_finite d.1).mem_toFinset.mpr ⟨hm₁, congrArg Prod.fst hd⟩,
             (monicOfDegree_finite d.2).mem_toFinset.mpr ⟨hm₂, congrArg Prod.snd hd⟩⟩⟩
        invFun := fun ⟨⟨m₁, m₂⟩, hm⟩ ↦
          let ⟨h1, h2⟩ := Finset.mem_product.mp hm
          let h1' := (monicOfDegree_finite d.1).mem_toFinset.mp h1
          let h2' := (monicOfDegree_finite d.2).mem_toFinset.mp h2
          ⟨⟨⟨m₁, h1'.1⟩, ⟨m₂, h2'.1⟩⟩, Prod.ext h1'.2 h2'.2⟩
        left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    let : Fintype {p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic} // deg p = d} :=
      Fintype.ofEquiv _ e_d.symm
    rw [tsum_fintype]
    calc ∑ p : {p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic} // deg p = d},
            f p.1.1.1 p.1.2.1
        = ∑ p : {p : F[X] × F[X] // p ∈ (monicOfDegree_finite (F := F) d.1).toFinset ×ˢ
            (monicOfDegree_finite (F := F) d.2).toFinset}, f p.1.1 p.1.2 :=
          Fintype.sum_equiv e_d _ _ (fun _ ↦ rfl)
      _ = ∑ p ∈ (monicOfDegree_finite (F := F) d.1).toFinset ×ˢ
            (monicOfDegree_finite (F := F) d.2).toFinset, f p.1 p.2 :=
          Finset.sum_coe_sort _ (fun p : F[X] × F[X] ↦ f p.1 p.2)
      _ = ∑ m₁ ∈ (monicOfDegree_finite (F := F) d.1).toFinset,
            ∑ m₂ ∈ (monicOfDegree_finite (F := F) d.2).toFinset, f m₁ m₂ :=
          Finset.sum_product' _ _ _
  have hsum_deg : Summable fun d : ℕ × ℕ ↦
      ∑' p : {p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic} // deg p = d},
        f p.1.1.1 p.1.2.1 := hsig.sigma
  have htsum_eq : (∑' d : ℕ × ℕ,
      ∑' p : {p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic} // deg p = d},
        f p.1.1.1 p.1.2.1) =
      ∑' p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic}, f p.1.1 p.2.1 := by
    change (∑' (d : ℕ × ℕ) (p : {p : {m : F[X] // m.Monic} × {m : F[X] // m.Monic} // deg p = d}),
        f (e ⟨d, p⟩).1.1 (e ⟨d, p⟩).2.1) = _
    rw [← hsig.tsum_sigma' hsig.sigma_factor]
    exact Equiv.tsum_eq e (fun p ↦ f p.1.1 p.2.1)
  refine ⟨hsum_deg.congr hfiber, ?_⟩
  rw [← htsum_eq]
  exact tsum_congr (fun d ↦ (hfiber d).symm)

/-- The shared local Euler-product tail appearing in both `M₁` and `T₃` (and Region 4A). -/
noncomputable def eulerTail (h : F[X]) (r : ℝ) (P : primes F) : ℝ :=
  if (P : F[X]) ∣ h then
    r ^ (P : F[X]).natDegree / (‖P‖ - r ^ (P : F[X]).natDegree)
  else
    r ^ (P : F[X]).natDegree / ((‖P‖ - r ^ (P : F[X]).natDegree) * (‖P‖ - 1))

lemma summable_pow_div_norm_sq_primes {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Nat.card F) :
    Summable fun P : primes F ↦ r ^ (P : F[X]).natDegree / ‖P‖ ^ 2 := by
  set q : ℝ := (Nat.card F : ℝ)
  have hqpos : 0 < q := Nat.cast_pos.mpr Nat.card_pos
  have hratio_nonneg : 0 ≤ r / q := div_nonneg hr0 hqpos.le
  have hratio_lt : r / q < 1 := (div_lt_one hqpos).mpr hr
  have hgeom : Summable fun d : ℕ ↦ (r / q) ^ d :=
    summable_geometric_of_lt_one hratio_nonneg hratio_lt
  refine summable_of_sum_le (c := ∑' d : ℕ, (r / q) ^ d) (fun P ↦ by positivity) fun s ↦ ?_
  set N := s.sup (fun P : primes F ↦ (P : F[X]).natDegree) + 1
  have hdecomp : ∑ P ∈ s, r ^ (P : F[X]).natDegree / ‖P‖ ^ 2 =
      ∑ d ∈ Finset.range N, ∑ P ∈ s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d),
        r ^ (P : F[X]).natDegree / ‖P‖ ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun P : primes F ↦ (P : F[X]).natDegree)
      (t := Finset.range N)]
    intro P hP
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun P : primes F ↦ (P : F[X]).natDegree) hP)
  rw [hdecomp]
  have hstep : ∀ d ∈ Finset.range N,
      ∑ P ∈ s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d),
        r ^ (P : F[X]).natDegree / ‖P‖ ^ 2 ≤ (r / q) ^ d := by
    intro d _
    have hconst : ∀ P ∈ s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d),
        r ^ (P : F[X]).natDegree / ‖P‖ ^ 2 = r ^ d / (q ^ d) ^ 2 := by
      intro P hP
      have hdeg : (P : F[X]).natDegree = d := (Finset.mem_filter.mp hP).2
      change r ^ (P : F[X]).natDegree / ‖(P : F[X])‖ ^ 2 = r ^ d / (q ^ d) ^ 2
      rw [norm_eq_pow_natDegree (primes_ne_zero P), hdeg]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d)).card ≤
        Nat.card F ^ d := by
      have hsub : (↑(s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d)) : Set (primes F)) ⊆
          {P : primes F | (P : F[X]).natDegree = d} := fun P hP ↦
        (Finset.mem_filter.mp (Finset.mem_coe.mp hP)).2
      calc (s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d)).card
          = Set.ncard (↑(s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d)) : Set (primes F)) :=
            (Set.ncard_coe_finset _).symm
        _ ≤ Set.ncard {P : primes F | (P : F[X]).natDegree = d} :=
            Set.ncard_le_ncard hsub (primes_of_natDegree_finite d)
        _ ≤ Nat.card F ^ d := ncard_primes_of_natDegree_le d
    have hcard_real : ((s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d)).card : ℝ) ≤ q ^ d := by
      simp only [q]
      exact_mod_cast hcard_le
    calc ((s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d)).card : ℝ) * (r ^ d / (q ^ d) ^ 2)
        ≤ q ^ d * (r ^ d / (q ^ d) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_real (by positivity)
      _ = (r / q) ^ d := by
          rw [div_pow]
          field_simp [pow_ne_zero d hqpos.ne']
  calc ∑ d ∈ Finset.range N,
        ∑ P ∈ s.filter (fun P : primes F ↦ (P : F[X]).natDegree = d),
          r ^ (P : F[X]).natDegree / ‖P‖ ^ 2
      ≤ ∑ d ∈ Finset.range N, (r / q) ^ d := Finset.sum_le_sum hstep
    _ ≤ ∑' d : ℕ, (r / q) ^ d := hgeom.sum_le_tsum _ (fun _ _ ↦ by positivity)

/-- Summability of `eulerTail h r P` over all primes `P : primes F`, for any `0 ≤ r < |F|`
and nonzero `h`. -/
lemma summable_eulerTail {h : F[X]} (hh : h ≠ 0) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < Nat.card F) :
    Summable fun P : primes F ↦ eulerTail h r P := by
  set q : ℝ := (Nat.card F : ℝ)
  have hqpos : 0 < q := Nat.cast_pos.mpr Nat.card_pos
  set δ : ℝ := 1 - r / q
  have hδpos : 0 < δ := by
    have : r / q < 1 := (div_lt_one hqpos).mpr hr
    linarith
  have hmain : Summable fun P : primes F ↦
      r ^ (P : F[X]).natDegree / ((‖P‖ - r ^ (P : F[X]).natDegree) * (‖P‖ - 1)) := by
    refine ((summable_pow_div_norm_sq_primes (F := F) hr0 hr).mul_left (2 / δ)).of_nonneg_of_le
      (fun P ↦ ?_) (fun P ↦ ?_)
    · have hnorm : ‖P‖ = q ^ (P : F[X]).natDegree := by
        change ‖(P : F[X])‖ = q ^ (P : F[X]).natDegree
        exact norm_eq_pow_natDegree (primes_ne_zero P)
      have hsub1 : 0 < ‖P‖ - r ^ (P : F[X]).natDegree := by
        rw [hnorm]
        have : r ^ (P : F[X]).natDegree < q ^ (P : F[X]).natDegree :=
          pow_lt_pow_left₀ hr hr0 (primes_natDegree_pos P).ne'
        linarith
      have hsub2 : 0 < ‖P‖ - 1 := by linarith [two_le_norm_primes P]
      exact div_nonneg (pow_nonneg hr0 _) (mul_nonneg hsub1.le hsub2.le)
    · have hnorm : ‖P‖ = q ^ (P : F[X]).natDegree := by
        change ‖(P : F[X])‖ = q ^ (P : F[X]).natDegree
        exact norm_eq_pow_natDegree (primes_ne_zero P)
      have hdeg : 1 ≤ (P : F[X]).natDegree := primes_natDegree_pos P
      have hratio_le : (r / q) ^ (P : F[X]).natDegree ≤ r / q :=
        pow_le_of_le_one (div_nonneg hr0 hqpos.le) ((div_lt_one hqpos).mpr hr).le
          (Nat.pos_iff_ne_zero.mp hdeg)
      have hsub1 : δ * ‖P‖ ≤ ‖P‖ - r ^ (P : F[X]).natDegree := by
        rw [hnorm]
        have hqpow_pos : 0 < q ^ (P : F[X]).natDegree := pow_pos hqpos _
        have hmul : (r / q) ^ (P : F[X]).natDegree * q ^ (P : F[X]).natDegree =
            r ^ (P : F[X]).natDegree := by
          rw [div_pow, div_mul_cancel₀ _ hqpow_pos.ne']
        have hle : r ^ (P : F[X]).natDegree ≤ (r / q) * q ^ (P : F[X]).natDegree := by
          rw [← hmul]
          exact mul_le_mul_of_nonneg_right hratio_le hqpow_pos.le
        simp only [δ]
        nlinarith
      have hsub2 : ‖P‖ / 2 ≤ ‖P‖ - 1 := by linarith [two_le_norm_primes P]
      have hnorm_pos : 0 < ‖P‖ := by linarith [two_le_norm_primes P]
      have hdenom_le : (δ / 2) * ‖P‖ ^ 2 ≤ (‖P‖ - r ^ (P : F[X]).natDegree) * (‖P‖ - 1) := by
        have h1 : (δ * ‖P‖) * (‖P‖ / 2) ≤ (‖P‖ - r ^ (P : F[X]).natDegree) * (‖P‖ - 1) :=
          mul_le_mul hsub1 hsub2 (by positivity) (by nlinarith)
        linarith
      have hdenom_pos : 0 < (‖P‖ - r ^ (P : F[X]).natDegree) * (‖P‖ - 1) :=
        lt_of_lt_of_le (by positivity) hdenom_le
      calc r ^ (P : F[X]).natDegree / ((‖P‖ - r ^ (P : F[X]).natDegree) * (‖P‖ - 1))
          ≤ r ^ (P : F[X]).natDegree / ((δ / 2) * ‖P‖ ^ 2) :=
            div_le_div_of_nonneg_left (pow_nonneg hr0 _) (by positivity) hdenom_le
        _ = (2 / δ) * (r ^ (P : F[X]).natDegree / ‖P‖ ^ 2) := by
            field_simp [hδpos.ne', hnorm_pos.ne']
  refine hmain.congr_cofinite ?_
  filter_upwards [(finite_primes_dvd hh).compl_mem_cofinite] with P hP
  have hndvd : ¬ (P : F[X]) ∣ h := hP
  simp [eulerTail, hndvd]

end DegreeFiberAndTail

end EulerProduct

end ChowlaAndTwinPrimeOverFqT
end
