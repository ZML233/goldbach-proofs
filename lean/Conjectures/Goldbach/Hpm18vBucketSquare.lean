import Mathlib

private lemma hpm18v_coeff_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℚ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma hpm18v_X_mul_deriv_X_pow (x : ℕ) :
    (Polynomial.X : Polynomial ℚ) * Polynomial.derivative (Polynomial.X ^ x) =
      Polynomial.C (x : ℚ) * Polynomial.X ^ x := by
  induction x with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, Polynomial.derivative_mul, Polynomial.derivative_X, mul_one]
      have h1 : (Polynomial.X : Polynomial ℚ) *
          (Polynomial.derivative (Polynomial.X ^ n) * Polynomial.X + Polynomial.X ^ n) =
          ((Polynomial.X : Polynomial ℚ) * Polynomial.derivative (Polynomial.X ^ n)) * Polynomial.X +
            Polynomial.X ^ n * Polynomial.X := by ring
      rw [h1, ih]
      push_cast
      rw [map_add, map_one]
      ring

private lemma hpm18v_dvd_X_pow_sub_mod (x : ℕ) {m : ℕ} :
    ((Polynomial.X : Polynomial ℚ) ^ m - 1) ∣
      (Polynomial.X : Polynomial ℚ) ^ x - Polynomial.X ^ (x % m) := by
  have hx : x % m + m * (x / m) = x := Nat.mod_add_div x m
  have hrew : (Polynomial.X : Polynomial ℚ) ^ x - Polynomial.X ^ (x % m) =
      Polynomial.X ^ (x % m) * (((Polynomial.X : Polynomial ℚ) ^ m) ^ (x / m) - 1 ^ (x / m)) := by
    rw [one_pow, mul_sub, mul_one, ← pow_mul, ← pow_add, hx]
  rw [hrew]
  exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow ((Polynomial.X : Polynomial ℚ) ^ m) 1 (x / m)) _

private lemma hpm18v_dvd_weighted_sub_rem (A : Finset ℕ) (w : ℕ → ℚ) {m : ℕ} (hm : 0 < m) :
    ((Polynomial.X : Polynomial ℚ) ^ m - 1) ∣
      (∑ x ∈ A, Polynomial.C (w x) * Polynomial.X ^ x) -
      (∑ r ∈ Finset.range m,
        Polynomial.C (∑ x ∈ A.filter (fun x => x % m = r), w x) * Polynomial.X ^ r) := by
  have hrem :
      (∑ r ∈ Finset.range m,
        Polynomial.C (∑ x ∈ A.filter (fun x => x % m = r), w x) * Polynomial.X ^ r) =
      ∑ x ∈ A, Polynomial.C (w x) * Polynomial.X ^ (x % m) := by
    calc (∑ r ∈ Finset.range m,
            Polynomial.C (∑ x ∈ A.filter (fun x => x % m = r), w x) * Polynomial.X ^ r)
      _ = ∑ r ∈ Finset.range m,
            ∑ x ∈ A.filter (fun x => x % m = r), Polynomial.C (w x) * Polynomial.X ^ (x % m) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [(Finset.mem_filter.mp hx).2]
      _ = ∑ x ∈ A, Polynomial.C (w x) * Polynomial.X ^ (x % m) := by
          exact Finset.sum_fiberwise_of_maps_to
            (fun x _ => Finset.mem_range.mpr (Nat.mod_lt x hm)) _
  rw [hrem, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun x _ => ?_
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (hpm18v_dvd_X_pow_sub_mod x) _

private lemma hpm18v_rem_zero_of_dvd (c : ℕ → ℚ) {m : ℕ} (hm : 0 < m)
    (hdvd : ((Polynomial.X : Polynomial ℚ) ^ m - 1) ∣
      ∑ r ∈ Finset.range m, Polynomial.C (c r) * Polynomial.X ^ r) :
    ∀ r < m, c r = 0 := by
  set R : Polynomial ℚ := ∑ r ∈ Finset.range m, Polynomial.C (c r) * Polynomial.X ^ r
  have hcoeff : ∀ n : ℕ, R.coeff n = if n < m then c n else 0 := by
    intro n
    rw [hpm18v_coeff_finset_sum]
    have hterm : ∀ r ∈ Finset.range m,
        (Polynomial.C (c r) * (Polynomial.X : Polynomial ℚ) ^ r).coeff n =
          if r = n then c r else 0 := by
      intro r _
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h : r = n
      · subst h; simp
      · have h' : n ≠ r := fun h0 => h h0.symm
        simp [h, h']
    rw [Finset.sum_congr rfl hterm]
    by_cases hn : n < m
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hn)]
      rw [Finset.sum_ite_eq' (Finset.range m) n c]
      exact ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_range.mpr hn))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hn)]
      rw [Finset.sum_ite_eq' (Finset.range m) n c]
      have hnot : n ∉ Finset.range m := fun hmem => hn (Finset.mem_range.mp hmem)
      exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
  obtain ⟨K, hK⟩ := hdvd
  have hK0 : K = 0 := by
    by_contra hne
    set d := K.natDegree
    have hR0 : R.coeff (d + m) = 0 := by
      rw [hcoeff (d + m)]
      have hnot : ¬ (d + m < m) := by omega
      exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
    have hRrew : R = K * Polynomial.X ^ m - K := by
      rw [hK]; ring
    have hRval : R.coeff (d + m) = K.coeff d := by
      rw [hRrew, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow]
      have hzero : K.coeff (d + m) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hzero, sub_zero]
    have hlead : K.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
    exact hlead (hRval.symm.trans hR0)
  have hRzero : R = 0 := by rw [hK, hK0, mul_zero]
  intro r hr
  have := hcoeff r
  rw [hRzero, Polynomial.coeff_zero, ite_eq_left_of_eq_true _ _ (eq_true hr)] at this
  exact this.symm

private lemma hpm18v_dvd_iff_bucket_sums (S T : Finset ℕ) (w : ℕ → ℚ) {m : ℕ} (hm : 0 < m) :
    (((Polynomial.X : Polynomial ℚ) ^ m - 1) ∣
      (∑ x ∈ S, Polynomial.C (w x) * Polynomial.X ^ x) -
      (∑ x ∈ T, Polynomial.C (w x) * Polynomial.X ^ x)) ↔
    (∀ r < m,
      (∑ x ∈ S.filter (fun x => x % m = r), w x) =
      (∑ x ∈ T.filter (fun x => x % m = r), w x)) := by
  set D : Polynomial ℚ := Polynomial.X ^ m - 1
  set PS : Polynomial ℚ := ∑ x ∈ S, Polynomial.C (w x) * Polynomial.X ^ x
  set PT : Polynomial ℚ := ∑ x ∈ T, Polynomial.C (w x) * Polynomial.X ^ x
  set RS : Polynomial ℚ := ∑ r ∈ Finset.range m,
    Polynomial.C (∑ x ∈ S.filter (fun x => x % m = r), w x) * Polynomial.X ^ r
  set RT : Polynomial ℚ := ∑ r ∈ Finset.range m,
    Polynomial.C (∑ x ∈ T.filter (fun x => x % m = r), w x) * Polynomial.X ^ r
  have hS : D ∣ PS - RS := hpm18v_dvd_weighted_sub_rem S w hm
  have hT : D ∣ PT - RT := hpm18v_dvd_weighted_sub_rem T w hm
  have hdiff : D ∣ (PS - PT) - (RS - RT) := by
    have : (PS - PT) - (RS - RT) = (PS - RS) - (PT - RT) := by ring
    rw [this]
    exact dvd_sub hS hT
  have hRsub : RS - RT = ∑ r ∈ Finset.range m,
      Polynomial.C ((∑ x ∈ S.filter (fun x => x % m = r), w x) -
        (∑ x ∈ T.filter (fun x => x % m = r), w x)) * Polynomial.X ^ r := by
    simp only [RS, RT, ← Finset.sum_sub_distrib, map_sub, sub_mul]
  constructor
  · intro hdvd
    have hR : D ∣ RS - RT := by
      have : RS - RT = (PS - PT) - ((PS - PT) - (RS - RT)) := by ring
      rw [this]
      exact dvd_sub hdvd hdiff
    rw [hRsub] at hR
    intro r hr
    have h0 := hpm18v_rem_zero_of_dvd _ hm hR r hr
    exact sub_eq_zero.mp h0
  · intro heq
    have hR0 : RS - RT = 0 := by
      rw [hRsub]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [heq r (Finset.mem_range.mp hr), sub_self, map_zero, zero_mul]
    rw [hR0, sub_zero] at hdiff
    exact hdiff

theorem Conjectures.Goldbach.Hpm18vBucketSquare : (by
  classical
  exact
    ∀ (S T : Finset ℕ) (m : ℕ), 0 < m →
    let P := fun S : Finset ℕ => ∑ x ∈ S, (Polynomial.X : Polynomial ℚ) ^ x
    let B := fun (S : Finset ℕ) (m r : ℕ) => S.filter (fun x => x % m = r)
    let F := fun (S : Finset ℕ) (m r : ℕ) => ((B S m r).card, ∑ x ∈ B S m r, x)
    ((∀ r < m, F S m r = F T m r) ↔
     (((Polynomial.X : Polynomial ℚ) ^ m - 1) ^ 2 ∣ (P S - P T)))) := by
  classical
  intro S T m hm
  dsimp only
  set D : Polynomial ℚ := Polynomial.X ^ m - 1
  set P := fun A : Finset ℕ => ∑ x ∈ A, (Polynomial.X : Polynomial ℚ) ^ x
  set B := fun (A : Finset ℕ) (m r : ℕ) => A.filter (fun x => x % m = r)
  set F := fun (A : Finset ℕ) (m r : ℕ) => ((B A m r).card, ∑ x ∈ B A m r, x)
  have hQ_eq : P S - P T =
      (∑ x ∈ S, Polynomial.C (1 : ℚ) * Polynomial.X ^ x) -
      (∑ x ∈ T, Polynomial.C (1 : ℚ) * Polynomial.X ^ x) := by
    simp [P]
  have hderiv_eq : (Polynomial.X : Polynomial ℚ) * Polynomial.derivative (P S - P T) =
      (∑ x ∈ S, Polynomial.C (x : ℚ) * Polynomial.X ^ x) -
      (∑ x ∈ T, Polynomial.C (x : ℚ) * Polynomial.X ^ x) := by
    have hsum : ∀ A : Finset ℕ,
        (Polynomial.X : Polynomial ℚ) * Polynomial.derivative (P A) =
          ∑ x ∈ A, Polynomial.C (x : ℚ) * Polynomial.X ^ x := by
      intro A
      simp only [P, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => hpm18v_X_mul_deriv_X_pow x
    rw [map_sub, mul_sub, hsum S, hsum T]
  have hcard_iff : D ∣ P S - P T ↔ ∀ r < m, (B S m r).card = (B T m r).card := by
    rw [hQ_eq, hpm18v_dvd_iff_bucket_sums S T (fun _ => (1 : ℚ)) hm]
    constructor
    · intro h r hr
      have h1 := h r hr
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      exact_mod_cast h1
    · intro h r hr
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast h r hr
  have hsum_iff : D ∣ (Polynomial.X : Polynomial ℚ) * Polynomial.derivative (P S - P T) ↔
      ∀ r < m, (∑ x ∈ B S m r, x) = ∑ x ∈ B T m r, x := by
    rw [hderiv_eq, hpm18v_dvd_iff_bucket_sums S T (fun x => (x : ℚ)) hm]
    constructor
    · intro h r hr
      have h1 := h r hr
      have h2 : ((∑ x ∈ B S m r, x : ℕ) : ℚ) = ((∑ x ∈ B T m r, x : ℕ) : ℚ) := by
        simp only [B, Nat.cast_sum]
        exact h1
      exact Nat.cast_injective h2
    · intro h r hr
      have h1 := h r hr
      have h2 : ((∑ x ∈ B S m r, x : ℕ) : ℚ) = ((∑ x ∈ B T m r, x : ℕ) : ℚ) :=
        congrArg Nat.cast h1
      simpa only [B, Nat.cast_sum] using h2
  have hderiv_rel : ∀ H : Polynomial ℚ,
      (Polynomial.X : Polynomial ℚ) * Polynomial.derivative (D * H) =
        Polynomial.C (m : ℚ) * H +
          D * (Polynomial.C (m : ℚ) * H + Polynomial.X * Polynomial.derivative H) := by
    intro H
    have hD : (Polynomial.X : Polynomial ℚ) * Polynomial.derivative D =
        Polynomial.C (m : ℚ) * Polynomial.X ^ m := by
      simp only [D, map_sub, Polynomial.derivative_one, sub_zero]
      exact hpm18v_X_mul_deriv_X_pow m
    rw [Polynomial.derivative_mul]
    have hstep : (Polynomial.X : Polynomial ℚ) *
        (Polynomial.derivative D * H + D * Polynomial.derivative H) =
        ((Polynomial.X : Polynomial ℚ) * Polynomial.derivative D) * H +
          D * ((Polynomial.X : Polynomial ℚ) * Polynomial.derivative H) := by ring
    rw [hstep, hD]
    have hXm : (Polynomial.X : Polynomial ℚ) ^ m = D + 1 := by simp [D]
    rw [hXm]
    ring
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  constructor
  · intro hF
    have h1 : D ∣ P S - P T := hcard_iff.mpr fun r hr => congrArg Prod.fst (hF r hr)
    have h2 : D ∣ (Polynomial.X : Polynomial ℚ) * Polynomial.derivative (P S - P T) :=
      hsum_iff.mpr fun r hr => congrArg Prod.snd (hF r hr)
    obtain ⟨H, hH⟩ := h1
    rw [hH, hderiv_rel H] at h2
    have hmH : D ∣ Polynomial.C (m : ℚ) * H := by
      have : Polynomial.C (m : ℚ) * H =
          (Polynomial.C (m : ℚ) * H +
            D * (Polynomial.C (m : ℚ) * H + Polynomial.X * Polynomial.derivative H)) -
          D * (Polynomial.C (m : ℚ) * H + Polynomial.X * Polynomial.derivative H) := by ring
      rw [this]
      exact dvd_sub h2 (dvd_mul_right D _)
    have hDH : D ∣ H := by
      have : H = Polynomial.C ((m : ℚ)⁻¹) * (Polynomial.C (m : ℚ) * H) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hmQ, map_one, one_mul]
      rw [this]
      exact dvd_mul_of_dvd_right hmH _
    obtain ⟨K, hK⟩ := hDH
    refine ⟨K, ?_⟩
    rw [hH, hK]
    ring
  · intro hsq
    obtain ⟨K, hK⟩ := hsq
    have hH : P S - P T = D * (D * K) := by rw [hK]; ring
    have h1 : D ∣ P S - P T := ⟨D * K, hH⟩
    have h2 : D ∣ (Polynomial.X : Polynomial ℚ) * Polynomial.derivative (P S - P T) := by
      rw [hH, hderiv_rel (D * K)]
      refine dvd_add ?_ (dvd_mul_right D _)
      exact dvd_mul_of_dvd_right (dvd_mul_right D K) _
    intro r hr
    exact Prod.ext (hcard_iff.mp h1 r hr) (hsum_iff.mp h2 r hr)
