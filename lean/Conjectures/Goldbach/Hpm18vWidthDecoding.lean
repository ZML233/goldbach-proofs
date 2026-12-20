import Mathlib

private lemma hpm18v_wd_coeff_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℚ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma hpm18v_wd_X_mul_deriv_X_pow (x : ℕ) :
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

private lemma hpm18v_wd_dvd_X_pow_sub_mod (x : ℕ) {m : ℕ} :
    ((Polynomial.X : Polynomial ℚ) ^ m - 1) ∣
      (Polynomial.X : Polynomial ℚ) ^ x - Polynomial.X ^ (x % m) := by
  have hx : x % m + m * (x / m) = x := Nat.mod_add_div x m
  have hrew : (Polynomial.X : Polynomial ℚ) ^ x - Polynomial.X ^ (x % m) =
      Polynomial.X ^ (x % m) * (((Polynomial.X : Polynomial ℚ) ^ m) ^ (x / m) - 1 ^ (x / m)) := by
    rw [one_pow, mul_sub, mul_one, ← pow_mul, ← pow_add, hx]
  rw [hrew]
  exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow ((Polynomial.X : Polynomial ℚ) ^ m) 1 (x / m)) _

private lemma hpm18v_wd_dvd_weighted_sub_rem (A : Finset ℕ) (w : ℕ → ℚ) {m : ℕ} (hm : 0 < m) :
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
  exact dvd_mul_of_dvd_right (hpm18v_wd_dvd_X_pow_sub_mod x) _

private lemma hpm18v_wd_dvd_of_bucket_sums (S T : Finset ℕ) (w : ℕ → ℚ) {m : ℕ} (hm : 0 < m)
    (heq : ∀ r < m,
      (∑ x ∈ S.filter (fun x => x % m = r), w x) =
      (∑ x ∈ T.filter (fun x => x % m = r), w x)) :
    ((Polynomial.X : Polynomial ℚ) ^ m - 1) ∣
      (∑ x ∈ S, Polynomial.C (w x) * Polynomial.X ^ x) -
      (∑ x ∈ T, Polynomial.C (w x) * Polynomial.X ^ x) := by
  set D : Polynomial ℚ := Polynomial.X ^ m - 1
  set PS : Polynomial ℚ := ∑ x ∈ S, Polynomial.C (w x) * Polynomial.X ^ x
  set PT : Polynomial ℚ := ∑ x ∈ T, Polynomial.C (w x) * Polynomial.X ^ x
  set RS : Polynomial ℚ := ∑ r ∈ Finset.range m,
    Polynomial.C (∑ x ∈ S.filter (fun x => x % m = r), w x) * Polynomial.X ^ r
  set RT : Polynomial ℚ := ∑ r ∈ Finset.range m,
    Polynomial.C (∑ x ∈ T.filter (fun x => x % m = r), w x) * Polynomial.X ^ r
  have hS : D ∣ PS - RS := hpm18v_wd_dvd_weighted_sub_rem S w hm
  have hT : D ∣ PT - RT := hpm18v_wd_dvd_weighted_sub_rem T w hm
  have hR : RS = RT := Finset.sum_congr rfl fun r hr => by rw [heq r (Finset.mem_range.mp hr)]
  have hrew : PS - PT = (PS - RS) - (PT - RT) := by rw [hR]; ring
  rw [hrew]
  exact dvd_sub hS hT

private lemma hpm18v_wd_sq_dvd_of_eq (S T : Finset ℕ) {m : ℕ} (hm : 0 < m)
    (hF : ∀ r < m,
      ((S.filter (fun x => x % m = r)).card, ∑ x ∈ S.filter (fun x => x % m = r), x) =
      ((T.filter (fun x => x % m = r)).card, ∑ x ∈ T.filter (fun x => x % m = r), x)) :
    (((Polynomial.X : Polynomial ℚ) ^ m - 1) ^ 2) ∣
      ((∑ x ∈ S, (Polynomial.X : Polynomial ℚ) ^ x) -
       (∑ x ∈ T, (Polynomial.X : Polynomial ℚ) ^ x)) := by
  set D : Polynomial ℚ := Polynomial.X ^ m - 1
  set Q : Polynomial ℚ :=
    (∑ x ∈ S, (Polynomial.X : Polynomial ℚ) ^ x) -
    (∑ x ∈ T, (Polynomial.X : Polynomial ℚ) ^ x)
  have h1 : D ∣ Q := by
    have hQ : Q =
        (∑ x ∈ S, Polynomial.C (1 : ℚ) * Polynomial.X ^ x) -
        (∑ x ∈ T, Polynomial.C (1 : ℚ) * Polynomial.X ^ x) := by simp [Q]
    rw [hQ]
    apply hpm18v_wd_dvd_of_bucket_sums S T (fun _ => (1 : ℚ)) hm
    intro r hr
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast congrArg Prod.fst (hF r hr)
  have h2 : D ∣ (Polynomial.X : Polynomial ℚ) * Polynomial.derivative Q := by
    have hdQ : (Polynomial.X : Polynomial ℚ) * Polynomial.derivative Q =
        (∑ x ∈ S, Polynomial.C (x : ℚ) * Polynomial.X ^ x) -
        (∑ x ∈ T, Polynomial.C (x : ℚ) * Polynomial.X ^ x) := by
      have hsum : ∀ A : Finset ℕ,
          (Polynomial.X : Polynomial ℚ) *
            Polynomial.derivative (∑ x ∈ A, (Polynomial.X : Polynomial ℚ) ^ x) =
            ∑ x ∈ A, Polynomial.C (x : ℚ) * Polynomial.X ^ x := by
        intro A
        simp only [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => hpm18v_wd_X_mul_deriv_X_pow x
      simp only [Q, map_sub, mul_sub, hsum S, hsum T]
    rw [hdQ]
    apply hpm18v_wd_dvd_of_bucket_sums S T (fun x => (x : ℚ)) hm
    intro r hr
    have h1 := congrArg Prod.snd (hF r hr)
    have h2 : ((∑ x ∈ S.filter (fun x => x % m = r), x : ℕ) : ℚ) =
        ((∑ x ∈ T.filter (fun x => x % m = r), x : ℕ) : ℚ) := congrArg Nat.cast h1
    simpa only [Nat.cast_sum] using h2
  obtain ⟨H, hH⟩ := h1
  have hderiv_rel :
      (Polynomial.X : Polynomial ℚ) * Polynomial.derivative (D * H) =
        Polynomial.C (m : ℚ) * H +
          D * (Polynomial.C (m : ℚ) * H + Polynomial.X * Polynomial.derivative H) := by
    have hD : (Polynomial.X : Polynomial ℚ) * Polynomial.derivative D =
        Polynomial.C (m : ℚ) * Polynomial.X ^ m := by
      simp only [D, map_sub, Polynomial.derivative_one, sub_zero]
      exact hpm18v_wd_X_mul_deriv_X_pow m
    rw [Polynomial.derivative_mul]
    have hstep : (Polynomial.X : Polynomial ℚ) *
        (Polynomial.derivative D * H + D * Polynomial.derivative H) =
        ((Polynomial.X : Polynomial ℚ) * Polynomial.derivative D) * H +
          D * ((Polynomial.X : Polynomial ℚ) * Polynomial.derivative H) := by ring
    rw [hstep, hD]
    have hXm : (Polynomial.X : Polynomial ℚ) ^ m = D + 1 := by simp [D]
    rw [hXm]
    ring
  rw [hH, hderiv_rel] at h2
  have hmH : D ∣ Polynomial.C (m : ℚ) * H := by
    have : Polynomial.C (m : ℚ) * H =
        (Polynomial.C (m : ℚ) * H +
          D * (Polynomial.C (m : ℚ) * H + Polynomial.X * Polynomial.derivative H)) -
        D * (Polynomial.C (m : ℚ) * H + Polynomial.X * Polynomial.derivative H) := by ring
    rw [this]
    exact dvd_sub h2 (dvd_mul_right D _)
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hDH : D ∣ H := by
    have : H = Polynomial.C ((m : ℚ)⁻¹) * (Polynomial.C (m : ℚ) * H) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hmQ, map_one, one_mul]
    rw [this]
    exact dvd_mul_of_dvd_right hmH _
  obtain ⟨K, hK⟩ := hDH
  exact ⟨K, by rw [hH, hK]; ring⟩

private lemma hpm18v_wd_exists_bezout_nat {m n : ℕ} (hcop : Nat.Coprime m n) (hn : 2 ≤ n) :
    ∃ a b : ℕ, a * m = b * n + 1 := by
  have hbez : (1 : ℤ) = (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n := by
    have h := Nat.gcd_eq_gcd_ab m n
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h
  have hnZ : (0 : ℤ) < n := by omega
  have hmod_nn : 0 ≤ Nat.gcdA m n % (n : ℤ) := Int.emod_nonneg _ (ne_of_gt hnZ)
  set a : ℕ := (Nat.gcdA m n % (n : ℤ)).toNat
  have haZ : (a : ℤ) = Nat.gcdA m n % (n : ℤ) := Int.toNat_of_nonneg hmod_nn
  have hmod_eq : ((a * m : ℕ) : ℤ) % (n : ℤ) = 1 := by
    have h1 : (m : ℤ) * (a : ℤ) % (n : ℤ) = ((m : ℤ) * Nat.gcdA m n) % (n : ℤ) := by
      rw [haZ, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have h2 : ((m : ℤ) * Nat.gcdA m n) % (n : ℤ) = (1 : ℤ) % (n : ℤ) := by
      have : (m : ℤ) * Nat.gcdA m n = 1 + (n : ℤ) * (-Nat.gcdB m n) := by linarith
      rw [this, Int.add_mul_emod_self_left]
    have h3 : (1 : ℤ) % (n : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    have hcomm : ((a * m : ℕ) : ℤ) = (m : ℤ) * (a : ℤ) := by push_cast; ring
    rw [hcomm, h1, h2, h3]
  have hnat_mod : (a * m) % n = 1 := by
    have hcast : (((a * m) % n : ℕ) : ℤ) = (1 : ℤ) := by
      rw [Int.natCast_emod]; exact hmod_eq
    exact_mod_cast hcast
  refine ⟨a, (a * m) / n, ?_⟩
  have hdiv := Nat.div_add_mod (a * m) n
  rw [hnat_mod] at hdiv
  linarith

private lemma hpm18v_wd_geom_coprime {m n : ℕ} (hcop : Nat.Coprime m n) (hn : 2 ≤ n) :
    IsCoprime
      (∑ i ∈ Finset.range m, (Polynomial.X : Polynomial ℚ) ^ i)
      (∑ j ∈ Finset.range n, (Polynomial.X : Polynomial ℚ) ^ j) := by
  obtain ⟨a, b, hab⟩ := hpm18v_wd_exists_bezout_nat hcop hn
  set qm : Polynomial ℚ := ∑ i ∈ Finset.range m, (Polynomial.X : Polynomial ℚ) ^ i
  set qn : Polynomial ℚ := ∑ j ∈ Finset.range n, (Polynomial.X : Polynomial ℚ) ^ j
  set u : Polynomial ℚ := ∑ i ∈ Finset.range a, ((Polynomial.X : Polynomial ℚ) ^ m) ^ i
  set v : Polynomial ℚ := ∑ j ∈ Finset.range b, ((Polynomial.X : Polynomial ℚ) ^ n) ^ j
  have hqm : qm * (Polynomial.X - 1) = Polynomial.X ^ m - 1 := geom_sum_mul Polynomial.X m
  have hqn : qn * (Polynomial.X - 1) = Polynomial.X ^ n - 1 := geom_sum_mul Polynomial.X n
  have hu : u * (Polynomial.X ^ m - 1) = Polynomial.X ^ (a * m) - 1 := by
    have h := geom_sum_mul ((Polynomial.X : Polynomial ℚ) ^ m) a
    rw [← pow_mul, mul_comm m a] at h
    exact h
  have hv : v * (Polynomial.X ^ n - 1) = Polynomial.X ^ (b * n) - 1 := by
    have h := geom_sum_mul ((Polynomial.X : Polynomial ℚ) ^ n) b
    rw [← pow_mul, mul_comm n b] at h
    exact h
  have hX1 : (Polynomial.X : Polynomial ℚ) - 1 ≠ 0 :=
    (Polynomial.monic_X_sub_C (1 : ℚ)).ne_zero
  have hmul : (u * qm) * (Polynomial.X - 1) =
      (Polynomial.X * v * qn + 1) * (Polynomial.X - 1) := by
    calc (u * qm) * (Polynomial.X - 1)
      _ = u * (qm * (Polynomial.X - 1)) := by ring
      _ = u * (Polynomial.X ^ m - 1) := by rw [hqm]
      _ = Polynomial.X ^ (a * m) - 1 := hu
      _ = Polynomial.X ^ (b * n + 1) - 1 := by rw [hab]
      _ = Polynomial.X * (Polynomial.X ^ (b * n) - 1) + (Polynomial.X - 1) := by
            rw [pow_succ]; ring
      _ = Polynomial.X * (v * (Polynomial.X ^ n - 1)) + (Polynomial.X - 1) := by rw [hv]
      _ = Polynomial.X * (v * (qn * (Polynomial.X - 1))) + (Polynomial.X - 1) := by rw [hqn]
      _ = (Polynomial.X * v * qn + 1) * (Polynomial.X - 1) := by ring
  have heq : u * qm = Polynomial.X * v * qn + 1 := mul_right_cancel₀ hX1 hmul
  refine ⟨u, -(Polynomial.X * v), ?_⟩
  rw [heq]
  ring

private lemma hpm18v_wd_geom_monic_deg {m : ℕ} (hm : 1 ≤ m) :
    (∑ i ∈ Finset.range m, (Polynomial.X : Polynomial ℚ) ^ i).Monic ∧
    (∑ i ∈ Finset.range m, (Polynomial.X : Polynomial ℚ) ^ i).natDegree = m - 1 := by
  set q : Polynomial ℚ := ∑ i ∈ Finset.range m, (Polynomial.X : Polynomial ℚ) ^ i
  have hcoeff : ∀ n : ℕ, q.coeff n = if n < m then 1 else 0 := by
    intro n
    rw [hpm18v_wd_coeff_finset_sum]
    have hterm : ∀ i ∈ Finset.range m,
        ((Polynomial.X : Polynomial ℚ) ^ i).coeff n = if i = n then (1 : ℚ) else 0 := by
      intro i _
      rw [Polynomial.coeff_X_pow]
      by_cases h : i = n
      · subst h; simp
      · have h' : n ≠ i := fun h0 => h h0.symm
        simp [h, h']
    rw [Finset.sum_congr rfl hterm]
    by_cases hn : n < m
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hn)]
      rw [Finset.sum_ite_eq' (Finset.range m) n (fun _ => (1 : ℚ))]
      exact ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_range.mpr hn))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hn)]
      rw [Finset.sum_ite_eq' (Finset.range m) n (fun _ => (1 : ℚ))]
      have hnot : n ∉ Finset.range m := fun hmem => hn (Finset.mem_range.mp hmem)
      exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
  have hdeg : q.natDegree = m - 1 := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      rw [hcoeff n]
      have hnot : ¬ (n < m) := by omega
      exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hcoeff (m - 1)]
      have hlt : m - 1 < m := by omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
      exact one_ne_zero
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hdeg, hcoeff (m - 1)]
  exact ite_eq_left_of_eq_true _ _ (eq_true (by omega))

private lemma hpm18v_wd_prod_dvd_of_coprime {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℚ) (g : Polynomial ℚ)
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → IsCoprime (f a) (f b))
    (hdvd : ∀ a ∈ s, f a ∣ g) :
    (∏ a ∈ s, f a) ∣ g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have h1 : f a ∣ g := hdvd a (Finset.mem_insert_self a s)
      have h2 : (∏ b ∈ s, f b) ∣ g :=
        ih (fun x hx y hy hxy => hcop x (Finset.mem_insert_of_mem hx) y
              (Finset.mem_insert_of_mem hy) hxy)
           (fun x hx => hdvd x (Finset.mem_insert_of_mem hx))
      have hca : IsCoprime (f a) (∏ b ∈ s, f b) :=
        IsCoprime.prod_right fun b hb =>
          hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
            (fun h => ha (h ▸ hb))
      exact hca.mul_dvd h1 h2

private lemma hpm18v_wd_prod_monic_deg {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℚ) (hm : ∀ a ∈ s, (f a).Monic) :
    (∏ a ∈ s, f a).Monic ∧ (∏ a ∈ s, f a).natDegree = ∑ a ∈ s, (f a).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hma : (f a).Monic := hm a (Finset.mem_insert_self a s)
      have hih := ih (fun x hx => hm x (Finset.mem_insert_of_mem hx))
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact ⟨hma.mul hih.1, by rw [hma.natDegree_mul hih.1, hih.2]⟩

theorem Conjectures.Goldbach.Hpm18vWidthDecoding : (by
  classical
  exact
    ∀ (W e : ℕ) (M : Finset ℕ) (R : ℕ → ℕ → ℕ × ℕ) (S T : Finset ℕ),
    S ⊆ Finset.range W → T ⊆ Finset.range W →
    (∀ m ∈ M, 2 ≤ m) → (∀ m ∈ M, ∀ n ∈ M, m ≠ n → Nat.Coprime m n) →
    (∀ K : Finset ℕ, K ⊆ M → (M \ K).card ≤ 2 * e →
     K.Nonempty ∧ W ≤ 2 * (1 + ∑ m ∈ K, (m - 1))) →
    let B := fun (S : Finset ℕ) (m r : ℕ) => S.filter (fun x => x % m = r)
    let F := fun (S : Finset ℕ) (m r : ℕ) => ((B S m r).card, ∑ x ∈ B S m r, x)
    let bad := fun A : Finset ℕ => M.filter (fun m => ∃ r < m, F A m r ≠ R m r)
    (bad S).card ≤ e → (bad T).card ≤ e → S = T) := by
  classical
  intro W e M R S T hSW hTW hM2 hMcop hKcond
  dsimp only
  intro hbadS hbadT
  set B := fun (A : Finset ℕ) (m r : ℕ) => A.filter (fun x => x % m = r)
  set F := fun (A : Finset ℕ) (m r : ℕ) => ((B A m r).card, ∑ x ∈ B A m r, x)
  set bad := fun A : Finset ℕ => M.filter (fun m => ∃ r < m, F A m r ≠ R m r)
  set K := M \ (bad S ∪ bad T)
  have hKM : K ⊆ M := Finset.sdiff_subset
  have hMK : (M \ K).card ≤ 2 * e := by
    have hsub : M \ K ⊆ bad S ∪ bad T := by
      intro m hm
      have h1 := (Finset.mem_sdiff.mp hm).1
      have h2 := (Finset.mem_sdiff.mp hm).2
      by_contra hnot
      exact h2 (Finset.mem_sdiff.mpr ⟨h1, hnot⟩)
    calc (M \ K).card ≤ (bad S ∪ bad T).card := Finset.card_le_card hsub
      _ ≤ (bad S).card + (bad T).card := Finset.card_union_le _ _
      _ ≤ e + e := Nat.add_le_add hbadS hbadT
      _ = 2 * e := by omega
  obtain ⟨hKne, hWle⟩ := hKcond K hKM hMK
  set P := fun A : Finset ℕ => ∑ x ∈ A, (Polynomial.X : Polynomial ℚ) ^ x
  set Q : Polynomial ℚ := P S - P T
  set q := fun m : ℕ => ∑ i ∈ Finset.range m, (Polynomial.X : Polynomial ℚ) ^ i
  have hKeq : ∀ m ∈ K, ∀ r < m, F S m r = F T m r := by
    intro m hm r hr
    have hmM : m ∈ M := hKM hm
    have hnot : m ∉ bad S ∪ bad T := (Finset.mem_sdiff.mp hm).2
    have hnotS : m ∉ bad S := fun h => hnot (Finset.mem_union_left _ h)
    have hnotT : m ∉ bad T := fun h => hnot (Finset.mem_union_right _ h)
    have hS : F S m r = R m r := by
      by_contra hne
      exact hnotS (Finset.mem_filter.mpr ⟨hmM, r, hr, hne⟩)
    have hT : F T m r = R m r := by
      by_contra hne
      exact hnotT (Finset.mem_filter.mpr ⟨hmM, r, hr, hne⟩)
    exact hS.trans hT.symm
  have hKdvd : ∀ m ∈ K, (((Polynomial.X : Polynomial ℚ) - 1) ^ 2 * (q m) ^ 2) ∣ Q := by
    intro m hm
    have hm2 : 2 ≤ m := hM2 m (hKM hm)
    have hsq := hpm18v_wd_sq_dvd_of_eq S T (by omega : 0 < m) (hKeq m hm)
    have hfac : (Polynomial.X : Polynomial ℚ) ^ m - 1 = (Polynomial.X - 1) * q m := by
      rw [mul_comm]; exact (geom_sum_mul Polynomial.X m).symm
    rw [hfac, mul_pow] at hsq
    exact hsq
  obtain ⟨m₀, hm₀⟩ := hKne
  have hX1sq_dvd : ((Polynomial.X : Polynomial ℚ) - 1) ^ 2 ∣ Q :=
    dvd_trans (dvd_mul_right _ _) (hKdvd m₀ hm₀)
  obtain ⟨G, hG⟩ := hX1sq_dvd
  have hX1sq_ne : ((Polynomial.X : Polynomial ℚ) - 1) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Polynomial.monic_X_sub_C (1 : ℚ)).ne_zero
  have hqsq_dvd_G : ∀ m ∈ K, (q m) ^ 2 ∣ G := by
    intro m hm
    obtain ⟨U, hU⟩ := hKdvd m hm
    refine ⟨U, ?_⟩
    apply mul_left_cancel₀ hX1sq_ne
    calc ((Polynomial.X : Polynomial ℚ) - 1) ^ 2 * G = Q := hG.symm
      _ = ((Polynomial.X : Polynomial ℚ) - 1) ^ 2 * (q m) ^ 2 * U := hU
      _ = ((Polynomial.X : Polynomial ℚ) - 1) ^ 2 * ((q m) ^ 2 * U) := by ring
  have hprod_dvd_G : (∏ m ∈ K, (q m) ^ 2) ∣ G := by
    refine hpm18v_wd_prod_dvd_of_coprime K (fun m => (q m) ^ 2) G ?_ hqsq_dvd_G
    intro a ha b hb hab
    exact (hpm18v_wd_geom_coprime (hMcop a (hKM ha) b (hKM hb) hab) (hM2 b (hKM hb))).pow
  set Dall : Polynomial ℚ := ((Polynomial.X : Polynomial ℚ) - 1) ^ 2 * ∏ m ∈ K, (q m) ^ 2
  have hDall_dvd : Dall ∣ Q := by
    obtain ⟨U, hU⟩ := hprod_dvd_G
    exact ⟨U, by rw [hG, hU]; ring⟩
  have hX1m : ((Polynomial.X : Polynomial ℚ) - 1).Monic := Polynomial.monic_X_sub_C 1
  have hX1sq_m : (((Polynomial.X : Polynomial ℚ) - 1) ^ 2).Monic := hX1m.pow 2
  have hX1sq_deg : (((Polynomial.X : Polynomial ℚ) - 1) ^ 2).natDegree = 2 := by
    have hdeg1 : ((Polynomial.X : Polynomial ℚ) - 1).natDegree = 1 := by
      simpa using Polynomial.natDegree_X_sub_C (1 : ℚ)
    rw [hX1m.natDegree_pow, hdeg1]
  have hqsq_m : ∀ m ∈ K, ((q m) ^ 2).Monic := fun m hm =>
    (hpm18v_wd_geom_monic_deg (m := m) (by have := hM2 m (hKM hm); omega)).1.pow 2
  have hqsq_deg : ∀ m ∈ K, ((q m) ^ 2).natDegree = 2 * (m - 1) := by
    intro m hm
    have hmd := hpm18v_wd_geom_monic_deg (m := m) (by have := hM2 m (hKM hm); omega)
    rw [hmd.1.natDegree_pow, hmd.2]
  have hprod_md := hpm18v_wd_prod_monic_deg K (fun m => (q m) ^ 2) hqsq_m
  have hDall_deg : Dall.natDegree = 2 * (1 + ∑ m ∈ K, (m - 1)) := by
    have h1 : Dall.natDegree =
        (((Polynomial.X : Polynomial ℚ) - 1) ^ 2).natDegree +
        (∏ m ∈ K, (q m) ^ 2).natDegree := hX1sq_m.natDegree_mul hprod_md.1
    rw [h1, hX1sq_deg, hprod_md.2, Finset.sum_congr rfl hqsq_deg, ← Finset.mul_sum]
    omega
  have hPcoeff : ∀ (A : Finset ℕ) (n : ℕ), (P A).coeff n = if n ∈ A then 1 else 0 := by
    intro A n
    rw [hpm18v_wd_coeff_finset_sum]
    have hterm : ∀ x ∈ A,
        ((Polynomial.X : Polynomial ℚ) ^ x).coeff n = if x = n then (1 : ℚ) else 0 := by
      intro x _
      rw [Polynomial.coeff_X_pow]
      by_cases h : x = n
      · subst h; simp
      · have h' : n ≠ x := fun h0 => h h0.symm
        simp [h, h']
    rw [Finset.sum_congr rfl hterm]
    exact Finset.sum_ite_eq' A n (fun _ => (1 : ℚ))
  have hQ0 : Q = 0 := by
    by_contra hne
    have hdeg_le : Dall.natDegree ≤ Q.natDegree := Polynomial.natDegree_le_of_dvd hDall_dvd hne
    have hW_le_Q : W ≤ Q.natDegree := hWle.trans (hDall_deg ▸ hdeg_le)
    have hnotS : Q.natDegree ∉ S := fun hmem => by
      have := Finset.mem_range.mp (hSW hmem); omega
    have hnotT : Q.natDegree ∉ T := fun hmem => by
      have := Finset.mem_range.mp (hTW hmem); omega
    have hcoeff0 : Q.coeff Q.natDegree = 0 := by
      rw [Polynomial.coeff_sub, hPcoeff S, hPcoeff T,
        ite_eq_right_of_eq_false _ _ (eq_false hnotS),
        ite_eq_right_of_eq_false _ _ (eq_false hnotT), sub_self]
    exact Polynomial.leadingCoeff_ne_zero.mpr hne hcoeff0
  have hPeq : P S = P T := sub_eq_zero.mp hQ0
  ext x
  have hc : (P S).coeff x = (P T).coeff x := congrArg (fun p => p.coeff x) hPeq
  rw [hPcoeff S x, hPcoeff T x] at hc
  by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T
  · simp [hxS, hxT]
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hxS),
        ite_eq_right_of_eq_false _ _ (eq_false hxT)] at hc
    exact False.elim (one_ne_zero hc)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hxS),
        ite_eq_left_of_eq_true _ _ (eq_true hxT)] at hc
    exact False.elim (one_ne_zero hc.symm)
  · simp [hxS, hxT]
