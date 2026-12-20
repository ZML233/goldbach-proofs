import Mathlib

theorem TT_resid : ∀ (J : ℕ) (x : ℝ), 0 < J → 0 ≤ x → x ≤ 1 →
    let c := fun i : ℕ => (Nat.choose (2*i) i : ℝ) / 4^i
    let t := 1-x^2
    let p := x * ∑ i ∈ Finset.range J, c i * t^i
    let a := 2*c J
    x ≤ p ∧ p ≤ 1 ∧ a*t^J ≤ 1-p^2 ∧ 1-p^2 ≤ (a+(1-a)*t)*t^J := by
  intro J x hJ hx0 hx1 c t p a
  have hrec : ∀ i : ℕ, ((i:ℝ)+1) * c (i+1) = ((i:ℝ) + 1/2) * c i := by
    intro i
    have h1 := Nat.succ_mul_centralBinom_succ i
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h1
    have h2 : ((i:ℝ)+1) * (Nat.choose (2*(i+1)) (i+1) : ℝ) = 2*(2*i+1) * (Nat.choose (2*i) i : ℝ) := by
      exact_mod_cast h1
    simp only [c]
    rw [pow_succ]
    field_simp
    linear_combination 2 * h2
  have cpos : ∀ i, 0 < c i := by
    intro i
    simp only [c]
    have : 0 < Nat.choose (2*i) i := Nat.choose_pos (by omega)
    positivity
  have c0 : c 0 = 1 := by simp [c]
  let S : ℝ → ℝ := fun s => ∑ i ∈ Finset.range J, c i * s^i
  let D : ℝ → ℝ := fun s => ∑ i ∈ Finset.range J, c i * ((i:ℝ) * s^(i-1))
  have I1 : ∀ s : ℝ, ∀ K : ℕ, (1 - s) * (∑ i ∈ Finset.range K, c i * ((i:ℝ) * s^(i-1))) =
      (∑ i ∈ Finset.range K, c i * s^i) / 2 - K * c K * s^(K-1) := by
    intro s K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
      have r := hrec K
      have hpow : (K:ℝ) * s^(K-1) * s = K * s^K := by
        rcases K with _ | K
        · simp
        · rw [Nat.add_sub_cancel, pow_succ]; push_cast; ring
      rw [Nat.add_sub_cancel]
      push_cast
      linear_combination (s^K) * r - (c K) * hpow
  have hS : ∀ s, HasDerivAt S (D s) s := by
    intro s
    apply HasDerivAt.fun_sum
    intro i _
    exact (hasDerivAt_pow i s).const_mul (c i)
  let w : ℕ → ℝ := fun i => 2 * J * c J * c i / ((J:ℝ) + i)
  let R : ℝ → ℝ := fun s => ∑ i ∈ Finset.range J, w i * s^(J+i)
  have hR : ∀ s, HasDerivAt R (∑ i ∈ Finset.range J, w i * (((J+i : ℕ):ℝ) * s^(J+i-1))) s := by
    intro s
    apply HasDerivAt.fun_sum
    intro i _
    exact (hasDerivAt_pow (J+i) s).const_mul (w i)
  let f : ℝ → ℝ := fun s => (1 - (1 - s) * (S s)^2) - R s
  have hf : ∀ s, HasDerivAt f 0 s := by
    intro s
    have h1 : HasDerivAt (fun s => (1 - (1 - s) * (S s)^2) - R s)
        ((0 - ((0 - 1) * (S s)^2 + (1 - s) * (2 * S s * D s))) -
          ∑ i ∈ Finset.range J, w i * (((J+i : ℕ):ℝ) * s^(J+i-1))) s := by
      have hsq : HasDerivAt (fun s => (S s)^2) (2 * S s * D s) s := by
        convert (hS s).fun_pow 2 using 1
        norm_num <;> ring
      exact ((hasDerivAt_const s (1:ℝ)).sub (((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)).mul hsq)).sub (hR s)
    convert h1 using 1
    have key := I1 s J
    have e1 : (1 - s) * (2 * S s * D s) = 2 * S s * ((1 - s) * D s) := by ring
    rw [e1]
    simp only [S, D] at key ⊢
    rw [key]
    have e2 : ∑ i ∈ Finset.range J, w i * (((J+i : ℕ):ℝ) * s^(J+i-1)) =
        2 * J * c J * s^(J-1) * ∑ i ∈ Finset.range J, c i * s^i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [w]
      have hJi : ((J:ℝ) + i) ≠ 0 := by positivity
      rw [show J + i - 1 = (J - 1) + i by omega, pow_add]
      push_cast
      field_simp
    rw [e2]
    ring
  have fconst : ∀ s, f s = f 0 := by
    intro s
    have hd : Differentiable ℝ f := fun s => (hf s).differentiableAt
    exact is_const_of_deriv_eq_zero hd (fun s => (hf s).deriv) s 0
  have f0 : f 0 = 0 := by
    simp only [f, S, R]
    have hS0 : ∑ i ∈ Finset.range J, c i * (0:ℝ)^i = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [c0]
      · intro i _ hi; simp [zero_pow hi]
      · intro h; exact absurd (Finset.mem_range.mpr hJ) h
    have hR0 : ∑ i ∈ Finset.range J, w i * (0:ℝ)^(J+i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [zero_pow (by omega), mul_zero]
    rw [hS0, hR0]
    ring
  have iden : ∀ s, 1 - (1 - s) * (S s)^2 = R s := by
    intro s
    have := fconst s
    rw [f0] at this
    simp only [f] at this
    linarith
  -- now the bounds
  have ht0 : 0 ≤ t := by simp only [t]; nlinarith
  have ht1 : t ≤ 1 := by simp only [t]; nlinarith
  have hp : p = x * S t := rfl
  have hE : 1 - p^2 = R t := by
    rw [← iden t, hp]
    have : 1 - t = x^2 := by simp only [t]; ring
    rw [this]; ring
  have hR1 : R 1 = 1 := by rw [← iden 1]; ring
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    simp only [w]
    have := cpos J
    have := cpos i
    positivity
  have hw0 : w 0 = a := by
    simp only [w, a]
    have : (J:ℝ) ≠ 0 := by positivity
    field_simp
    simp [c0, mul_comm]
  have hRsplit : ∀ s, R s = s^J * (w 0 + ∑ i ∈ Finset.range J with 1 ≤ i, w i * s^i) := by
    intro s
    simp only [R]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range J) (fun i => 1 ≤ i)]
    have : (Finset.range J).filter (fun i => ¬ 1 ≤ i) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · intro h; omega
      · intro h; omega
    rw [this, Finset.sum_singleton, mul_add, Finset.mul_sum]
    simp only [add_zero, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i _
      rw [pow_add]; ring
  have hS1 : 1 ≤ S t := by
    simp only [S]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hJ)]
    simp only [c0, pow_zero, mul_one]
    have : 0 ≤ ∑ i ∈ (Finset.range J).erase 0, c i * t^i := by
      apply Finset.sum_nonneg
      intro i _
      have := cpos i
      positivity
    linarith
  have hlow : a * t^J ≤ 1 - p^2 := by
    rw [hE, hRsplit, ← hw0]
    have : 0 ≤ ∑ i ∈ Finset.range J with 1 ≤ i, w i * t^i := by
      apply Finset.sum_nonneg; intro i _; have := hw i; positivity
    have : 0 ≤ t^J := by positivity
    nlinarith
  have hpx : x ≤ p := by rw [hp]; nlinarith
  have hp1 : p ≤ 1 := by
    have : 0 ≤ a * t^J := by
      have := cpos J
      simp only [a]; positivity
    nlinarith
  refine ⟨hpx, hp1, hlow, ?_⟩
  rw [hE, hRsplit]
  have hR1' := hR1
  rw [hRsplit] at hR1'
  simp only [one_pow, mul_one, one_mul] at hR1'
  have hle : ∑ i ∈ Finset.range J with 1 ≤ i, w i * t^i ≤ t * ∑ i ∈ Finset.range J with 1 ≤ i, w i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_filter] at hi
    have : t^i ≤ t := by
      calc t^i ≤ t^1 := pow_le_pow_of_le_one ht0 ht1 hi.2
        _ = t := pow_one t
    have := hw i
    nlinarith
  rw [← hw0]
  have : 0 ≤ t^J := by positivity
  have e : ∑ i ∈ Finset.range J with 1 ≤ i, w i = 1 - w 0 := by linarith
  rw [e] at hle
  nlinarith

theorem Conjectures.Goldbach.Hpz69mParity : (by
  classical
  exact
    ∀ (n J B P : ℕ) (S : Finset (Fin n)) (e : Fin n → Fin n)
      (x : Fin n → ℝ) (d y ε : ℝ),
      0 < J → 0 < d → d ≤ 1 → 0 ≤ ε →
      (∀ i ∈ S, e i ∈ S ∧ e (e i) = i ∧ x (e i) = -x i) →
      (∀ i ∈ Sᶜ, d ≤ x i ∧ x i ≤ 1) → B = (Sᶜ : Finset (Fin n)).card + 2*P →
      let c := fun i : ℕ => (Nat.choose (2*i) i : ℝ) / 4^i
      let p := fun u : ℝ => u * ∑ i ∈ Finset.range J, c i * (1-u^2)^i
      let t := 1-d^2
      let L := 1 - (2*c J+(1-2*c J)*t)*t^J/(1+d)
      |y - ∑ i, p (x i)| ≤ ε → 2*ε + (1-L)*B < 2 →
      (∀ k : ℕ, (2*k ≤ B ∧ L*((B : ℝ)-2*k)-ε ≤ y ∧ y ≤ (B : ℝ)-2*k+ε) ↔ k = P)) := by
  intro n J B P S e x d y ε hJ hd hd1 hε hS hSc hB c p t L hy hBε
  have pb : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u ≤ p u ∧ p u ≤ 1 ∧
      1 - (p u)^2 ≤ (2*c J + (1 - 2*c J)*(1-u^2))*(1-u^2)^J := by
    intro u h0 h1
    obtain ⟨r1, r2, _, r4⟩ := TT_resid J u hJ h0 h1
    exact ⟨r1, r2, r4⟩
  have codd : ∀ u, p (-u) = - p u := by
    intro u
    simp only [p]
    rw [neg_sq]
    ring
  have hrec : ∀ i : ℕ, ((i:ℝ)+1) * c (i+1) = ((i:ℝ) + 1/2) * c i := by
    intro i
    have h1 := Nat.succ_mul_centralBinom_succ i
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h1
    have h2 : ((i:ℝ)+1) * (Nat.choose (2*(i+1)) (i+1) : ℝ) = 2*(2*i+1) * (Nat.choose (2*i) i : ℝ) := by
      exact_mod_cast h1
    simp only [c]
    rw [pow_succ]
    field_simp
    linear_combination 2 * h2
  have cpos : ∀ i, 0 < c i := by
    intro i
    simp only [c]
    have : 0 < Nat.choose (2*i) i := Nat.choose_pos (by omega)
    positivity
  have chalf : ∀ i, c (i+1) ≤ 1/2 := by
    intro i
    induction i with
    | zero =>
      have := hrec 0
      simp only [CharP.cast_eq_zero, zero_add, one_mul] at this
      rw [this]
      simp [c]
    | succ i ih =>
      have h := hrec (i+1)
      push_cast at h
      have := cpos (i+1)
      have hle : c (i+1+1) ≤ c (i+1) := by
        have hpos : (0:ℝ) < (i:ℝ) + 1 + 1 := by positivity
        nlinarith
      linarith
  have ha1 : 2 * c J ≤ 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, J = j + 1 := ⟨J - 1, by omega⟩
    have := chalf j
    linarith
  have ha0 : 0 ≤ 2 * c J := by have := cpos J; linarith
  set a := 2 * c J with ha
  have ht0 : 0 ≤ t := by simp only [t]; nlinarith
  have ht1 : t ≤ 1 := by simp only [t]; nlinarith
  set Q := (a + (1 - a) * t) * t^J with hQ
  have hQ0 : 0 ≤ Q := by
    have : 0 ≤ a + (1 - a) * t := by nlinarith
    positivity
  have hL1 : L ≤ 1 := by
    have : 0 ≤ Q / (1 + d) := by positivity
    show 1 - Q / (1 + d) ≤ 1
    linarith
  -- bounds on Sᶜ
  have bnd : ∀ i ∈ Sᶜ, L ≤ p (x i) ∧ p (x i) ≤ 1 := by
    intro i hi
    obtain ⟨hdx, hx1⟩ := hSc i hi
    have hx0 : 0 ≤ x i := by linarith
    obtain ⟨r1, r2, r4⟩ := pb (x i) hx0 hx1
    refine ⟨?_, r2⟩
    have hs0 : 0 ≤ 1 - (x i)^2 := by nlinarith
    have hst : 1 - (x i)^2 ≤ t := by simp only [t]; nlinarith
    have mono : (a + (1-a)*(1 - (x i)^2)) * (1 - (x i)^2)^J ≤ Q := by
      have h1 : (1 - (x i)^2)^J ≤ t^J := pow_le_pow_left₀ hs0 hst J
      have h2 : a + (1-a)*(1 - (x i)^2) ≤ a + (1-a)*t := by nlinarith
      have h3 : 0 ≤ a + (1-a)*(1 - (x i)^2) := by nlinarith
      have h4 : 0 ≤ (1 - (x i)^2)^J := by positivity
      calc (a + (1-a)*(1 - (x i)^2)) * (1 - (x i)^2)^J ≤ (a + (1-a)*t) * (1 - (x i)^2)^J := by
            exact mul_le_mul_of_nonneg_right h2 h4
        _ ≤ (a + (1-a)*t) * t^J := by
            apply mul_le_mul_of_nonneg_left h1; linarith
    have hpd : d ≤ p (x i) := le_trans hdx r1
    have key : (1 - p (x i)) * (1 + d) ≤ Q := by
      have : (1 - p (x i)) * (1 + d) ≤ (1 - p (x i)) * (1 + p (x i)) := by
        apply mul_le_mul_of_nonneg_left (by linarith); linarith
      nlinarith
    show 1 - Q / (1 + d) ≤ p (x i)
    have h1d : 0 < 1 + d := by linarith
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h1d]
    linarith
  -- sum over S vanishes
  have hSzero : ∑ i ∈ S, p (x i) = 0 := by
    apply Finset.sum_involution (fun i _ => e i)
    · intro i hi
      rw [(hS i hi).2.2, codd]; ring
    · intro i hi hne heq
      apply hne
      have h1 := (hS i hi).2.2
      rw [heq] at h1
      have : x i = 0 := by linarith
      rw [this]
      simp [p]
    · intro i hi; exact (hS i hi).1
    · intro i hi; exact (hS i hi).2.1
  have hsum : ∑ i, p (x i) = ∑ i ∈ Sᶜ, p (x i) := by
    rw [← Finset.sum_add_sum_compl S, hSzero, zero_add]
  set N := (Sᶜ : Finset (Fin n)).card with hN
  have hlo : L * N ≤ ∑ i ∈ Sᶜ, p (x i) := by
    have := Finset.card_nsmul_le_sum Sᶜ (fun i => p (x i)) L (fun i hi => (bnd i hi).1)
    rw [nsmul_eq_mul] at this
    linarith
  have hhi : ∑ i ∈ Sᶜ, p (x i) ≤ N := by
    have := Finset.sum_le_card_nsmul Sᶜ (fun i => p (x i)) 1 (fun i hi => (bnd i hi).2)
    rw [nsmul_eq_mul, mul_one] at this
    exact this
  rw [hsum, abs_le] at hy
  obtain ⟨hy1, hy2⟩ := hy
  have hBr : (B:ℝ) = N + 2 * P := by rw [hB]; push_cast; ring
  intro k
  constructor
  · rintro ⟨hk, hk1, hk2⟩
    rcases lt_trichotomy k P with hlt | heq | hgt
    · exfalso
      have hkr : (k:ℝ) + 1 ≤ P := by exact_mod_cast hlt
      have hB2 : (N:ℝ) + 2 ≤ B := by rw [hBr]; linarith
      have hN0 : (0:ℝ) ≤ N := by positivity
      have hm : (1 - L) * 2 ≤ (1 - L) * B :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hLpos : 0 < L := by linarith
      have h1 : L * ((N:ℝ) + 2) ≤ L * ((B:ℝ) - 2 * k) := by
        apply mul_le_mul_of_nonneg_left _ hLpos.le
        rw [hBr]; linarith
      have hm2 : (1 - L) * ((N:ℝ) + 2) ≤ (1 - L) * B :=
        mul_le_mul_of_nonneg_left hB2 (by linarith)
      linarith
    · exact heq
    · exfalso
      have hkr : (P:ℝ) + 1 ≤ k := by exact_mod_cast hgt
      have hN0 : (0:ℝ) ≤ N := by positivity
      have hP0 : (0:ℝ) ≤ P := by positivity
      have hBN : (N:ℝ) ≤ B := by rw [hBr]; linarith
      have h1 : (1 - L) * N ≤ (1 - L) * B := mul_le_mul_of_nonneg_left hBN (by linarith)
      have h2 : (B:ℝ) - 2 * k ≤ N - 2 := by rw [hBr]; linarith
      linarith
  · rintro rfl
    refine ⟨by omega, ?_, ?_⟩
    · have : (B:ℝ) - 2 * k = N := by rw [hBr]; ring
      rw [this]; linarith
    · have : (B:ℝ) - 2 * k = N := by rw [hBr]; ring
      rw [this]; linarith
