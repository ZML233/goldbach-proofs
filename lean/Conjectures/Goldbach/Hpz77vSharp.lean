import Mathlib

private noncomputable def score77 (q : ℕ) : ℤ := by
  classical
  exact
    let P := q.primeFactors
    let D := P ×ˢ P
    let X := (D.filter fun t => t.1^3 ≤ q ∧ q < t.2^3 ∧ t.2^2 ≤ q).card
    let B := D.filter fun t => t.1 ≤ t.2 ∧ t.1*t.2 ∣ q ∧ (t.1*t.2)^2 ≤ q
    let V := (P.filter fun p => p^2 ≤ q).card
    let H := (B.filter fun t => t.1 < t.2).card
    let J := (D.filter fun t => t.1^2*t.2 ∣ q ∧ t.1^4 < q ∧ (t.1*t.2)^2 < q).card
    (1:ℤ) + H + X + J - V

private lemma card_filter_eq_sum {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (s.filter P).card = ∑ x ∈ s, if P x then 1 else 0 := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

private lemma card_filter_prod_eq_sum {α β : Type*} (s : Finset α) (t : Finset β)
    (P : α × β → Prop) [DecidablePred P] :
    ((s ×ˢ t).filter P).card = ∑ x ∈ s, ∑ y ∈ t, if P (x, y) then 1 else 0 := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

private lemma primeFactors_eq_toFinset {q : ℕ} (hq : q ≠ 0) :
    q.primeFactors = q.primeFactorsList.toFinset := by
  ext p
  rw [Nat.mem_primeFactors, List.mem_toFinset, Nat.mem_primeFactorsList hq]
  exact ⟨fun ⟨hp, hd, _⟩ => ⟨hp, hd⟩, fun ⟨hp, hd⟩ => ⟨hp, hd, hq⟩⟩

private lemma score77_as_sums (q : ℕ) :
    score77 q = by
      classical
      exact
        (1 : ℤ)
        + ((∑ u ∈ q.primeFactors, ∑ v ∈ q.primeFactors,
              if u < v ∧ (u * v) ^ 2 ≤ q then (1 : ℕ) else 0 : ℕ) : ℤ)
        + ((∑ p ∈ q.primeFactors, if p ^ 3 ≤ q then (1 : ℕ) else 0 : ℕ) : ℤ) *
            ((∑ p ∈ q.primeFactors, if q < p ^ 3 ∧ p ^ 2 ≤ q then (1 : ℕ) else 0 : ℕ) : ℤ)
        + ((∑ u ∈ q.primeFactors, ∑ v ∈ q.primeFactors,
              if u ^ 2 * v ∣ q ∧ u ^ 4 < q ∧ (u * v) ^ 2 < q then (1 : ℕ) else 0 : ℕ) : ℤ)
        - ((∑ p ∈ q.primeFactors, if p ^ 2 ≤ q then (1 : ℕ) else 0 : ℕ) : ℤ) := by
  classical
  unfold score77
  dsimp only
  have hH :
      (((q.primeFactors ×ˢ q.primeFactors).filter fun t =>
          t.1 ≤ t.2 ∧ t.1 * t.2 ∣ q ∧ (t.1 * t.2) ^ 2 ≤ q).filter fun t => t.1 < t.2) =
      (q.primeFactors ×ˢ q.primeFactors).filter fun t => t.1 < t.2 ∧ (t.1 * t.2) ^ 2 ≤ q := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨hu, hv⟩, _, _, hsq⟩, hlt⟩
      exact ⟨⟨hu, hv⟩, hlt, hsq⟩
    · rintro ⟨⟨hu, hv⟩, hlt, hsq⟩
      have huP := Nat.mem_primeFactors.mp hu
      have hvP := Nat.mem_primeFactors.mp hv
      have hcop : Nat.Coprime u v := (Nat.coprime_primes huP.1 hvP.1).mpr (Nat.ne_of_lt hlt)
      exact ⟨⟨⟨hu, hv⟩, Nat.le_of_lt hlt, hcop.mul_dvd_of_dvd_of_dvd huP.2.1 hvP.2.1, hsq⟩, hlt⟩
  have hX :
      ((q.primeFactors ×ˢ q.primeFactors).filter fun t =>
          t.1 ^ 3 ≤ q ∧ q < t.2 ^ 3 ∧ t.2 ^ 2 ≤ q) =
      (q.primeFactors.filter fun p => p ^ 3 ≤ q) ×ˢ
        (q.primeFactors.filter fun p => q < p ^ 3 ∧ p ^ 2 ≤ q) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    tauto
  have hHcard :
      ((((q.primeFactors ×ˢ q.primeFactors).filter fun t =>
          t.1 ≤ t.2 ∧ t.1 * t.2 ∣ q ∧ (t.1 * t.2) ^ 2 ≤ q).filter fun t => t.1 < t.2).card) =
      ∑ u ∈ q.primeFactors, ∑ v ∈ q.primeFactors, if u < v ∧ (u * v) ^ 2 ≤ q then 1 else 0 := by
    have h1 :
        (((q.primeFactors ×ˢ q.primeFactors).filter fun t =>
          t.1 ≤ t.2 ∧ t.1 * t.2 ∣ q ∧ (t.1 * t.2) ^ 2 ≤ q).filter fun t => t.1 < t.2).card =
        ((q.primeFactors ×ˢ q.primeFactors).filter fun t =>
          t.1 < t.2 ∧ (t.1 * t.2) ^ 2 ≤ q).card := by
      convert congrArg Finset.card hH
    rw [h1]
    exact card_filter_prod_eq_sum q.primeFactors q.primeFactors (fun t => t.1 < t.2 ∧ (t.1 * t.2) ^ 2 ≤ q)
  have hXcard :
      (((q.primeFactors ×ˢ q.primeFactors).filter fun t =>
          t.1 ^ 3 ≤ q ∧ q < t.2 ^ 3 ∧ t.2 ^ 2 ≤ q).card : ℤ) =
      ((∑ p ∈ q.primeFactors, if p ^ 3 ≤ q then 1 else 0 : ℕ) : ℤ) *
        ((∑ p ∈ q.primeFactors, if q < p ^ 3 ∧ p ^ 2 ≤ q then 1 else 0 : ℕ) : ℤ) := by
    have h1 :
        (((q.primeFactors ×ˢ q.primeFactors).filter fun t =>
            t.1 ^ 3 ≤ q ∧ q < t.2 ^ 3 ∧ t.2 ^ 2 ≤ q).card) =
        (∑ p ∈ q.primeFactors, if p ^ 3 ≤ q then 1 else 0) *
          (∑ p ∈ q.primeFactors, if q < p ^ 3 ∧ p ^ 2 ≤ q then 1 else 0) := by
      rw [← card_filter_eq_sum, ← card_filter_eq_sum, ← Finset.card_product]
      convert congrArg Finset.card hX
    exact_mod_cast h1
  have hJcard :
      (((q.primeFactors ×ˢ q.primeFactors).filter fun t =>
          t.1 ^ 2 * t.2 ∣ q ∧ t.1 ^ 4 < q ∧ (t.1 * t.2) ^ 2 < q).card) =
      ∑ u ∈ q.primeFactors, ∑ v ∈ q.primeFactors,
        if u ^ 2 * v ∣ q ∧ u ^ 4 < q ∧ (u * v) ^ 2 < q then 1 else 0 := by
    convert card_filter_prod_eq_sum q.primeFactors q.primeFactors
      (fun t => t.1 ^ 2 * t.2 ∣ q ∧ t.1 ^ 4 < q ∧ (t.1 * t.2) ^ 2 < q)
  have hVcard :
      ((q.primeFactors.filter fun p => p ^ 2 ≤ q).card) =
      ∑ p ∈ q.primeFactors, if p ^ 2 ≤ q then 1 else 0 := by
    convert card_filter_eq_sum q.primeFactors (fun p => p ^ 2 ≤ q)
  rw [hHcard, hXcard, hJcard, hVcard]

private lemma prime_sq_mul_dvd_iff {q p r : ℕ} (hq : q ≠ 0) (hp : Nat.Prime p) (hr : Nat.Prime r) :
    p ^ 2 * r ∣ q ↔
      (p = r ∧ 3 ≤ q.factorization p) ∨ (p ≠ r ∧ 2 ≤ q.factorization p ∧ 1 ≤ q.factorization r) := by
  by_cases hpr : p = r
  · subst hpr
    have h3 : p ^ 2 * p = p ^ 3 := by ring
    rw [h3, hp.pow_dvd_iff_le_factorization hq]
    simp
  · have hcop : Nat.Coprime (p ^ 2) r := ((Nat.coprime_primes hp hr).mpr hpr).pow_left 2
    have hmul : p ^ 2 * r ∣ q ↔ p ^ 2 ∣ q ∧ r ∣ q :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
       fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
    have hr1 : r ∣ q ↔ 1 ≤ q.factorization r := by
      simpa using (hr.pow_dvd_iff_le_factorization (k := 1) hq)
    rw [hmul, hp.pow_dvd_iff_le_factorization hq, hr1]
    simp [hpr]

private lemma pow_len_le_prod {p : ℕ} :
    ∀ L : List ℕ, (∀ x ∈ L, p ≤ x) → p ^ L.length ≤ L.prod
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h x (by simp)) (pow_len_le_prod xs (fun y hy => h y (by simp [hy])))

private lemma sq_le_mul_iff {x y : ℕ} (hx : 0 < x) : x ^ 2 ≤ x * y ↔ x ≤ y := by
  rw [sq]
  exact Nat.mul_le_mul_left_iff hx

private lemma sq_lt_mul_iff {x y : ℕ} (hx : 0 < x) : x ^ 2 < x * y ↔ x < y := by
  rw [sq]
  exact Nat.mul_lt_mul_left hx

private lemma sum_pair {α β : Type*} [AddCommMonoid β] [DecidableEq α]
    {a b : α} (hab : a ≠ b) (f : α → β) :
    ∑ x ∈ ({a, b} : Finset α), f x = f a + f b := by
  rw [Finset.sum_pair hab]

private lemma sum_triple {α β : Type*} [AddCommMonoid β] [DecidableEq α]
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : α → β) :
    ∑ x ∈ ({a, b, c} : Finset α), f x = f a + f b + f c := by
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]

private lemma sum_quad {α β : Type*} [AddCommMonoid β] [DecidableEq α]
    {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (f : α → β) :
    ∑ x ∈ ({a, b, c, d} : Finset α), f x = f a + f b + f c + f d := by
  rw [Finset.sum_insert (by simp [hab, hac, had]),
    Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_pair hcd]
  abel

private lemma score77_prime {a : ℕ} (ha : Nat.Prime a) : score77 a = 1 := by
  classical
  have ha2 : 2 ≤ a := ha.two_le
  rw [score77_as_sums, ha.primeFactors]
  simp only [Finset.sum_singleton]
  have h3 : ¬ (a ^ 2 * a ∣ a ∧ a ^ 4 < a ∧ (a * a) ^ 2 < a) := by
    intro ⟨_, h4, _⟩
    have : a ^ 2 ≤ a ^ 4 := Nat.pow_le_pow_right ha.pos (by norm_num)
    nlinarith
  have h4 : ¬ (a ^ 2 ≤ a) := by nlinarith
  simp [h3, h4]

private lemma score77_sq {a : ℕ} (ha : Nat.Prime a) : score77 (a * a) = 0 := by
  classical
  have ha2 : 2 ≤ a := ha.two_le
  have hP : (a * a).primeFactors = {a} := by
    rw [Nat.primeFactors_mul ha.ne_zero ha.ne_zero, ha.primeFactors]; simp
  rw [score77_as_sums, hP]
  simp only [Finset.sum_singleton]
  have h2 : ¬ (a ^ 3 ≤ a * a) := by
    intro h
    have h3 : a ^ 3 = a * a * a := by ring
    nlinarith
  have h3 : ¬ (a ^ 2 * a ∣ a * a ∧ a ^ 4 < a * a ∧ (a * a) ^ 2 < a * a) := by
    intro ⟨_, h4, _⟩
    have h4eq : a ^ 4 = (a * a) * (a * a) := by ring
    nlinarith
  have h4 : a ^ 2 ≤ a * a := by rw [sq]
  simp [h2, h3, h4]

private lemma score77_pq {a b : ℕ} (ha : Nat.Prime a) (hb : Nat.Prime b) (hab : a < b) :
    score77 (a * b) = 0 := by
  classical
  have ha2 : 2 ≤ a := ha.two_le
  have hb2 : 2 ≤ b := hb.two_le
  have hne : a ≠ b := Nat.ne_of_lt hab
  have hq0 : a * b ≠ 0 := mul_ne_zero ha.ne_zero hb.ne_zero
  have hP : (a * b).primeFactors = {a, b} := by
    rw [Nat.primeFactors_mul ha.ne_zero hb.ne_zero, ha.primeFactors, hb.primeFactors]
    ext p; simp
  have hfac : ∀ p, (a * b).factorization p = (if a = p then 1 else 0) + (if b = p then 1 else 0) := by
    intro p
    rw [Nat.factorization_mul ha.ne_zero hb.ne_zero, Finsupp.add_apply, ha.factorization,
      hb.factorization, Finsupp.single_apply, Finsupp.single_apply]
  rw [score77_as_sums, hP]
  simp only [sum_pair hne]
  have hH2 : ¬ (a < b ∧ (a * b) ^ 2 ≤ a * b) := by
    intro ⟨_, h⟩
    have h4 : 4 ≤ a * b := by nlinarith
    nlinarith
  have hH3 : ¬ (b < a ∧ (b * a) ^ 2 ≤ a * b) := by omega
  have hX1b : ¬ (b ^ 3 ≤ a * b) := by
    intro h
    have h1 : b ^ 3 = b * b * b := by ring
    have h2 : a * b < b * b := Nat.mul_lt_mul_of_pos_right hab hb.pos
    nlinarith
  have hJ : ∀ u ∈ ({a, b} : Finset ℕ), ∀ v ∈ ({a, b} : Finset ℕ),
      ¬ (u ^ 2 * v ∣ a * b ∧ u ^ 4 < a * b ∧ (u * v) ^ 2 < a * b) := by
    intro u hu v hv ⟨hdvd, _, _⟩
    have huP : Nat.Prime u := by simp at hu; rcases hu with rfl | rfl <;> assumption
    have hvP : Nat.Prime v := by simp at hv; rcases hv with rfl | rfl <;> assumption
    rw [prime_sq_mul_dvd_iff hq0 huP hvP] at hdvd
    have hf1 : (a * b).factorization u ≤ 1 := by
      rw [hfac]; simp at hu; rcases hu with rfl | rfl <;> simp [hne, hne.symm]
    rcases hdvd with ⟨_, h3⟩ | ⟨_, h2, _⟩ <;> omega
  have hVa : a ^ 2 ≤ a * b := by rw [sq]; exact Nat.mul_le_mul_left a (Nat.le_of_lt hab)
  have hVb : ¬ (b ^ 2 ≤ a * b) := by
    intro h; rw [sq] at h; have := Nat.le_of_mul_le_mul_right h hb.pos; omega
  by_cases h3 : a ^ 3 ≤ a * b
  · have h3not : ¬ (a * b < a ^ 3) := by omega
    simp [hH2, hH3, hX1b, hVa, hVb, h3, h3not,
      hJ a (by simp) a (by simp), hJ a (by simp) b (by simp),
      hJ b (by simp) a (by simp), hJ b (by simp) b (by simp)]
  · simp [hH2, hH3, hX1b, hVa, hVb, h3,
      hJ a (by simp) a (by simp), hJ a (by simp) b (by simp),
      hJ b (by simp) a (by simp), hJ b (by simp) b (by simp)]

private lemma score77_cube {a : ℕ} (ha : Nat.Prime a) : score77 (a * a * a) = 0 := by
  classical
  have ha2 : 2 ≤ a := ha.two_le
  have hP : (a * a * a).primeFactors = {a} := by
    rw [Nat.primeFactors_mul (mul_ne_zero ha.ne_zero ha.ne_zero) ha.ne_zero,
      Nat.primeFactors_mul ha.ne_zero ha.ne_zero, ha.primeFactors]; simp
  rw [score77_as_sums, hP]
  simp only [Finset.sum_singleton]
  have h2 : ¬ (a * a * a < a ^ 3) := by
    intro h
    have h3 : a ^ 3 = a * a * a := by ring
    omega
  have h3 : ¬ (a ^ 2 * a ∣ a * a * a ∧ a ^ 4 < a * a * a ∧ (a * a) ^ 2 < a * a * a) := by
    intro ⟨_, h4, _⟩
    have h4eq : a ^ 4 = a * a * a * a := by ring
    nlinarith [mul_pos ha.pos ha.pos]
  have h4 : a ^ 2 ≤ a * a * a := by
    have : a ^ 2 = a * a := by ring
    nlinarith [mul_pos ha.pos ha.pos]
  simp [h2, h3, h4]

private lemma score77_p2q {a c : ℕ} (ha : Nat.Prime a) (hc : Nat.Prime c) (hac : a < c) :
    score77 (a * a * c) = 0 := by
  classical
  have ha2 : 2 ≤ a := ha.two_le
  have hc2 : 2 ≤ c := hc.two_le
  have hne : a ≠ c := Nat.ne_of_lt hac
  have hq0 : a * a * c ≠ 0 := mul_ne_zero (mul_ne_zero ha.ne_zero ha.ne_zero) hc.ne_zero
  have hP : (a * a * c).primeFactors = {a, c} := by
    rw [Nat.primeFactors_mul (mul_ne_zero ha.ne_zero ha.ne_zero) hc.ne_zero,
      Nat.primeFactors_mul ha.ne_zero ha.ne_zero, ha.primeFactors, hc.primeFactors]
    ext p; simp
  have hfac : ∀ p, (a * a * c).factorization p =
      (if a = p then 1 else 0) + (if a = p then 1 else 0) + (if c = p then 1 else 0) := by
    intro p
    rw [Nat.factorization_mul (mul_ne_zero ha.ne_zero ha.ne_zero) hc.ne_zero,
      Nat.factorization_mul ha.ne_zero ha.ne_zero, Finsupp.add_apply, Finsupp.add_apply,
      ha.factorization, hc.factorization, Finsupp.single_apply, Finsupp.single_apply]
  rw [score77_as_sums, hP]
  simp only [sum_pair hne]
  have hH1 : ¬ (a < a ∧ (a * a) ^ 2 ≤ a * a * c) := by omega
  have hH2 : ¬ (a < c ∧ (a * c) ^ 2 ≤ a * a * c) := by
    intro ⟨_, h⟩
    have h1 : (a * c) ^ 2 = (a * a * c) * c := by ring
    rw [h1] at h
    have : c ≤ 1 := by
      have hpos : 0 < a * a * c := Nat.pos_of_ne_zero hq0
      have := Nat.le_of_mul_le_mul_left (by simpa using h : (a * a * c) * c ≤ (a * a * c) * 1) hpos
      exact this
    omega
  have hH3 : ¬ (c < a ∧ (c * a) ^ 2 ≤ a * a * c) := by omega
  have hH4 : ¬ (c < c ∧ (c * c) ^ 2 ≤ a * a * c) := by omega
  have hJaa : ¬ (a ^ 2 * a ∣ a * a * c ∧ a ^ 4 < a * a * c ∧ (a * a) ^ 2 < a * a * c) := by
    intro ⟨hdvd, _, _⟩
    rw [prime_sq_mul_dvd_iff hq0 ha ha] at hdvd
    rcases hdvd with ⟨_, h3⟩ | ⟨h, _⟩
    · rw [hfac] at h3; simp [hne.symm] at h3
    · exact h rfl
  have hJac : ¬ (a ^ 2 * c ∣ a * a * c ∧ a ^ 4 < a * a * c ∧ (a * c) ^ 2 < a * a * c) := by
    intro ⟨_, _, h⟩
    have h1 : (a * c) ^ 2 = (a * a * c) * c := by ring
    have hpos : 0 < a * a * c := Nat.pos_of_ne_zero hq0
    nlinarith
  have hJca : ¬ (c ^ 2 * a ∣ a * a * c ∧ c ^ 4 < a * a * c ∧ (c * a) ^ 2 < a * a * c) := by
    intro ⟨_, _, h⟩
    have h1 : (c * a) ^ 2 = (a * a * c) * c := by ring
    have hpos : 0 < a * a * c := Nat.pos_of_ne_zero hq0
    nlinarith
  have hJcc : ¬ (c ^ 2 * c ∣ a * a * c ∧ c ^ 4 < a * a * c ∧ (c * c) ^ 2 < a * a * c) := by
    intro ⟨hdvd, _, _⟩
    rw [prime_sq_mul_dvd_iff hq0 hc hc] at hdvd
    rcases hdvd with ⟨_, h3⟩ | ⟨h, _⟩
    · rw [hfac] at h3; simp [hne] at h3
    · exact h rfl
  have ha3 : a ^ 3 ≤ a * a * c := by
    have : a ^ 3 = a * a * a := by ring
    rw [this]; exact Nat.mul_le_mul_left (a * a) (Nat.le_of_lt hac)
  have ha3_not_lt : ¬ (a * a * c < a ^ 3) := by omega
  have hc3_gt : a * a * c < c ^ 3 := by
    have h1 : c ^ 3 = c * c * c := by ring
    have h2 : a * a < c * c := Nat.mul_lt_mul'' hac hac
    rw [h1]; exact Nat.mul_lt_mul_of_pos_right h2 hc.pos
  have hc3_not_le : ¬ (c ^ 3 ≤ a * a * c) := by omega
  have hVa : a ^ 2 ≤ a * a * c := by
    rw [sq]; exact Nat.le_mul_of_pos_right (a * a) hc.pos
  by_cases hc2_le : c ^ 2 ≤ a * a * c
  · simp [hH2, hH3, hJaa, hJac, hJca, hJcc, ha3, ha3_not_lt, hc3_gt, hc3_not_le, hVa, hc2_le]
  · simp [hH2, hH3, hJaa, hJac, hJca, hJcc, ha3, ha3_not_lt, hc3_not_le, hVa, hc2_le]

private lemma score77_pq2 {a b : ℕ} (ha : Nat.Prime a) (hb : Nat.Prime b) (hab : a < b) :
    score77 (a * b * b) = 0 := by
  classical
  have ha2 : 2 ≤ a := ha.two_le
  have hb2 : 2 ≤ b := hb.two_le
  have hne : a ≠ b := Nat.ne_of_lt hab
  have hq0 : a * b * b ≠ 0 := mul_ne_zero (mul_ne_zero ha.ne_zero hb.ne_zero) hb.ne_zero
  have hP : (a * b * b).primeFactors = {a, b} := by
    rw [Nat.primeFactors_mul (mul_ne_zero ha.ne_zero hb.ne_zero) hb.ne_zero,
      Nat.primeFactors_mul ha.ne_zero hb.ne_zero, ha.primeFactors, hb.primeFactors]
    ext p; simp
  have hfac : ∀ p, (a * b * b).factorization p =
      (if a = p then 1 else 0) + (if b = p then 1 else 0) + (if b = p then 1 else 0) := by
    intro p
    rw [Nat.factorization_mul (mul_ne_zero ha.ne_zero hb.ne_zero) hb.ne_zero,
      Nat.factorization_mul ha.ne_zero hb.ne_zero, Finsupp.add_apply, Finsupp.add_apply,
      ha.factorization, hb.factorization, Finsupp.single_apply, Finsupp.single_apply]
  rw [score77_as_sums, hP]
  simp only [sum_pair hne]
  have hH1 : ¬ (a < a ∧ (a * a) ^ 2 ≤ a * b * b) := by omega
  have hH2 : ¬ (a < b ∧ (a * b) ^ 2 ≤ a * b * b) := by
    intro ⟨_, h⟩
    have h1 : (a * b) ^ 2 = (a * b * b) * a := by ring
    have hpos : 0 < a * b * b := Nat.pos_of_ne_zero hq0
    nlinarith
  have hH3 : ¬ (b < a ∧ (b * a) ^ 2 ≤ a * b * b) := by omega
  have hH4 : ¬ (b < b ∧ (b * b) ^ 2 ≤ a * b * b) := by omega
  have hJaa : ¬ (a ^ 2 * a ∣ a * b * b ∧ a ^ 4 < a * b * b ∧ (a * a) ^ 2 < a * b * b) := by
    intro ⟨hdvd, _, _⟩
    rw [prime_sq_mul_dvd_iff hq0 ha ha] at hdvd
    rcases hdvd with ⟨_, h3⟩ | ⟨h, _⟩
    · rw [hfac] at h3; simp [hne.symm] at h3
    · exact h rfl
  have hJab : ¬ (a ^ 2 * b ∣ a * b * b ∧ a ^ 4 < a * b * b ∧ (a * b) ^ 2 < a * b * b) := by
    intro ⟨_, _, h⟩
    have h1 : (a * b) ^ 2 = (a * b * b) * a := by ring
    have hpos : 0 < a * b * b := Nat.pos_of_ne_zero hq0
    nlinarith
  have hJba : ¬ (b ^ 2 * a ∣ a * b * b ∧ b ^ 4 < a * b * b ∧ (b * a) ^ 2 < a * b * b) := by
    intro ⟨_, h4, _⟩
    have h1 : b ^ 4 = (b * b) * (b * b) := by ring
    have h2 : a * b * b < (b * b) * (b * b) := by
      have : a < b * b := by nlinarith
      nlinarith [mul_pos hb.pos hb.pos]
    omega
  have hJbb : ¬ (b ^ 2 * b ∣ a * b * b ∧ b ^ 4 < a * b * b ∧ (b * b) ^ 2 < a * b * b) := by
    intro ⟨hdvd, _, _⟩
    rw [prime_sq_mul_dvd_iff hq0 hb hb] at hdvd
    rcases hdvd with ⟨_, h3⟩ | ⟨h, _⟩
    · rw [hfac] at h3; simp [hne] at h3
    · exact h rfl
  have ha3 : a ^ 3 ≤ a * b * b := by
    have : a ^ 3 = a * a * a := by ring
    rw [this]; exact Nat.mul_le_mul (Nat.mul_le_mul_left a (Nat.le_of_lt hab)) (Nat.le_of_lt hab)
  have ha3_not_lt : ¬ (a * b * b < a ^ 3) := by omega
  have hb3_gt : a * b * b < b ^ 3 := by
    have : b ^ 3 = b * b * b := by ring
    rw [this]; exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hab hb.pos) hb.pos
  have hb3_not_le : ¬ (b ^ 3 ≤ a * b * b) := by omega
  have hVa : a ^ 2 ≤ a * b * b := by
    have h1 : a ^ 2 = a * a := by ring
    have h2 : a * a ≤ a * b := Nat.mul_le_mul_left a (Nat.le_of_lt hab)
    exact le_trans (by omega) (Nat.le_mul_of_pos_right (a * b) hb.pos)
  have hVb : b ^ 2 ≤ a * b * b := by
    have : b ^ 2 = 1 * (b * b) := by ring
    have h2 : a * b * b = a * (b * b) := by ring
    rw [this, h2]; exact Nat.mul_le_mul_right (b * b) ha.pos
  simp [hH2, hH3, hJaa, hJab, hJba, hJbb, ha3, ha3_not_lt, hb3_gt, hb3_not_le, hVa, hVb]

private lemma score77_pqr {a b c : ℕ} (ha : Nat.Prime a) (hb : Nat.Prime b) (hc : Nat.Prime c)
    (hab : a < b) (hbc : b < c) (hbound : (a * b * c) ^ 2 < a ^ 9) :
    score77 (a * b * c) = 0 := by
  classical
  have hac : a < c := lt_trans hab hbc
  have hab_ne : a ≠ b := Nat.ne_of_lt hab
  have hac_ne : a ≠ c := Nat.ne_of_lt hac
  have hbc_ne : b ≠ c := Nat.ne_of_lt hbc
  have ha2 : 2 ≤ a := ha.two_le
  have hb2 : 2 ≤ b := hb.two_le
  have hc2 : 2 ≤ c := hc.two_le
  have hq0 : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero
  have hP : (a * b * c).primeFactors = {a, b, c} := by
    rw [Nat.primeFactors_mul (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero,
      Nat.primeFactors_mul ha.ne_zero hb.ne_zero, ha.primeFactors, hb.primeFactors, hc.primeFactors]
    ext p; simp
  have hfac : ∀ p, (a * b * c).factorization p =
      (if a = p then 1 else 0) + (if b = p then 1 else 0) + (if c = p then 1 else 0) := by
    intro p
    rw [Nat.factorization_mul (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero,
      Nat.factorization_mul ha.ne_zero hb.ne_zero, Finsupp.add_apply, Finsupp.add_apply,
      ha.factorization, hb.factorization, hc.factorization,
      Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
  have hJ : ∀ u ∈ ({a, b, c} : Finset ℕ), ∀ v ∈ ({a, b, c} : Finset ℕ),
      ¬ (u ^ 2 * v ∣ a * b * c ∧ u ^ 4 < a * b * c ∧ (u * v) ^ 2 < a * b * c) := by
    intro u hu v hv ⟨hdvd, _, _⟩
    have huP : Nat.Prime u := by simp at hu; rcases hu with rfl | rfl | rfl <;> assumption
    have hvP : Nat.Prime v := by simp at hv; rcases hv with rfl | rfl | rfl <;> assumption
    rw [prime_sq_mul_dvd_iff hq0 huP hvP] at hdvd
    have hf1 : (a * b * c).factorization u ≤ 1 := by
      rw [hfac]; simp at hu
      rcases hu with rfl | rfl | rfl <;> simp [hab_ne, hac_ne, hbc_ne, hab_ne.symm, hac_ne.symm, hbc_ne.symm]
    rcases hdvd with ⟨_, h3⟩ | ⟨_, h2, _⟩ <;> omega
  have hH_ac : ¬ ((a * c) ^ 2 ≤ a * b * c) := by
    intro h
    have h1 : (a * c) ^ 2 = (a * c) * (a * c) := by ring
    have h2 : a * b * c = (a * c) * b := by ring
    rw [h1, h2] at h
    have := Nat.le_of_mul_le_mul_left h (mul_pos ha.pos hc.pos)
    nlinarith
  have hH_bc : ¬ ((b * c) ^ 2 ≤ a * b * c) := by
    intro h
    have h1 : (b * c) ^ 2 = (b * c) * (b * c) := by ring
    have h2 : a * b * c = (b * c) * a := by ring
    rw [h1, h2] at h
    have := Nat.le_of_mul_le_mul_left h (mul_pos hb.pos hc.pos)
    nlinarith
  have hVa : a ^ 2 ≤ a * b * c := by
    have : a ^ 2 = a * a := by ring
    have h1 : a * a ≤ a * b := Nat.mul_le_mul_left a (Nat.le_of_lt hab)
    exact le_trans (by omega) (Nat.le_mul_of_pos_right (a * b) hc.pos)
  have hVb : b ^ 2 ≤ a * b * c := by
    have : b ^ 2 = 1 * b * b := by ring
    rw [this]; exact Nat.mul_le_mul (Nat.mul_le_mul_right b ha.pos) (Nat.le_of_lt hbc)
  have ha3 : a ^ 3 ≤ a * b * c := by
    have : a ^ 3 = a * a * a := by ring
    rw [this]; exact Nat.mul_le_mul (Nat.mul_le_mul_left a (Nat.le_of_lt hab)) (Nat.le_of_lt hac)
  have hc3_gt : a * b * c < c ^ 3 := by
    have : c ^ 3 = c * c * c := by ring
    rw [this]; exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul'' hac hbc) hc.pos
  have hab_ne_c : a * b ≠ c := by
    intro heq
    have hd : a ∣ c := ⟨b, by linarith⟩
    rcases hc.eq_one_or_self_of_dvd a hd with h | h <;> omega
  rw [score77_as_sums, hP]
  have hJsum : (∑ u ∈ ({a, b, c} : Finset ℕ), ∑ v ∈ ({a, b, c} : Finset ℕ),
      if u ^ 2 * v ∣ a * b * c ∧ u ^ 4 < a * b * c ∧ (u * v) ^ 2 < a * b * c then (1 : ℕ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
    simp [hJ u hu v hv]
  rw [hJsum]
  simp only [sum_triple hab_ne hac_ne hbc_ne]
  have hHab_iff : (a * b) ^ 2 ≤ a * b * c ↔ a * b ≤ c := by
    rw [sq]; exact Nat.mul_le_mul_left_iff (mul_pos ha.pos hb.pos)
  have hVc_iff : c ^ 2 ≤ a * b * c ↔ c ≤ a * b := by
    rw [sq]; exact Nat.mul_le_mul_right_iff hc.pos
  rcases lt_or_gt_of_ne hab_ne_c with habc | hcab
  · have hb3 : b ^ 3 ≤ a * b * c := by
      by_contra hlt
      push Not at hlt
      have hacb2 : a * c < b ^ 2 := by
        have h1 : a * b * c = (a * c) * b := by ring
        have h2 : b ^ 3 = b ^ 2 * b := by ring
        rw [h1, h2] at hlt; exact Nat.lt_of_mul_lt_mul_right hlt
      have ha2b : a ^ 2 < b := by
        have h1 : a ^ 2 * b < a * c := by
          have : a ^ 2 * b = a * (a * b) := by ring
          rw [this]; exact Nat.mul_lt_mul_of_pos_left habc ha.pos
        have h2 : a ^ 2 * b < b * b := by rw [← sq]; omega
        exact Nat.lt_of_mul_lt_mul_right h2
      have hc_gt : a ^ 3 < c := by
        have h1 : a ^ 3 = a * a ^ 2 := by ring
        have h2 : a * a ^ 2 < a * b := Nat.mul_lt_mul_of_pos_left ha2b ha.pos
        omega
      have hq_gt : a ^ 6 < a * b * c := by
        have h1 : a ^ 3 < a * b := by
          have : a ^ 3 = a * a ^ 2 := by ring
          rw [this]; exact Nat.mul_lt_mul_of_pos_left ha2b ha.pos
        have h2 : a ^ 3 * a ^ 3 < (a * b) * c := Nat.mul_lt_mul'' h1 hc_gt
        have h3 : a ^ 3 * a ^ 3 = a ^ 6 := by ring
        omega
      have hq2_gt : a ^ 12 < (a * b * c) ^ 2 := by
        have h1 : (a ^ 6) ^ 2 < (a * b * c) ^ 2 := Nat.pow_lt_pow_left hq_gt (by norm_num)
        have h2 : (a ^ 6) ^ 2 = a ^ 12 := by ring
        omega
      have h912 : a ^ 9 ≤ a ^ 12 := Nat.pow_le_pow_right ha.pos (by norm_num)
      omega
    have hHab : (a * b) ^ 2 ≤ a * b * c := hHab_iff.mpr (Nat.le_of_lt habc)
    have hVc : ¬ (c ^ 2 ≤ a * b * c) := by rw [hVc_iff]; omega
    simp [hab, hac, hbc, not_lt.mpr (Nat.le_of_lt hab), not_lt.mpr (Nat.le_of_lt hac),
      not_lt.mpr (Nat.le_of_lt hbc), hHab, hH_ac, hH_bc, hVa, hVb, hVc, ha3, hb3,
      not_lt.mpr ha3, not_lt.mpr hb3]
  · have hHab : ¬ ((a * b) ^ 2 ≤ a * b * c) := by rw [hHab_iff]; omega
    have hVc : c ^ 2 ≤ a * b * c := hVc_iff.mpr (Nat.le_of_lt hcab)
    have hc3_not_le : ¬ (c ^ 3 ≤ a * b * c) := by omega
    by_cases hb3 : b ^ 3 ≤ a * b * c
    · simp [hab, hac, hbc, not_lt.mpr (Nat.le_of_lt hab), not_lt.mpr (Nat.le_of_lt hac),
        not_lt.mpr (Nat.le_of_lt hbc), hHab, hH_ac, hH_bc, hVa, hVb, hVc, ha3, hb3,
        hc3_gt, hc3_not_le, not_lt.mpr ha3, not_lt.mpr hb3]
    · have hb3_gt : a * b * c < b ^ 3 := by omega
      simp [hab, hac, hbc, not_lt.mpr (Nat.le_of_lt hab), not_lt.mpr (Nat.le_of_lt hac),
        not_lt.mpr (Nat.le_of_lt hbc), hHab, hH_ac, hH_bc, hVa, hVb, hVc, ha3, hb3,
        hb3_gt, hc3_gt, hc3_not_le, not_lt.mpr ha3]

private lemma omega4_setup {a b c d : ℕ}
    (ha : Nat.Prime a) (hb : Nat.Prime b) (hc : Nat.Prime c) (hd : Nat.Prime d)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hbound : (a * b * c * d) ^ 2 < a ^ 9) :
    let q := a * b * c * d
    score77 q = by
      classical
      exact
        (1 : ℤ)
        + ((∑ u ∈ q.primeFactors, ∑ v ∈ q.primeFactors,
              if u < v ∧ (u * v) ^ 2 ≤ q then (1 : ℕ) else 0 : ℕ) : ℤ)
        + ((∑ u ∈ q.primeFactors, ∑ v ∈ q.primeFactors,
              if u ^ 2 * v ∣ q ∧ u ^ 4 < q ∧ (u * v) ^ 2 < q then (1 : ℕ) else 0 : ℕ) : ℤ)
        - (q.primeFactors.card : ℤ) := by
  classical
  dsimp only
  set q := a * b * c * d
  have hP : q.primeFactors = {a, b, c, d} := by
    change (a * b * c * d).primeFactors = {a, b, c, d}
    rw [Nat.primeFactors_mul (mul_ne_zero (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero) hd.ne_zero,
      Nat.primeFactors_mul (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero,
      Nat.primeFactors_mul ha.ne_zero hb.ne_zero,
      ha.primeFactors, hb.primeFactors, hc.primeFactors, hd.primeFactors]
    ext p; simp
  have hd2_lt : d ^ 2 < a ^ 3 := by
    have h1 : a ^ 3 * d ≤ q := by
      have : a * a * a ≤ a * b * c := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hab) (le_trans hab hbc)
      have h3 : a ^ 3 = a * a * a := by ring
      rw [h3]; exact Nat.mul_le_mul_right d this
    have h2 : (a ^ 3 * d) ^ 2 < a ^ 9 := lt_of_le_of_lt (Nat.pow_le_pow_left h1 2) hbound
    have h3 : (a ^ 3 * d) ^ 2 = a ^ 6 * d ^ 2 := by ring
    have h4 : a ^ 9 = a ^ 6 * a ^ 3 := by ring
    rw [h3, h4] at h2
    exact Nat.lt_of_mul_lt_mul_left h2
  have hd3_lt : d ^ 3 < q := by
    have h1 : a ^ 3 ≤ a * b * c := by
      have : a * a * a ≤ a * b * c := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hab) (le_trans hab hbc)
      have h3 : a ^ 3 = a * a * a := by ring
      omega
    have h2 : d ^ 2 * d < a ^ 3 * d := Nat.mul_lt_mul_of_pos_right hd2_lt hd.pos
    have h3 : a ^ 3 * d ≤ q := Nat.mul_le_mul_right d h1
    have h4 : d ^ 3 = d ^ 2 * d := by ring
    omega
  have hall_le_d : ∀ p ∈ q.primeFactors, p ≤ d := by
    intro p hp; rw [hP] at hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> omega
  have hX2 : (∑ p ∈ q.primeFactors, if q < p ^ 3 ∧ p ^ 2 ≤ q then (1 : ℕ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have : p ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left (hall_le_d p hp) 3
    have : ¬ (q < p ^ 3 ∧ p ^ 2 ≤ q) := by omega
    simp [this]
  have hV : (∑ p ∈ q.primeFactors, if p ^ 2 ≤ q then (1 : ℕ) else 0) = q.primeFactors.card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h1 : p ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left (hall_le_d p hp) 2
    have h2 : d ^ 2 ≤ d ^ 3 := by have := hd.two_le; nlinarith
    have : p ^ 2 ≤ q := by omega
    simp [this]
  rw [score77_as_sums, hX2, hV]
  simp

private lemma score77_p4 {a : ℕ} (ha : Nat.Prime a) (hbound : (a * a * a * a) ^ 2 < a ^ 9) :
    score77 (a * a * a * a) = 0 := by
  classical
  have hP : (a * a * a * a).primeFactors = {a} := by
    rw [Nat.primeFactors_mul (mul_ne_zero (mul_ne_zero ha.ne_zero ha.ne_zero) ha.ne_zero) ha.ne_zero,
      Nat.primeFactors_mul (mul_ne_zero ha.ne_zero ha.ne_zero) ha.ne_zero,
      Nat.primeFactors_mul ha.ne_zero ha.ne_zero, ha.primeFactors]; simp
  rw [omega4_setup ha ha ha ha le_rfl le_rfl le_rfl hbound, hP]
  simp only [Finset.sum_singleton, Finset.card_singleton]
  have h2 : ¬ (a ^ 2 * a ∣ a * a * a * a ∧ a ^ 4 < a * a * a * a ∧ (a * a) ^ 2 < a * a * a * a) := by
    intro ⟨_, h4, _⟩
    have h4eq : a ^ 4 = a * a * a * a := by ring
    omega
  simp [h2]

private lemma score77_p3q {a d : ℕ} (ha : Nat.Prime a) (hd : Nat.Prime d)
    (had : a < d) (hbound : (a * a * a * d) ^ 2 < a ^ 9) :
    score77 (a * a * a * d) = 0 := by
  classical
  have hne : a ≠ d := Nat.ne_of_lt had
  have hq0 : a * a * a * d ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha.ne_zero ha.ne_zero) ha.ne_zero) hd.ne_zero
  have hP : (a * a * a * d).primeFactors = {a, d} := by
    rw [Nat.primeFactors_mul (mul_ne_zero (mul_ne_zero ha.ne_zero ha.ne_zero) ha.ne_zero) hd.ne_zero,
      Nat.primeFactors_mul (mul_ne_zero ha.ne_zero ha.ne_zero) ha.ne_zero,
      Nat.primeFactors_mul ha.ne_zero ha.ne_zero, ha.primeFactors, hd.primeFactors]
    ext p; simp
  rw [omega4_setup ha ha ha hd le_rfl le_rfl (Nat.le_of_lt had) hbound, hP]
  simp only [sum_pair hne, Finset.card_pair hne]
  have hHad : ¬ ((a * d) ^ 2 ≤ a * a * a * d) := by
    intro h
    have h1 : (a * d) ^ 2 = (a * a * d) * d := by ring
    have h2 : a * a * a * d = (a * a * d) * a := by ring
    rw [h1, h2] at h
    have := Nat.le_of_mul_le_mul_left h (mul_pos (mul_pos ha.pos ha.pos) hd.pos)
    omega
  have hJaa : a ^ 2 * a ∣ a * a * a * d ∧ a ^ 4 < a * a * a * d ∧ (a * a) ^ 2 < a * a * a * d := by
    refine ⟨⟨d, by ring⟩, ?_, ?_⟩
    · have : a ^ 4 = (a * a * a) * a := by ring
      rw [this]; exact Nat.mul_lt_mul_of_pos_left had (mul_pos (mul_pos ha.pos ha.pos) ha.pos)
    · have : (a * a) ^ 2 = (a * a * a) * a := by ring
      rw [this]; exact Nat.mul_lt_mul_of_pos_left had (mul_pos (mul_pos ha.pos ha.pos) ha.pos)
  have hJad : ¬ ((a * d) ^ 2 < a * a * a * d) := by intro h; exact hHad (Nat.le_of_lt h)
  have hJda : ¬ ((d * a) ^ 2 < a * a * a * d) := by rw [mul_comm d a]; exact hJad
  have hJdd : ¬ (d ^ 4 < a * a * a * d) := by
    intro h
    have h1 : d ^ 4 = (d * d * d) * d := by ring
    rw [h1] at h
    have h2 := Nat.lt_of_mul_lt_mul_right h
    have h3 : a * a * a < d * d * d := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' had had) had
    omega
  simp [had, not_lt.mpr (Nat.le_of_lt had), hHad, hJaa, hJad, hJda, hJdd]

private lemma score77_p2q2 {a c : ℕ} (ha : Nat.Prime a) (hc : Nat.Prime c)
    (hac : a < c) (hbound : (a * a * c * c) ^ 2 < a ^ 9) :
    score77 (a * a * c * c) = 0 := by
  classical
  have hne : a ≠ c := Nat.ne_of_lt hac
  have hq0 : a * a * c * c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha.ne_zero ha.ne_zero) hc.ne_zero) hc.ne_zero
  have hP : (a * a * c * c).primeFactors = {a, c} := by
    rw [Nat.primeFactors_mul (mul_ne_zero (mul_ne_zero ha.ne_zero ha.ne_zero) hc.ne_zero) hc.ne_zero,
      Nat.primeFactors_mul (mul_ne_zero ha.ne_zero ha.ne_zero) hc.ne_zero,
      Nat.primeFactors_mul ha.ne_zero ha.ne_zero, ha.primeFactors, hc.primeFactors]
    ext p; simp
  have hfac : ∀ p, (a * a * c * c).factorization p =
      (if a = p then 1 else 0) + (if a = p then 1 else 0) +
      (if c = p then 1 else 0) + (if c = p then 1 else 0) := by
    intro p
    rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero ha.ne_zero ha.ne_zero) hc.ne_zero) hc.ne_zero,
      Nat.factorization_mul (mul_ne_zero ha.ne_zero ha.ne_zero) hc.ne_zero,
      Nat.factorization_mul ha.ne_zero ha.ne_zero,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      ha.factorization, hc.factorization, Finsupp.single_apply, Finsupp.single_apply]
  rw [omega4_setup ha ha hc hc le_rfl (Nat.le_of_lt hac) le_rfl hbound, hP]
  simp only [sum_pair hne, Finset.card_pair hne]
  have hHac : (a * c) ^ 2 ≤ a * a * c * c := by
    have : (a * c) ^ 2 = a * a * c * c := by ring
    omega
  have hJaa : ¬ (a ^ 2 * a ∣ a * a * c * c) := by
    rw [prime_sq_mul_dvd_iff hq0 ha ha]
    rintro (⟨_, h3⟩ | ⟨h, _⟩)
    · rw [hfac] at h3; simp [hne.symm] at h3
    · exact h rfl
  have hJac : ¬ ((a * c) ^ 2 < a * a * c * c) := by
    have h1 : (a * c) ^ 2 = a * a * c * c := by ring
    omega
  have hJca : ¬ ((c * a) ^ 2 < a * a * c * c) := by
    have h1 : (c * a) ^ 2 = a * a * c * c := by ring
    omega
  have hJcc : ¬ (c ^ 2 * c ∣ a * a * c * c) := by
    rw [prime_sq_mul_dvd_iff hq0 hc hc]
    rintro (⟨_, h3⟩ | ⟨h, _⟩)
    · rw [hfac] at h3; simp [hne] at h3
    · exact h rfl
  simp [hac, not_lt.mpr (Nat.le_of_lt hac), hHac, hJaa, hJac, hJca, hJcc]

private lemma score77_pq3 {a b : ℕ} (ha : Nat.Prime a) (hb : Nat.Prime b)
    (hab : a < b) (hbound : (a * b * b * b) ^ 2 < a ^ 9) :
    score77 (a * b * b * b) = 0 := by
  classical
  have hne : a ≠ b := Nat.ne_of_lt hab
  have hq0 : a * b * b * b ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha.ne_zero hb.ne_zero) hb.ne_zero) hb.ne_zero
  have hP : (a * b * b * b).primeFactors = {a, b} := by
    rw [Nat.primeFactors_mul (mul_ne_zero (mul_ne_zero ha.ne_zero hb.ne_zero) hb.ne_zero) hb.ne_zero,
      Nat.primeFactors_mul (mul_ne_zero ha.ne_zero hb.ne_zero) hb.ne_zero,
      Nat.primeFactors_mul ha.ne_zero hb.ne_zero, ha.primeFactors, hb.primeFactors]
    ext p; simp
  have hfac : ∀ p, (a * b * b * b).factorization p =
      (if a = p then 1 else 0) + (if b = p then 1 else 0) +
      (if b = p then 1 else 0) + (if b = p then 1 else 0) := by
    intro p
    rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero ha.ne_zero hb.ne_zero) hb.ne_zero) hb.ne_zero,
      Nat.factorization_mul (mul_ne_zero ha.ne_zero hb.ne_zero) hb.ne_zero,
      Nat.factorization_mul ha.ne_zero hb.ne_zero,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      ha.factorization, hb.factorization, Finsupp.single_apply, Finsupp.single_apply]
  rw [omega4_setup ha hb hb hb (Nat.le_of_lt hab) le_rfl le_rfl hbound, hP]
  simp only [sum_pair hne, Finset.card_pair hne]
  have hHab : (a * b) ^ 2 ≤ a * b * b * b := by
    have h1 : (a * b) ^ 2 = (a * b * b) * a := by ring
    have h2 : a * b * b * b = (a * b * b) * b := by ring
    rw [h1, h2]; exact Nat.mul_le_mul_left (a * b * b) (Nat.le_of_lt hab)
  have hJaa : ¬ (a ^ 2 * a ∣ a * b * b * b) := by
    rw [prime_sq_mul_dvd_iff hq0 ha ha]
    rintro (⟨_, h3⟩ | ⟨h, _⟩)
    · rw [hfac] at h3; simp [hne.symm] at h3
    · exact h rfl
  have hJab : ¬ (a ^ 2 * b ∣ a * b * b * b) := by
    rw [prime_sq_mul_dvd_iff hq0 ha hb]
    rintro (⟨h, _⟩ | ⟨_, h2, _⟩)
    · exact hne h
    · rw [hfac] at h2; simp [hne.symm] at h2
  have hJb4 : ¬ (b ^ 4 < a * b * b * b) := by
    intro h
    have h1 : b ^ 4 = (b * b * b) * b := by ring
    have h2 : a * b * b * b = (b * b * b) * a := by ring
    rw [h1, h2] at h
    have := Nat.lt_of_mul_lt_mul_left h
    omega
  simp [hab, not_lt.mpr (Nat.le_of_lt hab), hHab, hJaa, hJab, hJb4]

private lemma score77_p2qr {a c d : ℕ} (ha : Nat.Prime a) (hc : Nat.Prime c) (hd : Nat.Prime d)
    (hac : a < c) (hcd : c < d) (hbound : (a * a * c * d) ^ 2 < a ^ 9) :
    score77 (a * a * c * d) = 0 := by
  classical
  have had : a < d := lt_trans hac hcd
  have hac_ne : a ≠ c := Nat.ne_of_lt hac
  have had_ne : a ≠ d := Nat.ne_of_lt had
  have hcd_ne : c ≠ d := Nat.ne_of_lt hcd
  have hq0 : a * a * c * d ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha.ne_zero ha.ne_zero) hc.ne_zero) hd.ne_zero
  have hP : (a * a * c * d).primeFactors = {a, c, d} := by
    rw [Nat.primeFactors_mul (mul_ne_zero (mul_ne_zero ha.ne_zero ha.ne_zero) hc.ne_zero) hd.ne_zero,
      Nat.primeFactors_mul (mul_ne_zero ha.ne_zero ha.ne_zero) hc.ne_zero,
      Nat.primeFactors_mul ha.ne_zero ha.ne_zero, ha.primeFactors, hc.primeFactors, hd.primeFactors]
    ext p; simp
  have hfac : ∀ p, (a * a * c * d).factorization p =
      (if a = p then 1 else 0) + (if a = p then 1 else 0) +
      (if c = p then 1 else 0) + (if d = p then 1 else 0) := by
    intro p
    rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero ha.ne_zero ha.ne_zero) hc.ne_zero) hd.ne_zero,
      Nat.factorization_mul (mul_ne_zero ha.ne_zero ha.ne_zero) hc.ne_zero,
      Nat.factorization_mul ha.ne_zero ha.ne_zero,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      ha.factorization, hc.factorization, hd.factorization,
      Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
  have hcard3 : ({a, c, d} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hac_ne, had_ne]), Finset.card_pair hcd_ne]
  rw [omega4_setup ha ha hc hd le_rfl (Nat.le_of_lt hac) (Nat.le_of_lt hcd) hbound, hP, hcard3]
  simp only [sum_triple hac_ne had_ne hcd_ne]
  have hHac : (a * c) ^ 2 ≤ a * a * c * d := by
    have h1 : (a * c) ^ 2 = (a * a * c) * c := by ring
    rw [h1]; exact Nat.mul_le_mul_left (a * a * c) (Nat.le_of_lt hcd)
  have hHad : ¬ ((a * d) ^ 2 ≤ a * a * c * d) := by
    intro h
    have h1 : (a * d) ^ 2 = (a * a * d) * d := by ring
    have h2 : a * a * c * d = (a * a * d) * c := by ring
    rw [h1, h2] at h
    have := Nat.le_of_mul_le_mul_left h (mul_pos (mul_pos ha.pos ha.pos) hd.pos)
    omega
  have hHcd : ¬ ((c * d) ^ 2 ≤ a * a * c * d) := by
    intro h
    have h1 : (c * d) ^ 2 = (c * d) * (c * d) := by ring
    have h2 : a * a * c * d = (c * d) * (a * a) := by ring
    rw [h1, h2] at h
    have := Nat.le_of_mul_le_mul_left h (mul_pos hc.pos hd.pos)
    have : a * a < c * d := Nat.mul_lt_mul'' hac had
    omega
  have hJaa : ¬ (a ^ 2 * a ∣ a * a * c * d) := by
    rw [prime_sq_mul_dvd_iff hq0 ha ha]
    rintro (⟨_, h3⟩ | ⟨h, _⟩)
    · rw [hfac] at h3; simp [hac_ne.symm, had_ne.symm] at h3
    · exact h rfl
  have hJac : a ^ 2 * c ∣ a * a * c * d ∧ a ^ 4 < a * a * c * d ∧ (a * c) ^ 2 < a * a * c * d := by
    refine ⟨⟨d, by ring⟩, ?_, ?_⟩
    · have h1 : a ^ 4 = (a * a) * (a * a) := by ring
      have h2 : a * a * c * d = (a * a) * (c * d) := by ring
      rw [h1, h2]; exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul'' hac had) (mul_pos ha.pos ha.pos)
    · have h1 : (a * c) ^ 2 = (a * a * c) * c := by ring
      rw [h1]; exact Nat.mul_lt_mul_of_pos_left hcd (mul_pos (mul_pos ha.pos ha.pos) hc.pos)
  have hJad : ¬ ((a * d) ^ 2 < a * a * c * d) := fun h => hHad (Nat.le_of_lt h)
  have hJc : ∀ v ∈ ({a, c, d} : Finset ℕ), ¬ (c ^ 2 * v ∣ a * a * c * d) := by
    intro v hv
    have hvP : Nat.Prime v := by simp at hv; rcases hv with rfl | rfl | rfl <;> assumption
    rw [prime_sq_mul_dvd_iff hq0 hc hvP]
    have hf1 : (a * a * c * d).factorization c = 1 := by
      rw [hfac]; simp [hac_ne, hcd_ne.symm]
    rintro (⟨_, h3⟩ | ⟨_, h2, _⟩) <;> omega
  have hJd : ∀ v ∈ ({a, c, d} : Finset ℕ), ¬ (d ^ 2 * v ∣ a * a * c * d) := by
    intro v hv
    have hvP : Nat.Prime v := by simp at hv; rcases hv with rfl | rfl | rfl <;> assumption
    rw [prime_sq_mul_dvd_iff hq0 hd hvP]
    have hf1 : (a * a * c * d).factorization d = 1 := by
      rw [hfac]; simp [had_ne, hcd_ne]
    rintro (⟨_, h3⟩ | ⟨_, h2, _⟩) <;> omega
  simp [hac, had, hcd, not_lt.mpr (Nat.le_of_lt hac), not_lt.mpr (Nat.le_of_lt had),
    not_lt.mpr (Nat.le_of_lt hcd), hHac, hHad, hHcd, hJaa, hJac, hJad,
    hJc a (by simp), hJc c (by simp), hJc d (by simp),
    hJd a (by simp), hJd c (by simp), hJd d (by simp)]

private lemma score77_pq2r {a b d : ℕ} (ha : Nat.Prime a) (hb : Nat.Prime b) (hd : Nat.Prime d)
    (hab : a < b) (hbd : b < d) (hbound : (a * b * b * d) ^ 2 < a ^ 9) :
    score77 (a * b * b * d) = 0 := by
  classical
  have had : a < d := lt_trans hab hbd
  have hab_ne : a ≠ b := Nat.ne_of_lt hab
  have had_ne : a ≠ d := Nat.ne_of_lt had
  have hbd_ne : b ≠ d := Nat.ne_of_lt hbd
  have hq0 : a * b * b * d ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha.ne_zero hb.ne_zero) hb.ne_zero) hd.ne_zero
  have hP : (a * b * b * d).primeFactors = {a, b, d} := by
    rw [Nat.primeFactors_mul (mul_ne_zero (mul_ne_zero ha.ne_zero hb.ne_zero) hb.ne_zero) hd.ne_zero,
      Nat.primeFactors_mul (mul_ne_zero ha.ne_zero hb.ne_zero) hb.ne_zero,
      Nat.primeFactors_mul ha.ne_zero hb.ne_zero, ha.primeFactors, hb.primeFactors, hd.primeFactors]
    ext p; simp
  have hfac : ∀ p, (a * b * b * d).factorization p =
      (if a = p then 1 else 0) + (if b = p then 1 else 0) +
      (if b = p then 1 else 0) + (if d = p then 1 else 0) := by
    intro p
    rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero ha.ne_zero hb.ne_zero) hb.ne_zero) hd.ne_zero,
      Nat.factorization_mul (mul_ne_zero ha.ne_zero hb.ne_zero) hb.ne_zero,
      Nat.factorization_mul ha.ne_zero hb.ne_zero,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      ha.factorization, hb.factorization, hd.factorization,
      Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
  have hcard3 : ({a, b, d} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab_ne, had_ne]), Finset.card_pair hbd_ne]
  rw [omega4_setup ha hb hb hd (Nat.le_of_lt hab) le_rfl (Nat.le_of_lt hbd) hbound, hP, hcard3]
  simp only [sum_triple hab_ne had_ne hbd_ne]
  have hHab : (a * b) ^ 2 ≤ a * b * b * d := by
    have h1 : (a * b) ^ 2 = (a * b * b) * a := by ring
    rw [h1]; exact Nat.mul_le_mul_left (a * b * b) (Nat.le_of_lt had)
  have hHbd : ¬ ((b * d) ^ 2 ≤ a * b * b * d) := by
    intro h
    have h1 : (b * d) ^ 2 = (b * b * d) * d := by ring
    have h2 : a * b * b * d = (b * b * d) * a := by ring
    rw [h1, h2] at h
    have := Nat.le_of_mul_le_mul_left h (mul_pos (mul_pos hb.pos hb.pos) hd.pos)
    omega
  have hJa : ∀ v ∈ ({a, b, d} : Finset ℕ), ¬ (a ^ 2 * v ∣ a * b * b * d) := by
    intro v hv
    have hvP : Nat.Prime v := by simp at hv; rcases hv with rfl | rfl | rfl <;> assumption
    rw [prime_sq_mul_dvd_iff hq0 ha hvP]
    have hf1 : (a * b * b * d).factorization a = 1 := by
      rw [hfac]; simp [hab_ne.symm, had_ne.symm]
    rintro (⟨_, h3⟩ | ⟨_, h2, _⟩) <;> omega
  have hJd : ∀ v ∈ ({a, b, d} : Finset ℕ), ¬ (d ^ 2 * v ∣ a * b * b * d) := by
    intro v hv
    have hvP : Nat.Prime v := by simp at hv; rcases hv with rfl | rfl | rfl <;> assumption
    rw [prime_sq_mul_dvd_iff hq0 hd hvP]
    have hf1 : (a * b * b * d).factorization d = 1 := by
      rw [hfac]; simp [had_ne, hbd_ne]
    rintro (⟨_, h3⟩ | ⟨_, h2, _⟩) <;> omega
  have hJbb : ¬ (b ^ 2 * b ∣ a * b * b * d) := by
    rw [prime_sq_mul_dvd_iff hq0 hb hb]
    rintro (⟨_, h3⟩ | ⟨h, _⟩)
    · rw [hfac] at h3; simp [hab_ne, hbd_ne.symm] at h3
    · exact h rfl
  have hJbd : ¬ ((b * d) ^ 2 < a * b * b * d) := fun h => hHbd (Nat.le_of_lt h)
  have hHad_iff : (a * d) ^ 2 ≤ a * b * b * d ↔ a * d ≤ b ^ 2 := by
    have h1 : (a * d) ^ 2 = (a * d) * (a * d) := by ring
    have h2 : a * b * b * d = (a * d) * b ^ 2 := by ring
    rw [h1, h2]; exact Nat.mul_le_mul_left_iff (mul_pos ha.pos hd.pos)
  have hJb4_iff : b ^ 4 < a * b * b * d ↔ b ^ 2 < a * d := by
    have h1 : b ^ 4 = b ^ 2 * b ^ 2 := by ring
    have h2 : a * b * b * d = b ^ 2 * (a * d) := by ring
    rw [h1, h2]; exact Nat.mul_lt_mul_left (pow_pos hb.pos 2)
  have hJba_rest : b ^ 2 * a ∣ a * b * b * d ∧ (b * a) ^ 2 < a * b * b * d := by
    refine ⟨⟨d, by ring⟩, ?_⟩
    have h1 : (b * a) ^ 2 = (a * b * b) * a := by ring
    rw [h1]; exact Nat.mul_lt_mul_of_pos_left had (mul_pos (mul_pos ha.pos hb.pos) hb.pos)
  by_cases had_le : a * d ≤ b ^ 2
  · have hHad : (a * d) ^ 2 ≤ a * b * b * d := hHad_iff.mpr had_le
    have hJb4 : ¬ (b ^ 4 < a * b * b * d) := by rw [hJb4_iff]; omega
    simp [hab, had, hbd, not_lt.mpr (Nat.le_of_lt hab), not_lt.mpr (Nat.le_of_lt had),
      not_lt.mpr (Nat.le_of_lt hbd), hHab, hHad, hHbd, hJbb, hJbd, hJb4,
      hJa a (by simp), hJa b (by simp), hJa d (by simp),
      hJd a (by simp), hJd b (by simp), hJd d (by simp)]
  · have hHad : ¬ ((a * d) ^ 2 ≤ a * b * b * d) := by rw [hHad_iff]; exact had_le
    have hJb4 : b ^ 4 < a * b * b * d := hJb4_iff.mpr (by omega)
    simp [hab, had, hbd, not_lt.mpr (Nat.le_of_lt hab), not_lt.mpr (Nat.le_of_lt had),
      not_lt.mpr (Nat.le_of_lt hbd), hHab, hHad, hHbd, hJbb, hJbd, hJb4, hJba_rest.1, hJba_rest.2,
      hJa a (by simp), hJa b (by simp), hJa d (by simp),
      hJd a (by simp), hJd b (by simp), hJd d (by simp)]

private lemma score77_pqr2 {a b c : ℕ} (ha : Nat.Prime a) (hb : Nat.Prime b) (hc : Nat.Prime c)
    (hab : a < b) (hbc : b < c) (hbound : (a * b * c * c) ^ 2 < a ^ 9) :
    score77 (a * b * c * c) = 0 := by
  classical
  have hac : a < c := lt_trans hab hbc
  have hab_ne : a ≠ b := Nat.ne_of_lt hab
  have hac_ne : a ≠ c := Nat.ne_of_lt hac
  have hbc_ne : b ≠ c := Nat.ne_of_lt hbc
  have hq0 : a * b * c * c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero) hc.ne_zero
  have hP : (a * b * c * c).primeFactors = {a, b, c} := by
    rw [Nat.primeFactors_mul (mul_ne_zero (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero) hc.ne_zero,
      Nat.primeFactors_mul (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero,
      Nat.primeFactors_mul ha.ne_zero hb.ne_zero, ha.primeFactors, hb.primeFactors, hc.primeFactors]
    ext p; simp
  have hfac : ∀ p, (a * b * c * c).factorization p =
      (if a = p then 1 else 0) + (if b = p then 1 else 0) +
      (if c = p then 1 else 0) + (if c = p then 1 else 0) := by
    intro p
    rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero) hc.ne_zero,
      Nat.factorization_mul (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero,
      Nat.factorization_mul ha.ne_zero hb.ne_zero,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      ha.factorization, hb.factorization, hc.factorization,
      Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
  have hcard3 : ({a, b, c} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne]), Finset.card_pair hbc_ne]
  rw [omega4_setup ha hb hc hc (Nat.le_of_lt hab) (Nat.le_of_lt hbc) le_rfl hbound, hP, hcard3]
  simp only [sum_triple hab_ne hac_ne hbc_ne]
  have hHab : (a * b) ^ 2 ≤ a * b * c * c := by
    have h1 : (a * b) ^ 2 = (a * b) * (a * b) := by ring
    have h2 : a * b * c * c = (a * b) * (c * c) := by ring
    rw [h1, h2]
    exact Nat.mul_le_mul_left (a * b) (Nat.mul_le_mul (Nat.le_of_lt hac) (Nat.le_of_lt hbc))
  have hHac : (a * c) ^ 2 ≤ a * b * c * c := by
    have h1 : (a * c) ^ 2 = (a * c * c) * a := by ring
    have h2 : a * b * c * c = (a * c * c) * b := by ring
    rw [h1, h2]; exact Nat.mul_le_mul_left (a * c * c) (Nat.le_of_lt hab)
  have hHbc : ¬ ((b * c) ^ 2 ≤ a * b * c * c) := by
    intro h
    have h1 : (b * c) ^ 2 = (b * c * c) * b := by ring
    have h2 : a * b * c * c = (b * c * c) * a := by ring
    rw [h1, h2] at h
    have := Nat.le_of_mul_le_mul_left h (mul_pos (mul_pos hb.pos hc.pos) hc.pos)
    omega
  have hJa : ∀ v ∈ ({a, b, c} : Finset ℕ), ¬ (a ^ 2 * v ∣ a * b * c * c) := by
    intro v hv
    have hvP : Nat.Prime v := by simp at hv; rcases hv with rfl | rfl | rfl <;> assumption
    rw [prime_sq_mul_dvd_iff hq0 ha hvP]
    have hf1 : (a * b * c * c).factorization a = 1 := by
      rw [hfac]; simp [hab_ne.symm, hac_ne.symm]
    rintro (⟨_, h3⟩ | ⟨_, h2, _⟩) <;> omega
  have hJb : ∀ v ∈ ({a, b, c} : Finset ℕ), ¬ (b ^ 2 * v ∣ a * b * c * c) := by
    intro v hv
    have hvP : Nat.Prime v := by simp at hv; rcases hv with rfl | rfl | rfl <;> assumption
    rw [prime_sq_mul_dvd_iff hq0 hb hvP]
    have hf1 : (a * b * c * c).factorization b = 1 := by
      rw [hfac]; simp [hab_ne, hbc_ne.symm]
    rintro (⟨_, h3⟩ | ⟨_, h2, _⟩) <;> omega
  have hJc4 : ¬ (c ^ 4 < a * b * c * c) := by
    intro h
    have h1 : c ^ 4 = (c * c) * (c * c) := by ring
    have h2 : a * b * c * c = (c * c) * (a * b) := by ring
    rw [h1, h2] at h
    have := Nat.lt_of_mul_lt_mul_left h
    have : a * b < c * c := Nat.mul_lt_mul'' hac hbc
    omega
  simp [hab, hac, hbc, not_lt.mpr (Nat.le_of_lt hab), not_lt.mpr (Nat.le_of_lt hac),
    not_lt.mpr (Nat.le_of_lt hbc), hHab, hHac, hHbc, hJc4,
    hJa a (by simp), hJa b (by simp), hJa c (by simp),
    hJb a (by simp), hJb b (by simp), hJb c (by simp)]

private lemma score77_pqrs {a b c d : ℕ}
    (ha : Nat.Prime a) (hb : Nat.Prime b) (hc : Nat.Prime c) (hd : Nat.Prime d)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hbound : (a * b * c * d) ^ 2 < a ^ 9) :
    score77 (a * b * c * d) = 0 := by
  classical
  have hac : a < c := lt_trans hab hbc
  have had : a < d := lt_trans hac hcd
  have hbd : b < d := lt_trans hbc hcd
  have hab_ne : a ≠ b := Nat.ne_of_lt hab
  have hac_ne : a ≠ c := Nat.ne_of_lt hac
  have had_ne : a ≠ d := Nat.ne_of_lt had
  have hbc_ne : b ≠ c := Nat.ne_of_lt hbc
  have hbd_ne : b ≠ d := Nat.ne_of_lt hbd
  have hcd_ne : c ≠ d := Nat.ne_of_lt hcd
  have hq0 : a * b * c * d ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero) hd.ne_zero
  have hP : (a * b * c * d).primeFactors = {a, b, c, d} := by
    rw [Nat.primeFactors_mul (mul_ne_zero (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero) hd.ne_zero,
      Nat.primeFactors_mul (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero,
      Nat.primeFactors_mul ha.ne_zero hb.ne_zero,
      ha.primeFactors, hb.primeFactors, hc.primeFactors, hd.primeFactors]
    ext p; simp
  have hfac : ∀ p, (a * b * c * d).factorization p =
      (if a = p then 1 else 0) + (if b = p then 1 else 0) +
      (if c = p then 1 else 0) + (if d = p then 1 else 0) := by
    intro p
    rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero) hd.ne_zero,
      Nat.factorization_mul (mul_ne_zero ha.ne_zero hb.ne_zero) hc.ne_zero,
      Nat.factorization_mul ha.ne_zero hb.ne_zero,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      ha.factorization, hb.factorization, hc.factorization, hd.factorization,
      Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
  have hcard4 : ({a, b, c, d} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne, had_ne]),
      Finset.card_insert_of_notMem (by simp [hbc_ne, hbd_ne]), Finset.card_pair hcd_ne]
  have hJsum : (∑ u ∈ ({a, b, c, d} : Finset ℕ), ∑ v ∈ ({a, b, c, d} : Finset ℕ),
      if u ^ 2 * v ∣ a * b * c * d ∧ u ^ 4 < a * b * c * d ∧ (u * v) ^ 2 < a * b * c * d
      then (1 : ℕ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
    have hnot : ¬ (u ^ 2 * v ∣ a * b * c * d) := by
      have huP : Nat.Prime u := by simp at hu; rcases hu with rfl | rfl | rfl | rfl <;> assumption
      have hvP : Nat.Prime v := by simp at hv; rcases hv with rfl | rfl | rfl | rfl <;> assumption
      rw [prime_sq_mul_dvd_iff hq0 huP hvP]
      have hf1 : (a * b * c * d).factorization u ≤ 1 := by
        rw [hfac]; simp at hu
        rcases hu with rfl | rfl | rfl | rfl <;>
          simp [hab_ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd_ne,
            hab_ne.symm, hac_ne.symm, had_ne.symm, hbc_ne.symm, hbd_ne.symm, hcd_ne.symm]
      rintro (⟨_, h3⟩ | ⟨_, h2, _⟩) <;> omega
    simp [hnot]
  rw [omega4_setup ha hb hc hd (Nat.le_of_lt hab) (Nat.le_of_lt hbc) (Nat.le_of_lt hcd) hbound,
    hP, hcard4, hJsum]
  simp only [sum_quad hab_ne hac_ne had_ne hbc_ne hbd_ne hcd_ne]
  have hHab : (a * b) ^ 2 ≤ a * b * c * d := by
    have h1 : (a * b) ^ 2 = (a * b) * (a * b) := by ring
    have h2 : a * b * c * d = (a * b) * (c * d) := by ring
    rw [h1, h2]
    exact Nat.mul_le_mul_left (a * b) (Nat.mul_le_mul (Nat.le_of_lt hac) (Nat.le_of_lt hbd))
  have hHac : (a * c) ^ 2 ≤ a * b * c * d := by
    have h1 : (a * c) ^ 2 = (a * c) * (a * c) := by ring
    have h2 : a * b * c * d = (a * c) * (b * d) := by ring
    rw [h1, h2]
    exact Nat.mul_le_mul_left (a * c) (Nat.mul_le_mul (Nat.le_of_lt hab) (Nat.le_of_lt hcd))
  have hHbd : ¬ ((b * d) ^ 2 ≤ a * b * c * d) := by
    intro h
    have h1 : (b * d) ^ 2 = (b * d) * (b * d) := by ring
    have h2 : a * b * c * d = (b * d) * (a * c) := by ring
    rw [h1, h2] at h
    have := Nat.le_of_mul_le_mul_left h (mul_pos hb.pos hd.pos)
    have : a * c < b * d := Nat.mul_lt_mul'' hab hcd
    omega
  have hHcd : ¬ ((c * d) ^ 2 ≤ a * b * c * d) := by
    intro h
    have h1 : (c * d) ^ 2 = (c * d) * (c * d) := by ring
    have h2 : a * b * c * d = (c * d) * (a * b) := by ring
    rw [h1, h2] at h
    have := Nat.le_of_mul_le_mul_left h (mul_pos hc.pos hd.pos)
    have : a * b < c * d := Nat.mul_lt_mul'' hac hbd
    omega
  have hHad_iff : (a * d) ^ 2 ≤ a * b * c * d ↔ a * d ≤ b * c := by
    have h1 : (a * d) ^ 2 = (a * d) * (a * d) := by ring
    have h2 : a * b * c * d = (a * d) * (b * c) := by ring
    rw [h1, h2]; exact Nat.mul_le_mul_left_iff (mul_pos ha.pos hd.pos)
  have hHbc_iff : (b * c) ^ 2 ≤ a * b * c * d ↔ b * c ≤ a * d := by
    have h1 : (b * c) ^ 2 = (b * c) * (b * c) := by ring
    have h2 : a * b * c * d = (b * c) * (a * d) := by ring
    rw [h1, h2]; exact Nat.mul_le_mul_left_iff (mul_pos hb.pos hc.pos)
  have had_ne_bc : a * d ≠ b * c := by
    intro heq
    have ha2 : 2 ≤ a := ha.two_le
    have hdvd : a ∣ b * c := ⟨d, by linarith⟩
    rcases ha.dvd_mul.mp hdvd with h1 | h2
    · rcases hb.eq_one_or_self_of_dvd a h1 with h | h <;> omega
    · rcases hc.eq_one_or_self_of_dvd a h2 with h | h <;> omega
  rcases lt_or_gt_of_ne had_ne_bc with hadbc | hbcad
  · have hHad : (a * d) ^ 2 ≤ a * b * c * d := hHad_iff.mpr (Nat.le_of_lt hadbc)
    have hHbc : ¬ ((b * c) ^ 2 ≤ a * b * c * d) := by rw [hHbc_iff]; omega
    simp [hab, hac, had, hbc, hbd, hcd,
      not_lt.mpr (Nat.le_of_lt hab), not_lt.mpr (Nat.le_of_lt hac), not_lt.mpr (Nat.le_of_lt had),
      not_lt.mpr (Nat.le_of_lt hbc), not_lt.mpr (Nat.le_of_lt hbd), not_lt.mpr (Nat.le_of_lt hcd),
      hHab, hHac, hHad, hHbc, hHbd, hHcd]
  · have hHad : ¬ ((a * d) ^ 2 ≤ a * b * c * d) := by rw [hHad_iff]; omega
    have hHbc : (b * c) ^ 2 ≤ a * b * c * d := hHbc_iff.mpr (Nat.le_of_lt hbcad)
    simp [hab, hac, had, hbc, hbd, hcd,
      not_lt.mpr (Nat.le_of_lt hab), not_lt.mpr (Nat.le_of_lt hac), not_lt.mpr (Nat.le_of_lt had),
      not_lt.mpr (Nat.le_of_lt hbc), not_lt.mpr (Nat.le_of_lt hbd), not_lt.mpr (Nat.le_of_lt hcd),
      hHab, hHac, hHad, hHbc, hHbd, hHcd]

private lemma score77_counterexample {a b : ℕ} (ha : Nat.Prime a) (hb : Nat.Prime b)
    (hab : a < b) (hcube : a ^ 3 < b ^ 2) (hsq : b < a ^ 2) :
    score77 (a ^ 3 * b) = 1 := by
  classical
  have hne : a ≠ b := Nat.ne_of_lt hab
  have ha2 : 2 ≤ a := ha.two_le
  have hb2 : 2 ≤ b := hb.two_le
  set q := a ^ 3 * b
  have hq0 : q ≠ 0 := by positivity
  have hP : q.primeFactors = {a, b} := by
    change (a ^ 3 * b).primeFactors = {a, b}
    rw [Nat.primeFactors_mul (pow_ne_zero 3 ha.ne_zero) hb.ne_zero,
      Nat.primeFactors_pow a (by norm_num), ha.primeFactors, hb.primeFactors]
    ext p; simp
  have hfac : ∀ p, q.factorization p = (if a = p then 3 else 0) + (if b = p then 1 else 0) := by
    intro p
    change (a ^ 3 * b).factorization p = _
    rw [Nat.factorization_mul (pow_ne_zero 3 ha.ne_zero) hb.ne_zero,
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      ha.factorization, hb.factorization, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> omega
  rw [score77_as_sums, hP]
  simp only [sum_pair hne]
  have hHab : ¬ ((a * b) ^ 2 ≤ q) := by
    intro h
    have h1 : (a * b) ^ 2 = (a ^ 2 * b) * b := by ring
    have h2 : q = (a ^ 2 * b) * a := by dsimp only [q]; ring
    rw [h1, h2] at h
    have := Nat.le_of_mul_le_mul_left h (mul_pos (pow_pos ha.pos 2) hb.pos)
    omega
  have ha3 : a ^ 3 ≤ q := Nat.le_mul_of_pos_right (a ^ 3) hb.pos
  have hb3_gt : q < b ^ 3 := by
    have h1 : b ^ 3 = b ^ 2 * b := by ring
    rw [h1]; exact Nat.mul_lt_mul_of_pos_right hcube hb.pos
  have hVa : a ^ 2 ≤ q := by
    have : a ^ 2 ≤ a ^ 3 := Nat.pow_le_pow_right ha.pos (by norm_num)
    omega
  have hVb : b ^ 2 ≤ q := by
    have h1 : b ^ 2 = b * b := by ring
    have h2 : b < a ^ 3 := lt_of_lt_of_le hsq (Nat.pow_le_pow_right ha.pos (by norm_num))
    rw [h1]; exact Nat.mul_le_mul_right b (Nat.le_of_lt h2)
  have hJaa : a ^ 2 * a ∣ q ∧ a ^ 4 < q ∧ (a * a) ^ 2 < q := by
    refine ⟨⟨b, by dsimp only [q]; ring⟩, ?_, ?_⟩
    · have h1 : a ^ 4 = a ^ 3 * a := by ring
      rw [h1]; exact Nat.mul_lt_mul_of_pos_left hab (pow_pos ha.pos 3)
    · have h1 : (a * a) ^ 2 = a ^ 3 * a := by ring
      rw [h1]; exact Nat.mul_lt_mul_of_pos_left hab (pow_pos ha.pos 3)
  have hJab : ¬ ((a * b) ^ 2 < q) := fun h => hHab (Nat.le_of_lt h)
  have hJba : ¬ ((b * a) ^ 2 < q) := by rw [mul_comm b a]; exact hJab
  have hJbb : ¬ (b ^ 2 * b ∣ q) := by
    rw [prime_sq_mul_dvd_iff hq0 hb hb]
    rintro (⟨_, h3⟩ | ⟨h, _⟩)
    · rw [hfac] at h3; simp [hne] at h3
    · exact h rfl
  simp [hab, not_lt.mpr (Nat.le_of_lt hab), hHab, ha3, not_lt.mpr ha3, hb3_gt, not_le.mpr hb3_gt,
    hVa, hVb, hJaa, hJab, hJba, hJbb]

theorem Conjectures.Goldbach.Hpz77vSharp : (by
  classical
  exact
    let score := fun q : ℕ =>
      let P := q.primeFactors
      let D := P ×ˢ P
      let X := (D.filter fun t => t.1^3 ≤ q ∧ q < t.2^3 ∧ t.2^2 ≤ q).card
      let B := D.filter fun t => t.1 ≤ t.2 ∧ t.1*t.2 ∣ q ∧ (t.1*t.2)^2 ≤ q
      let V := (P.filter fun p => p^2 ≤ q).card
      let H := (B.filter fun t => t.1 < t.2).card
      let J := (D.filter fun t => t.1^2*t.2 ∣ q ∧ t.1^4 < q ∧ (t.1*t.2)^2 < q).card
      (1:ℤ) + H + X + J - V
    (∀ q : ℕ, 1 < q → (∀ p ∈ q.primeFactors, q^2 < p^9) →
      score q = (if Nat.Prime q then 1 else 0)) ∧
    ∀ N : ℕ, ∃ a b : ℕ, Nat.Prime a ∧ Nat.Prime b ∧ N < a ∧ a < b ∧
      let q := a^3*b
      (∀ p ∈ q.primeFactors, q < p^5) ∧ a^9 < q^2 ∧ q^2 < 4*a^9 ∧
        ¬ Nat.Prime q ∧ score q = 1) := by
  classical
  dsimp only
  constructor
  · intro q hq1 hbound
    have hq0 : q ≠ 0 := by omega
    have hprod : q.primeFactorsList.prod = q := Nat.prod_primeFactorsList hq0
    have hsorted : q.primeFactorsList.Pairwise (· ≤ ·) := (Nat.primeFactorsList_sorted q).pairwise
    have hmemP : ∀ p ∈ q.primeFactorsList, Nat.Prime p :=
      fun p hp => Nat.prime_of_mem_primeFactorsList hp
    have hmemF : ∀ p ∈ q.primeFactorsList, p ∈ q.primeFactors := by
      intro p hp
      rw [primeFactors_eq_toFinset hq0, List.mem_toFinset]
      exact hp
    change score77 q = if Nat.Prime q then 1 else 0
    match hL : q.primeFactorsList with
    | [] =>
      rw [hL] at hprod; simp at hprod; omega
    | [a] =>
      rw [hL] at hprod hmemP; simp at hprod; subst hprod
      have ha : Nat.Prime a := hmemP a (by simp)
      simp only [ha, ↓reduceIte]
      exact score77_prime ha
    | [a, b] =>
      rw [hL] at hprod hsorted hmemP
      simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
      have ha : Nat.Prime a := hmemP a (by simp)
      have hb : Nat.Prime b := hmemP b (by simp)
      have hab : a ≤ b := (List.pairwise_cons.mp hsorted).1 b (by simp)
      have hnp : ¬ Nat.Prime (a * b) := Nat.not_prime_mul ha.ne_one hb.ne_one
      rw [← hprod]; simp only [hnp, ↓reduceIte]
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact score77_sq ha
      · exact score77_pq ha hb hlt
    | [a, b, c] =>
      rw [hL] at hprod hsorted hmemP hmemF
      simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
      have hq_eq : a * b * c = q := by linarith
      have ha : Nat.Prime a := hmemP a (by simp)
      have hb : Nat.Prime b := hmemP b (by simp)
      have hc : Nat.Prime c := hmemP c (by simp)
      have hab : a ≤ b := (List.pairwise_cons.mp hsorted).1 b (by simp)
      have hbc : b ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 c (by simp)
      have hnp : ¬ Nat.Prime (a * b * c) :=
        Nat.not_prime_mul (by
          have := ha.two_le
          have := hb.two_le
          have h4 : 4 ≤ a * b := by nlinarith
          omega) hc.ne_one
      have hba : (a * b * c) ^ 2 < a ^ 9 := by rw [hq_eq]; exact hbound a (hmemF a (by simp))
      rw [← hq_eq]; simp only [hnp, ↓reduceIte]
      rcases eq_or_lt_of_le hab with rfl | hablt <;> rcases eq_or_lt_of_le hbc with rfl | hbclt
      · exact score77_cube ha
      · exact score77_p2q ha hc hbclt
      · exact score77_pq2 ha hb hablt
      · exact score77_pqr ha hb hc hablt hbclt hba
    | [a, b, c, d] =>
      rw [hL] at hprod hsorted hmemP hmemF
      simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
      have hq_eq : a * b * c * d = q := by linarith
      have ha : Nat.Prime a := hmemP a (by simp)
      have hb : Nat.Prime b := hmemP b (by simp)
      have hc : Nat.Prime c := hmemP c (by simp)
      have hd : Nat.Prime d := hmemP d (by simp)
      have hab : a ≤ b := (List.pairwise_cons.mp hsorted).1 b (by simp)
      have hbc : b ≤ c := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 c (by simp)
      have hcd : c ≤ d :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 d (by simp)
      have hnp : ¬ Nat.Prime (a * b * c * d) :=
        Nat.not_prime_mul (by
          have := ha.two_le
          have := hb.two_le
          have := hc.two_le
          have h1 : 4 ≤ a * b := by nlinarith
          have h2 : 8 ≤ a * b * c := by nlinarith
          omega) hd.ne_one
      have hba : (a * b * c * d) ^ 2 < a ^ 9 := by rw [hq_eq]; exact hbound a (hmemF a (by simp))
      rw [← hq_eq]; simp only [hnp, ↓reduceIte]
      rcases eq_or_lt_of_le hab with rfl | hablt <;>
      rcases eq_or_lt_of_le hbc with rfl | hbclt <;>
      rcases eq_or_lt_of_le hcd with rfl | hcdlt
      · exact score77_p4 ha hba
      · exact score77_p3q ha hd hcdlt hba
      · exact score77_p2q2 ha hc hbclt hba
      · exact score77_p2qr ha hc hd hbclt hcdlt hba
      · exact score77_pq3 ha hb hablt hba
      · exact score77_pq2r ha hb hd hablt hcdlt hba
      · exact score77_pqr2 ha hb hc hablt hbclt hba
      · exact score77_pqrs ha hb hc hd hablt hbclt hcdlt hba
    | a :: b :: c :: d :: e :: rest =>
      exfalso
      rw [hL] at hprod hsorted hmemP hmemF
      have ha : Nat.Prime a := hmemP a (by simp)
      have hall : ∀ x ∈ a :: b :: c :: d :: e :: rest, a ≤ x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact le_rfl
        · exact (List.pairwise_cons.mp hsorted).1 x hxt
      have hpow : a ^ (a :: b :: c :: d :: e :: rest).length ≤ q := by
        rw [← hprod]; exact pow_len_le_prod _ hall
      have h5 : a ^ 5 ≤ q := le_trans (Nat.pow_le_pow_right ha.pos (by simp)) hpow
      have h10 : a ^ 10 ≤ q ^ 2 := by
        have : (a ^ 5) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left h5 2
        have h1 : (a ^ 5) ^ 2 = a ^ 10 := by ring
        omega
      have h9 : q ^ 2 < a ^ 9 := hbound a (hmemF a (by simp))
      have hlt : a ^ 9 < a ^ 10 := Nat.pow_lt_pow_right ha.one_lt (by norm_num)
      omega
  · intro N
    obtain ⟨a, haN, ha⟩ := Nat.exists_infinite_primes (max N 4 + 1)
    have hNa : N < a := by omega
    have ha5 : 5 ≤ a := by omega
    set m := Nat.sqrt (a ^ 3)
    have hm_le : m ^ 2 ≤ a ^ 3 := by have := Nat.sqrt_le (a ^ 3); nlinarith
    have hm_gt : a ^ 3 < (m + 1) ^ 2 := by have := Nat.lt_succ_sqrt (a ^ 3); nlinarith
    have hm_ge_a : a ≤ m := Nat.le_sqrt.mpr (by nlinarith)
    have hm0 : m ≠ 0 := by omega
    obtain ⟨b, hb, hmb, hb2m⟩ := Nat.exists_prime_lt_and_le_two_mul m hm0
    have hab : a < b := lt_of_le_of_lt hm_ge_a hmb
    have hb_lt_2m : b < 2 * m := by
      rcases lt_or_eq_of_le hb2m with hlt | heq
      · exact hlt
      · exact False.elim ((Nat.not_prime_mul (by norm_num) (by omega)) (heq ▸ hb))
    have hcube : a ^ 3 < b ^ 2 := by
      have : (m + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (Nat.succ_le_of_lt hmb) 2
      omega
    have hb2_lt : b ^ 2 < 4 * a ^ 3 := by
      have h1 : b ^ 2 < (2 * m) ^ 2 := Nat.pow_lt_pow_left hb_lt_2m (by norm_num)
      have h2 : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
      omega
    have hsq : b < a ^ 2 := by
      have h1 : 4 * a ^ 3 < (a ^ 2) ^ 2 := by
        have : (a ^ 2) ^ 2 = a * a ^ 3 := by ring
        nlinarith [pow_pos ha.pos 3]
      have h2 : b ^ 2 < (a ^ 2) ^ 2 := lt_trans hb2_lt h1
      nlinarith
    refine ⟨a, b, ha, hb, hNa, hab, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      have hP : (a ^ 3 * b).primeFactors = {a, b} := by
        rw [Nat.primeFactors_mul (pow_ne_zero 3 ha.ne_zero) hb.ne_zero,
          Nat.primeFactors_pow a (by norm_num), ha.primeFactors, hb.primeFactors]
        ext x; simp
      rw [hP] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with hpa | hpb
      · rw [hpa]
        have h5 : a ^ 5 = a ^ 3 * a ^ 2 := by ring
        rw [h5]; exact Nat.mul_lt_mul_of_pos_left hsq (pow_pos ha.pos 3)
      · rw [hpb]
        have h3 : a ^ 3 < b ^ 4 := by
          have : a ^ 3 < b ^ 3 := Nat.pow_lt_pow_left hab (by norm_num)
          have : b ^ 3 < b ^ 4 := Nat.pow_lt_pow_right hb.one_lt (by norm_num)
          omega
        have h5 : b ^ 5 = b ^ 4 * b := by ring
        rw [h5]; exact Nat.mul_lt_mul_of_pos_right h3 hb.pos
    · have h1 : a ^ 9 = a ^ 6 * a ^ 3 := by ring
      have h2 : (a ^ 3 * b) ^ 2 = a ^ 6 * b ^ 2 := by ring
      rw [h1, h2]; exact Nat.mul_lt_mul_of_pos_left hcube (pow_pos ha.pos 6)
    · have h1 : 4 * a ^ 9 = a ^ 6 * (4 * a ^ 3) := by ring
      have h2 : (a ^ 3 * b) ^ 2 = a ^ 6 * b ^ 2 := by ring
      rw [h1, h2]; exact Nat.mul_lt_mul_of_pos_left hb2_lt (pow_pos ha.pos 6)
    · exact Nat.not_prime_mul (by nlinarith [pow_two a]) hb.ne_one
    · change score77 (a ^ 3 * b) = 1
      exact score77_counterexample ha hb hab hcube hsq
