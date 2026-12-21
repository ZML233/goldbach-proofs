import Mathlib

private lemma hpz84s_cnt (k : ℕ) (a : ℕ → ℕ) (h : ∀ i < k, a i < a (i+1)) :
    ∃ A : ℕ → ℕ, (∀ x, A x ≤ k+1) ∧ (∀ x i, i ≤ k → (a i ≤ x ↔ i < A x)) ∧
      (∀ x y, x ≤ y → A x ≤ A y) ∧ A 0 ≤ 1 ∧ (∀ x, A (x+1) ≤ A x + 1) := by
  have hmono : ∀ i j, i ≤ j → j ≤ k → a i ≤ a j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j hj ih => intro hjk; exact le_trans (ih (by omega)) (le_of_lt (h j (by omega)))
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℕ, ∀ x, A x = sInf {i | k < i ∨ x < a i} :=
    ⟨fun x => sInf {i | k < i ∨ x < a i}, fun _ => rfl⟩
  have hbd : ∀ x, A x ≤ k+1 := by
    intro x
    rw [hA]
    exact Nat.sInf_le (show k+1 ∈ {i | k < i ∨ x < a i} from Or.inl (Nat.lt_succ_self k))
  have hmem : ∀ x, k < A x ∨ x < a (A x) := by
    intro x
    have h1 : A x ∈ {i | k < i ∨ x < a i} := by
      rw [hA]
      exact Nat.sInf_mem ⟨k+1, Or.inl (Nat.lt_succ_self k)⟩
    exact h1
  have hmin : ∀ x i, (k < i ∨ x < a i) → A x ≤ i := by
    intro x i hi
    rw [hA]
    exact Nat.sInf_le hi
  have hle : ∀ x i, i ≤ k → (a i ≤ x ↔ i < A x) := by
    intro x i hi
    constructor
    · intro hax
      by_contra hc
      rcases hmem x with h1 | h1
      · omega
      · have := hmono (A x) i (by omega) hi
        omega
    · intro hlt
      by_contra hc
      have := hmin x i (Or.inr (by omega))
      omega
  refine ⟨A, hbd, hle, ?_, ?_, ?_⟩
  · intro x y hxy
    by_contra hc
    have h1 := hbd x
    have h2 : a (A y) ≤ x := (hle x (A y) (by omega)).mpr (by omega)
    have h3 := (hle y (A y) (by omega)).mp (by omega)
    omega
  · by_contra hc
    have h0 := hbd 0
    have h1 : a 1 ≤ 0 := (hle 0 1 (by omega)).mpr (by omega)
    have h2 : a 0 < a 1 := h 0 (by omega)
    omega
  · intro x
    by_contra hc
    have h0 := hbd (x+1)
    have h1 : a (A x + 1) ≤ x+1 := (hle (x+1) (A x + 1) (by omega)).mpr (by omega)
    have h2 : ¬ (a (A x) ≤ x) := fun hh => by
      have := (hle x (A x) (by omega)).mp hh
      omega
    have h3 := h (A x) (by omega)
    omega

private lemma hpz84s_card (k : ℕ) (a A : ℕ → ℕ) (hbd : ∀ x, A x ≤ k+1)
    (hle : ∀ x i, i ≤ k → (a i ≤ x ↔ i < A x)) (j : ℕ)
    [inst : DecidablePred fun i => a i = j] :
    (@Finset.filter ℕ (fun i => a i = j) inst (Finset.range (k+1))).card =
      A j - (if j = 0 then 0 else A (j-1)) := by
  by_cases hj : j = 0
  · have hs : (@Finset.filter ℕ (fun i => a i = j) inst (Finset.range (k+1))) =
        Finset.range (A j) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        exact (hle j i (by omega)).mp (by omega)
      · intro h1
        have := hbd j
        have h2 := (hle j i (by omega)).mpr h1
        exact ⟨by omega, by omega⟩
    have e : (if j = 0 then 0 else A (j-1)) = 0 := if_pos hj
    rw [e, hs, Finset.card_range, Nat.sub_zero]
  · have hs : (@Finset.filter ℕ (fun i => a i = j) inst (Finset.range (k+1))) =
        Finset.Ico (A (j-1)) (A j) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, (hle j i (by omega)).mp (by omega)⟩
        by_contra hcon
        have := (hle (j-1) i (by omega)).mpr (by omega)
        omega
      · rintro ⟨h1, h2⟩
        have := hbd j
        have h3 := (hle j i (by omega)).mpr h2
        have h4 : ¬ (a i ≤ j - 1) := fun hh => by
          have := (hle (j-1) i (by omega)).mp hh
          omega
        exact ⟨by omega, by omega⟩
    have e : (if j = 0 then 0 else A (j-1)) = A (j-1) := if_neg hj
    rw [e, hs, Nat.card_Ico]

private lemma hpz84s_V (X H : ℕ → ℤ) (k n : ℕ) (a A : ℕ → ℕ)
    (hle : ∀ x i, i ≤ k → (a i ≤ x ↔ i < A x)) (h0 : a 0 = 0) (hk : a k = n) :
    ∑ i ∈ Finset.range k, (X (a (i+1)) - X (a i)) * H (a (i+1)) =
    ∑ j ∈ Finset.range n, (X (j+1) - X j) * H (a (A j)) := by
  have hmono : ∀ i j, i ≤ j → j ≤ k → a i ≤ a j := by
    intro i j hij hjk
    have h1 := (hle (a j) j hjk).mp le_rfl
    exact (hle (a j) i (by omega)).mpr (by omega)
  have htele : ∀ p q, p ≤ q → ∑ j ∈ Finset.Ico p q, (X (j+1) - X j) = X q - X p := by
    intro p q hpq
    induction q, hpq using Nat.le_induction with
    | base => simp
    | succ q hq ih => rw [Finset.sum_Ico_succ_top hq, ih]; ring
  have hstep : ∀ i, i < k → (X (a (i+1)) - X (a i)) * H (a (i+1)) =
      ∑ j ∈ Finset.Ico (a i) (a (i+1)), (X (j+1) - X j) * H (a (A j)) := by
    intro i hi
    have hA : ∀ j ∈ Finset.Ico (a i) (a (i+1)),
        (X (j+1) - X j) * H (a (A j)) = (X (j+1) - X j) * H (a (i+1)) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have h1 := (hle j i (by omega)).mp hj.1
      have h2 : ¬ (i + 1 < A j) := fun hh => by
        have := (hle j (i+1) (by omega)).mpr hh
        omega
      have e : A j = i + 1 := by omega
      rw [e]
    rw [Finset.sum_congr rfl hA, ← Finset.sum_mul,
      htele _ _ (hmono i (i+1) (by omega) (by omega))]
  have hsum : ∀ m, m ≤ k → ∑ i ∈ Finset.range m, (X (a (i+1)) - X (a i)) * H (a (i+1)) =
      ∑ j ∈ Finset.Ico (a 0) (a m), (X (j+1) - X j) * H (a (A j)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega), hstep m (by omega)]
      exact Finset.sum_Ico_consecutive _ (hmono 0 m (by omega) (by omega))
        (hmono m (m+1) (by omega) (by omega))
  rw [hsum k le_rfl, h0, hk, Finset.range_eq_Ico]

private lemma hpz84s_w (N : ℕ → ℕ) (hN : ∀ x y, x ≤ y → N x ≤ N y) (m n : ℕ)
    (hm : m < N n) (x : ℕ) :
    sInf {y | m < N y} ≤ x ↔ m < N x := by
  constructor
  · intro h
    have hmem : sInf {y | m < N y} ∈ {y | m < N y} := Nat.sInf_mem ⟨n, hm⟩
    have h2 : m < N (sInf {y | m < N y}) := hmem
    exact lt_of_lt_of_le h2 (hN _ _ h)
  · intro h
    exact Nat.sInf_le h

theorem Conjectures.Goldbach.Hpz84sWeave : (by
  classical
  exact
    ∀ (n : ℕ) (X H : ℕ → ℤ), 0 < n → StrictMono X → Antitone H →
      (∀ i ≤ n, 0 ≤ H i) →
      let path := fun (k : ℕ) (a : ℕ → ℕ) =>
        a 0 = 0 ∧ a k = n ∧ ∀ i < k, a i < a (i+1)
      let V := fun (k : ℕ) (a : ℕ → ℕ) =>
        ∑ i ∈ Finset.range k, (X (a (i+1)) - X (a i)) * H (a (i+1))
      ∀ (r s : ℕ) (a b : ℕ → ℕ), path r a → path s b →
        let u := (r+s+1)/2
        let v := (r+s)/2
        ∃ c d, path u c ∧ path v d ∧
          (∀ i ≤ v, c i ≤ d i) ∧ (∀ i < u, d i ≤ c (i+1)) ∧
          (∀ j : ℕ, ((Finset.range (r+1)).filter fun i => a i = j).card +
            ((Finset.range (s+1)).filter fun i => b i = j).card =
            ((Finset.range (u+1)).filter fun i => c i = j).card +
            ((Finset.range (v+1)).filter fun i => d i = j).card) ∧
          V r a + V s b ≤ V u c + V v d) := by
  classical
  intro n X H hn hX hH hHnn
  dsimp only
  rintro r s a b ⟨ha0, har, hast⟩ ⟨hb0, hbs, hbst⟩
  generalize hu : (r+s+1)/2 = u
  generalize hv : (r+s)/2 = v
  obtain ⟨A, hAbd, hAle, hAmono, hA0, hAJ⟩ := hpz84s_cnt r a hast
  obtain ⟨B, hBbd, hBle, hBmono, hB0, hBJ⟩ := hpz84s_cnt s b hbst
  have hNmono : ∀ x y, x ≤ y → A x + B x ≤ A y + B y :=
    fun x y h => Nat.add_le_add (hAmono x y h) (hBmono x y h)
  have hAn : A n = r + 1 := by
    have := hAbd n
    have := (hAle n r le_rfl).mp (by omega)
    omega
  have hBn : B n = s + 1 := by
    have := hBbd n
    have := (hBle n s le_rfl).mp (by omega)
    omega
  have hAlt : ∀ x, x < n → A x ≤ r := by
    intro x hx
    by_contra hc
    have := (hAle x r le_rfl).mpr (by omega)
    omega
  have hBlt : ∀ x, x < n → B x ≤ s := by
    intro x hx
    by_contra hc
    have := (hBle x s le_rfl).mpr (by omega)
    omega
  have hA0' : 0 < A 0 := (hAle 0 0 (by omega)).mp (by omega)
  have hB0' : 0 < B 0 := (hBle 0 0 (by omega)).mp (by omega)
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, ∀ i, c i = sInf {y | 2*i < A y + B y} :=
    ⟨fun i => sInf {y | 2*i < A y + B y}, fun _ => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℕ, ∀ i, d i = sInf {y | 2*i+1 < A y + B y} :=
    ⟨fun i => sInf {y | 2*i+1 < A y + B y}, fun _ => rfl⟩
  have hcle : ∀ x i, i ≤ u → (c i ≤ x ↔ 2*i < A x + B x) := by
    intro x i hi
    have key := hpz84s_w (fun y => A y + B y) hNmono (2*i) n
      (by show 2*i < A n + B n; omega) x
    rw [hc]
    exact key
  have hdle : ∀ x i, i ≤ v → (d i ≤ x ↔ 2*i+1 < A x + B x) := by
    intro x i hi
    have key := hpz84s_w (fun y => A y + B y) hNmono (2*i+1) n
      (by show 2*i+1 < A n + B n; omega) x
    rw [hd]
    exact key
  have hc0 : c 0 = 0 := by
    have := (hcle 0 0 (by omega)).mpr (by omega)
    omega
  have hd0 : d 0 = 0 := by
    have := (hdle 0 0 (by omega)).mpr (by omega)
    omega
  have hcu : c u = n := by
    have h1 := (hcle n u le_rfl).mpr (by omega)
    have h2 : ¬ (c u ≤ n - 1) := fun hh => by
      have := (hcle (n-1) u le_rfl).mp hh
      have := hAlt (n-1) (by omega)
      have := hBlt (n-1) (by omega)
      omega
    omega
  have hdv : d v = n := by
    have h1 := (hdle n v le_rfl).mpr (by omega)
    have h2 : ¬ (d v ≤ n - 1) := fun hh => by
      have := (hdle (n-1) v le_rfl).mp hh
      have := hAlt (n-1) (by omega)
      have := hBlt (n-1) (by omega)
      omega
    omega
  have hcst : ∀ i, i < u → c i < c (i+1) := by
    intro i hi
    by_contra hcon
    have h1 := (hcle (c i) (i+1) (by omega)).mp (by omega)
    rcases Nat.eq_zero_or_pos (c i) with hz | hpos
    · rw [hz] at h1
      omega
    · have h3 : ¬ (2*i < A (c i - 1) + B (c i - 1)) := fun hh => by
        have := (hcle (c i - 1) i (by omega)).mpr hh
        omega
      have h4 := hAJ (c i - 1)
      have h5 := hBJ (c i - 1)
      have e : c i - 1 + 1 = c i := by omega
      rw [e] at h4 h5
      omega
  have hdst : ∀ i, i < v → d i < d (i+1) := by
    intro i hi
    by_contra hcon
    have h1 := (hdle (d i) (i+1) (by omega)).mp (by omega)
    rcases Nat.eq_zero_or_pos (d i) with hz | hpos
    · rw [hz] at h1
      omega
    · have h3 : ¬ (2*i+1 < A (d i - 1) + B (d i - 1)) := fun hh => by
        have := (hdle (d i - 1) i (by omega)).mpr hh
        omega
      have h4 := hAJ (d i - 1)
      have h5 := hBJ (d i - 1)
      have e : d i - 1 + 1 = d i := by omega
      rw [e] at h4 h5
      omega
  have hcd : ∀ i, i ≤ v → c i ≤ d i := by
    intro i hi
    have := (hdle (d i) i hi).mp le_rfl
    exact (hcle (d i) i (by omega)).mpr (by omega)
  have hdc : ∀ i, i < u → d i ≤ c (i+1) := by
    intro i hi
    have := (hcle (c (i+1)) (i+1) (by omega)).mp le_rfl
    exact (hdle (c (i+1)) i (by omega)).mpr (by omega)
  obtain ⟨C, hC⟩ : ∃ C : ℕ → ℕ, ∀ x, C x = (A x + B x + 1)/2 :=
    ⟨fun x => (A x + B x + 1)/2, fun _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℕ, ∀ x, D x = (A x + B x)/2 :=
    ⟨fun x => (A x + B x)/2, fun _ => rfl⟩
  have hCbd : ∀ x, C x ≤ u+1 := by
    intro x
    have := hAbd x
    have := hBbd x
    have := hC x
    omega
  have hDbd : ∀ x, D x ≤ v+1 := by
    intro x
    have := hAbd x
    have := hBbd x
    have := hD x
    omega
  have hCle : ∀ x i, i ≤ u → (c i ≤ x ↔ i < C x) := by
    intro x i hi
    rw [hcle x i hi]
    have := hC x
    constructor <;> intro hh <;> omega
  have hDle : ∀ x i, i ≤ v → (d i ≤ x ↔ i < D x) := by
    intro x i hi
    rw [hdle x i hi]
    have := hD x
    constructor <;> intro hh <;> omega
  refine ⟨c, d, ⟨hc0, hcu, hcst⟩, ⟨hd0, hdv, hdst⟩, hcd, hdc, ?_, ?_⟩
  · intro j
    rw [@hpz84s_card r a A hAbd hAle j _, @hpz84s_card s b B hBbd hBle j _,
      @hpz84s_card u c C hCbd hCle j _, @hpz84s_card v d D hDbd hDle j _]
    have c1 := hC j
    have c2 := hC (j-1)
    have d1 := hD j
    have d2 := hD (j-1)
    by_cases hj : j = 0
    · simp only [if_pos hj]
      omega
    · simp only [if_neg hj]
      have := hAmono (j-1) j (by omega)
      have := hBmono (j-1) j (by omega)
      omega
  · rw [hpz84s_V X H r n a A hAle ha0 har, hpz84s_V X H s n b B hBle hb0 hbs,
      hpz84s_V X H u n c C hCle hc0 hcu, hpz84s_V X H v n d D hDle hd0 hdv,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by have := hX (Nat.lt_add_one j); linarith)
    have hAj := hAlt j hj
    have hBj := hBlt j hj
    have hCj := hC j
    have hDj := hD j
    have hboth : ∀ x, a (A j) ≤ x → b (B j) ≤ x → c (C j) ≤ x ∧ d (D j) ≤ x := by
      intro x h1 h2
      have h3 := (hAle x (A j) hAj).mp h1
      have h4 := (hBle x (B j) hBj).mp h2
      exact ⟨(hcle x (C j) (by omega)).mpr (by omega), (hdle x (D j) (by omega)).mpr (by omega)⟩
    have hone : ∀ x, j ≤ x → (a (A j) ≤ x ∨ b (B j) ≤ x) → (c (C j) ≤ x ∨ d (D j) ≤ x) := by
      intro x hjx h
      have m1 := hAmono j x hjx
      have m2 := hBmono j x hjx
      have h3 : A j + B j < A x + B x := by
        rcases h with h | h
        · have := (hAle x (A j) hAj).mp h
          omega
        · have := (hBle x (B j) hBj).mp h
          omega
      by_cases he : (A j + B j) % 2 = 0
      · left
        exact (hcle x (C j) (by omega)).mpr (by omega)
      · right
        exact (hdle x (D j) (by omega)).mpr (by omega)
    have haj : j < a (A j) := by
      by_contra hcon
      have := (hAle j (A j) hAj).mp (by omega)
      omega
    have hbj : j < b (B j) := by
      by_contra hcon
      have := (hBle j (B j) hBj).mp (by omega)
      omega
    rcases le_total (a (A j)) (b (B j)) with hab | hab
    · obtain ⟨k1, k2⟩ := hboth (b (B j)) hab le_rfl
      have g1 := hH k1
      have g2 := hH k2
      have g3 := hH hab
      rcases hone (a (A j)) (by omega) (Or.inl le_rfl) with k3 | k3
      · have g4 := hH k3
        linarith
      · have g4 := hH k3
        linarith
    · obtain ⟨k1, k2⟩ := hboth (a (A j)) le_rfl hab
      have g1 := hH k1
      have g2 := hH k2
      have g3 := hH hab
      rcases hone (b (B j)) (by omega) (Or.inr le_rfl) with k3 | k3
      · have g4 := hH k3
        linarith
      · have g4 := hH k3
        linarith
