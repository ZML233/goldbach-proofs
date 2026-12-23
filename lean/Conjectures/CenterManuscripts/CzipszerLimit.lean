import Mathlib

theorem Conjectures.CenterManuscripts.CzipszerLimit : (by
  classical
  exact let M := fun n : ℕ => sInf {d : ℕ | ∃ A : Finset ℤ, A.card = n ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → n ≤ (A.filter (fun x => x+(k:ℤ) ∈ A)).card + d}; ∃ L : ℝ, Filter.Tendsto (fun n : ℕ => (M n : ℝ) / n) Filter.atTop (nhds L) ∧ IsGLB {x : ℝ | ∃ m : ℕ, 0 < m ∧ x = (M m : ℝ) / m} L ∧ L ≤ 7/11 ∧ L < 2/3) := by
  classical
  intro M
  have h22NeroliVariant : M 22 ≤ 14 := by
    apply Nat.sInf_le
    refine ⟨({1,6,8,15,16,17,18,19,20,21,22,23,24,27,28,30,36,37,38,39,40,41} : Finset ℤ), by decide +kernel, ?_⟩
    intro k hk hu
    interval_cases k <;> decide +kernel
  have hb : ∀ m : ℕ, 0 < m → ∀ n : ℕ, M n ≤ n / m * M m + m*m := by
    intro m hm n
    have hM : ∃ A : Finset ℤ, A.card = m ∧ ∀ k : ℕ, 1 ≤ k → k ≤ m →
        m ≤ (A.filter (fun x => x+(k:ℤ) ∈ A)).card + M m := by
      refine Nat.sInf_mem (s := {d : ℕ | ∃ A : Finset ℤ, A.card = m ∧ ∀ k : ℕ,
        1 ≤ k → k ≤ m → m ≤ (A.filter (fun x => x+(k:ℤ) ∈ A)).card + d}) ?_
      obtain ⟨T,_,hT⟩ := Infinite.exists_superset_card_eq (∅ : Finset ℤ) m (by simp)
      exact ⟨m,T,hT, fun _ _ _ => Nat.le_add_left _ _⟩
    obtain ⟨A,hA,hk⟩ := hM
    let q := n / m
    let r := n % m
    have hr : r < m := Nat.mod_lt _ hm
    have he : n = q*m + r := (Nat.div_add_mod' n m).symm
    let f : (Σ _ : ℕ, ℤ) → ℤ := fun a => a.2 * (q:ℤ) + a.1
    let B := ((Finset.range q).sigma (fun _ => A)).image f
    have hB : B.card ≤ n := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_sigma]
      simp only [hA, Finset.sum_const, Finset.card_range, smul_eq_mul]
      omega
    obtain ⟨C,hBC,hC⟩ := Infinite.exists_superset_card_eq B n hB
    apply Nat.sInf_le
    refine ⟨C,hC,?_⟩
    intro k hk1 hk2
    let l := q-r
    let W := Finset.range l
    let t := fun i : ℕ => (i+k)/q
    let D := fun i : ℕ => A.filter (fun x => x+(t i : ℤ) ∈ A)
    have hi (i : ℕ) (h : i ∈ W) : i + r < q := by
      have : i < q-r := Finset.mem_range.mp h
      omega
    have ht (i : ℕ) (h : i ∈ W) : t i ≤ m := by
      have u := hi i h
      apply Nat.le_of_lt_succ
      rw [show t i = (i+k)/q from rfl, Nat.div_lt_iff_lt_mul (by omega : 0 < q)]
      rw [Nat.succ_mul, Nat.mul_comm m q]
      omega
    have hd (i : ℕ) (h : i ∈ W) : m ≤ (D i).card + M m := by
      by_cases z : t i = 0
      · simp [D, z, hA]
      · exact hk _ (by omega : 1 ≤ t i) (ht i h)
    let T := W.sigma D
    have hV : l*m ≤ T.card + l*M m := by
      have u := Finset.sum_le_sum hd
      dsimp [T]
      rw [Finset.card_sigma]
      simpa only [Finset.sum_add_distrib, Finset.sum_const, W, Finset.card_range,
        smul_eq_mul] using u
    have inj : Set.InjOn f (↑T) := by
      have hlt (i : ℕ) (h : i ∈ W) (j : ℕ) (a b : ℤ) (h' : a < b) :
          a*(q:ℤ)+i < b*(q:ℤ)+j := by
        have y := hi i h
        have e := mul_le_mul_of_nonneg_right (show a+1 ≤ b by omega) (Int.natCast_nonneg q)
        rw [add_mul,one_mul] at e
        omega
      rintro ⟨i,a⟩ ha ⟨j,b⟩ hb hab
      change a*(q:ℤ)+i = b*(q:ℤ)+j at hab
      have aa : i ∈ W := (Finset.mem_sigma.mp ha).1
      have bb : j ∈ W := (Finset.mem_sigma.mp hb).1
      rcases lt_trichotomy a b with h|h|h
      · exact ((hlt i aa j a b h).ne hab).elim
      · subst b
        have h' : i=j := by omega
        subst j
        rfl
      · exact ((hlt j bb i b a h).ne hab.symm).elim
    have sub : T.image f ⊆ C.filter (fun x => x+(k:ℤ) ∈ C) := by
      intro x hx
      obtain ⟨⟨i,a⟩,ha,rfl⟩ := Finset.mem_image.mp hx
      have ii : i ∈ W := (Finset.mem_sigma.mp ha).1
      have ia : a ∈ A ∧ a+(t i:ℤ) ∈ A := Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2
      have u := hi i ii
      refine Finset.mem_filter.mpr ⟨hBC (Finset.mem_image.mpr
        ⟨⟨i,a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),ia.1⟩,rfl⟩),?_⟩
      apply hBC
      refine Finset.mem_image.mpr ⟨⟨(i+k) % q,a+(t i:ℤ)⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega : 0 < q)),ia.2⟩,?_⟩
      have u' : (t i:ℤ)*q + ↑((i+k) % q) = (i:ℤ)+k := by
        exact_mod_cast Nat.div_add_mod' (i+k) q
      dsimp only [f]
      rw [add_mul, add_assoc, u', add_assoc]
    have hU := Finset.card_le_card sub
    rw [Finset.card_image_of_injOn inj] at hU
    have h1 := Nat.mul_le_mul_right m (show q ≤ l+r by dsimp [l]; omega)
    rw [Nat.add_mul] at h1
    have h2 := Nat.mul_le_mul_right (M m) (show l ≤ q by exact Nat.sub_le ..)
    have h3 := Nat.mul_le_mul_right m (show r+1 ≤ m by omega)
    rw [Nat.add_mul,one_mul] at h3
    change n ≤ _ + (q * M m + m*m)
    omega
  let f : ℕ → ℝ := fun n => (M n : ℝ) / n
  let S : Set ℝ := {x | ∃ m : ℕ, 0 < m ∧ x = f m}
  have hne : S.Nonempty := ⟨f 22, 22, by decide, rfl⟩
  have hbd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro x ⟨m, hm, rfl⟩
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hgl : IsGLB S (sInf S) := isGLB_csInf hne hbd
  have hle (m : ℕ) (hm : 0 < m) : sInf S ≤ f m :=
    hgl.1 (show f m ∈ S from ⟨m, hm, rfl⟩)
  have hbound : sInf S ≤ (7 : ℝ) / 11 := by
    apply (hle 22 (by decide)).trans
    have h' : (M 22 : ℝ) ≤ 14 := by exact_mod_cast h22NeroliVariant
    change (M 22 : ℝ) / ((22 : ℕ) : ℝ) ≤ 7 / 11
    norm_num
    linarith
  refine ⟨sInf S, ?_, hgl, hbound, hbound.trans_lt (by norm_num)⟩
  change Filter.Tendsto f Filter.atTop (nhds (sInf S))
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    exact ha.trans_le (hle n hn)
  · intro b hB
    obtain ⟨x, ⟨m, hm, rfl⟩, hmb⟩ := exists_lt_of_csInf_lt hne hB
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    obtain ⟨N, hN⟩ := exists_nat_gt ((m:ℝ) * m / (b - f m))
    filter_upwards [Filter.eventually_ge_atTop N, Filter.eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hn0 : 0 < n := hn1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have he := (div_lt_iff₀ (sub_pos.mpr hmb)).mp (hN.trans_le hNn)
    have hf : f m * (m : ℝ) = (M m : ℝ) := div_mul_cancel₀ _ hm'.ne'
    have hnq : (((n / m : ℕ) : ℝ) * m) ≤ n := by exact_mod_cast Nat.div_mul_le_self n m
    have hfm : 0 ≤ f m := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hh : (M n : ℝ) ≤ ((n / m : ℕ) : ℝ) * M m + (m:ℝ) * m := by
      exact_mod_cast hb m hm n
    have hq := mul_le_mul_of_nonneg_left hnq hfm
    rw [mul_left_comm, hf] at hq
    apply (div_lt_iff₀ hn').mpr
    linarith only [hh, hq, he]
