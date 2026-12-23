import Mathlib
import Conjectures.Goldbach.DswAllOdd
import Conjectures.Goldbach.C2portTwins
import Conjectures.Goldbach.C2portStrongLimit

/- Consequence of Conjectures.Goldbach.DswAllOdd (verified by quietsmile); Conjectures.Goldbach.C2portTwins (verified by uctpexx-hs); Conjectures.Goldbach.C2portStrongLimit (verified by moonriselin).
The lemma is an implication between the frozen statements; nothing else is used. -/
namespace ZzPair

open Filter Topology

theorem dsw_real1 (x : ℝ) (hx : 2 ≤ x) : 1 / (x - 1)^2 ≤ 4 / x^2 := by
  rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 3*x - 2) (by linarith : (0:ℝ) ≤ x - 2)]

theorem dsw_real2 (x : ℝ) (hx : 2 ≤ x) : x / (x - 1) = (1 - 1/x)⁻¹ := by
  have h1 : x ≠ 0 := by linarith
  have h2 : x - 1 ≠ 0 := by linarith
  field_simp

theorem dsw_real3 (x : ℝ) (hx : 3 ≤ x) : 0 < 1 - 1/(x-1)^2 := by
  have h4 : (1:ℝ) < (x - 1)^2 := by nlinarith
  have : 1 / (x - 1)^2 < 1 := by
    rw [div_lt_one (by linarith)]; exact h4
  linarith

theorem dsw_real4 (x : ℝ) (hx : 2 ≤ x) : 0 < (1 - 1/x)⁻¹ := by
  have : 1 / x ≤ 1/2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  exact inv_pos.mpr (by linarith)

theorem dsw_real5 (x : ℝ) : 1 - 1/(x-1)^2 ≤ 1 := by
  have : 0 ≤ 1/(x-1)^2 := by positivity
  linarith

theorem dsw_real_final (a b ε : ℝ) (c : ℕ) (hd : dist (a * (c:ℝ) / b) 1 < min ε (1/2)) :
    0 < c ∧ |a * (c:ℝ) / b - 1| ≤ ε := by
  rw [Real.dist_eq] at hd
  have h1 := lt_of_lt_of_le hd (min_le_left _ _)
  have h2 := lt_of_lt_of_le hd (min_le_right _ _)
  refine ⟨?_, h1.le⟩
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · exfalso
    rw [h0] at h2
    norm_num at h2
  · exact h0

theorem dsw_two (K : Type) [Field K] [Fintype K] (hc : Fintype.card K = 2) (a : K) :
    a = 0 ∨ a = 1 := by
  classical
  by_contra hcon
  push Not at hcon
  have h3 : ({0, 1, a} : Finset K).card = 3 :=
    Finset.card_eq_three.mpr ⟨0, 1, a, zero_ne_one, Ne.symm hcon.1, Ne.symm hcon.2, rfl⟩
  have := Finset.card_le_univ ({0, 1, a} : Finset K)
  omega

theorem dsw_sub (K : Type) [Field K] [Fintype K] (d : ℕ) :
    {P : Polynomial K | P.natDegree ≤ d} ⊆
      (Polynomial.degreeLT K (d+1) : Set (Polynomial K)) := by
  intro P hP
  simp only [Set.mem_ofPred_eq] at hP
  simp only [SetLike.mem_coe, Polynomial.mem_degreeLT]
  exact lt_of_le_of_lt (Polynomial.natDegree_le_iff_degree_le.mp hP)
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d))

theorem dsw_finite (K : Type) [Field K] [Fintype K] (d : ℕ) :
    {P : Polynomial K | P.natDegree ≤ d}.Finite := by
  have hfin : Finite (Polynomial.degreeLT K (d+1)) :=
    Finite.of_equiv _ (Polynomial.degreeLTEquiv K (d+1)).symm.toEquiv
  exact Set.Finite.subset (Set.toFinite _) (dsw_sub K d)

theorem dsw_card (K : Type) [Field K] [Fintype K] (d : ℕ) :
    Set.ncard {P : Polynomial K | P.natDegree ≤ d} ≤ Fintype.card K ^ (d+1) := by
  have hfin : Finite (Polynomial.degreeLT K (d+1)) :=
    Finite.of_equiv _ (Polynomial.degreeLTEquiv K (d+1)).symm.toEquiv
  calc Set.ncard {P : Polynomial K | P.natDegree ≤ d}
      ≤ Set.ncard (Polynomial.degreeLT K (d+1) : Set (Polynomial K)) :=
        Set.ncard_le_ncard (dsw_sub K d) (Set.toFinite _)
    _ = Nat.card (Polynomial.degreeLT K (d+1)) := rfl
    _ = Nat.card (Fin (d+1) → K) := Nat.card_congr (Polynomial.degreeLTEquiv K (d+1)).toEquiv
    _ = Fintype.card K ^ (d+1) := by
        rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem dsw_abs_limit {ι : Type} (B : ℕ → Finset ι) (hB : Monotone B)
    (hex : ∀ i, ∃ d, i ∈ B d)
    (g : ι → ℝ) (hpos : ∀ i, 0 < g i) (hsum : Summable (fun i => g i - 1)) (d0 : ℕ)
    (hle : ∀ d, d0 ≤ d → ∀ i ∈ B (d+1), i ∉ B d → g i ≤ 1) :
    0 < ∏' i, g i ∧ ⨅ k : ℕ, ∏ i ∈ B (d0 + k), g i = ∏' i, g i := by
  classical
  have hlog : Summable (fun i => Real.log (g i)) := by
    have := Real.summable_log_one_add_of_summable hsum
    simpa using this
  have hmul : Multipliable g := Real.multipliable_of_summable_log hpos hlog
  have hpos' : 0 < ∏' i, g i := by
    rw [← Real.rexp_tsum_eq_tprod hpos hlog]; exact Real.exp_pos _
  refine ⟨hpos', ?_⟩
  have ht : Tendsto (fun s : Finset ι => ∏ i ∈ s, g i) atTop (𝓝 (∏' i, g i)) :=
    hmul.hasProd
  have hB' : Tendsto (fun k : ℕ => B (d0 + k)) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun a b hab => hB (by omega)) (fun i => by
      obtain ⟨d, hd⟩ := hex i
      exact ⟨d, hB (by omega) hd⟩)
  have ht2 : Tendsto (fun k : ℕ => ∏ i ∈ B (d0 + k), g i) atTop (𝓝 (∏' i, g i)) :=
    ht.comp hB'
  have hanti : Antitone (fun k : ℕ => ∏ i ∈ B (d0 + k), g i) := by
    refine antitone_nat_of_succ_le (fun k => ?_)
    have hsub : B (d0 + k) ⊆ B (d0 + (k+1)) := hB (by omega)
    rw [← Finset.prod_sdiff hsub]
    have h1 : ∏ i ∈ B (d0 + (k+1)) \ B (d0 + k), g i ≤ 1 := by
      refine Finset.prod_le_one₀ (fun i _ => (hpos i).le) (fun i hi => ?_)
      rw [Finset.mem_sdiff] at hi
      exact hle (d0 + k) (by omega) i hi.1 hi.2
    have h2 : 0 ≤ ∏ i ∈ B (d0 + k), g i := Finset.prod_nonneg (fun i _ => (hpos i).le)
    calc (∏ i ∈ B (d0 + (k+1)) \ B (d0 + k), g i) * ∏ i ∈ B (d0 + k), g i
        ≤ 1 * ∏ i ∈ B (d0 + k), g i := mul_le_mul_of_nonneg_right h1 h2
      _ = ∏ i ∈ B (d0 + k), g i := one_mul _
  have hbdd : BddBelow (Set.range (fun k : ℕ => ∏ i ∈ B (d0 + k), g i)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact Finset.prod_nonneg (fun i _ => (hpos i).le)⟩
  exact tendsto_nhds_unique (tendsto_atTop_ciInf hanti hbdd) ht2

theorem dsw_abs_summable {ι : Type} (B : ℕ → Finset ι) (hB : Monotone B)
    (hex : ∀ i, ∃ d, i ∈ B d)
    (q : ℕ) (hq : 2 ≤ q) (hcard : ∀ d, (B d).card ≤ q ^ (d+1))
    (a : ι → ℝ) (ha0 : ∀ i, 0 ≤ a i) (hB0 : ∀ i ∈ B 0, a i = 0)
    (hbd : ∀ d, ∀ i ∈ B (d+1), i ∉ B d → a i ≤ 4 / ((q:ℝ)^(d+1))^2) : Summable a := by
  classical
  have hqR : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  have key : ∀ d, ∑ i ∈ B d, a i ≤ 8 * q - 4 * q / 2^d := by
    intro d
    induction d with
    | zero =>
      rw [Finset.sum_eq_zero hB0]
      norm_num
      linarith
    | succ d ih =>
      rw [← Finset.sum_sdiff (hB (Nat.le_succ d))]
      have h1 : ∑ i ∈ B (d+1) \ B d, a i ≤ 4 * q / 2^(d+1) := by
        calc ∑ i ∈ B (d+1) \ B d, a i
            ≤ ∑ i ∈ B (d+1) \ B d, 4 / ((q:ℝ)^(d+1))^2 :=
              Finset.sum_le_sum (fun i hi => by
                rw [Finset.mem_sdiff] at hi; exact hbd d i hi.1 hi.2)
          _ = ((B (d+1) \ B d).card : ℝ) * (4 / ((q:ℝ)^(d+1))^2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (q:ℝ)^(d+2) * (4 / ((q:ℝ)^(d+1))^2) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc ((B (d+1) \ B d).card : ℝ) ≤ ((B (d+1)).card : ℝ) := by
                    exact_mod_cast Finset.card_le_card Finset.sdiff_subset
                _ ≤ (q:ℝ)^(d+2) := by exact_mod_cast hcard (d+1)
          _ = 4 * q / (q:ℝ)^(d+1) := by
              have hq1 : (q:ℝ) ≠ 0 := hq0.ne'
              field_simp
              ring
          _ ≤ 4 * q / 2^(d+1) := by
              refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
              exact pow_le_pow_left₀ (by norm_num) hqR _
      have h2 : (4:ℝ) * q / 2^d = 2 * (4 * q / 2^(d+1)) := by
        rw [pow_succ]; field_simp
      linarith
  refine summable_of_sum_le (c := 8 * q) ha0 (fun u => ?_)
  obtain ⟨D, hD⟩ : ∃ D, u ⊆ B D := by
    induction u using Finset.induction_on with
    | empty => exact ⟨0, Finset.empty_subset _⟩
    | insert i s _ ih =>
      obtain ⟨D, hD⟩ := ih
      obtain ⟨d, hd⟩ := hex i
      refine ⟨max D d, ?_⟩
      intro j hj
      rw [Finset.mem_insert] at hj
      rcases hj with rfl | hj
      · exact hB (le_max_right _ _) hd
      · exact hB (le_max_left _ _) (hD hj)
  calc ∑ x ∈ u, a x ≤ ∑ x ∈ B D, a x :=
        Finset.sum_le_sum_of_subset_of_nonneg hD (fun i _ _ => ha0 i)
    _ ≤ 8 * q - 4 * q / 2^D := key D
    _ ≤ 8 * q := by
        have : (0:ℝ) ≤ 4 * q / 2^D := by positivity
        linarith

theorem dsw_count_set (K : Type) [Field K] (n : ℕ) (h : Polynomial K) (hdeg : h.natDegree < n) :
    {P : Polynomial K | (P.Monic ∧ P.natDegree = n ∧ Irreducible P) ∧
      ((Polynomial.C 1 * P + h).Monic ∧ (Polynomial.C 1 * P + h).natDegree = n ∧
        Irreducible (Polynomial.C 1 * P + h))}
    = {P : Polynomial K | (P.Monic ∧ P.natDegree = n) ∧ Irreducible P ∧ Irreducible (P + h)} := by
  ext P
  simp only [Set.mem_ofPred_eq, Polynomial.C_1, one_mul]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, -, -, h6⟩
    exact ⟨⟨h1, h2⟩, h3, h6⟩
  · rintro ⟨⟨h1, h2⟩, h3, h6⟩
    have hd : h.degree < P.degree := by
      rw [Polynomial.degree_eq_natDegree h1.ne_zero, h2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hdeg)
    refine ⟨⟨h1, h2, h3⟩, h1.add_of_left hd, ?_, h6⟩
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [h2]; exact hdeg), h2]

theorem dsw_G_ncard (K : Type) [Field K] [CharP K 2] (n : ℕ) (h : Polynomial K) :
    Set.ncard {P : Polynomial K | (P.Monic ∧ P.natDegree = n ∧ Irreducible P) ∧
      ((h - P).Monic ∧ (h - P).natDegree = n - 1 ∧ Irreducible (h - P))}
    = Set.ncard {Q : Polynomial K | (Q.Monic ∧ Q.natDegree = n - 1) ∧ Irreducible Q ∧
      ((Q + h).Monic ∧ (Q + h).natDegree = n) ∧ Irreducible (Q + h)} := by
  have key : {P : Polynomial K | (P.Monic ∧ P.natDegree = n ∧ Irreducible P) ∧
      ((h - P).Monic ∧ (h - P).natDegree = n - 1 ∧ Irreducible (h - P))}
      = (fun Q : Polynomial K => Q + h) '' {Q : Polynomial K | (Q.Monic ∧ Q.natDegree = n - 1) ∧
        Irreducible Q ∧ ((Q + h).Monic ∧ (Q + h).natDegree = n) ∧ Irreducible (Q + h)} := by
    ext P
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩
      have e : h - P + h = P := by
        rw [CharTwo.sub_eq_add, add_comm h P, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      exact ⟨h - P, ⟨⟨b1, b2⟩, b3, by rw [e]; exact ⟨a1, a2⟩, by rw [e]; exact a3⟩, e⟩
    · rintro ⟨Q, ⟨⟨b1, b2⟩, b3, ⟨a1, a2⟩, a3⟩, rfl⟩
      have e : h - (Q + h) = Q := by
        rw [CharTwo.sub_eq_add, add_comm Q h, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      exact ⟨⟨a1, a2, a3⟩, by rw [e]; exact ⟨b1, b2, b3⟩⟩
  rw [key]
  exact Set.ncard_image_of_injective _ (add_left_injective h)


theorem dsw_S_bridge : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let sigma := fun (x : ℝ) (b : Prop) => if b then x/(x-1) else 1-1/(x-1)^2
    let pref := fun (d : ℕ) (h : Polynomial K) => ∏ᶠ P : Polynomial K, if P.Monic ∧ Irreducible P ∧ P.natDegree ≤ d then sigma (q^P.natDegree) (P ∣ h) else 1
    let S2 := fun h : Polynomial K => ⨅ k : ℕ, pref (h.natDegree+k) h
    let q1 := Fintype.card K
    let S1 := fun h : Polynomial K => ∏' P : {P : Polynomial K // P.Monic ∧ Irreducible P},
      let x : ℝ := (q1 : ℝ) ^ P.val.natDegree
      if P.val ∣ h then (1 - 1 / x)⁻¹ else 1 - 1 / (x - 1)^2
    ∀ h : Polynomial K, h ≠ 0 →
      (Fintype.card K = 2 → (Polynomial.X * (Polynomial.X+1) : Polynomial K) ∣ h) →
      S2 h = S1 h ∧ 0 < S1 h) := by
  intro K _ _
  dsimp only
  intro h hh hA
  classical
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hqR : (2:ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast hq2
  have hdpos : ∀ P : Polynomial K, Irreducible P → 1 ≤ P.natDegree := fun P hP =>
    Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hP)
  have hx2 : ∀ P : Polynomial K, Irreducible P → (2:ℝ) ≤ (Fintype.card K : ℝ) ^ P.natDegree := by
    intro P hP
    calc (2:ℝ) ≤ (Fintype.card K : ℝ) := hqR
      _ = (Fintype.card K : ℝ)^1 := (pow_one _).symm
      _ ≤ (Fintype.card K : ℝ) ^ P.natDegree := pow_le_pow_right₀ (by linarith) (hdpos P hP)
  have hx3 : ∀ P : Polynomial K, P.Monic → Irreducible P → ¬ P ∣ h →
      (3:ℝ) ≤ (Fintype.card K : ℝ) ^ P.natDegree := by
    intro P hm hP hnd
    by_cases hc : Fintype.card K = 2
    · have hd2 : 2 ≤ P.natDegree := by
        by_contra hlt
        have hd1 : P.natDegree = 1 := by have := hdpos P hP; omega
        have hPe := hm.eq_X_add_C hd1
        apply hnd
        rcases dsw_two K hc (P.coeff 0) with h0 | h1
        · rw [hPe, h0, Polynomial.C_0, add_zero]
          exact dvd_trans (dvd_mul_right _ _) (hA hc)
        · rw [hPe, h1, Polynomial.C_1]
          exact dvd_trans (dvd_mul_left _ _) (hA hc)
      have hq : (Fintype.card K : ℝ) = 2 := by rw [hc]; norm_num
      calc (3:ℝ) ≤ 2^2 := by norm_num
        _ ≤ 2 ^ P.natDegree := pow_le_pow_right₀ (by norm_num) hd2
        _ = (Fintype.card K : ℝ) ^ P.natDegree := by rw [hq]
    · have h3 : 3 ≤ Fintype.card K := by omega
      have h3R : (3:ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast h3
      calc (3:ℝ) ≤ (Fintype.card K : ℝ) := h3R
        _ = (Fintype.card K : ℝ)^1 := (pow_one _).symm
        _ ≤ (Fintype.card K : ℝ) ^ P.natDegree := pow_le_pow_right₀ (by linarith) (hdpos P hP)
  have hBmem : ∀ d (P : Polynomial K), P ∈ (dsw_finite K d).toFinset ↔ P.natDegree ≤ d := by
    intro d P
    rw [Set.Finite.mem_toFinset]
    rfl
  have hBmono : Monotone (fun d => (dsw_finite K d).toFinset) := fun a b hab P hP =>
    (hBmem b P).mpr (le_trans ((hBmem a P).mp hP) hab)
  have hBex : ∀ P : Polynomial K, ∃ d, P ∈ (dsw_finite K d).toFinset := fun P =>
    ⟨P.natDegree, (hBmem _ P).mpr le_rfl⟩
  have hBcard : ∀ d, ((dsw_finite K d).toFinset).card ≤ Fintype.card K ^ (d+1) := by
    intro d
    have e := Set.ncard_eq_toFinset_card {P : Polynomial K | P.natDegree ≤ d} (dsw_finite K d)
    rw [← e]
    exact dsw_card K d
  have hndvd : ∀ P : Polynomial K, h.natDegree < P.natDegree → ¬ P ∣ h := fun P hlt hdvd => by
    have := Polynomial.natDegree_le_of_dvd hdvd hh
    omega
  obtain ⟨g, hgdef⟩ : ∃ g : Polynomial K → ℝ, g = fun P => if P.Monic ∧ Irreducible P then
      (if P ∣ h then (1 - 1 / (Fintype.card K : ℝ) ^ P.natDegree)⁻¹
        else 1 - 1 / ((Fintype.card K : ℝ) ^ P.natDegree - 1)^2) else 1 := ⟨_, rfl⟩
  have hg1 : ∀ P : Polynomial K, P.Monic → Irreducible P → P ∣ h →
      g P = (1 - 1 / (Fintype.card K : ℝ) ^ P.natDegree)⁻¹ := by
    intro P h1 h2 h3
    rw [hgdef]
    simp only
    rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h3]
  have hg2 : ∀ P : Polynomial K, P.Monic → Irreducible P → ¬ P ∣ h →
      g P = 1 - 1 / ((Fintype.card K : ℝ) ^ P.natDegree - 1)^2 := by
    intro P h1 h2 h3
    rw [hgdef]
    simp only
    rw [ite_eq_left ⟨h1, h2⟩, ite_eq_right h3]
  have hg3 : ∀ P : Polynomial K, ¬ (P.Monic ∧ Irreducible P) → g P = 1 := by
    intro P h1
    rw [hgdef]
    simp only
    rw [ite_eq_right h1]
  have hgpos : ∀ P, 0 < g P := by
    intro P
    by_cases h1 : P.Monic ∧ Irreducible P
    · by_cases h2 : P ∣ h
      · rw [hg1 P h1.1 h1.2 h2]
        exact dsw_real4 _ (hx2 P h1.2)
      · rw [hg2 P h1.1 h1.2 h2]
        exact dsw_real3 _ (hx3 P h1.1 h1.2 h2)
    · rw [hg3 P h1]
      exact one_pos
  have hsum : Summable (fun P => g P - 1) := by
    obtain ⟨a, hadef⟩ : ∃ a : Polynomial K → ℝ, a = fun P =>
        if P.Monic ∧ Irreducible P ∧ ¬ P ∣ h then
          1 / ((Fintype.card K : ℝ) ^ P.natDegree - 1)^2 else 0 := ⟨_, rfl⟩
    have ha1 : ∀ P : Polynomial K, (P.Monic ∧ Irreducible P ∧ ¬ P ∣ h) →
        a P = 1 / ((Fintype.card K : ℝ) ^ P.natDegree - 1)^2 := by
      intro P h1
      rw [hadef]
      simp only
      rw [ite_eq_left h1]
    have ha2 : ∀ P : Polynomial K, ¬ (P.Monic ∧ Irreducible P ∧ ¬ P ∣ h) → a P = 0 := by
      intro P h1
      rw [hadef]
      simp only
      rw [ite_eq_right h1]
    have ha0 : ∀ P, 0 ≤ a P := by
      intro P
      by_cases h1 : P.Monic ∧ Irreducible P ∧ ¬ P ∣ h
      · rw [ha1 P h1]; positivity
      · rw [ha2 P h1]
    have hasum : Summable a := by
      refine dsw_abs_summable (fun d => (dsw_finite K d).toFinset) hBmono hBex
        (Fintype.card K) hq2 hBcard a ha0 ?_ ?_
      · intro P hP
        rw [hBmem] at hP
        refine ha2 P ?_
        rintro ⟨-, hirr, -⟩
        have := hdpos P hirr
        omega
      · intro d P hP1 hP2
        rw [hBmem] at hP1 hP2
        have hd : P.natDegree = d + 1 := by omega
        by_cases h1 : P.Monic ∧ Irreducible P ∧ ¬ P ∣ h
        · rw [ha1 P h1]
          have h2 := hx2 P h1.2.1
          rw [hd] at h2 ⊢
          exact dsw_real1 _ h2
        · rw [ha2 P h1]; positivity
    have hneg : Summable (fun P => - a P) := hasum.neg
    refine hneg.congr_cofinite ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine Set.Finite.subset (dsw_finite K h.natDegree) ?_
    intro P hP
    simp only [Set.mem_ofPred_eq] at hP ⊢
    by_contra hlt
    apply hP
    have hnd : ¬ P ∣ h := hndvd P (by omega)
    by_cases hc : P.Monic ∧ Irreducible P
    · rw [ha1 P ⟨hc.1, hc.2, hnd⟩, hg2 P hc.1 hc.2 hnd]; ring
    · rw [ha2 P (fun hx => hc ⟨hx.1, hx.2.1⟩), hg3 P hc]; ring
  have hle : ∀ d, h.natDegree ≤ d → ∀ P ∈ (dsw_finite K (d+1)).toFinset,
      P ∉ (dsw_finite K d).toFinset → g P ≤ 1 := by
    intro d hd P hP1 hP2
    rw [hBmem] at hP1 hP2
    have hnd : ¬ P ∣ h := hndvd P (by omega)
    by_cases hc : P.Monic ∧ Irreducible P
    · rw [hg2 P hc.1 hc.2 hnd]
      exact dsw_real5 _
    · rw [hg3 P hc]
  obtain ⟨hpos, hinf⟩ := dsw_abs_limit (fun d => (dsw_finite K d).toFinset) hBmono hBex g
    hgpos hsum h.natDegree hle
  have hS1 : (∏' P : {P : Polynomial K // P.Monic ∧ Irreducible P},
      (if P.val ∣ h then (1 - 1 / (Fintype.card K : ℝ) ^ P.val.natDegree)⁻¹
        else 1 - 1 / ((Fintype.card K : ℝ) ^ P.val.natDegree - 1)^2)) = ∏' P, g P := by
    have hts := tprod_subtype {P : Polynomial K | P.Monic ∧ Irreducible P}
      (fun P => if P ∣ h then (1 - 1 / (Fintype.card K : ℝ) ^ P.natDegree)⁻¹
        else 1 - 1 / ((Fintype.card K : ℝ) ^ P.natDegree - 1)^2)
    refine hts.trans (tprod_congr (fun P => ?_))
    by_cases hc : P.Monic ∧ Irreducible P
    · rw [Set.mulIndicator_of_mem (by exact hc)]
      by_cases h2 : P ∣ h
      · rw [hg1 P hc.1 hc.2 h2, ite_eq_left h2]
      · rw [hg2 P hc.1 hc.2 h2, ite_eq_right h2]
    · rw [Set.mulIndicator_of_notMem (by exact hc), hg3 P hc]
  have hpref : ∀ d : ℕ, (∏ᶠ P : Polynomial K, if P.Monic ∧ Irreducible P ∧ P.natDegree ≤ d then
      (if P ∣ h then (Fintype.card K : ℝ) ^ P.natDegree / ((Fintype.card K : ℝ) ^ P.natDegree - 1)
        else 1 - 1 / ((Fintype.card K : ℝ) ^ P.natDegree - 1)^2) else 1)
      = ∏ P ∈ (dsw_finite K d).toFinset, g P := by
    intro d
    rw [finprod_eq_prod_of_mulSupport_subset (s := (dsw_finite K d).toFinset)]
    · refine Finset.prod_congr rfl (fun P hP => ?_)
      rw [hBmem] at hP
      by_cases hc : P.Monic ∧ Irreducible P
      · rw [ite_eq_left ⟨hc.1, hc.2, hP⟩]
        by_cases h2 : P ∣ h
        · rw [hg1 P hc.1 hc.2 h2, ite_eq_left h2]
          exact dsw_real2 _ (hx2 P hc.2)
        · rw [hg2 P hc.1 hc.2 h2, ite_eq_right h2]
      · rw [ite_eq_right (fun hx => hc ⟨hx.1, hx.2.1⟩), hg3 P hc]
    · intro P hP
      rw [Function.mem_mulSupport] at hP
      rw [Finset.mem_coe, hBmem]
      by_contra hlt
      apply hP
      rw [ite_eq_right (fun hx => hlt hx.2.2)]
  refine ⟨?_, ?_⟩
  · rw [hS1, ← hinf]
    refine congrArg _ (funext (fun k => ?_))
    exact hpref _
  · rw [hS1]
    exact hpos

end ZzPair

theorem ZzPair.DswAllFields_of_DswAllOdd_and_C2portTwins_and_C2portStrongLimit (h1 : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let S := fun h : Polynomial K => ∏' P : {P : Polynomial K // P.Monic ∧ Irreducible P},
      let x : ℝ := (q : ℝ) ^ P.val.natDegree
      if P.val ∣ h then (1 - 1 / x)⁻¹ else 1 - 1 / (x - 1)^2
    let prime := fun (n : ℕ) (P : Polynomial K) => P.Monic ∧ P.natDegree = n ∧ Irreducible P
    let count := fun (n : ℕ) (a : K) (h : Polynomial K) =>
      Set.ncard {P : Polynomial K | prime n P ∧ prime n (Polynomial.C a * P + h)}
    Odd q →
    let b : ℝ := if ringChar K = 3 ∨ q = 625 ∨ 1087 ≤ q then 0 else
      if ringChar K = 5 then 206 / 1000000 else if ringChar K = 7 then 543 / 1000000 else 389 / 100000
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ a : K, a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
      (h - Polynomial.C (1 - a) * Polynomial.X ^ n).natDegree < n →
      0 < count n a h ∧ 0 < S h ∧
      |(n : ℝ)^2 * (count n a h : ℝ) / ((q : ℝ)^n * S h) - 1| ≤ b + ε)) (h2 : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K] [CharP K 2],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (P : Polynomial K) => P.Monic ∧ P.natDegree = n
    let A := fun h : Polynomial K => (Fintype.card K = 2 → (Polynomial.X * (Polynomial.X+1) : Polynomial K) ∣ h)
    let T := fun (n : ℕ) (h : Polynomial K) => (Set.ncard {P : Polynomial K | M n P ∧ Irreducible P ∧ Irreducible (P+h)} : ℝ)
    let sigma := fun (x : ℝ) (b : Prop) => if b then x/(x-1) else 1-1/(x-1)^2
    let pref := fun (d : ℕ) (h : Polynomial K) => ∏ᶠ P : Polynomial K, if P.Monic ∧ Irreducible P ∧ P.natDegree ≤ d then sigma (q^P.natDegree) (P ∣ h) else 1
    let S := fun h : Polynomial K => ⨅ k : ℕ, pref (h.natDegree+k) h
    (∃ N : ℕ, ∀ n ≥ N, ∀ h : Polynomial K, h ≠ 0 → h.degree < n → A h → ∃ P Q : Polynomial K, M n P ∧ Irreducible P ∧ M n Q ∧ Irreducible Q ∧ P ≠ Q ∧ Q=P+h ∧ P+Q=h) ∧ (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ h : Polynomial K, h ≠ 0 → h.degree < n → A h → dist ((n:ℝ)^2*T n h/(q^n*S h)) 1 < ε))) (h3 : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K] [CharP K 2],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (P : Polynomial K) => P.Monic ∧ P.natDegree = n
    let A := fun h : Polynomial K => (Fintype.card K = 2 → (Polynomial.X * (Polynomial.X+1) : Polynomial K) ∣ h)
    let C := fun (n : ℕ) (h : Polynomial K) => (Set.ncard {Q : Polynomial K | M (n-1) Q ∧ Irreducible Q ∧ M n (Q+h) ∧ Irreducible (Q+h)} : ℝ)
    let sigma := fun (x : ℝ) (b : Prop) => if b then x/(x-1) else 1-1/(x-1)^2
    let pref := fun (d : ℕ) (h : Polynomial K) => ∏ᶠ P : Polynomial K, if P.Monic ∧ Irreducible P ∧ P.natDegree ≤ d then sigma (q^P.natDegree) (P ∣ h) else 1
    let S := fun h : Polynomial K => ⨅ k : ℕ, pref (h.natDegree+k) h
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ h : Polynomial K, M n h → A h → dist ((n:ℝ)*((n-1:ℕ):ℝ)*C n h/(q^(n-1:ℕ)*S h)) 1 < ε)) :
    (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let S := fun h : Polynomial K => ∏' P : {P : Polynomial K // P.Monic ∧ Irreducible P},
      let x : ℝ := (q : ℝ) ^ P.val.natDegree
      if P.val ∣ h then (1 - 1 / x)⁻¹ else 1 - 1 / (x - 1)^2
    let prime := fun (n : ℕ) (P : Polynomial K) => P.Monic ∧ P.natDegree = n ∧ Irreducible P
    let count := fun (n : ℕ) (a : K) (h : Polynomial K) =>
      Set.ncard {P : Polynomial K | prime n P ∧ prime n (Polynomial.C a * P + h)}
    let ok := fun h : Polynomial K => q ≠ 2 ∨ Polynomial.X * (Polynomial.X + 1) ∣ h
    let G := fun (n : ℕ) (h : Polynomial K) =>
      Set.ncard {P : Polynomial K | prime n P ∧ prime (n-1) (h-P)}
    if ringChar K = 2 then
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (∀ h : Polynomial K, h ≠ 0 → h.natDegree < n → ok h →
          0 < count n 1 h ∧ 0 < S h ∧
          |(n : ℝ)^2 * (count n 1 h : ℝ) / ((q : ℝ)^n * S h) - 1| ≤ ε) ∧
        (∀ h : Polynomial K, h.Monic → h.natDegree = n → ok h →
          0 < G n h ∧ 0 < S h ∧
          |(n : ℝ) * ((n : ℝ)-1) * (G n h : ℝ) / ((q : ℝ)^(n-1) * S h) - 1| ≤ ε)
    else
    (let b : ℝ := if ringChar K = 3 ∨ q = 625 ∨ 1087 ≤ q then 0 else
      if ringChar K = 5 then 206 / 1000000 else if ringChar K = 7 then 543 / 1000000 else 389 / 100000
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ a : K, a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
      (h - Polynomial.C (1 - a) * Polynomial.X ^ n).natDegree < n →
      0 < count n a h ∧ 0 < S h ∧
      |(n : ℝ)^2 * (count n a h : ℝ) / ((q : ℝ)^n * S h) - 1| ≤ b + ε)) := by
  intro K _ _
  dsimp only
  by_cases hc : ringChar K = 2
  · rw [ite_eq_left hc]
    have : CharP K 2 := ringChar.of_eq hc
    have H2 := (h2 K).2
    have H3 := h3 K
    have HS := ZzPair.dsw_S_bridge K
    dsimp only at H2 H3 HS
    intro ε hε
    obtain ⟨N2, hN2⟩ := H2 (min ε (1/2)) (lt_min hε (by norm_num))
    obtain ⟨N3, hN3⟩ := H3 (min ε (1/2)) (lt_min hε (by norm_num))
    refine ⟨max (max N2 N3) 1, fun n hn => ⟨?_, ?_⟩⟩
    · intro h hh hdeg hok
      have hA : Fintype.card K = 2 → (Polynomial.X * (Polynomial.X+1) : Polynomial K) ∣ h :=
        fun hq => hok.resolve_left (not_not.mpr hq)
      obtain ⟨hS, hSpos⟩ := HS h hh hA
      have hd := hN2 n (by omega) h hh
        (lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hdeg)) hA
      rw [hS, ← ZzPair.dsw_count_set K n h hdeg] at hd
      obtain ⟨r1, r2⟩ := ZzPair.dsw_real_final _ _ _ _ hd
      exact ⟨r1, hSpos, r2⟩
    · intro h hm hdeg hok
      have hn1 : 1 ≤ n := by omega
      have hA : Fintype.card K = 2 → (Polynomial.X * (Polynomial.X+1) : Polynomial K) ∣ h :=
        fun hq => hok.resolve_left (not_not.mpr hq)
      obtain ⟨hS, hSpos⟩ := HS h hm.ne_zero hA
      have hd := hN3 n (by omega) h ⟨hm, hdeg⟩ hA
      have e1 : ((n - 1 : ℕ) : ℝ) = (n:ℝ) - 1 := by
        rw [Nat.cast_sub hn1, Nat.cast_one]
      rw [hS, ← ZzPair.dsw_G_ncard K n h, e1] at hd
      obtain ⟨r1, r2⟩ := ZzPair.dsw_real_final _ _ _ _ hd
      exact ⟨r1, hSpos, r2⟩
  · rw [ite_eq_right hc]
    have hodd : Odd (Fintype.card K) :=
      Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hc)
    exact h1 K hodd

theorem Conjectures.Goldbach.DswAllFields : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let S := fun h : Polynomial K => ∏' P : {P : Polynomial K // P.Monic ∧ Irreducible P},
      let x : ℝ := (q : ℝ) ^ P.val.natDegree
      if P.val ∣ h then (1 - 1 / x)⁻¹ else 1 - 1 / (x - 1)^2
    let prime := fun (n : ℕ) (P : Polynomial K) => P.Monic ∧ P.natDegree = n ∧ Irreducible P
    let count := fun (n : ℕ) (a : K) (h : Polynomial K) =>
      Set.ncard {P : Polynomial K | prime n P ∧ prime n (Polynomial.C a * P + h)}
    let ok := fun h : Polynomial K => q ≠ 2 ∨ Polynomial.X * (Polynomial.X + 1) ∣ h
    let G := fun (n : ℕ) (h : Polynomial K) =>
      Set.ncard {P : Polynomial K | prime n P ∧ prime (n-1) (h-P)}
    if ringChar K = 2 then
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (∀ h : Polynomial K, h ≠ 0 → h.natDegree < n → ok h →
          0 < count n 1 h ∧ 0 < S h ∧
          |(n : ℝ)^2 * (count n 1 h : ℝ) / ((q : ℝ)^n * S h) - 1| ≤ ε) ∧
        (∀ h : Polynomial K, h.Monic → h.natDegree = n → ok h →
          0 < G n h ∧ 0 < S h ∧
          |(n : ℝ) * ((n : ℝ)-1) * (G n h : ℝ) / ((q : ℝ)^(n-1) * S h) - 1| ≤ ε)
    else
    (let b : ℝ := if ringChar K = 3 ∨ q = 625 ∨ 1087 ≤ q then 0 else
      if ringChar K = 5 then 206 / 1000000 else if ringChar K = 7 then 543 / 1000000 else 389 / 100000
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ a : K, a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
      (h - Polynomial.C (1 - a) * Polynomial.X ^ n).natDegree < n →
      0 < count n a h ∧ 0 < S h ∧
      |(n : ℝ)^2 * (count n a h : ℝ) / ((q : ℝ)^n * S h) - 1| ≤ b + ε)) := by
  exact ZzPair.DswAllFields_of_DswAllOdd_and_C2portTwins_and_C2portStrongLimit Conjectures.Goldbach.DswAllOdd Conjectures.Goldbach.C2portTwins Conjectures.Goldbach.C2portStrongLimit
