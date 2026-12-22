import Mathlib
import Conjectures.TriangleLogSaving.Pf09.PartB

private lemma card_biUnion_add_inter_ge (s : Finset ℕ) (f : ℕ → Finset ℕ) :
    ∑ x ∈ s, (f x).card ≤
      (s.biUnion f).card +
        ∑ x ∈ s, ∑ y ∈ s.filter (fun y => x < y), (f x ∩ f y).card := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    by_cases hne : s.Nonempty
    · set m := s.min' hne
      set t := s.erase m
      have hm : m ∈ s := Finset.min'_mem s hne
      have hm_not : m ∉ t := Finset.notMem_erase m s
      have hs_eq : s = insert m t := (Finset.insert_erase hm).symm
      have ht_lt : t.card < k := hn ▸ Finset.card_erase_lt_of_mem hm
      have hm_lt : ∀ y ∈ t, m < y := fun y hy =>
        lt_of_le_of_ne (Finset.min'_le s y (Finset.mem_of_mem_erase hy))
          (Finset.ne_of_mem_erase hy).symm
      have hih := ih t.card ht_lt t rfl
      have hsum_s : ∑ x ∈ s, (f x).card = (f m).card + ∑ x ∈ t, (f x).card := by
        rw [hs_eq, Finset.sum_insert hm_not]
      have hbu : s.biUnion f = f m ∪ t.biUnion f := by
        rw [hs_eq, Finset.biUnion_insert]
      have hcard_u : (f m ∪ t.biUnion f).card + (f m ∩ t.biUnion f).card =
          (f m).card + (t.biUnion f).card :=
        Finset.card_union_add_card_inter (f m) (t.biUnion f)
      have hinter_eq : f m ∩ t.biUnion f = t.biUnion (fun y => f m ∩ f y) := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_biUnion]
        exact ⟨fun ⟨h1, y, hy, h2⟩ => ⟨y, hy, h1, h2⟩,
          fun ⟨y, hy, h1, h2⟩ => ⟨h1, y, hy, h2⟩⟩
      have hinter_le : (f m ∩ t.biUnion f).card ≤ ∑ y ∈ t, (f m ∩ f y).card := by
        rw [hinter_eq]
        exact Finset.card_biUnion_le
      have hfilt_m : s.filter (fun y => m < y) = t := by
        ext y
        simp only [Finset.mem_filter, t, Finset.mem_erase]
        constructor
        · rintro ⟨hy, hlt⟩; exact ⟨hlt.ne', hy⟩
        · rintro ⟨hne', hy⟩; exact ⟨hy, hm_lt y (Finset.mem_erase.mpr ⟨hne', hy⟩)⟩
      have hfilt_t : ∀ x ∈ t, s.filter (fun y => x < y) = t.filter (fun y => x < y) := by
        intro x hx
        have hmx : m < x := hm_lt x hx
        ext y
        simp only [Finset.mem_filter, t, Finset.mem_erase]
        constructor
        · rintro ⟨hy, hlt⟩; exact ⟨⟨by omega, hy⟩, hlt⟩
        · rintro ⟨⟨_, hy⟩, hlt⟩; exact ⟨hy, hlt⟩
      have hdouble : ∑ x ∈ s, ∑ y ∈ s.filter (fun y => x < y), (f x ∩ f y).card =
          (∑ y ∈ t, (f m ∩ f y).card) +
          ∑ x ∈ t, ∑ y ∈ t.filter (fun y => x < y), (f x ∩ f y).card := by
        rw [← Finset.add_sum_erase s _ hm]
        congr 1
        · rw [hfilt_m]
        · exact Finset.sum_congr rfl fun x hx => by rw [hfilt_t x hx]
      rw [hsum_s, hbu, hdouble]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp

private lemma pf09_sq_step {hits_q R_card : ℕ} {J U E E_ub : ℝ}
    (hJ : 0 < J) (hE0 : 0 ≤ E) (hEle : E ≤ E_ub)
    (hU : U = (hits_q : ℝ) + E - (R_card : ℝ) * J) :
    ((hits_q : ℝ) / J - (R_card : ℝ)) ^ 2 ≤ (2 / J ^ 2) * (U ^ 2 + E_ub ^ 2) := by
  have hJne : J ≠ 0 := hJ.ne'
  have hdiff : (hits_q : ℝ) / J - (R_card : ℝ) = (U - E) / J := by
    rw [hU]; field_simp [hJne]; ring
  have hE_sq : E ^ 2 ≤ E_ub ^ 2 := pow_le_pow_left₀ hE0 hEle 2
  have hsq : (U - E) ^ 2 ≤ 2 * (U ^ 2 + E ^ 2) := by nlinarith [sq_nonneg (U + E)]
  have hJ2 : 0 < J ^ 2 := sq_pos_of_pos hJ
  rw [hdiff, div_pow]
  calc
    (U - E) ^ 2 / J ^ 2 ≤ (2 * (U ^ 2 + E ^ 2)) / J ^ 2 :=
      div_le_div_of_nonneg_right hsq hJ2.le
    _ ≤ (2 * (U ^ 2 + E_ub ^ 2)) / J ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl hE_sq) (by norm_num)) hJ2.le
    _ = (2 / J ^ 2) * (U ^ 2 + E_ub ^ 2) := by ring

private lemma pf09_final_alg {A B n J : ℝ} (hJ : J ≠ 0) :
    (2 / J ^ 2) * (A * n * J + B * n * J) = 2 * (A + B) * n / J := by
  field_simp [hJ]

private lemma pf09_pointwise {X H q : ℕ} (hq : q ∈ Pf09.Pset X) (hJ_pos : 0 < Pf09.Jval H)
    (R_q : Finset ℕ) (hits_q : ℕ)
    (hR_iff : ∀ a : ℕ, a ∈ R_q ↔ a ∈ Pf09.Pset X ∧ a < q ∧ q ≤ a + H)
    (hhits_eq : hits_q = ((Pf09.Iset H).filter (fun l => ∃ a ∈ R_q, l ∣ q - a)).card) :
    ((hits_q : ℝ) / Pf09.Jval H - (R_q.card : ℝ)) ^ 2 ≤
      (2 / (Pf09.Jval H) ^ 2) * ((Pf09.Ufun X H q) ^ 2 + (Pf09.E_ub X H q) ^ 2) := by
  classical
  let G : Finset ℕ := (Finset.Ioc 0 H).filter (fun h => q ∈ Pf09.hit X h)
  have hG_iff : ∀ h : ℕ, h ∈ G ↔ 0 < h ∧ h ≤ H ∧ X + h < q ∧ Nat.Prime (q - h) := by
    intro h
    simp only [G, Finset.mem_filter, Finset.mem_Ioc, Pf09.hit_mem]
    exact ⟨fun ⟨⟨h0, hH⟩, _, hXh, hp⟩ => ⟨h0, hH, hXh, hp⟩,
      fun ⟨h0, hH, hXh, hp⟩ => ⟨⟨h0, hH⟩, hq, hXh, hp⟩⟩
  have hq_b : X < q ∧ q ≤ 2 * X ∧ q.Prime := by
    simpa [Pf09.Pset, Finset.mem_filter, Finset.mem_Ioc, and_assoc] using hq
  have hcard_RG : R_q.card = G.card := by
    refine Finset.card_bij (fun a _ => q - a) ?_ ?_ ?_
    · intro a ha
      obtain ⟨haP, hlt, hle⟩ := (hR_iff a).mp ha
      have ha_b : X < a ∧ a ≤ 2 * X ∧ a.Prime := by
        simpa [Pf09.Pset, Finset.mem_filter, Finset.mem_Ioc, and_assoc] using haP
      refine (hG_iff (q - a)).mpr ⟨by omega, by omega, by omega, ?_⟩
      have hqq : q - (q - a) = a := by omega
      rw [hqq]; exact ha_b.2.2
    · intro a1 ha1 a2 ha2 heq
      have h1 := ((hR_iff a1).mp ha1).2.1
      have h2 := ((hR_iff a2).mp ha2).2.1
      omega
    · intro h hh
      obtain ⟨h0, hH, hXh, hp⟩ := (hG_iff h).mp hh
      refine ⟨q - h, ?_, by omega⟩
      refine (hR_iff (q - h)).mpr ⟨?_, by omega, by omega⟩
      simp only [Pf09.Pset, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨by omega, by omega⟩, hp⟩
  let f : ℕ → Finset ℕ := fun h => (Pf09.Iset H).filter (fun l => l ∣ h)
  have hhits_biUnion : (Pf09.Iset H).filter (fun l => ∃ a ∈ R_q, l ∣ q - a) = G.biUnion f := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_biUnion, f]
    constructor
    · rintro ⟨hlI, a, haR, hdvd⟩
      obtain ⟨haP, hlt, hle⟩ := (hR_iff a).mp haR
      have ha_b : X < a ∧ a ≤ 2 * X ∧ a.Prime := by
        simpa [Pf09.Pset, Finset.mem_filter, Finset.mem_Ioc, and_assoc] using haP
      refine ⟨q - a, (hG_iff (q - a)).mpr ⟨by omega, by omega, by omega, ?_⟩, hlI, hdvd⟩
      have hqq : q - (q - a) = a := by omega
      rw [hqq]; exact ha_b.2.2
    · rintro ⟨h, hhG, hlI, hdvd⟩
      obtain ⟨h0, hH, hXh, hp⟩ := (hG_iff h).mp hhG
      refine ⟨hlI, q - h, (hR_iff (q - h)).mpr ⟨?_, by omega, by omega⟩, ?_⟩
      · simp only [Pf09.Pset, Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨by omega, by omega⟩, hp⟩
      · have hqq : q - (q - h) = h := by omega
        rw [hqq]; exact hdvd
  have hhits_card : hits_q = (G.biUnion f).card := by
    rw [hhits_eq, hhits_biUnion]
  have hsum_eq : ∑ h ∈ G, Pf09.omegaI H h = ∑ h ∈ G, ((f h).card : ℝ) := by
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [Pf09.omegaI, f]
  have hE_nonneg : 0 ≤ (∑ h ∈ G, Pf09.omegaI H h) - (hits_q : ℝ) := by
    rw [hhits_card, hsum_eq]
    have hle : (G.biUnion f).card ≤ ∑ h ∈ G, (f h).card := Finset.card_biUnion_le
    have hcast : ((G.biUnion f).card : ℝ) ≤ ∑ h ∈ G, ((f h).card : ℝ) := by
      exact_mod_cast hle
    exact sub_nonneg.mpr hcast
  have hE_le : (∑ h ∈ G, Pf09.omegaI H h) - (hits_q : ℝ) ≤ Pf09.E_ub X H q := by
    rw [hhits_card, hsum_eq]
    have hbonf := card_biUnion_add_inter_ge G f
    have hbonfR : (∑ h ∈ G, ((f h).card : ℝ)) ≤
        ((G.biUnion f).card : ℝ) +
        ∑ h ∈ G, ∑ k ∈ G.filter (fun k => h < k), (((f h ∩ f k).card : ℝ)) := by
      exact_mod_cast hbonf
    have hinter_gcd : ∀ h k : ℕ, ((f h ∩ f k).card : ℝ) = Pf09.omegaI H (Nat.gcd h k) := by
      intro h k
      unfold Pf09.omegaI
      congr 2
      ext l
      simp only [f, Finset.mem_inter, Finset.mem_filter, Nat.dvd_gcd_iff]
      tauto
    have hdouble_eq :
        ∑ h ∈ G, ∑ k ∈ G.filter (fun k => h < k), (((f h ∩ f k).card : ℝ)) =
          Pf09.E_ub X H q := by
      simp_rw [hinter_gcd]
      unfold Pf09.E_ub
      dsimp only [G]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases hqh : q ∈ Pf09.hit X h
      · rw [ite_eq_left hqh]
        have hfilt : ((Finset.Ioc 0 H).filter (fun k => q ∈ Pf09.hit X k)).filter (fun k => h < k) =
            ((Finset.Ioc 0 H).filter (fun k => h < k)).filter (fun k => q ∈ Pf09.hit X k) := by
          ext k; simp only [Finset.mem_filter]
          exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨⟨a, b⟩, c⟩⟩
        rw [hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => by
          simp only [Finset.mem_inter, hqh, true_and]
      · rw [ite_eq_right hqh]
        symm
        refine Finset.sum_eq_zero fun k _ => by
          rw [ite_eq_right]
          intro hk
          exact hqh (Finset.mem_inter.mp hk).1
    rw [hdouble_eq] at hbonfR
    exact sub_le_iff_le_add'.mpr hbonfR
  have hU_eq : Pf09.Ufun X H q =
      (hits_q : ℝ) + ((∑ h ∈ G, Pf09.omegaI H h) - (hits_q : ℝ)) - (R_q.card : ℝ) * Pf09.Jval H := by
    unfold Pf09.Ufun
    rw [← Finset.sum_filter]
    have hG_filt : (Finset.Ioc 0 H).filter (fun h => q ∈ Pf09.hit X h) = G := by
      ext h; simp [G]
    rw [hG_filt]
    simp_rw [Pf09.gval]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hcard_RG]
    ring
  exact pf09_sq_step hJ_pos hE_nonneg hE_le hU_eq

theorem Conjectures.TriangleLogSaving.Pf09 : (open scoped Classical in
∀ t : ℝ, 0 < t → ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
let L := Real.log X
let P := (Finset.Ioc X (2*X)).filter Nat.Prime
let n := P.card
let H := ⌊t*L⌋₊
let pairs := (P ×ˢ P).filter fun pq => pq.1 < pq.2 ∧ pq.2 ≤ pq.1+H
let I := (Finset.Icc 2 H).filter Nat.Prime
let J := ∑ l ∈ I, 1/(l:ℝ)
let R := fun q : ℕ => P.filter fun a => (a,q) ∈ pairs
let hits := fun q => (I.filter fun l => ∃ a ∈ R q, l ∣ q-a).card
0 < n ∧ 0 < J ∧
 (∑ q ∈ P, ((hits q:ℝ)/J - (R q).card)^2) ≤ C*n/J) := by
  intro t ht
  obtain ⟨A, hA_pos, hA_eq⟩ : ∃ A : ℝ, 0 < A ∧ A =
      2 * Pf09.K5 * t * Real.sqrt (Pf09.M50 * Pf09.C_TK) +
      3 * Pf09.K5 * t ^ 2 * Pf09.M50 * Real.sqrt (Pf09.M50 * Pf09.C_TK) := by
    refine ⟨_, ?_, rfl⟩
    have hK := Pf09.K5pos
    have hM := Pf09.M50_pos
    have hT := Pf09.C_TK_pos
    have hsq : 0 < Real.sqrt (Pf09.M50 * Pf09.C_TK) := Real.sqrt_pos.mpr (mul_pos hM hT)
    positivity
  obtain ⟨B, hB_pos, hB_eq⟩ : ∃ B : ℝ, 0 < B ∧ B = Pf09.C_B t := by
    refine ⟨Pf09.C_B t, ?_, rfl⟩
    unfold Pf09.C_B
    have := Pf09.K5pos; have := Pf09.M50_pos; have := Pf09.Z2_nonneg
    positivity
  refine ⟨2 * (A + B), mul_pos (by norm_num : (0 : ℝ) < 2) (add_pos hA_pos hB_pos), ?_⟩
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp (Pf09.good5 ht)
  refine ⟨max 16 X₁, le_max_left 16 X₁, ?_⟩
  intro X hX
  have hg : Pf09.Good5 X ⌊t * Real.log X⌋₊ t := hX₁ X ((le_max_right 16 X₁).trans hX)
  intro L P n H pairs I J R hits
  have hP_eq : P = Pf09.Pset X := by ext q; simp [P, Pf09.Pset]
  have hI_eq : I = Pf09.Iset H := by ext l; simp [I, Pf09.Iset]
  have hJ_eq : J = Pf09.Jval H := by simp only [J, Pf09.Jval, hI_eq]
  have hn_pos : 0 < P.card := by
    have h1 : (0 : ℝ) < (P.card : ℝ) := by
      have h2 := hg.npos
      rw [Pf09.nP, ← hP_eq] at h2
      exact h2
    exact_mod_cast h1
  have hJ_pos : 0 < J := by
    rw [hJ_eq]
    exact Pf09.Jval_pos hg.h2
  refine ⟨hn_pos, hJ_pos, ?_⟩
  have hpt : ∀ q ∈ P,
      ((hits q : ℝ) / J - ((R q).card : ℝ)) ^ 2 ≤
        (2 / J ^ 2) * ((Pf09.Ufun X H q) ^ 2 + (Pf09.E_ub X H q) ^ 2) := by
    intro q hq
    rw [hJ_eq]
    refine pf09_pointwise (hP_eq ▸ hq) (hJ_eq ▸ hJ_pos) (R q) (hits q) ?_ ?_
    · intro a
      simp only [R, pairs, Finset.mem_filter, Finset.mem_product, ← hP_eq]
      exact ⟨fun ⟨ha, ⟨_, _⟩, hlt, hle⟩ => ⟨ha, hlt, hle⟩,
        fun ⟨ha, hlt, hle⟩ => ⟨ha, ⟨ha, hq⟩, hlt, hle⟩⟩
    · dsimp only [hits]
      simp only [hI_eq]
  have hU_bd : ∑ q ∈ P, (Pf09.Ufun X H q) ^ 2 ≤ A * (P.card : ℝ) * J := by
    have h1 := Pf09.sum_U_sq_le hg
    rw [Pf09.nP, ← hP_eq, ← hJ_eq, ← hA_eq] at h1
    exact h1
  have hE_bd : ∑ q ∈ P, (Pf09.E_ub X H q) ^ 2 ≤ B * (P.card : ℝ) * J := by
    have h1 := Pf09.sum_E_sq_le hg
    rw [Pf09.nP, ← hP_eq, ← hJ_eq, ← hB_eq] at h1
    exact h1
  have hJne : J ≠ 0 := hJ_pos.ne'
  calc
    ∑ q ∈ P, ((hits q : ℝ) / J - ((R q).card : ℝ)) ^ 2
        ≤ ∑ q ∈ P, (2 / J ^ 2) * ((Pf09.Ufun X H q) ^ 2 + (Pf09.E_ub X H q) ^ 2) :=
      Finset.sum_le_sum fun q hq => hpt q hq
    _ = (2 / J ^ 2) * ((∑ q ∈ P, (Pf09.Ufun X H q) ^ 2) + (∑ q ∈ P, (Pf09.E_ub X H q) ^ 2)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (2 / J ^ 2) * (A * (P.card : ℝ) * J + B * (P.card : ℝ) * J) :=
      mul_le_mul_of_nonneg_left (add_le_add hU_bd hE_bd) (by positivity)
    _ = 2 * (A + B) * (P.card : ℝ) / J := pf09_final_alg hJne
