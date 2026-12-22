import Conjectures.Goldbach.RoughLeastPrimeLayerDistributionWithWindows.Factor

noncomputable section
open Finset Filter
open scoped Classical
namespace Lay


variable {N n p q r : ℕ} {η K t C : ℝ} {a b W : ℝ → ℝ} {R : ℝ → ℝ → ℝ}

theorem log_mass (h : large N) {s : Finset ℕ} (hs : s ⊆ N.primeFactors)
    (he : 0 < η) (hlo : ∀ q ∈ s, η ≤ X N q) : (s.card:ℝ) ≤ 1/η := by
  have hp (q : ℕ) (hq : q ∈ s) : 0 < (q:ℝ) := by
    exact_mod_cast Nat.pos_of_mem_primeFactors (hs hq)
  have hd : (∏ q ∈ s, q) ∣ N := (prod_dvd_prod_of_subset _ _ _ hs).trans (Nat.prod_primeFactors_dvd _)
  have hu : (∏ q ∈ s, (q:ℝ)) ≤ N := by rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd h.np hd
  rw [le_div_iff₀ he,← mul_le_mul_iff_left₀ h.lp,one_mul]
  calc
    _ = ∑ _q ∈ s, η * L N := by simp [mul_assoc]
    _ ≤ ∑ q ∈ s, Real.log q := sum_le_sum fun q hq => (le_div_iff₀ h.lp).mp (hlo q hq)
    _ = Real.log (∏ q ∈ s, (q:ℝ)) := (Real.log_prod (fun q hq => (hp q hq).ne')).symm
    _ ≤ _ := Real.log_le_log (prod_pos hp) hu

theorem prime_lower (h : large N) {q : ℕ} (hq : η ≤ X N q) : η * L N ≤ q :=
  ((le_div_iff₀ h.lp).mp hq).trans (Real.log_le_self (by positivity))

theorem root_bound (h : large N) (hp : p ∈ P N η) :
    L N^4 ≤ M N p ∧ L N / 2 ≤ Real.log (M N p) := by
  have hl := h.lp
  have pp : (0:ℝ) < p := Nat.cast_pos.mpr (prime_p hp).pos
  constructor
  · have hsq : (p:ℝ)^2 ≤ N := by exact_mod_cast p2 hp
    rw [M,le_div_iff₀ pp]
    nlinarith [h.2.2,sq_nonneg (L N^4 - (p:ℝ))]
  · rw [logM h (prime_p hp).pos]
    nlinarith [(pX h hp).2]

private def badD (N p : ℕ) := N.primeFactors.filter (p < ·)
def excess (N p : ℕ) (η : ℝ) :=
  (badD N p).biUnion fun q =>
    insert (p*q) ((Nat.primesLE ⌊M N p / (η*L N)⌋₊).image fun r => p*(q*r))

theorem bad_sub (h : large N) (he : 0 < η) (hp : p ∈ P N η)
    (hn : n ∈ raw N p t) (hb : ¬ n.Coprime N) : n ∈ excess N p η := by
  have pp := prime_p hp
  have hc := pp.coprime_iff_not_dvd.mpr (pnod hp)
  have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr pp.pos
  have hp' := prime_lower h (pX h hp).1
  have hn' : (n:ℝ) ≤ N := Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hn).1).2
  have memD {q : ℕ} (hq : q.Prime) (hlt : p < q) (hd : ¬ q.Coprime N) : q ∈ badD N p :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,not_not.mp (mt hq.coprime_iff_not_dvd.mpr hd),
      h.np.ne'⟩,hlt⟩
  have insert3 {q r : ℕ} (hD : q ∈ badD N p) (hr : r.Prime) (e : n = p*(q*r)) :
      n ∈ excess N p η := by
    refine mem_biUnion.mpr ⟨q,hD,mem_insert_of_mem (mem_image.mpr ⟨r,?_,e.symm⟩)⟩
    refine Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_,hr⟩
    rw [e,Nat.cast_mul,Nat.cast_mul] at hn'
    rw [le_div_iff₀ (mul_pos he h.lp),M,le_div_iff₀ hp0,mul_comm _ (p:ℝ),mul_comm (r:ℝ)]
    have hh : (p:ℝ) ≤ q := by exact_mod_cast (mem_filter.mp hD).2.le
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hp'.trans hh) (by positivity)) hp0.le).trans hn'
  rcases (mem_filter.mp hn).2.2.2.2 with hc2|hc3
  · obtain ⟨q,hq,hlt,eq⟩ := two_raw hn hc2
    rw [eq] at hb ⊢
    exact mem_biUnion.mpr ⟨q,memD hq hlt (fun hf => hb (hc.mul_left hf)),mem_insert_self _ _⟩
  · obtain ⟨q,r,hq,hr,hlt,hlt',eq⟩ := three_raw pp hn hc3
    rw [eq] at hb
    by_cases hqN : q.Coprime N
    · have hD := memD hr (hlt.trans hlt') (fun hf => hb (hc.mul_left (hqN.mul_left hf)))
      exact insert3 hD hq (eq.trans (by rw [mul_comm q]))
    · exact insert3 (memD hq hlt hqN) hr eq

theorem excess_bound (h : large N) (he : 0 < η) (he' : η ≤ 1/2)
    (hp : p ∈ P N η) (hc : 1 ≤ C) (hpi : PNT N C) :
    ((excess N p η).card:ℝ) ≤ 2*C * M N p / (η^2 * L N^2) := by
  let u := M N p / (η*L N)
  have hl := h.lp
  have hl1 := h.2.1
  have hmp := mass_pos h (prime_p hp).pos
  have hms := root_bound h hp
  have hη1 : η ≤ 1 := by linarith
  have hlow : L N^2 ≤ M N p := (pow_le_pow_right₀ hl1 (by decide : 2 ≤ (4:ℕ))).trans hms.1
  have hu : Real.sqrt (M N p) ≤ u := by
    unfold u
    rw [le_div_iff₀ (by positivity)]
    have hh : L N ≤ Real.sqrt (M N p) := (Real.le_sqrt hl.le hmp.le).mpr hlow
    exact (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left hl.le hη1).trans hh) (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt hmp.le)
  have h1 : 1 ≤ u := ((Real.one_le_sqrt.mpr ((one_le_pow₀ hl1).trans hlow))).trans hu
  have h2 : L N / 4 ≤ Real.log u := by
    refine le_trans ?_ (Real.log_le_log (Real.sqrt_pos.2 hmp) hu)
    rw [Real.log_sqrt hmp.le]
    linarith [hms.2]
  have h3 := (hpi u h2 h1).1
  have hcard : ((badD N p).card:ℝ) ≤ 1/η := by
    refine log_mass h (filter_subset _ _) he fun q hq => (pX h hp).1.trans ?_
    exact (log_mono h (prime_p hp).pos (Nat.pos_of_mem_primeFactors (mem_filter.mp hq).1)).mpr
      (mem_filter.mp hq).2.le
  have h4 : 1 ≤ C*u / L N := by
    rw [le_div_iff₀ hl,one_mul]
    refine le_trans ?_ (le_mul_of_one_le_left (by linarith : 0 ≤ u) hc)
    exact ((Real.le_sqrt hl.le hmp.le).mpr hlow).trans hu
  have bound : (excess N p η).card ≤ (badD N p).card * ((Nat.primesLE ⌊u⌋₊).card + 1) := by
    refine card_biUnion_le.trans ?_
    have heq : (badD N p).card * ((Nat.primesLE ⌊u⌋₊).card + 1) =
        ∑ _q ∈ badD N p, ((Nat.primesLE ⌊u⌋₊).card + 1) := by simp
    rw [heq]
    exact sum_le_sum fun q _ => (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
  calc
    _ ≤ (badD N p).card * (cnt u + 1) := by unfold cnt; exact_mod_cast bound
    _ ≤ 1/η * (2*(C*u/L N)) := mul_le_mul hcard (by linarith)
      (by unfold cnt; positivity) (by positivity)
    _ = _ := by unfold u; field_simp
