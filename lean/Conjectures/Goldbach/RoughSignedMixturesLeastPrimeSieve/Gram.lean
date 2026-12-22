import Conjectures.Goldbach.RoughSignedMixturesLeastPrimeSieve.Defs

-- Divisor identities, diagonalization and inversion adapted from
-- xiyveyveyve's RoughDivisorIdealSieveWeights, here for two distinct ideals.
noncomputable section
open Finset
open scoped Classical
namespace QMix
namespace GramAux

private noncomputable def κ (r : ℕ) : ℝ :=
  ∏ p ∈ r.primeFactors, ((p : ℝ) - 2)

private noncomputable def μ (r : ℕ) : ℝ :=
  (ArithmeticFunction.moebius r : ℝ)

private lemma κ_pos_of_gt_two {r : ℕ} (hr : ∀ p ∈ r.primeFactors, 2 < p) : 0 < κ r := by
  unfold κ
  apply Finset.prod_pos
  intro p hp
  have h2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hr p hp
  linarith

private lemma coprime_of_squarefree_mul {a b : ℕ} (hsf : Squarefree (a * b)) : a.Coprime b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpa : p ∣ a := dvd_trans hpd (Nat.gcd_dvd_left a b)
  have hpb : p ∣ b := dvd_trans hpd (Nat.gcd_dvd_right a b)
  have hp2 : p * p ∣ a * b := mul_dvd_mul hpa hpb
  exact hp.not_isUnit (hsf p hp2)

private lemma prod_primes_pos (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    0 < ∏ p ∈ S, p := by
  apply Finset.prod_pos
  intro p hp
  exact (hS p hp).pos

private lemma coprime_prod_of_not_mem {p : ℕ} {s : Finset ℕ}
    (hp : Nat.Prime p) (hs : ∀ q ∈ s, Nat.Prime q) (hpnot : p ∉ s) :
    p.Coprime (∏ q ∈ s, q) := by
  apply Nat.Coprime.prod_right
  intro q hq
  have hne : p ≠ q := fun h => hpnot (h ▸ hq)
  exact (Nat.coprime_primes hp (hs q hq)).mpr hne

private lemma totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ((∏ p ∈ S, p).totient : ℝ) = ∏ p ∈ S, ((p : ℝ) - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hpnot ih =>
    have hp : Nat.Prime p := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) := coprime_prod_of_not_mem hp hs hpnot
    rw [Finset.prod_insert hpnot, Nat.totient_mul hcop, Nat.totient_prime hp,
      Nat.cast_mul, ih hs, Finset.prod_insert hpnot, Nat.cast_sub hp.one_le, Nat.cast_one]

private lemma divisors_prime_mul_of_coprime {p m : ℕ}
    (hp : Nat.Prime p) (hm : m ≠ 0) :
    (p * m).divisors = m.divisors ∪ m.divisors.image (p * ·) := by
  classical
  ext d
  simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hd, _⟩
    by_cases hpd : p ∣ d
    · right
      rcases hpd with ⟨k, rfl⟩
      refine ⟨k, ⟨?_, hm⟩, rfl⟩
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
    · left
      have hcopd : p.Coprime d := (hp.coprime_iff_not_dvd).mpr hpd
      exact ⟨hcopd.symm.dvd_of_dvd_mul_left hd, hm⟩
  · rintro (⟨hd, _⟩ | ⟨k, ⟨hk, _⟩, rfl⟩)
    · exact ⟨dvd_mul_of_dvd_right hd p, mul_ne_zero hp.ne_zero hm⟩
    · exact ⟨mul_dvd_mul_left p hk, mul_ne_zero hp.ne_zero hm⟩

private lemma disjoint_divisors_image_prime_mul {p m : ℕ}
    (hp : Nat.Prime p) (hcop : p.Coprime m) :
    Disjoint m.divisors (m.divisors.image (p * ·)) := by
  classical
  rw [Finset.disjoint_left]
  intro d hdm hdimg
  rw [Finset.mem_image] at hdimg
  rcases hdimg with ⟨k, _, rfl⟩
  have hpm : p ∣ m := dvd_trans (dvd_mul_right p k) (Nat.dvd_of_mem_divisors hdm)
  have hpg : p ∣ Nat.gcd p m := Nat.dvd_gcd dvd_rfl hpm
  rw [hcop.gcd_eq_one] at hpg
  exact hp.not_dvd_one hpg

private lemma sum_divisors_prod_primeFactors (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (g : ℕ → ℝ) :
    ∑ r ∈ (∏ p ∈ S, p).divisors, (∏ p ∈ r.primeFactors, g p) = ∏ p ∈ S, (1 + g p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hpnot ih =>
    have hp : Nat.Prime p := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    set m := ∏ q ∈ s, q
    have hm_pos : 0 < m := prod_primes_pos s hs
    have hcop : p.Coprime m := coprime_prod_of_not_mem hp hs hpnot
    rw [Finset.prod_insert hpnot,
      divisors_prime_mul_of_coprime hp hm_pos.ne',
      Finset.sum_union (disjoint_divisors_image_prime_mul hp hcop),
      Finset.sum_image (fun a _ b _ hab => mul_left_cancel₀ hp.ne_zero hab)]
    have himg :
        ∑ d ∈ m.divisors, (∏ q ∈ (p * d).primeFactors, g q) =
          g p * ∑ d ∈ m.divisors, (∏ q ∈ d.primeFactors, g q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
      have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hdm hm_pos)
      have hcopd : p.Coprime d := hcop.coprime_dvd_right hdm
      rw [Nat.primeFactors_mul hp.ne_zero hd0,
        Finset.prod_union hcopd.disjoint_primeFactors, hp.primeFactors, Finset.prod_singleton]
    rw [himg, ih hs, Finset.prod_insert hpnot]
    ring

private lemma totient_eq_sum_divisors_κ {d : ℕ} (hd : Squarefree d) :
    (d.totient : ℝ) = ∑ r ∈ d.divisors, κ r := by
  have hprod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd
  have hS : ∀ p ∈ d.primeFactors, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
  conv_lhs => rw [← hprod]
  conv_rhs => rw [← hprod]
  unfold κ
  rw [totient_prod_primes d.primeFactors hS,
    sum_divisors_prod_primeFactors d.primeFactors hS (fun p => (p : ℝ) - 2)]
  apply Finset.prod_congr rfl
  intro p _
  ring

private lemma totient_lcm_mul_gcd {d e : ℕ} (hd0 : 0 < d) (he_sf : Squarefree e) :
    (Nat.lcm d e).totient * (Nat.gcd d e).totient = d.totient * e.totient := by
  set g := Nat.gcd d e
  set t := e / g
  have hge : g * t = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
  have hcop_gt : g.Coprime t := coprime_of_squarefree_mul (hge.symm ▸ he_sf)
  have hcop_dt : d.Coprime t := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hp_d : p ∣ d := dvd_trans hpd (Nat.gcd_dvd_left d t)
    have hp_t : p ∣ t := dvd_trans hpd (Nat.gcd_dvd_right d t)
    have hp_e : p ∣ e := dvd_trans hp_t (hge ▸ dvd_mul_left t g)
    have hp_g : p ∣ g := Nat.dvd_gcd hp_d hp_e
    have hp_gt : p ∣ Nat.gcd g t := Nat.dvd_gcd hp_g hp_t
    rw [hcop_gt.gcd_eq_one] at hp_gt
    exact hp.not_dvd_one hp_gt
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left e hd0
  have hlcm_eq : Nat.lcm d e = d * t := by
    have h1 : Nat.lcm d e * g = d * t * g := by
      rw [mul_comm (Nat.lcm d e) g, Nat.gcd_mul_lcm, mul_right_comm, mul_assoc, hge]
    exact Nat.eq_of_mul_eq_mul_right hg_pos h1
  rw [hlcm_eq, Nat.totient_mul hcop_dt, ← hge, Nat.totient_mul hcop_gt]
  ring

private lemma moebius_sq_eq_one {r : ℕ} (hr : Squarefree r) : (μ r) ^ 2 = 1 := by
  unfold μ
  rw [ArithmeticFunction.moebius_apply_of_squarefree hr]
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma moebius_mul_of_dvd {d r : ℕ} (hr : Squarefree r) (hdr : d ∣ r) :
    μ (r / d) * μ r = μ d := by
  have hmul : d * (r / d) = r := Nat.mul_div_cancel' hdr
  have hcop : d.Coprime (r / d) := coprime_of_squarefree_mul (hmul.symm ▸ hr)
  have hsf_q : Squarefree (r / d) := hr.squarefree_of_dvd (Nat.div_dvd_of_dvd hdr)
  have hmult : μ r = μ d * μ (r / d) := by
    unfold μ
    conv_lhs => rw [← hmul]
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
    push_cast
    rfl
  rw [hmult]
  have hsq : (μ (r / d)) ^ 2 = 1 := moebius_sq_eq_one hsf_q
  calc
    μ (r / d) * (μ d * μ (r / d)) = μ d * (μ (r / d)) ^ 2 := by ring
    _ = μ d * 1 := by rw [hsq]
    _ = μ d := by ring

private lemma μ_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    μ (∏ p ∈ S, p) = ∏ _p ∈ S, (-1 : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [μ]
  | @insert p s hpnot ih =>
    have hp : Nat.Prime p := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) := coprime_prod_of_not_mem hp hs hpnot
    have hmul : μ (p * ∏ q ∈ s, q) = μ p * μ (∏ q ∈ s, q) := by
      unfold μ
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
      push_cast
      rfl
    have hμp : μ p = -1 := by
      unfold μ
      rw [ArithmeticFunction.moebius_apply_prime hp]
      norm_num
    rw [Finset.prod_insert hpnot, hmul, hμp, ih hs, Finset.prod_insert hpnot]

private lemma sum_divisors_moebius_real {n : ℕ} (hn : Squarefree n) :
    ∑ r ∈ n.divisors, μ r = if n = 1 then 1 else 0 := by
  have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hn
  have hS : ∀ p ∈ n.primeFactors, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hterm :
      ∑ r ∈ n.divisors, μ r =
        ∑ r ∈ (∏ p ∈ n.primeFactors, p).divisors, (∏ _p ∈ r.primeFactors, (-1 : ℝ)) := by
    rw [hprod]
    apply Finset.sum_congr rfl
    intro r hr
    have hsf_r : Squarefree r := hn.squarefree_of_dvd (Nat.dvd_of_mem_divisors hr)
    have hr_prod : ∏ p ∈ r.primeFactors, p = r := Nat.prod_primeFactors_of_squarefree hsf_r
    have hrS : ∀ p ∈ r.primeFactors, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
    conv_lhs => rw [← hr_prod]
    exact μ_prod_primes r.primeFactors hrS
  rw [hterm, sum_divisors_prod_primeFactors n.primeFactors hS (fun _ => (-1 : ℝ))]
  by_cases hn1 : n = 1
  · simp [hn1]
  · simp only [hn1, ↓reduceIte]
    have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by
      have hn0 : n ≠ 0 := hn.ne_zero
      omega)
    rcases hne with ⟨p, hp⟩
    exact Finset.prod_eq_zero hp (by norm_num)


private lemma ideal (M R : ℕ) :
    ∀ d ∈ SelTr.D M R, 0 < d ∧ d.Coprime M ∧ Squarefree d ∧
      ∀ e : ℕ, e ∣ d → e ∈ SelTr.D M R := by
  intro d hd
  simp only [SelTr.D, mem_filter, mem_Icc] at hd ⊢
  obtain ⟨⟨hp, hR⟩, hs, hc⟩ := hd
  refine ⟨hp, hc, hs, fun e h => ?_⟩
  exact ⟨⟨Nat.pos_of_dvd_of_pos h hp, (Nat.le_of_dvd hp h).trans hR⟩,
    hs.squarefree_of_dvd h, hc.of_dvd_left h⟩

private def V (D : Finset ℕ) (w : ℕ → ℝ) (r : ℕ) :=
  ∑ d ∈ D.filter (fun d => r ∣ d), w d / (d.totient : ℝ)

private lemma invert (M R : ℕ) (r : ℕ) (hr : r ∈ SelTr.D M R) :
    V (SelTr.D M R) (raw M R) r = μ r * (κ r)⁻¹ := by
    let D := SelTr.D M R
    have hD := ideal M R
    let a := fun r : ℕ => μ r * (κ r)⁻¹
    let W := raw M R
    change V D W r = a r
    have hV1 :
        V D W r = ∑ d ∈ D, ∑ s ∈ D, if r ∣ d ∧ d ∣ s then μ (s / d) * a s else 0 := by
      calc
        V D W r = ∑ d ∈ D.filter (fun d => r ∣ d),
            ∑ s ∈ D.filter (fun s => d ∣ s), μ (s / d) * a s := by
          apply Finset.sum_congr rfl
          intro d hd
          have hdD : d ∈ D := (Finset.mem_filter.mp hd).1
          have hφ_ne : (d.totient : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.totient_pos.mpr (hD d hdD).1).ne'
          change μ d * (d.totient : ℝ) * (∑ s ∈ D.filter (fun s => d ∣ s), (κ s)⁻¹) /
            (d.totient : ℝ) = _
          rw [mul_right_comm, mul_div_cancel_right₀ _ hφ_ne, mul_sum]
          refine sum_congr rfl fun s hs => ?_
          obtain ⟨hsD, hds⟩ := mem_filter.mp hs
          dsimp only [a]
          rw [← mul_assoc, moebius_mul_of_dvd (hD s hsD).2.2.1 hds]
        _ = ∑ d ∈ D, if r ∣ d then ∑ s ∈ D, if d ∣ s then μ (s / d) * a s else 0 else 0 := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro d _
          split_ifs with h
          · rw [Finset.sum_filter]
          · rfl
        _ = ∑ d ∈ D, ∑ s ∈ D, if r ∣ d ∧ d ∣ s then μ (s / d) * a s else 0 := by
          apply Finset.sum_congr rfl
          intro d _
          by_cases hrd : r ∣ d
          · simp [hrd]
          · simp [hrd]
    rw [hV1, Finset.sum_comm]
    have hinner :
        ∀ s ∈ D,
          ∑ d ∈ D, (if r ∣ d ∧ d ∣ s then μ (s / d) * a s else 0) =
            if s = r then a s else 0 := by
      intro s hs
      have hpull :
          ∑ d ∈ D, (if r ∣ d ∧ d ∣ s then μ (s / d) * a s else 0) =
            (∑ d ∈ D.filter (fun d => r ∣ d ∧ d ∣ s), μ (s / d)) * a s := by
        rw [Finset.sum_filter, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro d _
        split_ifs <;> ring
      rw [hpull]
      by_cases hrs : r ∣ s
      · have hbij :
            ∑ d ∈ D.filter (fun d => r ∣ d ∧ d ∣ s), μ (s / d) =
              ∑ t ∈ (s / r).divisors, μ t := by
          have hr0 : 0 < r := (hD r hr).1
          have hs0 : 0 < s := (hD s hs).1
          have hm0 : 0 < s / r := Nat.pos_of_mul_pos_left (Nat.mul_div_cancel' hrs ▸ hs0)
          apply Finset.sum_bij (fun d _ => s / d)
          · intro d hd
            rw [Finset.mem_filter] at hd
            rw [Nat.mem_divisors]
            refine ⟨?_, hm0.ne'⟩
            rcases hd.2.1 with ⟨k, rfl⟩
            have hmul : r * k * (s / (r * k)) = s := Nat.mul_div_cancel' hd.2.2
            have hrm : r * (s / r) = s := Nat.mul_div_cancel' hrs
            have hk : k * (s / (r * k)) = s / r := by
              apply mul_left_cancel₀ hr0.ne'
              calc
                r * (k * (s / (r * k))) = r * k * (s / (r * k)) := by ring
                _ = s := hmul
                _ = r * (s / r) := hrm.symm
            exact ⟨k, by rw [mul_comm, hk]⟩
          · intro d₁ hd₁ d₂ hd₂ hdiv
            rw [Finset.mem_filter] at hd₁ hd₂
            have h1 : d₁ * (s / d₁) = s := Nat.mul_div_cancel' hd₁.2.2
            have h2 : d₂ * (s / d₂) = s := Nat.mul_div_cancel' hd₂.2.2
            have ht0 : 0 < s / d₁ := Nat.pos_of_mul_pos_left (h1 ▸ hs0)
            have hmul_eq : d₁ * (s / d₁) = d₂ * (s / d₁) := by rw [h1, hdiv, h2]
            exact mul_right_cancel₀ ht0.ne' hmul_eq
          · intro t ht
            rw [Nat.mem_divisors] at ht
            have hrm : r * (s / r) = s := Nat.mul_div_cancel' hrs
            have htm : t * (s / r / t) = s / r := Nat.mul_div_cancel' ht.1
            have ht0 : 0 < t := Nat.pos_of_dvd_of_pos ht.1 hm0
            set d := r * (s / r / t)
            have hdt : d * t = s := by
              calc
                d * t = r * (t * (s / r / t)) := by dsimp only [d]; ring
                _ = r * (s / r) := by rw [htm]
                _ = s := hrm
            have hds : d ∣ s := ⟨t, hdt.symm⟩
            refine ⟨d, Finset.mem_filter.mpr ⟨(hD s hs).2.2.2 d hds, dvd_mul_right r _, hds⟩, ?_⟩
            have hd0 : 0 < d := Nat.pos_of_mul_pos_right (hdt ▸ hs0)
            exact Nat.div_eq_of_eq_mul_right hd0 (by rw [← hdt, mul_comm])
          · intro _ _
            rfl
        rw [hbij, sum_divisors_moebius_real ((hD s hs).2.2.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hrs))]
        have hsr1 : s / r = 1 ↔ s = r := by
          constructor
          · intro h1
            have hmul := Nat.mul_div_cancel' hrs
            rw [h1, mul_one] at hmul
            exact hmul.symm
          · intro heq
            rw [heq]
            exact Nat.div_self (hD r hr).1
        by_cases hsr : s = r
        · rw [hsr, Nat.div_self (hD r hr).1]
          simp
        · have hne1 : s / r ≠ 1 := fun h => hsr (hsr1.mp h)
          simp [hsr, hne1]
      · have hempty : D.filter (fun d => r ∣ d ∧ d ∣ s) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro d _ h
          exact hrs (dvd_trans h.1 h.2)
        have hsr : s ≠ r := fun h => hrs (h ▸ dvd_rfl)
        simp [hempty, hsr]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' D r]
    simp [D, hr]

private lemma diag (M R T : ℕ) (w v : ℕ → ℝ) :
    ∑ d ∈ SelTr.D M R, ∑ e ∈ SelTr.D M T,
      w d * v e / ((Nat.lcm d e).totient : ℝ) =
    ∑ r ∈ SelTr.D M R ∩ SelTr.D M T,
      κ r * (V (SelTr.D M R) w r * V (SelTr.D M T) v r) := by
    let D := SelTr.D M R
    let E := SelTr.D M T
    have hD := ideal M R
    have hE := ideal M T
    let Q := ∑ d ∈ D, ∑ e ∈ E, w d * v e / ((Nat.lcm d e).totient : ℝ)
    change Q = ∑ r ∈ D ∩ E, κ r * (V D w r * V E v r)
    have hstep1 :
        Q = ∑ d ∈ D, ∑ e ∈ E, ∑ r ∈ D ∩ E,
          if r ∣ d ∧ r ∣ e then κ r * (w d / (d.totient : ℝ)) * (v e / (e.totient : ℝ)) else 0 := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      have hd0 : 0 < d := (hD d hd).1
      have he0 : 0 < e := (hE e he).1
      have hd_sf : Squarefree d := (hD d hd).2.2.1
      have he_sf : Squarefree e := (hE e he).2.2.1
      have hgcd_sf : Squarefree (Nat.gcd d e) := hd_sf.squarefree_of_dvd (Nat.gcd_dvd_left d e)
      have hgcd_pos : 0 < Nat.gcd d e := Nat.gcd_pos_of_pos_left e hd0
      have hlcm_pos : 0 < Nat.lcm d e := Nat.lcm_pos hd0 he0
      have hφ_lcm_ne : ((Nat.lcm d e).totient : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr hlcm_pos).ne'
      have hφ_d_ne : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd0).ne'
      have hφ_e_ne : (e.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr he0).ne'
      have hmul_tot :
          ((Nat.lcm d e).totient : ℝ) * ((Nat.gcd d e).totient : ℝ) =
            (d.totient : ℝ) * (e.totient : ℝ) := by
        exact_mod_cast totient_lcm_mul_gcd hd0 he_sf
      have hdiv_eq :
          w d * v e / ((Nat.lcm d e).totient : ℝ) =
            ((Nat.gcd d e).totient : ℝ) * (w d / (d.totient : ℝ)) * (v e / (e.totient : ℝ)) := by
        field_simp [hφ_lcm_ne, hφ_d_ne, hφ_e_ne]
        calc
          w d * v e * (d.totient : ℝ) * (e.totient : ℝ)
              = w d * v e * ((d.totient : ℝ) * (e.totient : ℝ)) := by ring
          _ = w d * v e * (((Nat.lcm d e).totient : ℝ) * ((Nat.gcd d e).totient : ℝ)) := by
                rw [hmul_tot]
          _ = w d * v e * ((Nat.lcm d e).totient : ℝ) * ((Nat.gcd d e).totient : ℝ) := by ring
      rw [hdiv_eq, totient_eq_sum_divisors_κ hgcd_sf]
      have hfilt : (D ∩ E).filter (fun r => r ∣ d ∧ r ∣ e) = (Nat.gcd d e).divisors := by
        ext r
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, hgcd_pos.ne', ne_eq,
          not_false_eq_true, and_true]
        constructor
        · exact fun h => h.2
        · intro h
          exact ⟨mem_inter.mpr ⟨(hD d hd).2.2.2 r h.1, (hE e he).2.2.2 r h.2⟩, h⟩
      rw [← hfilt, Finset.sum_mul, Finset.sum_mul, Finset.sum_filter]
    rw [hstep1]
    calc
      ∑ d ∈ D, ∑ e ∈ E, ∑ r ∈ D ∩ E,
          (if r ∣ d ∧ r ∣ e then κ r * (w d / (d.totient : ℝ)) * (v e / (e.totient : ℝ)) else 0)
          = ∑ d ∈ D, ∑ r ∈ D ∩ E, ∑ e ∈ E,
              (if r ∣ d ∧ r ∣ e then κ r * (w d / (d.totient : ℝ)) * (v e / (e.totient : ℝ)) else 0) := by
            apply Finset.sum_congr rfl
            intro d _
            exact Finset.sum_comm
      _ = ∑ r ∈ D ∩ E, ∑ d ∈ D, ∑ e ∈ E,
            (if r ∣ d ∧ r ∣ e then κ r * (w d / (d.totient : ℝ)) * (v e / (e.totient : ℝ)) else 0) :=
            Finset.sum_comm
      _ = ∑ r ∈ D ∩ E, κ r * (V D w r * V E v r) := by
            apply Finset.sum_congr rfl
            intro r _
            rw [show V D w r = ∑ d ∈ D, if r ∣ d then w d / (d.totient : ℝ) else 0 by
              simp [V, Finset.sum_filter],
              show V E v r = ∑ e ∈ E, if r ∣ e then v e / (e.totient : ℝ) else 0 by
                simp [V, Finset.sum_filter],
              Finset.sum_mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro d _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro e _
            by_cases hrd : r ∣ d <;> by_cases hre : r ∣ e <;> simp [hrd, hre]
            ring

end GramAux
open GramAux

theorem gram (M R T : ℕ) (hm : 0 < M) (he : Even M) :
    ∑ d ∈ SelTr.D M R, ∑ e ∈ SelTr.D M T,
      raw M R d * raw M T e / ((Nat.lcm d e).totient:ℝ) = SelTr.Z M (min R T) := by
  have hint : SelTr.D M (min R T) = SelTr.D M R ∩ SelTr.D M T := by
    ext r
    simp only [SelTr.D, mem_inter, mem_filter, mem_Icc, le_min_iff]
    tauto
  rw [GramAux.diag, SelTr.Z, hint]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨hR,hT⟩ := mem_inter.mp hr
  have hd := ideal M R r hR
  have hk : 0 < κ r := by
    apply κ_pos_of_gt_two
    intro p hp
    refine lt_of_le_of_ne (Nat.prime_of_mem_primeFactors hp).two_le ?_
    rintro rfl
    exact Finset.disjoint_left.mp hd.2.1.disjoint_primeFactors hp
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp he, hm.ne'⟩)
  rw [invert M R r hR, invert M T r hT, ← sq, mul_pow, moebius_sq_eq_one hd.2.2.1, one_mul]
  change κ r * (κ r)⁻¹ ^ 2 = (κ r)⁻¹
  rw [sq, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]

end QMix
