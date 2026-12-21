import Conjectures.Oeis.Sun24ExceptionalSet11Part16.Averaging
import Conjectures.Oeis.Sun24ExceptionalSet11Part16.Setup
import Conjectures.Oeis.Sun24ExceptionalSet11Part16.Cone
import Conjectures.Oeis.Sun24ExceptionalSet11Part16.Density
import Conjectures.Oeis.Sun24ExceptionalSet11Part16.Charts

/-!
# The global count

Parseval, the cone estimate and the prime radical sum control the
variance. We cover by residue classes and use a geometric induction
to handle the small integers and multiples of sixteen.

Proof by allezgavin with Codex (GPT-6.3-Astra).
-/

section YParsevalPart

open Finset
open scoped Classical BigOperators
noncomputable section
namespace S24

open scoped ComplexConjugate

lemma back_conj (q k n : ℕ) : conj (back q k n) = wav q k n := by
  have h := Complex.mul_conj (back q k n)
  rw [Complex.normSq_eq_norm_sq,back_norm,one_pow,Complex.ofReal_one] at h
  have he := wav_cancel q k n
  calc
    _ = (wav q k n * back q k n) * conj (back q k n) := by rw [he,one_mul]
    _ = _ := by rw [mul_assoc,h,mul_one]

lemma parseval_freq {q : ℕ} (hq : 1 ≤ q) (f : ℕ → ℂ) :
    (q:ℝ) * ∑ k ∈ Icc 1 q, ‖freq q f k‖^2 = ∑ n ∈ range q, ‖f n‖^2 := by
  have hh (k : ℕ) :
      (q:ℂ) * (freq q f k * conj (freq q f k)) =
        ∑ n ∈ range q, (freq q f k * wav q k n) * conj (f n) := by
    have hu : conj (freq q f k) = (q:ℂ)⁻¹ *
        ∑ t ∈ range q, conj (f t) * wav q k t := by
      simp [freq,map_sum,back_conj]
    have hn : (q:ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    rw [hu,mul_left_comm (q:ℂ),← mul_assoc (q:ℂ),mul_inv_cancel₀ hn,one_mul,mul_sum]
    apply sum_congr rfl
    intro n _
    ring
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,Complex.sq_norm,
    ← Complex.mul_conj]
  rw [mul_sum]
  simp_rw [hh]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  rw [← sum_mul,wav_inv hq,Nat.mod_eq_of_lt (mem_range.mp hn)]

def powerV (q : ℕ) (B : Finset (ℕ × ℕ)) : ℝ :=
  ∑ n ∈ range q, ‖V q B (fun _ => 1) n‖ ^ 2

def powerB (q : ℕ) (B : Finset (ℕ × ℕ)) : ℝ :=
  ∑ k ∈ Icc 1 q, ‖beta q B (fun _ => 1) (k:ℤ)‖ ^ 2

lemma power_eq {q : ℕ} (hq : 1 ≤ q) (B : Finset (ℕ × ℕ)) :
    (q:ℝ) * powerB q B = powerV q B :=
  parseval_freq hq (V q B (fun _ => 1))

def occur (B : Finset (ℕ × ℕ)) (q n : ℕ) : ℕ :=
  (B.filter (fun p => F0 p.1 p.2 % q = n % q)).card

def energy (B : Finset (ℕ × ℕ)) (q : ℕ) : ℝ :=
  ∑ n ∈ range q, (occur B q n:ℝ)^2

lemma V_eq (B : Finset (ℕ × ℕ)) (q n : ℕ) :
    V q B (fun _ => 1) n = (occur B q n:ℂ) - ((B.card:ℂ) / (q:ℂ)^2) * rho q n := by
  simp only [V,one_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_boole,occur]
  ring

lemma power_est (B : Finset (ℕ × ℕ)) (q : ℕ) :
    powerV q B ≤ 2 * energy B q +
      (2 * ((B.card:ℝ) / (q:ℝ)^2)^2) * energy (range q ×ˢ range q) q := by
  unfold powerV energy
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro n _
  rw [V_eq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ..) 2).trans ?_
  rw [norm_mul,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_natCast,
    Complex.norm_natCast,Complex.norm_natCast]
  change _ ≤ 2 * (occur B q n:ℝ)^2 + 2 * ((B.card:ℝ) / (q:ℝ)^2)^2 * (rho q n:ℝ)^2
  nlinarith [sq_nonneg ((occur B q n:ℝ) - (B.card:ℝ)/(q:ℝ)^2 * (rho q n:ℝ))]
end S24
end

end YParsevalPart

section YEnergyPart

open Finset
open scoped Classical BigOperators
noncomputable section
namespace S24

abbrev Head := ℕ × ℕ

def hits (B : Finset Head) (q : ℕ) : Finset (Head × Head) :=
  (B ×ˢ B).filter fun z => F0 z.1.1 z.1.2 % q = F0 z.2.1 z.2.2 % q

lemma energy_count (B : Finset Head) {q : ℕ} (hq : 1 ≤ q) :
    energy B q = ((hits B q).card : ℝ) := by
  let f (z : Head × Head) := F0 z.1.1 z.1.2 % q
  have hm : Set.MapsTo f (hits B q) (range q) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hq)
  rw [energy,card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  apply sum_congr rfl
  intro n hn
  let D := B.filter (fun z => F0 z.1 z.2 % q = n % q)
  have he : (hits B q).filter (fun z => f z = n) = D ×ˢ D := by
    ext z
    simp only [hits,D,f,mem_filter,mem_product,Nat.mod_eq_of_lt (mem_range.mp hn)]
    constructor
    · rintro ⟨⟨⟨h1,h2⟩,h⟩,e⟩
      exact ⟨⟨h1,e⟩,h2,h.symm.trans e⟩
    rintro ⟨⟨h1,e1⟩,h2,e2⟩
    exact ⟨⟨⟨h1,h2⟩,e1.trans e2.symm⟩,e1⟩
  rw [he,card_product,Nat.cast_mul,pow_two]
  rfl

def twist (z : Head) : ℤ × ℤ := (z.1,z.1 + 12*(z.2:ℤ))

lemma twist_inj : Function.Injective twist := by
  rintro ⟨a,t⟩ ⟨b,u⟩ h
  simp only [twist,Prod.mk.injEq] at h
  congr 1 <;> omega

def poly (a b : ℤ) := 577*a^4 - 2*a^2*b^2 + b^4

lemma poly_twist (z : Head) :
    poly (twist z).1 (twist z).2 = 576 * (F0 z.1 z.2:ℤ) := by
  unfold poly twist F0
  dsimp
  ring

def InGrid (B : Finset Head) (P : ℕ) :=
  ∀ z ∈ B, z.1 ≤ P ∧ z.2 ≤ P

def signed (P : ℕ) := Icc (-(P:ℤ)) (P:ℤ)

lemma twist_mem {B : Finset Head} {P : ℕ} (hg : InGrid B P)
    {z : Head} (hz : z ∈ B) :
    twist z ∈ signed (13*P) ×ˢ signed (13*P) := by
  obtain ⟨h1,h2⟩ := hg _ hz
  simp only [twist,mem_product,signed,mem_Icc]
  omega

def Kset (r P : ℕ) :=
  let b := signed P ×ˢ signed P
  (b ×ˢ b).filter fun z => (r:ℤ) ∣ poly z.1.1 z.1.2 - poly z.2.1 z.2.2

lemma energy_twist {P r q : ℕ} {B : Finset Head} (hg : InGrid B P)
    (hq : 1 ≤ q) (hr : r ∣ q) :
    energy B q ≤ ((Kset r (13 * P)).card : ℝ) := by
  rw [energy_count B hq,Nat.cast_le]
  apply card_le_card_of_injOn (fun z : Head × Head => (twist z.1,twist z.2))
  · intro z hz
    obtain ⟨h,hc⟩ := mem_filter.mp hz
    obtain ⟨h1,h2⟩ := mem_product.mp h
    refine mem_filter.mpr ⟨mem_product.mpr
      ⟨twist_mem hg h1,twist_mem hg h2⟩,?_⟩
    change (r:ℤ) ∣ poly (twist z.1).1 (twist z.1).2 - poly (twist z.2).1 (twist z.2).2
    rw [poly_twist,poly_twist,← mul_sub]
    have e : F0 z.1.1 z.1.2 ≡ F0 z.2.1 z.2.2 [MOD q] := hc
    exact dvd_mul_of_dvd_right (e.symm.of_dvd hr).dvd _
  · intro z _ w _ he
    exact Prod.ext (twist_inj (congrArg Prod.fst he)) (twist_inj (congrArg Prod.snd he))

def rad (q : ℕ) := ∏ p ∈ q.primeFactors, p

lemma rad_pos (q : ℕ) : 0 < rad q :=
  Nat.pos_of_ne_zero (Nat.squarefree_prod_primeFactors q).ne_zero

lemma rad_dvd (q : ℕ) : rad q ∣ q := Nat.prod_primeFactors_dvd q

lemma energy_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q P : ℕ) (B : Finset Head),
    1 ≤ q → 1 ≤ P → q.Coprime (6*577) → InGrid B P →
    energy B q ≤ C * (rad q:ℝ)^δ *
      ((13*(P:ℝ))^4 / rad q + 13*(P:ℝ) * (rad q:ℝ)^((7:ℝ)/8) + (13*(P:ℝ))^2) := by
  obtain ⟨C,hC,hh⟩ := S24Cone.finish S24Cone.prime_sections δ hδ
  refine ⟨C,hC,?_⟩
  intro q P B hq hp hc hg
  refine (energy_twist hg hq (rad_dvd q)).trans ?_
  have h := hh (rad q) (13*P) (rad_pos q)
    (Nat.mul_pos (by decide) hp) (Nat.squarefree_prod_primeFactors q) (hc.of_dvd_left (rad_dvd q))
  push_cast at h
  exact h

def EnergyInput (δ C : ℝ) : Prop :=
  ∀ (q P : ℕ) (B : Finset Head), 1 ≤ q → 1 ≤ P → q.Coprime (6*577) → InGrid B P →
    energy B q ≤ C * (rad q:ℝ)^δ *
      ((13*(P:ℝ))^4 / rad q + 13*(P:ℝ) * (rad q:ℝ)^((7:ℝ)/8) + (13*(P:ℝ))^2)

lemma grid_rect {P u v : ℕ} (hu : u ≤ P) (hv : v ≤ P) (L a b : ℕ) :
    InGrid (rect L a b u v) P := by
  intro z hz
  obtain ⟨h₁,h₂⟩ := mem_product.mp hz
  exact ⟨(Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h₁).1)).trans hu,
    (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h₂).1)).trans hv⟩

lemma grid_range (q : ℕ) : InGrid (range q ×ˢ range q) q := by
  intro z hz
  obtain ⟨h₁,h₂⟩ := mem_product.mp hz
  exact ⟨(mem_range.mp h₁).le,(mem_range.mp h₂).le⟩

lemma grid_size {P : ℕ} (hP : 1 ≤ P) {B : Finset Head} (hg : InGrid B P) :
    (B.card:ℝ) ≤ 4 * (P:ℝ)^2 := by
  have hs : B ⊆ range (P+1) ×ˢ range (P+1) := by
    intro z hz
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hg _ hz).1),
      mem_range.mpr (Nat.lt_succ_of_le (hg _ hz).2)⟩
  have h := card_le_card hs
  rw [card_product,card_range] at h
  exact_mod_cast (show B.card ≤ 4 * P^2 by nlinarith)

lemma rad_le {q : ℕ} (hq : 1 ≤ q) : (rad q : ℝ) ≤ q :=
  Nat.cast_le.mpr (Nat.le_of_dvd hq (rad_dvd q))

lemma rad_scale {q : ℕ} (hq : 1 ≤ q) : (rad q:ℝ)^((7:ℝ)/8) ≤ q := by
  refine le_trans ?_ (rad_le hq)
  have hh : (1:ℝ) ≤ rad q := by exact_mod_cast (show 1 ≤ rad q from rad_pos q)
  simpa using Real.rpow_le_rpow_of_exponent_le hh (show (7:ℝ)/8 ≤ 1 by norm_num)

lemma power_energy {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hE : EnergyInput δ C)
    {q P : ℕ} {B : Finset Head} (hq : 1 ≤ q) (hP : 1 ≤ P)
    (hc : q.Coprime (6*577)) (hg : InGrid B P) :
    (rad q:ℝ) * energy B q ≤ C * (q:ℝ)^δ *
      ((13*(P:ℝ))^4 + 13*(P:ℝ) * (rad q:ℝ)^((7:ℝ)/8) * q + (13*(P:ℝ))^2 * q) := by
  have hr : (0:ℝ) < rad q := by exact_mod_cast rad_pos q
  have hs := hE q P B hq hP hc hg
  have h0 := rad_le hq
  calc
    _ ≤ (rad q:ℝ) * (C * (rad q:ℝ)^δ *
       ((13*(P:ℝ))^4 / rad q + 13*(P:ℝ) * (rad q:ℝ)^((7:ℝ)/8) + (13*(P:ℝ))^2)) :=
      mul_le_mul_of_nonneg_left hs hr.le
    _ = C * (rad q:ℝ)^δ * ((13*(P:ℝ))^4 + 13*(P:ℝ) * (rad q:ℝ)^((7:ℝ)/8) * rad q +
        (13*(P:ℝ))^2 * rad q) := by field_simp
    _ ≤ _ := by gcongr
end S24
end

end YEnergyPart

section YScalingPart

open Finset
open scoped Classical BigOperators
noncomputable section
namespace S24

def envelope (P : ℕ) := (P:ℝ)^((11:ℝ)/4)

lemma env_pos {P : ℕ} (hP : 1 ≤ P) : 0 < envelope P := by
  have h : 0 < P := hP
  unfold envelope
  positivity

lemma max_scale {P q : ℕ} (hP : 1 ≤ P) (hq : 1 ≤ q) (hQ : q ≤ Qmax P) :
    (P:ℝ) * (rad q:ℝ)^((7:ℝ)/8) ≤ 1024 * envelope P := by
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  have he : (rad q : ℝ) ≤ 1024 * (P:ℝ)^2 := by
    exact (rad_le hq).trans (by exact_mod_cast (show q ≤ 1024*P^2 from hQ))
  have hle : (1024:ℝ)^((7:ℝ)/8) ≤ 1024 := by
    simpa using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 1024) (show (7:ℝ)/8 ≤ 1 by norm_num)
  calc
    _ ≤ (P:ℝ) * (1024 * (P:ℝ)^2)^((7:ℝ)/8) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) he (by norm_num)) hp.le
    _ = (P:ℝ) * (1024^((7:ℝ)/8) * ((P:ℝ)^2)^((7:ℝ)/8)) := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
    _ ≤ (P:ℝ) * (1024 * ((P:ℝ)^2)^((7:ℝ)/8)) := by gcongr
    _ = _ := by
      rw [← Real.rpow_natCast_mul hp.le, mul_left_comm,envelope]
      conv_lhs => rhs; lhs; rw [← Real.rpow_one (P:ℝ)]
      rw [← Real.rpow_add hp]
      norm_num

lemma env_sq {P : ℕ} (hP : 1 ≤ P) : (P:ℝ)^2 ≤ envelope P := by
  have h : (1:ℝ) ≤ P := by exact_mod_cast hP
  rw [← Real.rpow_natCast,envelope]
  exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)

def crossing (P : ℕ) := (P:ℝ)^((5:ℝ)/4)

lemma env_four {P q : ℕ} (hP : 1 ≤ P) (h : crossing P ≤ q) :
    (P:ℝ)^4 ≤ envelope P * q := by
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (env_pos hP).le)
  rw [envelope,crossing,← Real.rpow_add hp,← Real.rpow_natCast]
  norm_num

lemma crossing_low {P q : ℕ} (hP : 1 ≤ P) (h : (q:ℝ) ≤ crossing P) :
    ((P:ℝ)+q)^2 ≤ 4 * envelope P := by
  have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hc : (P:ℝ) ≤ crossing P := by
    simpa [crossing] using Real.rpow_le_rpow_of_exponent_le hp (show (1:ℝ) ≤ 5/4 by norm_num)
  have he : (crossing P)^2 ≤ envelope P := by
    rw [crossing,← Real.rpow_mul_natCast (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (5:ℝ)/4 * (↑(2:ℕ):ℝ) ≤ 11/4)
  nlinarith [pow_le_pow_left₀ (show (0:ℝ) ≤ P + (q:ℝ) by positivity) (add_le_add hc h) 2]

lemma complete_energy {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hE : EnergyInput δ C)
    {q : ℕ} (hq : 1 ≤ q) (hc : q.Coprime (6*577)) :
    (rad q:ℝ) * energy (range q ×ˢ range q) q ≤ C * (q:ℝ)^δ * (30000 * (q:ℝ)^4) := by
  have hp : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h1 : (q:ℝ)^3 ≤ (q:ℝ)^4 := pow_le_pow_right₀ hp (by decide)
  have h2 := mul_le_mul_of_nonneg_left (rad_scale hq) (by positivity : (0:ℝ) ≤ 13 * q)
  refine (power_energy hδ hC hE hq hq hc (grid_range q)).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  nlinarith [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α:=ℝ) q),pow_nonneg
    (Nat.cast_nonneg (α:=ℝ) q) 4]

lemma box_energy {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hE : EnergyInput δ C)
    {P q : ℕ} (hP : 1 ≤ P) (hq : 1 ≤ q) (hQ : q ≤ Qmax P) (hc : q.Coprime (6*577))
    (hh : crossing P ≤ q) {B : Finset Head} (hg : InGrid B P) :
    (rad q:ℝ) * energy B q ≤ C * (q:ℝ)^δ * (50000 * (envelope P * q)) := by
  have h₁ := env_four hP hh
  have h₂ := mul_le_mul_of_nonneg_right (max_scale hP hq hQ) (Nat.cast_nonneg (α:=ℝ) q)
  have h₃ := mul_le_mul_of_nonneg_right (env_sq hP) (Nat.cast_nonneg (α:=ℝ) q)
  have h₄ := mul_nonneg (env_pos hP).le (Nat.cast_nonneg (α:=ℝ) q)
  refine (power_energy hδ hC hE hq hP hc hg).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith only [h₁,h₂,h₃,h₄]
end S24
end

end YScalingPart

section YMajorPart

open Finset
open scoped Classical BigOperators
noncomputable section
namespace S24

lemma major_total {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hE : EnergyInput δ C)
    {P q : ℕ} (hP : 1 ≤ P) (hq : 1 ≤ q) (hQ : q ≤ Qmax P) (hc : q.Coprime (6*577))
    (hh : crossing P ≤ q) {B : Finset Head} (hg : InGrid B P) :
    (rad q:ℝ) * powerV q B ≤ 1060000 * C * (q:ℝ)^δ * envelope P * q := by
  have hr := (Nat.cast_nonneg (α:=ℝ) (rad q))
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have h1 := box_energy hδ hC hE hP hq hQ hc hh hg
  have h2 := complete_energy hδ hC hE hq hc
  have h3 : (B.card:ℝ)^2 ≤ 16 * (envelope P * q) :=
    (pow_le_pow_left₀ (by positivity) (grid_size hP hg) 2).trans
      ((le_of_eq (show (4 * (P:ℝ)^2)^2 = 16 * (P:ℝ)^4 by ring)).trans
      (mul_le_mul_of_nonneg_left (env_four hP hh) (by norm_num)))
  have hi := mul_le_mul_of_nonneg_left (power_est B q) hr
  rw [mul_add,mul_left_comm _ (2:ℝ) _,mul_left_comm (rad q:ℝ) (2 * _) _] at hi
  refine hi.trans ((add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
    (mul_le_mul_of_nonneg_left h2 (by positivity))).trans ?_)
  calc
    _ = C * (q:ℝ)^δ * (100000 * (envelope P * q) + 60000 * (B.card:ℝ)^2) := by
      field_simp
      ring
    _ ≤ C * (q:ℝ)^δ * (100000 * (envelope P * q) + 60000 * (16 * (envelope P * q))) := by
      gcongr
    _ = _ := by ring

def VInput (δ C : ℝ) (L : ℕ) : Prop :=
  ∀ q P a b u v : ℕ, 1 ≤ q → q.Coprime L → 1 ≤ P → u ≤ P → v ≤ P →
    powerV q (rect L a b u v) ≤ C * (q:ℝ) ^ (1+δ) * ((P:ℝ)+(q:ℝ))^2 / (rad q:ℝ)

lemma minor_total {δ C : ℝ} {L : ℕ} (hC : 0 < C) (hh : VInput δ C L)
    {P q u v : ℕ} (hP : 1 ≤ P) (hq : 1 ≤ q) (hc : q.Coprime L) (hu : u ≤ P) (hv : v ≤ P)
    (hs : (q:ℝ) ≤ crossing P) (a b : ℕ) :
    (rad q:ℝ) * powerV q (rect L a b u v) ≤ 4 * C * (q:ℝ)^δ * envelope P * q := by
  have hr : (0:ℝ) < rad q := by exact_mod_cast rad_pos q
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  rw [mul_comm]
  refine ((le_div_iff₀ hr).mp (hh q P a b u v hq hc hP hu hv)).trans ?_
  refine (mul_le_mul_of_nonneg_left (crossing_low hP hs) (by positivity)).trans_eq ?_
  rw [Real.rpow_add hp,Real.rpow_one]
  ring

lemma per_q {δ C₁ C₂ : ℝ} {L : ℕ} (hl : 6*577 ∣ L) (hδ : 0 < δ)
    (h₁ : 0 < C₁) (h₂ : 0 < C₂) (hE : EnergyInput δ C₁) (hm : VInput δ C₂ L)
    {P u v : ℕ} (hP : 1 ≤ P) (hu : u ≤ P) (hv : v ≤ P) (a b q : ℕ)
    (hq : q ∈ Icc 1 (Qmax P)) :
    (if q.Coprime L then powerB q (rect L a b u v) else 0) ≤
      (1060000*C₁ + 4*C₂) * (Qmax P:ℝ)^δ * envelope P * (1 / (rad q:ℝ)) := by
  obtain ⟨hp,hQ⟩ := mem_Icc.mp hq
  have hqr : (0:ℝ) < q := by exact_mod_cast hp
  have hr : (0:ℝ) < rad q := by exact_mod_cast rad_pos q
  have hen := env_pos hP
  have hle := Real.rpow_le_rpow hqr.le (Nat.cast_le.mpr hQ) hδ.le
  split
  next hc =>
    rw [← mul_div_assoc,mul_one,le_div_iff₀ hr]
    apply le_of_mul_le_mul_right _ hqr
    rw [mul_comm _ (rad q:ℝ),mul_assoc _ (powerB ..),mul_comm (powerB ..),power_eq hp]
    rcases le_total (crossing P) (q:ℝ) with he|he
    · exact (major_total hδ h₁ hE hP hp hQ (hc.of_dvd_right hl) he
        (grid_rect hu hv L a b)).trans (by gcongr; linarith)
    exact (minor_total h₂ hm hP hp hc hu hv he a b).trans (by gcongr; linarith)
  exact by positivity
end S24
end

end YMajorPart

section YVariancePart

open Finset
open scoped Classical BigOperators
noncomputable section
namespace S24

lemma sum_pack {P : ℕ} (hP : 1 ≤ P) {δ ε A R : ℝ} (hδ : 4*δ = ε) :
    A * (Qmax P:ℝ)^δ * envelope P * (R * (Qmax P:ℝ)^δ) =
    (A * R * ((1024:ℝ)^δ)^2) * (P:ℝ)^((11:ℝ)/4+ε) := by
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  have hQ : (Qmax P:ℝ) = 1024 * (P:ℝ)^2 := by simp [Qmax]
  rw [hQ, Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul hp.le]
  have he : (P:ℝ)^ε = ((P:ℝ)^((↑(2:ℕ):ℝ)*δ))^2 := by
    rw [← Real.rpow_mul_natCast hp.le, ← hδ]
    congr 1
    push_cast
    ring
  rw [Real.rpow_add hp,he,envelope]
  ring

theorem variance_of_minor (hb : MinorBound) : Variance := by
  intro L hL hl ε hε
  let δ := ε/4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨C₁,h₁,hE⟩ := energy_bound hδ
  obtain ⟨C₂,h₂,hm⟩ := hb L hL hl δ hδ
  obtain ⟨R,hR,hS⟩ :=
    Conjectures.Oeis.Sun24TargetFourierDropAndRadical.2.2 δ hδ
  let A := 1060000*C₁ + 4*C₂
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A * R * ((1024:ℝ)^δ)^2, by positivity, ?_⟩
  intro P a b u v hP hu hv
  have hQ : 1 ≤ Qmax P := Nat.mul_pos (by decide) (pow_pos hP _)
  have hx : VInput δ C₂ L := hm
  have hy : EnergyInput δ C₁ := hE
  have hs := hS (Qmax P) hQ
  change ∑ q ∈ Icc 1 (Qmax P), 1 / (rad q:ℝ) ≤ _ at hs
  have hen := env_pos hP
  have he : 4*δ = ε := by unfold δ; ring
  change ∑ q ∈ Icc 1 (Qmax P), (if q.Coprime L then powerB q (rect L a b u v) else 0) ≤ _
  refine (sum_le_sum (per_q hl hδ h₁ h₂ hy hx hP hu hv a b)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (sum_pack hP he)
end S24
end

end YVariancePart

section XHeadsPart

open Finset
open scoped Classical BigOperators
noncomputable section
namespace S24

lemma seg_low {L P : ℕ} (hL : 1 ≤ L) (x : ℕ) :
    P / L ≤ (seg L x P).card := by
  let g (k : ℕ) := x % L + L*k
  have h : (range (P/L)).card ≤ (seg L x P).card := by
    apply card_le_card_of_injOn g
    · intro k hk
      have ht := (mem_range.mp hk : k < P/L)
      have hm := Nat.mul_le_mul_left L (show k+1 ≤ P/L from ht)
      rw [Nat.mul_succ] at hm
      have hu := Nat.mul_div_le P L
      have hr := Nat.mod_lt x hL
      refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
      · unfold g
        omega
      simp [g,Nat.add_mul_mod_self_left]
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left hL (Nat.add_left_cancel h)
  simpa using h

lemma heads_low {L P : ℕ} (hL : 1 ≤ L) (hl : L ≤ P) (x y : ℕ) :
    (P:ℝ)^2 ≤ (2 * (L:ℝ))^2 * (rect L x y P P).card := by
  have h0 (t : ℕ) : P ≤ 2 * L * (seg L t P).card := by
    have hh := Nat.lt_mul_div_succ P hL
    have hi : 0 < P/L := Nat.div_pos hl hL
    have ht := seg_low hL t (P:=P)
    calc
      _ ≤ L * (P / L + 1) := hh.le
      _ ≤ L * (2 * (seg L t P).card) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have h1 : P^2 ≤ (2*L)^2 * (rect L x y P P).card := by
    rw [rect,card_product,pow_two,pow_two,mul_mul_mul_comm]
    exact Nat.mul_le_mul (h0 _) (h0 _)
  exact_mod_cast h1

lemma heads_total {P L x y r : ℕ} {u : ℝ} {E : Finset ℕ}
    (hh : ∀ n ∈ E, Across P L n x y r u) :
    E.card * (rect L x y P P).card * (2*u) ≤
      ‖∑ n ∈ E, ∑ z ∈ rect L x y P P, headError P L r n z‖ := by
  let B := rect L x y P P
  calc
    _ = ∑ _n ∈ E, ∑ _z ∈ B, 2*u := by rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_assoc]
    _ ≤ ∑ n ∈ E, ∑ z ∈ B, -(headError P L r n z).re :=
      sum_le_sum fun n hn => sum_le_sum (hh n hn)
    _ = -(∑ n ∈ E, ∑ z ∈ B, headError P L r n z).re := by
      simp only [Complex.re_sum,sum_neg_distrib]
    _ ≤ _ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)

def factorE (L : ℕ) (c : ℝ) := (2*(L:ℝ))^2 * fullCost / c

lemma factorE_pos {L : ℕ} (hL : 1 ≤ L) {c : ℝ} (hc : 0 < c) : 0 < factorE L c := by
  have h : 0 < L := hL
  have h0 := fullCost_pos
  unfold factorE
  positivity

lemma heads_compare {P L x y r : ℕ} {δ c D : ℝ} (hL : 1 ≤ L)
    (hl : L ≤ P) (hr : 1 ≤ r) (hr' : r ≤ 4) (hc : 0 < c)
    {E : Finset ℕ} (he : ∀ n ∈ E, slab P n) (hD : RectBound P L x y D)
    (hh : ∀ n ∈ E, Across P L n x y r (c/(P:ℝ)^δ)) :
    (E.card:ℝ) * (P:ℝ)^2 ≤
      factorE L c * (P:ℝ)^δ * bound (top P) (Qmax P) E D := by
  have hP := hL.trans hl
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  have hpos : 0 < c / (P:ℝ)^δ := by positivity
  have h := (heads_total hh).trans (error_bound hP hr hr' he hD)
  have h₁ : (E.card:ℝ) * (P:ℝ)^2 * (c/(P:ℝ)^δ) ≤
      (2*(L:ℝ))^2 * (fullCost * bound (top P) (Qmax P) E D) := by
    calc
      _ ≤ (E.card:ℝ) * ((2*(L:ℝ))^2 * (rect L x y P P).card) * (2*(c/(P:ℝ)^δ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (heads_low hL hl x y) (by positivity))
          (by linarith) hpos.le (by positivity)
      _ = (2*(L:ℝ))^2 * ((E.card:ℝ) * (rect L x y P P).card * (2*(c/(P:ℝ)^δ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at h₁
  apply (le_div_iff₀ hc).mpr at h₁
  exact h₁.trans_eq (by unfold factorE; ring)
end S24
end

end XHeadsPart

section XParamPart

open Finset
open scoped Classical BigOperators
noncomputable section
namespace S24

def lamp (δ : ℝ) := 1 + Real.log 1024 + 2 / δ

lemma lamp_pos {δ : ℝ} (hδ : 0 < δ) : 0 < lamp δ := by
  have h : 0 ≤ Real.log 1024 := Real.log_nonneg (by norm_num)
  unfold lamp
  positivity

lemma log_price {P : ℕ} (hP : 1 ≤ P) {δ : ℝ} (hδ : 0 < δ) :
    1 + Real.log (Qmax P) ≤ lamp δ * (P:ℝ)^δ := by
  have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
  have hp' : (0:ℝ) < P := lt_of_lt_of_le one_pos hp
  have hq : (Qmax P : ℝ) = 1024 * (P:ℝ)^2 := by simp [Qmax]
  rw [hq,Real.log_mul (by norm_num) (by positivity),Real.log_pow,
    ← add_assoc,lamp,add_mul]
  apply add_le_add
  · exact le_mul_of_one_le_right (add_nonneg zero_le_one (Real.log_nonneg (by norm_num)))
      (Real.one_le_rpow hp hδ.le)
  push_cast
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hp'.le hδ) (by norm_num)

def topFactor : ℝ := 1024 + 1024^2

lemma topFactor_pos : 0 < topFactor := by unfold topFactor; positivity

lemma top_eq (P : ℕ) : (top P:ℝ) + (Qmax P:ℝ)^2 = topFactor * (P:ℝ)^4 := by
  unfold top Qmax topFactor
  push_cast
  ring

def price (A V₀ δ : ℝ) := A^2 * lamp δ ^ 2 * V₀ * topFactor

lemma price_pos {A V₀ δ : ℝ} (ha : 0 < A) (hv : 0 < V₀) (hδ : 0 < δ) :
    0 < price A V₀ δ := by
  have h := lamp_pos hδ
  have ht := topFactor_pos
  unfold price
  positivity

def powErr (δ : ℝ) := 11 / 4 + δ
def powTotal (δ : ℝ) := 11 / 4 + 5 * δ

lemma pow_assemble {P : ℕ} (hP : 1 ≤ P) (δ : ℝ) :
    (P:ℝ)^powTotal δ = (P:ℝ)^powErr δ * ((P:ℝ)^δ)^4 := by
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
  congr 1
  unfold powTotal powErr
  push_cast
  ring

lemma charge_count {P : ℕ} (hP : 1 ≤ P) {A V₀ δ : ℝ}
    (hδ : 0 < δ) (hv : 0 < V₀) (E : Finset ℕ)
    (h : (E.card:ℝ) * (P:ℝ)^2 ≤ A * (P:ℝ)^δ *
      bound (top P) (Qmax P) E (V₀ * (P:ℝ)^powErr δ)) :
    (E.card:ℝ) ≤ price A V₀ δ * (P:ℝ)^powTotal δ := by
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  by_cases hc : E.card = 0
  · rw [hc,Nat.cast_zero]
    have ht := topFactor_pos
    unfold price
    positivity
  have he : (0:ℝ) < E.card := by exact_mod_cast Nat.pos_of_ne_zero hc
  have hm := pow_le_pow_left₀ (by positivity) h 2
  have ht := topFactor_pos
  have hq := pow_le_pow_left₀
    (add_nonneg zero_le_one (Real.log_natCast_nonneg _)) (log_price hP hδ) 2
  rw [bound,top_eq,mul_pow (A * _),mul_pow (1 + Real.log _),mul_pow (Real.sqrt _),
    Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)] at hm
  have hi := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hq
      (show 0 ≤ V₀ * (P:ℝ)^powErr δ * (topFactor * (P:ℝ)^4 * (E.card:ℝ)) by positivity))
    (sq_nonneg (A * (P:ℝ)^δ))
  apply le_of_mul_le_mul_right _ (show 0 < (E.card:ℝ) * (P:ℝ)^4 by positivity)
  rw [pow_assemble hP,price]
  exact le_trans (le_of_eq (by ring : (E.card:ℝ) * ((E.card:ℝ) * (P:ℝ)^4) =
    ((E.card:ℝ) * (P:ℝ)^2)^2)) ((hm.trans hi).trans_eq (by ring))
end S24
end

end XParamPart

section XCoverPart

open Finset
open scoped Classical BigOperators
noncomputable section
namespace S24

def fail (X : ℕ) := (Icc 1 X).filter (fun n : ℕ => ¬ Represented n)

def badBand (P : ℕ) :=
  (fail (top P)).filter (fun n => 128*P^4 ≤ n ∧ ¬ 16 ∣ n)

lemma bad_info {P n : ℕ} (hn : n ∈ badBand P) :
    slab P n ∧ ¬ 16 ∣ n ∧ ¬ Represented n := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp hn
  obtain ⟨h₄,h₅⟩ := mem_filter.mp h₁
  exact ⟨⟨h₂,(mem_Icc.mp h₄).2⟩,h₃,h₅⟩

abbrev Chart := ℕ × ℕ × ℕ

def choices (L : ℕ) := range L ×ˢ (range L ×ˢ Icc 1 4)

def leaf (P L : ℕ) (u : ℝ) (t : Chart) : Finset ℕ :=
  (badBand P).filter (fun n => Across P L n t.1 t.2.1 t.2.2 u)

lemma in_band {L P : ℕ} {t : Chart} {u : ℝ} {n : ℕ} (hn : n ∈ leaf P L u t) :
    slab P n := (bad_info (mem_filter.mp hn).1).1

lemma leaf_count {P L : ℕ} {V₀ c δ : ℝ} (hL : 1 ≤ L)
    (hl : L ≤ P) (hδ : 0 < δ) (hv : 0 < V₀) (hc : 0 < c)
    (hD : ∀ x y, RectBound P L x y (V₀ * (P:ℝ)^powErr δ))
    {t : Chart} (ht : t ∈ choices L) :
    ((leaf P L (c/(P:ℝ)^δ) t).card:ℝ) ≤
      price (factorE L c) V₀ δ * (P:ℝ)^powTotal δ := by
  apply charge_count (hL.trans hl) hδ hv
  obtain ⟨hr,hr'⟩ := mem_Icc.mp (mem_product.mp (mem_product.mp ht).2).2
  exact heads_compare hL hl hr hr' hc (fun _ hn => in_band hn)
    (hD t.1 t.2.1) (fun _ hn => (mem_filter.mp hn).2)

def totalPrice (L : ℕ) (c V₀ δ : ℝ) : ℝ :=
  (choices L).card * price (factorE L c) V₀ δ

lemma totalPrice_pos {L : ℕ} {c V₀ δ : ℝ} (hL : 1 ≤ L)
    (hc : 0 < c) (hv : 0 < V₀) (hδ : 0 < δ) : 0 < totalPrice L c V₀ δ := by
  have hn : (choices L).Nonempty :=
    ⟨(0,0,1),mem_product.mpr ⟨mem_range.mpr hL,mem_product.mpr
      ⟨mem_range.mpr hL,mem_Icc.mpr (by decide)⟩⟩⟩
  exact mul_pos (by exact_mod_cast card_pos.mpr hn)
    (price_pos (factorE_pos hL hc) hv hδ)

lemma cover_count (ht : Charts) {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    {L P : ℕ} (hdef : L = 16 * ∏ p ∈ S, p)
    {V₀ c δ : ℝ} (hL : 1 ≤ L)
    (hl : L ≤ P) (hδ : 0 < δ) (hv : 0 < V₀) (hc : 0 < c)
    (hD : ∀ x y, RectBound P L x y (V₀ * (P:ℝ)^powErr δ))
    (hM : ∀ n, slab P n → lowerAt P n L (c/(P:ℝ)^δ)) :
    ((badBand P).card:ℝ) ≤ totalPrice L c V₀ δ * (P:ℝ)^powTotal δ := by
  let u := c/(P:ℝ)^δ
  have hi : badBand P ⊆ (choices L).biUnion (leaf P L u) := by
    intro n hn
    obtain ⟨hf,hd,he⟩ := bad_info hn
    have h := ht S hs P n u (hL.trans hl) hf hd he
    rw [← hdef] at h
    obtain ⟨x,y,r,hx,hy,hr,hr',hb⟩ := h (hM n hf)
    exact mem_biUnion.mpr ⟨(x,y,r),mem_product.mpr ⟨mem_range.mpr hx,mem_product.mpr
      ⟨mem_range.mpr hy,mem_Icc.mpr ⟨hr,hr'⟩⟩⟩,mem_filter.mpr ⟨hn,hb⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hi).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun _ ht => leaf_count hL hl hδ hv hc hD ht)).trans ?_
  rw [sum_const,nsmul_eq_mul,totalPrice,mul_assoc]

lemma L_condition {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (h3 : 3 ∈ S) (h577 : 577 ∈ S) :
    let L := 16 * ∏ p ∈ S, p
    1 ≤ L ∧ 6 * 577 ∣ L := by
  intro L
  have h16 : 16 ∣ L := dvd_mul_right _ _
  have h2 := dvd_trans (show 2 ∣ 16 by decide) h16
  have h3' : 3 ∣ L :=
    (dvd_prod_of_mem (fun q => q) h3).trans (dvd_mul_left _ _)
  have hp' : 577 ∣ L :=
    (dvd_prod_of_mem (fun q => q) h577).trans (dvd_mul_left _ _)
  have hl : 6 ∣ L := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3'
  exact ⟨Nat.mul_pos (by decide) (Finset.prod_pos fun p hp => (hs p hp).1.pos),
    (show Nat.Coprime 6 577 by decide).mul_dvd_of_dvd_of_dvd hl hp'⟩

def Bands : Prop := ∀ δ : ℝ, 0 < δ → ∃ (K : ℝ) (P₀ : ℕ), 0 < K ∧
  ∀ P : ℕ, P₀ ≤ P → ((badBand P).card:ℝ) ≤ K * (P:ℝ)^powTotal δ

lemma bands (hm : MainTerm) (hv : Variance) (ht : Charts) : Bands := by
  intro δ hδ
  obtain ⟨S,c,P₀,hs,h3,h577,hc,hM⟩ := hm δ hδ
  let L := 16 * ∏ p ∈ S, p
  obtain ⟨hL,hd⟩ := L_condition hs h3 h577
  obtain ⟨V₀,hV,hD⟩ := hv L hL hd δ hδ
  refine ⟨totalPrice L c V₀ δ,max L P₀,totalPrice_pos hL hc hV hδ,?_⟩
  intro P hP
  obtain ⟨hl,hp₀⟩ := max_le_iff.mp hP
  have h1 := hL.trans hl
  refine cover_count ht hs rfl hL hl hδ hV hc (fun x y u v hu hv' => hD P x y u v h1 hu hv') ?_
  intro n hn D hd'
  exact hM P n D hp₀ h1 ((Nat.mul_le_mul_right _ (by decide : 64 ≤ 128)).trans hn.1) hn.2 hd'
end S24
end

end XCoverPart

section YShellPart

open Finset
open scoped Classical BigOperators
noncomputable section
namespace S24

lemma lift16 {n : ℕ} (h : Represented n) : Represented (16*n) := by
  obtain ⟨x,y,z,w,hn,hle,⟨u,hu⟩,⟨v,hv⟩⟩ := h
  refine ⟨4*x,4*y,4*z,4*w,?_,Nat.mul_le_mul_left _ hle,⟨2*u,?_⟩,⟨2*v,?_⟩⟩
  · rw [hn]; ring
  · rw [hu]; ring
  · rw [show 4*x + 24*(4*y) = 4*(x+24*y) by ring,hv]
    ring

lemma fail_split {P X : ℕ} (hl : 512*P^4 ≤ X) (hu : X ≤ top P) :
    (fail X).card ≤ (fail (X/4)).card + (fail (X/16)).card + (badBand P).card := by
  have hs : fail X ⊆ fail (X/4) ∪ (fail (X/16)).image (fun n => 16*n) ∪ badBand P := by
    intro n hn
    obtain ⟨h,hno⟩ := mem_filter.mp hn
    obtain ⟨h1,hX⟩ := mem_Icc.mp h
    by_cases he : n ≤ X/4
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,he⟩,hno⟩))
    by_cases hd : 16 ∣ n
    · obtain ⟨m,rfl⟩ := hd
      refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨m,?_,rfl⟩))
      exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),fun hh => hno (lift16 hh)⟩
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,hX.trans hu⟩,hno⟩,by omega,hd⟩)
  exact (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _)) _))

lemma chooseScale {p X : ℕ} (hp : 6 ≤ p) (hx : 512*p^4 ≤ X) :
    ∃ P : ℕ, p ≤ P ∧ 512*P^4 ≤ X ∧ X ≤ top P := by
  let ok (k : ℕ) := 512*k^4 ≤ X
  let P := Nat.findGreatest ok X
  have le_self (k : ℕ) : k ≤ 512 * k^4 := by
    have h : k ≤ k^4 := Nat.le_self_pow (by decide) k
    omega
  have hpX := (le_self p).trans hx
  have hs : p ≤ P := Nat.le_findGreatest hpX hx
  have h : ok P := Nat.findGreatest_spec hpX hx
  have hu : X < 512 * (P+1)^4 := by
    by_contra! h'
    exact (Nat.findGreatest_is_greatest (P:=ok) (n:=X) (show P < P+1 by omega)
      ((le_self _).trans h')) h'
  have h1 : (6*(P+1))^4 ≤ (7*P)^4 := Nat.pow_le_pow_left (by omega) _
  rw [mul_pow,mul_pow] at h1
  norm_num at h1
  refine ⟨P,hs,h,?_⟩
  unfold top
  omega

def expo (ε : ℝ) := 11/16 + ε

lemma pow_budget {X P : ℕ} (hx : 512*P^4 ≤ X) {ε : ℝ} (hε : 0 < ε) :
    (P:ℝ)^powTotal (4*ε/5) ≤ (X:ℝ)^expo ε := by
  have he : powTotal (4*ε/5) = (↑(4:ℕ):ℝ) * expo ε := by
    unfold powTotal expo
    push_cast
    ring
  rw [he,Real.rpow_natCast_mul (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : P^4 ≤ X))
    (by unfold expo; positivity)

lemma split_power {ε : ℝ} (hε : 0 < ε) (X : ℕ) :
    2 * (((X/4:ℕ):ℝ)^expo ε) ≤ (X:ℝ)^expo ε ∧
    4 * (((X/16:ℕ):ℝ)^expo ε) ≤ (X:ℝ)^expo ε := by
  have hl : 1 / 2 ≤ expo ε := by unfold expo; linarith
  have hs (j : ℕ) (hj : 1 ≤ j) :
      (j:ℝ) * (((X/j^2:ℕ):ℝ)^expo ε) ≤ (X:ℝ)^expo ε := by
    have hi : (1:ℝ) ≤ j := by exact_mod_cast hj
    have ht : (j:ℝ) ≤ ((j:ℝ)^2)^expo ε := by
      rw [← Real.rpow_natCast_mul (by positivity)]
      simpa using Real.rpow_le_rpow_of_exponent_le hi
        (show (1:ℝ) ≤ (↑(2:ℕ):ℝ) * expo ε by push_cast; linarith)
    refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.mul_div_le X (j^2))
      (by linarith)
  constructor
  · simpa using hs 2 (by decide)
  simpa using hs 4 (by decide)

lemma fail_small (X : ℕ) : (fail X).card ≤ X := by
  unfold fail
  exact (card_filter_le ..).trans (by simp)

lemma assemble {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K)
    (p : ℕ) (hp : 6 ≤ p)
    (hh : ∀ P : ℕ, p ≤ P → ((badBand P).card:ℝ) ≤ K * (P:ℝ)^powTotal (4*ε/5))
    {C : ℝ} (h1 : 4*K ≤ C) (h2 : ((512*p^4:ℕ):ℝ) ≤ C) (X : ℕ) :
    ((fail X).card:ℝ) ≤ C * (X:ℝ)^expo ε := by
  have hC : 0 ≤ C := by linarith
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    by_cases hz : X = 0
    · rw [show (fail X).card = 0 by have := fail_small X; omega,Nat.cast_zero]
      positivity
    have hX : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr hz
    by_cases hx : 512 * p^4 ≤ X
    · obtain ⟨P,hp',hlo,hhi⟩ := chooseScale hp hx
      have he := (hh P hp').trans (mul_le_mul_of_nonneg_left (pow_budget hlo hε) hK.le)
      have h4 := ih (X/4) (by omega)
      have h16 := ih (X/16) (by omega)
      have hh4 := mul_le_mul_of_nonneg_left (split_power hε X).1 hC
      have hh16 := mul_le_mul_of_nonneg_left (split_power hε X).2 hC
      have hhC := mul_le_mul_of_nonneg_right h1
        (show (0:ℝ) ≤ (X:ℝ)^expo ε by positivity)
      have hb := Nat.cast_le (α:=ℝ) |>.mpr (fail_split hlo hhi)
      push_cast at hb
      linarith only [h4,h16,hh4,hh16,hhC,he,hb]
    refine (Nat.cast_le.mpr ((fail_small X).trans (le_of_not_ge hx))).trans (h2.trans ?_)
    exact le_mul_of_one_le_right hC
      (Real.one_le_rpow (by exact_mod_cast hX) (by unfold expo; positivity))

theorem from_bands (hb : Bands) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((fail X).card:ℝ) ≤ C * (X:ℝ)^((11:ℝ)/16+ε) := by
  intro ε hε
  obtain ⟨K,p,hK,hh⟩ := hb (4*ε/5) (by positivity)
  let M := max 6 p
  let C : ℝ := max (4*K) ((512*M^4:ℕ):ℝ)
  refine ⟨C,lt_of_lt_of_le (by positivity : (0:ℝ) < 4*K) (le_max_left ..), fun X _ => ?_⟩
  exact assemble hε hK M (le_max_left ..)
    (fun P hp => hh P (le_trans (le_max_right ..) hp)) (le_max_left ..) (le_max_right ..) X

end S24
end

end YShellPart

section YCombinePart

open Finset
open scoped Classical BigOperators
noncomputable section
namespace S24

theorem finish (h : MinorBound) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      ((fail X).card:ℝ) ≤ C * (X:ℝ)^((11:ℝ)/16+ε) :=
  from_bands (bands main_term (variance_of_minor h) charts)
end S24
end

end YCombinePart
