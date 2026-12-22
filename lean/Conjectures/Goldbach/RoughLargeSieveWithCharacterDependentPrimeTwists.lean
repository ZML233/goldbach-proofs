import Mathlib
import Main
import Conjectures.Goldbach.AlpogeWangPrimeBoxGrhSingleMellinMainTerm
import Conjectures.Goldbach.KcTargetCor28Bilinear.Perron
import Conjectures.Goldbach.AlpogeWangShortSideProductSeparator.Bounds
import Conjectures.Goldbach.MultiplicativeLargeSieve

/- Partial summation reduces the product weight to a family of cuts.
Use the same integrable envelope for every half-integer Perron kernel.
Then apply Cauchy-Schwarz before the multiplicative large sieve, so the
coefficients at each frequency are independent of the character.
The prime estimate uses the site's GRH module and the verified single
Mellin estimate, as in RoughMellinPrimeTuplesAfterDivisorExtraction. -/
section
open Finset MeasureTheory
noncomputable section
namespace TLS
def ph (u : ℝ) (n : ℕ) := Complex.exp (((u * Real.log (n:ℝ):ℝ):ℂ)*Complex.I)
def BV (X : ℕ) (f : ℕ → ℂ) := ∀ x ∈ Finset.Icc 1 X,
      ‖f x‖ + (∑ n ∈ Finset.Ico 1 X, ‖f (n+1) - f n‖) ≤ 1
def E (t : ℝ) (p : ℕ) :=
      Complex.exp (((-t * Real.log p : ℝ) : ℂ) * Complex.I) / (Real.sqrt p : ℂ)
def L (N : ℕ) (t : ℝ) := Real.log ((N:ℝ) * (3 + |t|))
def M (B : ℕ) (a : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (u : ℝ) :=
  ∑ m ∈ Finset.Icc 1 B, a m * χ (m : ZMod q) * ph u m
def S (N B : ℕ) (a : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (F W : ℕ → ℂ) :=
  ∑ m ∈ Finset.Icc 1 B, a m * χ (m : ZMod q) *
    ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
      χ (p : ZMod q) * W p * E t p * F (m*p)
end TLS
end
end

section
noncomputable section
namespace TLS
open Finset
private lemma tp_abel_id (f W : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ i ∈ Ioc 1 N, f i * W i) =
      (∑ i ∈ Ioc 1 N, f i) * W N -
      ∑ i ∈ Ico 1 N, (∑ n ∈ Ioc 1 i, f n) * (W (i+1) - W i) := by
  induction N, hN using Nat.le_induction with
  | base => rw [Finset.Ioc_self]; simp
  | succ b h ih =>
    rw [sum_Ioc_succ_top h, sum_Ioc_succ_top h, sum_Ico_succ_top h, ih]
    ring

lemma bv_abel (f W : ℕ → ℂ) {N : ℕ} {D : ℝ} (hN : 1 ≤ N)
    (hd : 0 ≤ D) (hw : BV N W) (hf : ∀ i ∈ Icc 1 N, ‖∑ n ∈ Ioc 1 i, f n‖ ≤ D) :
    ‖∑ i ∈ Ioc 1 N, f i * W i‖ ≤ D := by
  have h := mem_Icc.mpr (show 1 ≤ N ∧ N ≤ N from ⟨hN,le_rfl⟩)
  have hb := mul_le_mul_of_nonneg_left (hw N h) hd
  rw [mul_one, mul_add, mul_sum] at hb
  rw [tp_abel_id _ _ hN]
  refine (norm_sub_le _ _).trans ((add_le_add ?_ ?_).trans hb)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hf N h) (norm_nonneg _)
  · refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hf i (mem_Icc.mpr ⟨hi,hi'.le⟩)) (norm_nonneg _)
end TLS
end
end

section
/- Dyadic estimates adapted from our proof of
RoughMellinPrimeTuplesAfterDivisorExtraction (MT.Single and MT.scale). -/
noncomputable section
namespace TLS.PrimeBlock
open Finset Real
open scoped Classical
def E (t x : ℝ) := Complex.exp (((-t * Real.log x : ℝ) : ℂ) * Complex.I)
def G (N : ℕ) (t : ℝ) := Real.log ((N : ℝ) * (3 + |t|))
def z {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (p : ℕ) :=
  χ (p : ZMod q) * E t p / (Real.sqrt p : ℂ)

private lemma abel_id (f : ℕ → ℂ) (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ i ∈ Ioc a b, f i * (g i:ℂ)) =
      (∑ i ∈ Ioc a b, f i) * (g b:ℂ) -
      ∑ i ∈ Ico a b, (∑ n ∈ Ioc a i, f n) * ((g (i+1) - g i : ℝ):ℂ) := by
  induction b, hab using Nat.le_induction with
  | base => rw [Finset.Ioc_self]; simp
  | succ b h ih =>
    rw [sum_Ioc_succ_top h, sum_Ioc_succ_top h, sum_Ico_succ_top h, ih,Complex.ofReal_sub]
    ring

lemma abel (f : ℕ → ℂ) (g : ℕ → ℝ) {a b : ℕ} {D R : ℝ} (hab : a ≤ b)
    (hd : 0 ≤ D) (hf : ∀ i ∈ Icc a b, ‖∑ n ∈ Ioc a i, f n‖ ≤ D)
    (hg : ∀ i ∈ Icc a b, 0 ≤ g i ∧ g i ≤ R)
    (hm : MonotoneOn g (Set.Icc a b) ∨ AntitoneOn g (Set.Icc a b)) :
    ‖∑ i ∈ Ioc a b, f i * (g i:ℂ)‖ ≤ 2*D*R := by
  have ha := hg a (mem_Icc.mpr ⟨le_rfl,hab⟩)
  have hb := hg b (mem_Icc.mpr ⟨hab,le_rfl⟩)
  have hvar : (∑ i ∈ Ico a b, |g (i+1) - g i|) ≤ R := by
    rcases hm with hm|hm
    · refine le_trans (sum_le_sum (g := fun i => g (i+1) - g i) ?_) ?_
      · intro i hi
        obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
        exact (abs_of_nonneg (sub_nonneg.mpr
          (hm ⟨hi,hi'.le⟩ ⟨by omega,hi'⟩ (Nat.le_succ i)))).le
      · rw [sum_Ico_sub g hab]
        exact (sub_le_self _ ha.1).trans hb.2
    · refine le_trans (sum_le_sum (g := fun i => -(g (i+1) - g i)) ?_) ?_
      · intro i hi
        obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
        exact (abs_of_nonpos (sub_nonpos.mpr
          (hm ⟨hi,hi'.le⟩ ⟨by omega,hi'⟩ (Nat.le_succ i)))).le
      · rw [sum_neg_distrib,sum_Ico_sub g hab, neg_sub]
        exact (sub_le_self _ hb.1).trans ha.2
  rw [abel_id _ _ hab, two_mul, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hb.1]
    exact mul_le_mul (hf b (mem_Icc.mpr ⟨hab,le_rfl⟩)) hb.2 hb.1 hd
  · refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hvar hd))
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hf i (mem_Icc.mpr ⟨hi,hi'.le⟩)) (abs_nonneg _)

def f {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (i : ℕ) : ℂ :=
  if i.Prime then χ (i : ZMod q) * E t i else 0

lemma plain {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    {a b : ℕ} (hab : a ≤ b) (ha : 2 ≤ a) {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ i ∈ Icc a b, ‖∑ n ∈ Ioc a i, f χ t n‖ ≤ D * Real.sqrt a) :
    ‖∑ n ∈ Ioc a b, (if n.Prime then z χ t n else 0)‖ ≤ 2*D := by
  let g (i : ℕ) := (Real.sqrt i)⁻¹
  have hg : AntitoneOn g (Set.Icc a b) := by
    intro i hi j _ hij
    have ha' := ha.trans hi.1
    exact inv_anti₀ (by positivity) (sqrt_le_sqrt (by exact_mod_cast hij))
  have hR (i : ℕ) (hi : i ∈ Icc a b) : 0 ≤ g i ∧ g i ≤ (Real.sqrt a)⁻¹ := by
    obtain ⟨hi,hb⟩ := mem_Icc.mp hi
    exact ⟨by unfold g; positivity, hg ⟨le_rfl,hab⟩ ⟨hi,hb⟩ hi⟩
  have he (n : ℕ) : (if n.Prime then z χ t n else 0) = f χ t n * (g n:ℂ) := by
    simp [g,f,z,div_eq_mul_inv,ite_mul]
  simp_rw [he]
  refine (abel _ g hab (by positivity) hf hR (.inr hg)).trans ?_
  have hsa : 0 < Real.sqrt a := by positivity
  exact le_of_eq (by field_simp)

def Raw (C : ℝ) : Prop :=
  ∀ (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 16 ≤ N → q ≤ N → χ ≠ 1 →
    ∀ (t : ℝ) (a n : ℕ), 2 ≤ a → a ≤ n → n ≤ 2*a → n ≤ N →
      ‖∑ i ∈ Ioc a n, f χ t i‖ ≤ C * G N t^3 * Real.sqrt a

lemma one_G {N : ℕ} (hN : 16 ≤ N) (t : ℝ) : 1 ≤ G N t := by
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hx : (3:ℝ) ≤ (N:ℝ)*(3+|t|) := by nlinarith [abs_nonneg t]
  exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])

lemma prefix_lemma {N q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hN : 16 ≤ N)
    (hq : q ≤ N) (hχ : χ ≠ 1) (t : ℝ) {C : ℝ} (hc : 0 < C) (h : Raw C)
    (d n : ℕ) (hn : n ≤ N) (hd : n ≤ 2^(d+1)) :
    ‖∑ i ∈ Ioc 1 n, (if i.Prime then z χ t i else 0)‖ ≤
      1 + d * (2 * (C * G N t^3)) := by
  have hg := one_G hN t
  induction d generalizing n with
  | zero =>
    norm_num at hd
    interval_cases n
    · rw [Finset.Ioc_eq_empty (by decide)]; simp
    · rw [Finset.Ioc_self]; simp
    · have he : Ioc (1:ℕ) 2 = {2} := by decide
      simp only [he,sum_singleton,Nat.prime_two,ite_true,Nat.cast_zero,zero_mul,add_zero]
      rw [z,norm_div,norm_mul,show ‖E t ((2:ℕ):ℝ)‖ = 1 from Complex.norm_exp_ofReal_mul_I _,
        mul_one, Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _)]
      exact (div_le_self (norm_nonneg _) (Real.one_le_sqrt.mpr (by norm_num))).trans
        (χ.norm_le_one _)
  | succ d ih =>
    let a := 2^(d+1)
    have ha : 2 ≤ a := le_self_pow₀ (by decide) (by omega)
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    by_cases hna : n ≤ a
    · exact (ih n hn hna).trans (le_add_of_nonneg_right (by positivity))
    have han : a ≤ n := by omega
    rw [← sum_Ioc_consecutive _ (show 1 ≤ a by omega) han]
    refine (norm_add_le _ _).trans (add_le_add (ih a (han.trans hn) le_rfl) ?_)
    refine plain χ t han ha (by positivity) ?_
    intro i hi
    obtain ⟨hi,hin⟩ := mem_Icc.mp hi
    have hna' : n ≤ 2*a := by simpa only [pow_succ, a, mul_comm] using hd
    exact h N q χ hN hq hχ t a i ha hi (hin.trans hna') (hin.trans hn)

lemma ind_depth {N : ℕ} (hN : 16 ≤ N) (t : ℝ) :
    N ≤ 2^(⌈2*G N t⌉₊+1) ∧ (⌈2*G N t⌉₊:ℝ) ≤ 3*G N t := by
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hg := one_G hN t
  have hng : Real.log (N:ℝ) ≤ G N t :=
    Real.log_le_log (by positivity) (le_mul_of_one_le_right (by positivity)
      (by linarith [abs_nonneg t]))
  have h := Nat.le_ceil (2*G N t)
  constructor
  · apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow]
    push_cast
    nlinarith [Real.log_two_gt_d9]
  · linarith [Nat.ceil_lt_add_one (show 0 ≤ 2*G N t from by positivity)]

lemma raw_of_dyadic (h :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X Y l u t : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        2 ≤ X → 2 ≤ Y → Y ≤ 2*X → Y ≤ l → l ≤ u → u ≤ 2*Y →
        (q : ℝ) ≤ X → |t| ≤ 8*X^3 →
        let P := (Finset.Ioc ⌊l⌋₊ ⌊u⌋₊).filter Nat.Prime
        let model := if χ = 1 then
          ∫ y in Set.Ioc l u, E t y / (Real.log y : ℂ)
        else 0
        ‖(∑ p ∈ P, χ (p : ZMod q)*E t (p : ℝ)) - model‖ ≤
          C * Real.sqrt Y * (1+Real.log (2*X))^3) :
    ∃ C : ℝ, 0 < C ∧ Raw C := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨27*C,by positivity,?_⟩
  intro N q _ χ hN hq hχ t a n ha han hna hn
  let X := (N:ℝ)*(3+|t|)
  have hN' : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hNX : (N:ℝ) ≤ X := le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg t])
  have hX : 2 ≤ X := by linarith
  have hY : (2:ℝ) ≤ a := by exact_mod_cast ha
  have han' : (a:ℝ) ≤ n := by exact_mod_cast han
  have hn' : (n:ℝ) ≤ N := by exact_mod_cast hn
  have hna' : (n:ℝ) ≤ 2*a := by exact_mod_cast hna
  have hq' : (q:ℝ) ≤ N := by exact_mod_cast hq
  have ht : |t| ≤ 8*X^3 := by
    have hx : |t| ≤ X := (show |t| ≤ 3+|t| by linarith).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
    linarith [le_self_pow₀ (show 1 ≤ X by linarith) (show (3:ℕ) ≠ 0 by decide)]
  have hb := h X a a n t q χ hX hY (by linarith) le_rfl han' hna' (hq'.trans hNX) ht
  simp only [ite_false,hχ,Nat.floor_natCast,sub_zero, sum_filter] at hb
  have hg : 1 ≤ Real.log X := one_G hN t
  have h0 : 0 ≤ 1 + Real.log (2*X) := by
    have := Real.log_nonneg (show 1 ≤ 2*X by linarith)
    linarith
  have h3 : 1 + Real.log (2*X) ≤ 3 * G N t := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    change 1 + (Real.log 2 + Real.log X) ≤ 3 * Real.log X
    linarith [Real.log_two_lt_d9]
  refine hb.trans ?_
  calc
    _ ≤ C * Real.sqrt a * (3*G N t)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h3 3) (by positivity)
    _ = _ := by ring

theorem scale (k : ℕ) (_hk : 1 ≤ k) (N : ℕ) (hN : 16 ≤ N) (t a : ℝ)
    (ha : |a| ≤ ((N:ℝ)^k)^3) : G N (t+a) ≤ (3*(k:ℝ)+2) * G N t := by
  have h2 : 2 ≤ (N:ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have hn : 1 ≤ (N:ℝ) := by linarith
  have hn' := zero_lt_one.trans_le hn
  have hu : 1 ≤ ((N:ℝ)^k)^3 := one_le_pow₀ (one_le_pow₀ hn)
  have ht : 1 ≤ 3 + |t| := by linarith [abs_nonneg t]
  have hG : log (N:ℝ) ≤ G N t :=
    log_le_log hn' (le_mul_of_one_le_right hn'.le ht)
  have hx : 3 + |t+a| ≤ (3+|t|) * (N:ℝ) * ((N:ℝ)^k)^3 := by
    have hlarge : 2 * (3+|t|) * ((N:ℝ)^k)^3 ≤ (3+|t|) * (N:ℝ) * ((N:ℝ)^k)^3 := by
      rw [mul_comm (2:ℝ)]
      gcongr
    refine le_trans ?_ hlarge
    linarith only [abs_add_le t a, ha, le_mul_of_one_le_right (zero_le_one.trans ht) hu,
      le_mul_of_one_le_left (zero_le_one.trans hu) ht]
  calc
    _ ≤ log ((N:ℝ) * ((3+|t|) * (N:ℝ) * ((N:ℝ)^k)^3)) :=
      log_le_log (by positivity) (mul_le_mul_of_nonneg_left hx hn'.le)
    _ = G N t + (1 + 3*(k:ℝ)) * log N := by
      rw [← mul_assoc, ← mul_assoc, log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_pow, log_pow, Nat.cast_ofNat]
      unfold G
      ring
    _ ≤ G N t + (1 + 3*(k:ℝ)) * G N t :=
      by exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hG (by positivity))
    _ = _ := by ring

lemma raw : ∃ C : ℝ, 0 < C ∧ Raw C := by
  apply raw_of_dyadic
  obtain ⟨C,hC,h⟩ :=
    Conjectures.Goldbach.AlpogeWangPrimeBoxGrhSingleMellinMainTerm LFunction_eq_zero_re
  refine ⟨C,hC,?_⟩
  intro X Y l u t q _ χ hX hY hYX hYl hlu huY hq ht
  by_cases he : χ = 1
  · simpa only [PrimeBlock.E,he,ite_true] using h X Y l u t q χ hX hY hYX hYl hlu huY hq ht
  · simpa only [PrimeBlock.E,he,ite_false] using h X Y l u t q χ hX hY hYX hYl hlu huY hq ht

end TLS.PrimeBlock
end
end

section
noncomputable section
namespace TLS
open Finset
open scoped Classical

private lemma phase_combine {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℕ → ℂ) (t u : ℝ) (p : ℕ) :
    χ (p : ZMod q) * W p * E t p * ph u p = PrimeBlock.z χ (t+ -u) p * W p := by
  have he : PrimeBlock.E (t+ -u) p = PrimeBlock.E t p * ph u p := by
    unfold PrimeBlock.E ph
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  change χ (p : ZMod q) * W p * (PrimeBlock.E t p / (Real.sqrt p:ℂ)) * ph u p = _
  rw [PrimeBlock.z, he]
  ring

theorem prime_est : ∃ K : ℝ, 0 < K ∧ ∀ (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℕ → ℂ) (t u : ℝ), 16 ≤ N → q ≤ N → χ ≠ 1 → BV N W → |u| ≤ ((N:ℝ)^2)^3 →
    ‖∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, χ (p : ZMod q) * W p * E t p * ph u p‖
      ≤ K * (Real.log ((N:ℝ) * (3 + |t|)))^4 := by
  obtain ⟨C,hc,hc'⟩ := PrimeBlock.raw
  refine ⟨(1+6*C)*8^4, by positivity, ?_⟩
  intro N q _ χ W t u hN hq hχ hw hu
  have hset : Icc 2 N = Ioc 1 N := by ext p; simp only [mem_Icc,mem_Ioc]; omega
  let b (p : ℕ) := if p.Prime then PrimeBlock.z χ (t+ -u) p else 0
  have hm (p : ℕ) : (if p.Prime then χ (p : ZMod q) * W p * E t p * ph u p else 0) =
      b p * W p := by
    simp only [b, ← phase_combine, ite_mul, zero_mul]
  rw [hset,sum_filter]
  simp_rw [hm]
  have hg := PrimeBlock.one_G hN (t+ -u)
  obtain ⟨hd,hd'⟩ := PrimeBlock.ind_depth hN (t+ -u)
  have he : PrimeBlock.G N (t+ -u) ≤ 8 * PrimeBlock.G N t := by
    simpa only [Nat.cast_ofNat, show (3:ℝ)*2+2 = 8 by norm_num]
      using PrimeBlock.scale 2 (by decide) N hN t (-u) (by simpa only [abs_neg] using hu)
  refine bv_abel b W (by omega) (by positivity) hw ?_
  intro i hi
  have hiN := (mem_Icc.mp hi).2
  let G := PrimeBlock.G N (t+ -u)
  refine (PrimeBlock.prefix_lemma χ hN hq hχ (t+ -u) hc hc' _ i hiN (hiN.trans hd)).trans ?_
  calc
    _ ≤ G^4 + (3*G)*(2*(C*G^3)) := by
      exact add_le_add (one_le_pow₀ hg) (mul_le_mul_of_nonneg_right hd' (by positivity))
    _ = (1+6*C)*G^4 := by ring
    _ ≤ (1+6*C)*(8 * PrimeBlock.G N t)^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hg) he _) (by positivity)
    _ = _ := by unfold PrimeBlock.G; ring

end TLS
end
end

section
noncomputable section
namespace TLS

theorem score_scale (K P n l t z b E H : ℝ) (hk : 0 < K) (hp : 0 < P)
    (hn : 1 ≤ n) (hl : 1 ≤ l) (ht : 1 ≤ t) (hz : 0 ≤ z) (_hb : 0 ≤ b)
    (hE : 0 ≤ E) (hH : 0 ≤ H)
    (h : z ≤ 100/n^2 * Real.sqrt H + b * (P*t^4)) (hb2 : b^2 ≤ K*l*E) :
    z^2/t^8 ≤ (20000+2*K*P^2+K) * l * E + (20000+2*K*P^2+K)/n^2 * H := by
  let A := 100/n^2 * Real.sqrt H
  let B := b * (P*t^4)
  let D := 20000+2*K*P^2+K
  have ht8 : 1 ≤ t^8 := one_le_pow₀ ht
  have hn2 : 1 ≤ n^2 := one_le_pow₀ hn
  have ha : 2*A^2/t^8 ≤ D/n^2 * H := by
    calc
      _ ≤ 2*A^2 := div_le_self (by positivity) ht8
      _ = (20000 / (n^2 * n^2)) * H := by
        unfold A
        rw [mul_pow,Real.sq_sqrt hH,div_pow]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hH
        refine div_le_div₀ (by unfold D; positivity) ?_ (by positivity) ?_
        · unfold D
          linarith [show 0 ≤ 2*K*P^2 by positivity]
        · exact le_mul_of_one_le_right (sq_nonneg _) hn2
  have hb' : 2*B^2/t^8 ≤ D * l * E := by
    calc
      _ = 2*b^2*P^2 := by unfold B; field_simp
      _ ≤ 2*(K*l*E)*P^2 := by gcongr
      _ = (2*K*P^2)*l*E := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hE
        apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hl)
        unfold D
        linarith
  have hz' : z^2 ≤ 2*B^2 + 2*A^2 := by
    refine (pow_le_pow_left₀ hz h 2).trans ?_
    change (A+B)^2 ≤ _
    nlinarith only [sq_nonneg (A-B)]
  refine (div_le_div_of_nonneg_right hz' (by positivity : 0 ≤ t^8)).trans ?_
  rw [add_div]
  exact add_le_add hb' ha

end TLS
end
end

section
open MeasureTheory Finset
noncomputable section
namespace TLS
lemma weighted_int {B q : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ q} {g : ℝ → ℝ}
    (hg : Integrable g) (k : ℕ) :
    Integrable (fun u => g u * ‖M B a q χ u‖ ^ k) := by
  let A := ∑ m ∈ Icc 1 B, ‖a m * χ (m:ZMod q)‖
  have hc : Continuous (fun u => ‖M B a q χ u‖ ^ k) := by unfold M ph;fun_prop
  refine hg.mul_bdd (c := A^k) hc.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
  rw [norm_mul, ph, Complex.norm_exp_ofReal_mul_I,mul_one]

lemma weighted_cs (B : ℕ) (a : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q) {g : ℝ → ℝ}
    (hg : Integrable g) (hg0 : ∀ u, 0 ≤ g u) {G : ℝ} (hG : 0 < G) (hb : (∫ u, g u) ≤ G) :
    (∫ u : ℝ, g u * ‖M B a q χ u‖)^2 ≤ G * (∫ u : ℝ, g u * ‖M B a q χ u‖^2) := by
  let f := fun u => ‖M B a q χ u‖
  let z := ∫ u, g u * f u
  have i1 : Integrable (fun u => g u * f u) := by
    simpa only [pow_one] using (weighted_int (a:=a) (B:=B) (χ:=χ) hg 1)
  have i2 : Integrable (fun u => g u * f u^2) := weighted_int hg 2
  have h : 0 ≤ ∫ u, g u * z^2 - (g u * f u) * (2 * G * z) + (g u * f u^2) * G^2 := by
    apply integral_nonneg
    intro u
    change 0 ≤ g u * z^2 - g u * f u * (2 * G * z) + g u * f u^2 * G^2
    convert mul_nonneg (hg0 u) (sq_nonneg (z - G * f u)) using 1
    ring
  have isub : Integrable (fun u => g u * z^2 - (g u * f u) * (2 * G * z)) :=
    (hg.mul_const (z^2)).sub (i1.mul_const (2*G*z))
  rw [integral_add isub (i2.mul_const (G^2)),
    integral_sub (hg.mul_const _) (i1.mul_const _), integral_mul_const, integral_mul_const,
    integral_mul_const] at h
  change z^2 ≤ G * (∫ u, g u * f u ^ 2)
  apply le_of_mul_le_mul_left _ hG
  change 0 ≤ (∫ u, g u) * z^2 - z * (2 * G * z) + (∫ u, g u * f u^2) * G^2 at h
  linarith only [h, mul_le_mul_of_nonneg_right hb (sq_nonneg z)]

lemma ph_prod {m p : ℕ} (hm : 0 < m) (hp : 0 < p) (u : ℝ) :
    ph u (m*p) = ph u m * ph u p := by
  unfold ph
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),mul_add,
    Complex.ofReal_add,add_mul,Complex.exp_add]

theorem log_pair {N : ℕ} (hn : 16 ≤ N) (t : ℝ) : 1 ≤ Real.log N ∧ 1 ≤ L N t := by
  have hN : (16:ℝ) ≤ N := by exact_mod_cast hn
  have hlog := Real.log_le_log (by norm_num : 0 < (2:ℝ)^4)
    (show (2:ℝ)^4 ≤ N by norm_num;exact hn)
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have h : 1 ≤ Real.log N := by linarith [Real.log_two_gt_d9]
  exact ⟨h,h.trans (Real.log_le_log (by positivity)
    (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg t])))⟩
end TLS
end
end

section
open MeasureTheory Finset
noncomputable section
namespace TLS

private lemma cut_id (N k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) (F : ℕ → ℂ) :
    F k = F N - ∑ i ∈ Ico 1 N, (if k ≤ i then (1:ℂ) else 0) * (F (i+1)-F i) := by
  have hset : (Ico 1 N).filter (fun i => k ≤ i) = Ico k N := by
    ext x
    simp only [mem_filter,mem_Ico]
    omega
  simp only [ite_mul,one_mul,zero_mul,← sum_filter,hset,sum_Ico_sub _ hkN]
  ring

lemma cut_bound {ι : Type} (s : Finset ι) (f : ι → ℂ) (k : ι → ℕ) (F : ℕ → ℂ)
    (N : ℕ) (D : ℝ) (hD : 0 ≤ D) (hN : 1 ≤ N)
    (hk : ∀ i ∈ s, 1 ≤ k i ∧ k i ≤ N) (hF : BV N F)
    (hs : ∀ h ∈ Icc 1 N, ‖∑ x ∈ s, f x * (if k x ≤ h then (1:ℂ) else 0)‖ ≤ D) :
    ‖∑ x ∈ s, f x * F (k x)‖ ≤ D := by
  let z (h : ℕ) := ∑ x ∈ s, f x * (if k x ≤ h then (1:ℂ) else 0)
  have hN' : N ∈ Icc 1 N := mem_Icc.mpr ⟨hN,le_rfl⟩
  have hx : (∑ x ∈ s, f x * F (k x)) =
      z N * F N - ∑ i ∈ Ico 1 N, z i * (F (i+1) - F i) := by
    simp only [z,sum_mul]
    rw [sum_comm (s := Ico 1 N), ← sum_sub_distrib]
    refine sum_congr rfl fun x hx => ?_
    simp only [mul_assoc,← mul_sum, ← mul_sub, (hk x hx).2,↓reduceIte,one_mul]
    rw [← cut_id N _ (hk x hx).1 (hk x hx).2]
  rw [hx]
  refine (norm_sub_le _ _).trans (le_trans ?_
    (mul_le_of_le_one_right hD (hF N hN')))
  rw [mul_add,norm_mul,mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_right (hs N hN') (norm_nonneg _))
    ((norm_sum_le _ _).trans (sum_le_sum ?_))
  intro i hi
  rw [norm_mul]
  obtain ⟨h1,h2⟩ := mem_Ico.mp hi
  exact mul_le_mul_of_nonneg_right (hs i (mem_Icc.mpr ⟨h1,h2.le⟩)) (norm_nonneg _)

def box (N B : ℕ) := Icc 1 B ×ˢ ((Icc 2 N).filter Nat.Prime)
def coeff (a : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (W : ℕ → ℂ) (x : ℕ × ℕ) :=
  (a x.1 * χ (x.1 : ZMod q)) * (χ (x.2 : ZMod q) * W x.2 * E t x.2)
def H (B : ℕ) (a : ℕ → ℂ) : ℝ := ∑ m ∈ Icc 1 B, ‖a m‖^2

lemma box_val {N B : ℕ} (hB : B ≤ N) (x : ℕ × ℕ) (hx : x ∈ box N B) :
    1 ≤ x.1 * x.2 ∧ x.1 * x.2 ≤ N^2 := by
  obtain ⟨hm,hp⟩ := mem_product.mp hx
  obtain ⟨a,b⟩ := mem_Icc.mp hm
  obtain ⟨c,d⟩ := mem_Icc.mp (mem_filter.mp hp).1
  exact ⟨Nat.mul_pos a (by omega), by rw [sq]; exact Nat.mul_le_mul (b.trans hB) d⟩

lemma coeff_le {N B q : ℕ} (a : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (t : ℝ)
    {W : ℕ → ℂ} (hw : BV N W) (x : ℕ × ℕ) (hx : x ∈ box N B) :
    ‖coeff a χ t W x‖ ≤ Real.sqrt (H B a) := by
  obtain ⟨hm,hp⟩ := mem_product.mp hx
  obtain ⟨hp,hN⟩ := mem_Icc.mp (mem_filter.mp hp).1
  have hv : ‖a x.1‖ ≤ Real.sqrt (H B a) :=
    Real.le_sqrt_of_sq_le (single_le_sum (f := fun m => ‖a m‖^2)
      (fun m _ => sq_nonneg _) hm)
  have hE : ‖E t x.2‖ ≤ 1 := by
    rw [E,norm_div,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ x.2 by omega))) |>.trans (by norm_num)
  have hw' : ‖W x.2‖ ≤ 1 := (le_add_of_nonneg_right
    (sum_nonneg fun _ _ => norm_nonneg _)).trans (hw x.2 (mem_Icc.mpr ⟨by omega,hN⟩))
  unfold coeff
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  have hh := (mul_le_of_le_one_right (norm_nonneg _) hw').trans (χ.norm_le_one (x.2:ZMod q))
  exact (mul_le_of_le_one_right (by positivity)
    ((mul_le_of_le_one_right (by positivity) hE).trans hh)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans hv)

lemma box_card {N B : ℕ} (hB : B ≤ N) : ((box N B).card:ℝ) ≤ (N:ℝ)^2 := by
  norm_cast
  rw [box,card_product,Nat.card_Icc,sq]
  refine Nat.mul_le_mul (by omega) ((card_filter_le _ _).trans ?_)
  rw [Nat.card_Icc];omega

lemma S_eq (N B : ℕ) (a : ℕ → ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (t : ℝ) (F W : ℕ → ℂ) :
    S N B a q χ t F W = ∑ x ∈ box N B, coeff a χ t W x * F (x.1*x.2) := by
  simp only [S,box,sum_product,coeff,mul_sum,mul_assoc]
end TLS
end
end

section
noncomputable section
namespace TLS
open Real KcCor28 MeasureTheory Set ShortSeparator

-- Common majorant for all upper limits, using the two pointwise kernel estimates
-- in KcTargetCor28Bilinear.Perron.
lemma tk_major {T D : ℝ} (hT : 1 ≤ T) (hD : 0 ≤ D) :
    ∃ g : ℝ → ℝ, Integrable g ∧ (∀ u, 0 ≤ g u) ∧
      (∫ u : ℝ, g u) = 2 * D + 2 * log T ∧
      ∀ α β : ℝ, 0 < α → α ≤ β → log β - log α ≤ D →
        ∀ u, ‖(Ioc (-T) T).indicator (perronKernel α β) u‖ ≤ g u := by
  let l := (Ioc (-T) (-1)).indicator (fun t : ℝ => -t⁻¹)
  let c := (Ioc (-1:ℝ) 1).indicator (fun _ : ℝ => D)
  let r := (Ioc 1 T).indicator (fun t : ℝ => t⁻¹)
  have ht : 0 < T := by linarith
  have hn : -T ≤ -1 := by linarith
  have hm : (-1:ℝ) ≤ 1 := by norm_num
  have il : Integrable l := by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hn).mp
    refine ContinuousOn.intervalIntegrable (ContinuousOn.neg (ContinuousOn.inv₀ continuousOn_id ?_))
    intro x hx
    rw [Set.uIcc_of_le hn] at hx
    linarith [hx.2]
  have ir : Integrable r := by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
    refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ continuousOn_id ?_)
    intro x hx
    rw [Set.uIcc_of_le hT] at hx
    linarith [hx.1]
  have ic : Integrable c :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hm).mp intervalIntegrable_const)
  have pl : ∀ x, 0 ≤ l x := indicator_nonneg fun x hx =>
    neg_nonneg.mpr (inv_nonpos.mpr (by linarith [hx.2]))
  have pc : ∀ x, 0 ≤ c x := indicator_nonneg fun _ _ => hD
  have pr : ∀ x, 0 ≤ r x := indicator_nonneg fun x hx => inv_nonneg.mpr (by linarith [hx.1])
  have hg (x : ℝ) : 0 ≤ l x + c x + r x := add_nonneg (add_nonneg (pl x) (pc x)) (pr x)
  refine ⟨fun x => l x + c x + r x,(il.add ic).add ir,hg,?_,?_⟩
  · have h0 : (0:ℝ) ∉ Set.uIcc (-T) (-1) := by
      rw [Set.uIcc_of_le hn]
      intro h0
      linarith [h0.2]
    have hl : (∫ x, l x) = log T := by
      unfold l
      rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hn,
        intervalIntegral.integral_neg, integral_inv h0, show (-1:ℝ) / -T = T⁻¹ by field_simp,
        Real.log_inv, neg_neg]
    have hr : (∫ x, r x) = log T := by
      unfold r
      rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hT,
        integral_inv_of_pos one_pos ht, div_one]
    have hc : (∫ x, c x) = 2*D := by
      unfold c
      rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hm,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    change (∫ u : ℝ, l u + c u + r u) = _
    have ilc : Integrable (fun x => l x + c x) := il.add ic
    rw [integral_add ilc ir, integral_add il ic, hl, hr, hc]
    ring
  · intro α β ha hb hd u
    by_cases hu : u ∈ Ioc (-T) T
    · rw [indicator_of_mem hu]
      by_cases hl : u ≤ -1
      · have hneg : u < 0 := by linarith
        have hbound := norm_perronKernel_le_inv ha hb hneg.ne
        rw [abs_of_neg hneg,one_div,inv_neg] at hbound
        have he : l u = -u⁻¹ := indicator_of_mem (show u ∈ Ioc (-T) (-1) from ⟨hu.1,hl⟩) (fun t : ℝ => -t⁻¹)
        linarith [pc u,pr u]
      by_cases hr : u ≤ 1
      · have he : c u = D := indicator_of_mem (show u ∈ Ioc (-1:ℝ) 1 from ⟨lt_of_not_ge hl,hr⟩) (fun _ => D)
        have hbound := norm_perronKernel_le_const ha hb u
        have hd' : (log β - log α)/(2*π) ≤ D := by
          apply (div_le_iff₀ (by positivity : 0 < 2*π)).mpr
          exact hd.trans (le_mul_of_one_le_right hD (by linarith [pi_gt_three]))
        linarith [pl u,pr u]
      · have hpos : 0 < u := by linarith
        have hbound := norm_perronKernel_le_inv ha hb hpos.ne'
        rw [abs_of_pos hpos,one_div] at hbound
        have he : r u = u⁻¹ := indicator_of_mem (show u ∈ Ioc 1 T from ⟨lt_of_not_ge hr,hu.2⟩) (fun t : ℝ => t⁻¹)
        linarith [pl u,pc u]
    · rw [indicator_of_notMem hu,norm_zero]
      exact hg u
end TLS
end
end

section
noncomputable section
namespace TLS
open Real KcCor28 MeasureTheory Set ShortSeparator

-- Adapt the half-integer endpoints in AlpogeWangShortSideProductSeparator
-- to all prefixes with a single integrable envelope.
theorem kernel_est : ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 16 ≤ N →
    ∃ g : ℝ → ℝ, Integrable g ∧ (∀ u, 0 ≤ g u) ∧
      (∫ u : ℝ, g u) ≤ K * Real.log N ∧
    ∀ h : ℕ, 1 ≤ h → h ≤ N^2 →
      ∃ A : ℝ → ℂ, Integrable A ∧
        Function.support A ⊆ Set.Icc (-(((N:ℝ)^2)^3)) (((N:ℝ)^2)^3) ∧
        (∀ u, ‖A u‖ ≤ g u) ∧ ∀ n : ℕ, 1 ≤ n → n ≤ N^2 →
          ‖(∫ u : ℝ, A u * ph u n) - (if n ≤ h then (1:ℂ) else 0)‖ ≤ 100 / (N:ℝ)^4 := by
  classical
  refine ⟨20,by norm_num,?_⟩
  intro N hN
  let X := (N:ℝ)^2
  let T := X^3
  have h2 : (2:ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hnp : (0:ℝ) < N := by linarith
  have hx : 2 ≤ X := by unfold X; nlinarith
  have hx0 : 0 < X := by linarith
  have hT : 1 ≤ T := one_le_pow₀ (by linarith : 1 ≤ X)
  have ht : -T ≤ T := by linarith
  have hlog : 0 ≤ log (N:ℝ) := log_nonneg (by linarith)
  obtain ⟨g,gi,gp,gm,gb⟩ := tk_major hT (by positivity : 0 ≤ 4*log (N:ℝ))
  refine ⟨g,gi,gp,?_,?_⟩
  · rw [gm]
    unfold T X
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith
  intro h hh hhN
  let α := ((1:ℕ):ℝ)-1/2
  let β := (h:ℝ)+1/2
  have hap : 0 < α := by norm_num [α]
  have hh' : (h:ℝ) ≤ X := by unfold X; exact_mod_cast hhN
  have hab : α ≤ β := by norm_num [α,β]
  have hbp := hap.trans_le hab
  have hb : β ≤ 17*X := by dsimp [β]; linarith
  have hd : log β - log α ≤ 4*log (N:ℝ) := by
    rw [← Real.log_div hbp.ne' hap.ne']
    have hp : β / α ≤ 2^2 * X := by
      apply (div_le_iff₀ hap).mpr
      norm_num [α,β]
      linarith
    refine (Real.log_le_log (div_pos hbp hap) hp).trans ?_
    rw [Real.log_mul (by norm_num) hx0.ne',Real.log_pow]
    unfold X
    rw [Real.log_pow]
    push_cast
    linarith [Real.log_le_log (by norm_num) h2]
  let A := (Ioc (-T) T).indicator (perronKernel α β)
  refine ⟨A,?_,?_,gb α β hap hab hd,?_⟩
  · exact (integrable_indicator_iff measurableSet_Ioc).mpr
      ((continuous_perronKernel hap hab).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  · exact support_indicator_subset.trans Ioc_subset_Icc_self
  intro n hn hnX
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hns : (n:ℝ) ≤ 17*X := by linarith [show (n:ℝ) ≤ X by unfold X; exact_mod_cast hnX]
  obtain ⟨gl,il⟩ := lower_half n 1
  obtain ⟨gr,ir⟩ := upper_half n h
  change 1/2 ≤ |(n:ℝ)-α| at gl
  change 1/2 ≤ |(n:ℝ)-β| at gr
  change α < n ↔ 1 ≤ n at il
  change (n:ℝ) < β ↔ n ≤ h at ir
  have hna : (n:ℝ) ≠ α := by intro he; rw [he,sub_self,abs_zero] at gl; linarith
  have hnb : (n:ℝ) ≠ β := by intro he; rw [he,sub_self,abs_zero] at gr; linarith
  have H := perron_truncated_indicator hap hab hn' hna hnb (zero_lt_one.trans_le hT)
  simp only [il,ir,hn,true_and] at H
  have phaseeq (t:ℝ) : ph t n = ((n:ℝ):ℂ)^(Complex.I*(t:ℂ)) := by
    rw [ph,cpow_eq_cexp_log hn']
    congr 1
    push_cast
    ring
  simp_rw [phaseeq]
  unfold A
  simp_rw [← indicator_mul_left (Ioc (-T) T) (perronKernel α β)
    (fun t:ℝ => ((n:ℝ):ℂ)^(Complex.I*(t:ℂ)))]
  rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le ht]
  apply H.trans
  have h1 := endpoint_error hap hn' hx0 (hab.trans hb) hns gl
  have h2' := endpoint_error hbp hn' hx0 hb hns gr
  dsimp only [T]
  calc
    _ ≤ _ := add_le_add h1 h2'
    _ = 68/(N:ℝ)^4 := by unfold X; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (by positivity)
end TLS
end
end

section
noncomputable section
namespace TLS
open Finset MeasureTheory

theorem kern_error {N B q : ℕ} (a : ℕ → ℂ) (χ : DirichletCharacter ℂ q)
    (t : ℝ) {W : ℕ → ℂ} (hw : BV N W) (hn : 16 ≤ N) (hB : B ≤ N) (h : ℕ)
    (A : ℝ → ℂ) (ha : ∀ n : ℕ, 1 ≤ n → n ≤ N^2 →
      ‖(∫ u : ℝ, A u * ph u n) - (if n ≤ h then (1:ℂ) else 0)‖ ≤ 100 / (N:ℝ)^4) :
    ‖(∑ x ∈ box N B, coeff a χ t W x * (if x.1*x.2 ≤ h then (1:ℂ) else 0)) -
      (∑ x ∈ box N B, coeff a χ t W x * (∫ u : ℝ, A u * ph u (x.1*x.2)))‖ ≤
      100 / (N:ℝ)^2 * Real.sqrt (H B a) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [norm_sub_rev, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ box N B, Real.sqrt (H B a) * (100 / (N:ℝ)^4) := by
      apply sum_le_sum
      intro x hx
      rw [← mul_sub,norm_mul]
      obtain ⟨hx1,hxN⟩ := box_val hB x hx
      exact mul_le_mul (coeff_le a χ t hw x hx) (ha _ hx1 hxN) (norm_nonneg _) (Real.sqrt_nonneg _)
    _ ≤ (N:ℝ)^2 * (Real.sqrt (H B a) * (100 / (N:ℝ)^4)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (box_card hB) (by positivity)
    _ = _ := by field_simp
end TLS
end
end

section
noncomputable section
namespace TLS
open MeasureTheory Finset

def P (N q : ℕ) (χ : DirichletCharacter ℂ q) (W : ℕ → ℂ) (t u : ℝ) :=
  ∑ p ∈ (Icc 2 N).filter Nat.Prime, χ (p : ZMod q) * W p * E t p * ph u p

lemma sep (N B : ℕ) (a : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (W : ℕ → ℂ) (t : ℝ) {A : ℝ → ℂ} (ha : Integrable A) :
    (∑ x ∈ box N B, coeff a χ t W x * (∫ u : ℝ, A u * ph u (x.1*x.2))) =
      ∫ u : ℝ, A u * (M B a q χ u * P N q χ W t u) := by
  let f (x : ℕ × ℕ) (u : ℝ) := coeff a χ t W x * (A u * ph u (x.1*x.2))
  have hf (x : ℕ × ℕ) (_ : x ∈ box N B) : Integrable (f x) := by
    have hc : Continuous (fun u => ph u (x.1*x.2)) := by unfold ph;fun_prop
    exact (ha.mul_bdd (c:=1) hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => (Complex.norm_exp_ofReal_mul_I _).le)).const_mul _
  calc
    _ = ∑ x ∈ box N B, ∫ u : ℝ, f x u := by simp only [f,integral_const_mul]
    _ = _ := by
      rw [← integral_finsetSum _ hf]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [box,sum_product,M,P,sum_mul,mul_sum]
      refine sum_congr rfl fun m hm => ?_
      rw [mul_sum,mul_sum]
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hp).1
      simp only [f,coeff,ph_prod (mem_Icc.mp hm).1 (show 0 < p by omega)]
      ring

lemma int_bound {N B : ℕ} (a : ℕ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (W : ℕ → ℂ) (t : ℝ) {A : ℝ → ℂ} {g : ℝ → ℝ} (hg : Integrable g)
    (ha : Integrable A) (hs : Function.support A ⊆ Set.Icc (-(((N:ℝ)^2)^3)) (((N:ℝ)^2)^3))
    (hA : ∀ u, ‖A u‖ ≤ g u) {R : ℝ} (hr : 0 ≤ R)
    (hp : ∀ u : ℝ, |u| ≤ ((N:ℝ)^2)^3 → ‖P N q χ W t u‖ ≤ R) :
    ‖∑ x ∈ box N B, coeff a χ t W x * (∫ u : ℝ, A u * ph u (x.1*x.2))‖ ≤
      (∫ u : ℝ, g u * ‖M B a q χ u‖) * R := by
  have hi : Integrable (fun u => g u * ‖M B a q χ u‖) := by
    simpa only [pow_one] using (weighted_int (B:=B) (a:=a) (χ:=χ) hg 1)
  rw [sep N B a χ W t ha, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.mul_const R) (Filter.Eventually.of_forall fun u => ?_)
  have hg0 := (norm_nonneg _).trans (hA u)
  by_cases h : A u = 0
  · rw [h,zero_mul,norm_zero];positivity
  rw [norm_mul,norm_mul,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hA u) (norm_nonneg _))
    (hp u (abs_le.mpr (hs h))) (norm_nonneg _) (by positivity)
end TLS
end
end

section
open Finset MeasureTheory
namespace TLS
set_option maxHeartbeats 800000 in
theorem single : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
      ∃ g : ℝ → ℝ, Integrable g ∧ (∀ u, 0 ≤ g u) ∧ (∫ u : ℝ, g u) ≤ C * Real.log N ∧
      ∀ (B : ℕ) (a : ℕ → ℂ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (t : ℝ) (F W : ℕ → ℂ), 1 ≤ B → B ≤ N → q ≤ N → χ ≠ 1 →
        BV (N^2) F → BV N W →
        ‖S N B a q χ t F W‖^2 / (L N t)^8 ≤ C * Real.log N *
          (∫ u : ℝ, g u * ‖M B a q χ u‖^2) +
          C / (N:ℝ)^2 * (∑ m ∈ Finset.Icc 1 B, ‖a m‖^2) := by
  obtain ⟨K,hk,hker⟩ := kernel_est
  obtain ⟨R,hr,hrp⟩ := prime_est
  refine ⟨20000 + 2*K*R^2 + K,by positivity,?_⟩
  intro N hn
  obtain ⟨g,hg,hg0,hb,hs⟩ := hker N hn
  have hl := (log_pair hn 0).1
  refine ⟨g,hg,hg0,hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by linarith)),?_⟩
  intro B a q inst χ t F W _ hB hq hc hf hw
  let b := ∫ u, g u * ‖M B a q χ u‖
  have hb0 : 0 ≤ b := integral_nonneg fun _ => mul_nonneg (hg0 _) (norm_nonneg _)
  have hH : 0 ≤ H B a := sum_nonneg fun m _ => sq_nonneg _
  refine score_scale K R (N:ℝ) (Real.log N) (L N t) _ b _ (H B a) hk hr
    (by exact_mod_cast (show 1 ≤ N by omega)) hl (log_pair hn t).2 (norm_nonneg _) hb0
    (integral_nonneg fun _ => mul_nonneg (hg0 _) (sq_nonneg _)) hH ?_
    (weighted_cs B a q χ hg hg0 (by positivity) hb)
  rw [S_eq]
  have hn2 : 1 ≤ N^2 := one_le_pow₀ (by omega)
  refine cut_bound (box N B) (coeff a χ t W) (fun x => x.1*x.2) F (N^2) _
    (by positivity) hn2 (box_val hB) hf ?_
  intro h hh
  obtain ⟨A,hA,hs',hA',ha⟩ := hs h (mem_Icc.mp hh).1 (mem_Icc.mp hh).2
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (kern_error a χ t hw hn hB h A ha)
    (int_bound a χ W t hg hA hs' hA' (by positivity)
      (fun u hu => hrp N q χ W t u hn hq hc hw hu)))
end TLS
end

section
noncomputable section
namespace TLS
open Finset MeasureTheory
open scoped Classical

def tgA (B : ℕ) (a : ℕ → ℂ) := ∑ m ∈ Icc 1 B, ‖a m‖ ^ 2
def tgW (r : ℕ) := ((r:ℝ)+1) / ((r+1).totient : ℝ)
def tgD (B : ℕ) (a : ℕ → ℂ) (r : ℕ) (χ : DirichletCharacter ℂ (r+1)) (u : ℝ) :=
  if χ.IsPrimitive then ‖M B a (r+1) χ u‖ ^ 2 else 0
def tgJ (g : ℝ → ℝ) (B : ℕ) (a : ℕ → ℂ) (r : ℕ) (χ : DirichletCharacter ℂ (r+1)) :=
  ∫ u : ℝ, g u * tgD B a r χ u

lemma tgW_pos (r : ℕ) : 0 ≤ tgW r := by unfold tgW; positivity
lemma tgA_pos (B : ℕ) (a : ℕ → ℂ) : 0 ≤ tgA B a := by unfold tgA; positivity
lemma tgD_pos (B : ℕ) (a : ℕ → ℂ) (r : ℕ) (χ : DirichletCharacter ℂ (r+1)) (u : ℝ) :
    0 ≤ tgD B a r χ u := by unfold tgD; split <;> positivity

private lemma tg_phase (u : ℝ) (m : ℕ) : ‖ph u m‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma tg_sieve (B Q : ℕ) (a : ℕ → ℂ) (u : ℝ) :
    (∑ r ∈ range Q, tgW r * ∑ χ : DirichletCharacter ℂ (r+1), tgD B a r χ u) ≤
      (Real.pi * (B:ℝ) + (Q:ℝ)^2) * tgA B a := by
  let c := fun k => a k * ph u k
  have h := Conjectures.Goldbach.MultiplicativeLargeSieve 1 B Q c
  have hi : Ico 1 (1+B) = Icc 1 B := by ext m; simp only [mem_Ico,mem_Icc]; omega
  rw [hi] at h
  have he (r : ℕ) (χ : DirichletCharacter ℂ (r+1)) :
      (∑ k ∈ Icc 1 B, c k * χ (k : ZMod (r+1))) = M B a (r+1) χ u := by
    unfold M c
    exact sum_congr rfl fun k _ => mul_right_comm _ _ _
  have hc (k : ℕ) : ‖c k‖ = ‖a k‖ := by rw [show c k = _ from rfl,norm_mul,tg_phase,mul_one]
  simp only [he,hc] at h
  exact h

private lemma tg_int {g : ℝ → ℝ} (hg : Integrable g) (hg0 : ∀ u, 0 ≤ g u)
    (B : ℕ) (a : ℕ → ℂ) (r : ℕ) (χ : DirichletCharacter ℂ (r+1)) :
    Integrable (fun u : ℝ => g u * tgD B a r χ u) := by
  by_cases h : χ.IsPrimitive
  · simp only [tgD,ite_eq_left h]
    let A := ∑ m ∈ Icc 1 B, ‖a m * χ (m : ZMod (r+1))‖
    have hm : Continuous (fun u => ‖M B a (r+1) χ u‖^2) := by unfold M ph; fun_prop
    refine (hg.mul_const (A^2)).mono' (hg.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun u => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (hg0 _) (sq_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ (hg0 _)
    apply pow_le_pow_left₀ (norm_nonneg _)
    unfold M
    refine (norm_sum_le _ _).trans ?_
    exact sum_le_sum fun m _ => by rw [norm_mul,tg_phase,mul_one]
  · simp [tgD,h]

lemma tg_mean {g : ℝ → ℝ} (hg : Integrable g) (hg0 : ∀ u, 0 ≤ g u)
    (B Q : ℕ) (a : ℕ → ℂ) :
    (∑ r ∈ range Q, tgW r * ∑ χ : DirichletCharacter ℂ (r+1), tgJ g B a r χ) ≤
      (∫ u : ℝ, g u) * ((Real.pi * (B:ℝ) + (Q:ℝ)^2) * tgA B a) := by
  let h (r : ℕ) (u : ℝ) :=
    ∑ χ : DirichletCharacter ℂ (r+1), g u * tgD B a r χ u
  have hh (r : ℕ) : Integrable (h r) :=
    integrable_finsetSum _ (fun χ _ => tg_int hg hg0 B a r χ)
  have he (r : ℕ) :
      tgW r * (∑ χ : DirichletCharacter ℂ (r+1), tgJ g B a r χ) =
        ∫ u : ℝ, tgW r * h r u := by
    rw [integral_const_mul,show (∫ u : ℝ, h r u) = ∑ χ : DirichletCharacter ℂ (r+1),
        tgJ g B a r χ from integral_finsetSum _ (fun χ _ => tg_int hg hg0 B a r χ)]
  simp_rw [he]
  rw [← integral_finsetSum _ (fun r _ => (hh r).const_mul (tgW r)), ← integral_mul_const]
  refine integral_mono (integrable_finsetSum _ (fun r _ => (hh r).const_mul (tgW r)))
    (hg.mul_const _) fun u => ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (tg_sieve B Q a u) (hg0 u))
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_left_comm (g u)]
  simp only [h, mul_sum]

end TLS
end
end

section
noncomputable section
namespace TLS
open Finset MeasureTheory
open scoped Classical

private lemma tg_cnt (r : ℕ) :
    tgW r * (Fintype.card (DirichletCharacter ℂ (r+1)) : ℝ) = (r:ℝ) + 1 := by
  have hp : (0:ℝ) < ((r+1).totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.succ_pos r)
  rw [tgW, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
    div_mul_cancel₀ _ hp.ne']

private lemma tg_weight_sum {g : ℝ → ℝ} {D E : ℝ} (hE : 0 ≤ E)
    (B Q : ℕ) (a : ℕ → ℂ)
    (f : ∀ r : ℕ, DirichletCharacter ℂ (r+1) → ℝ)
    (hf : ∀ r < Q, ∀ χ, f r χ ≤ D * tgJ g B a r χ + E) :
    (∑ r ∈ range Q, tgW r * ∑ χ, f r χ) ≤
      D * (∑ r ∈ range Q, tgW r * ∑ χ, tgJ g B a r χ) + (Q:ℝ)^2 * E := by
  have he : (Q:ℝ)^2 * E = ∑ _r ∈ range Q, (Q:ℝ) * E := by
    rw [sum_const,card_range,nsmul_eq_mul,sq,mul_assoc]
  rw [he,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  have hq := mem_range.mp hr
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ => hf r hq χ) (tgW_pos r)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_add,
    mul_left_comm (tgW r) D,← mul_assoc (tgW r) _ E,tg_cnt]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show r+1 ≤ Q from hq)) hE)

private lemma tg_final_cost {C l n b q x : ℝ} (hc : 0 < C) (hl : 1 ≤ l) (hn : 1 ≤ n)
    (hb : 0 ≤ b) (hx : 0 ≤ x) :
    C*l*(C*l*((Real.pi*b+q^2)*x)) + q^2*(C/n^2*x) ≤
    (4*C^2+C)*l^2*(b+q^2)*x := by
  have h1 : Real.pi*b+q^2 ≤ 4*(b+q^2) := by
    linarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le hb, sq_nonneg q]
  have h2 : C/n^2 ≤ C := div_le_self hc.le (one_le_pow₀ hn)
  have h3 : q^2 ≤ l^2*(b+q^2) :=
    (le_add_of_nonneg_left hb).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hl))
  calc
    _ ≤ C*l*(C*l*(4*(b+q^2)*x)) + (l^2*(b+q^2))*(C*x) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h1 hx) (by positivity)) (by positivity))
        (mul_le_mul h3 (mul_le_mul_of_nonneg_right h2 hx) (by positivity) (by positivity))
    _ = _ := by ring

theorem tg_sum {N B Q : ℕ} {C : ℝ} (hc : 0 < C) (hN : 16 ≤ N)
    (a : ℕ → ℂ) {g : ℝ → ℝ} (hg : Integrable g) (hg0 : ∀ u, 0 ≤ g u)
    (hgm : (∫ u : ℝ, g u) ≤ C * Real.log N)
    (f : ∀ r : ℕ, DirichletCharacter ℂ (r+1) → ℝ)
    (hf : ∀ r < Q, ∀ χ, f r χ ≤ C * Real.log N * tgJ g B a r χ +
      C / (N:ℝ)^2 * tgA B a) :
    (∑ r ∈ range Q, tgW r * ∑ χ, f r χ) ≤
      (4*C^2+C)*(Real.log N)^2*((B:ℝ)+(Q:ℝ)^2)*tgA B a := by
  have hn : 16 ≤ (N:ℝ) := by exact_mod_cast hN
  have hl : 1 ≤ Real.log N := (Real.le_log_iff_exp_le (by positivity)).mpr
    (by linarith [Real.exp_one_lt_d9])
  have hx := tgA_pos B a
  have he : 0 ≤ C / (N:ℝ)^2 * tgA B a := by positivity
  refine (tg_weight_sum he B Q a f hf).trans ?_
  refine le_trans ?_ (tg_final_cost hc hl (show 1 ≤ (N:ℝ) by linarith)
    (Nat.cast_nonneg B) hx)
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((tg_mean hg hg0 B Q a).trans (mul_le_mul_of_nonneg_right hgm (by positivity)))
    (by positivity)) le_rfl

end TLS
end
end

section
open TLS in
open MeasureTheory in
theorem Conjectures.Goldbach.RoughLargeSieveWithCharacterDependentPrimeTwists
 :
    (by
  classical
  exact
    let BV := fun (X : ℕ) (f : ℕ → ℂ) => ∀ x ∈ Finset.Icc 1 X,
      ‖f x‖ + (∑ n ∈ Finset.Ico 1 X, ‖f (n+1) - f n‖) ≤ 1
    let E := fun (t : ℝ) (p : ℕ) =>
      Complex.exp (((-t * Real.log p : ℝ) : ℂ) * Complex.I) / (Real.sqrt p : ℂ)
    ∃ C : ℝ, 0 < C ∧
    ∀ (N B Q : ℕ) (a : ℕ → ℂ),
      16 ≤ N → 1 ≤ B → B ≤ N → 1 ≤ Q → Q ≤ N →
    ∀ (t : ∀ r : ℕ, DirichletCharacter ℂ (r+1) → ℝ)
      (F W : ∀ r : ℕ, DirichletCharacter ℂ (r+1) → ℕ → ℂ),
      (∀ r < Q, ∀ χ, BV (N^2) (F r χ) ∧ BV N (W r χ)) →
    let S := fun (r : ℕ) (χ : DirichletCharacter ℂ (r+1)) =>
      ∑ m ∈ Finset.Icc 1 B, a m * χ (m : ZMod (r+1)) *
        ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
          χ (p : ZMod (r+1)) * W r χ p * E (t r χ) p * F r χ (m*p)
    (∑ r ∈ Finset.range Q, ((r : ℝ) + 1) / ((r+1).totient : ℝ) *
      ∑ χ : DirichletCharacter ℂ (r+1),
        if χ.IsPrimitive ∧ χ ≠ 1 then
          ‖S r χ‖ ^ 2 / (Real.log ((N : ℝ) * (3 + |t r χ|))) ^ 8
        else 0) ≤ C * (Real.log N)^2 * ((B : ℝ) + (Q : ℝ)^2) *
          ∑ m ∈ Finset.Icc 1 B, ‖a m‖ ^ 2) := by
  classical
  obtain ⟨C,hC,hs⟩ := TLS.single
  refine ⟨4*C^2+C,by positivity,?_⟩
  intro N B Q a hN hB hBN hQ hQN t F W hFW
  dsimp only
  obtain ⟨g,hg,hg0,hgm,h⟩ := hs N hN
  let f (r : ℕ) (χ : DirichletCharacter ℂ (r+1)) :=
    if χ.IsPrimitive ∧ χ ≠ 1 then
      ‖S N B a (r+1) χ (t r χ) (F r χ) (W r χ)‖ ^ 2 / (L N (t r χ))^8 else 0
  refine tg_sum hC hN a hg hg0 hgm (Q := Q) (B := B) f ?_
  intro r hr χ
  unfold f
  split
  · rename_i hp
    simp only [tgJ,tgD,ite_eq_left hp.1,tgA]
    exact h B a (r+1) χ (t r χ) (F r χ) (W r χ) hB hBN (by omega)
      hp.2 (hFW r hr χ).1 (hFW r hr χ).2
  · have hJ : 0 ≤ tgJ g B a r χ := integral_nonneg fun u =>
      mul_nonneg (hg0 _) (tgD_pos B a r χ u)
    have hx := tgA_pos B a
    have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : 1 ≤ (N:ℝ))
    positivity
end
