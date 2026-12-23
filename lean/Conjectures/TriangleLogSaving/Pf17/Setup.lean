import Conjectures.Goldbach.CentralPositiveDensity

-- CommonPF
noncomputable section
namespace PF
open scoped Classical
open Filter

def rough (n x : ℕ) : Prop :=
  ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
def R (n : ℕ) := (Finset.range n).filter fun q =>
  n < 2*q ∧ 4*q ≤ 3*n ∧ Nat.Prime q ∧ rough n (n-q)
def E (X : ℕ) := (Finset.Ico X (2*X)).filter Even
def pool (X n : ℕ) := (Finset.Icc 3 n).filter fun l =>
  Nat.Prime l ∧ (Real.log X)^2 < (l:ℝ) ∧ ¬ l ∣ n ∧ l^3 ≤ n
def k (n : ℕ) := ⌊Real.log (R n).card / (2*Real.log 2)⌋₊
def good (X n : ℕ) := 4 ≤ (R n).card ∧ k n ≤ (pool X n).card
def cols (X n : ℕ) := (pool X n).filter fun l => ((pool X n).filter fun p => p < l).card < k n
def a (l x : ℕ) := if jacobiSym (x:ℤ) l = -1 then (1:ℕ) else 0
def S (δ : ℝ) (X : ℕ) := (E X).filter fun n => good X n ∧ δ*n/(Real.log n)^2 ≤ ((R n).card:ℝ)
def mean (n : ℕ) (f : ℕ → ℝ) := (∑ x ∈ R n, f x)/((R n).card:ℝ)
def y (n q : ℕ) := if Nat.Prime (n-q) then (1:ℝ) else 0
def chi (U : Finset ℕ) (q : ℕ) := (-1:ℝ)^(∑ l ∈ U, a l q)
def score (n : ℕ) (U : Finset ℕ) :=
  |mean n (fun q => chi U q * (y n q - mean n (y n)))|
def best (X n : ℕ) :=
  let G := (cols X n).powerset.erase ∅
  if h : G.Nonempty then G.sup' h (score n) else 0
def raw (α : ℝ) (n : ℕ) (U : Finset ℕ) :=
  ∑ q ∈ R n, chi U q * (y n q - α)
def Adaptive (α : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
   ∀ u : ℕ → Finset ℕ, (∀ n ∈ E X, u n ⊆ cols X n) →
    (∑ n ∈ E X, |raw (α X) n (u n)|) ≤ ε * X^2 / (Real.log X)^2

end PF
end

-- Wide
noncomputable section
namespace PF
open scoped Classical

def wide (X n : ℕ) := (Finset.range n).filter fun q =>
  n < 2*q ∧ 4*q ≤ 3*n ∧ Nat.Prime q ∧ rough X (n-q)

def excess (X n : ℕ) := wide X n \ R n

end PF
end

-- Rough
noncomputable section
namespace PF
open scoped Classical
open Filter Real

def cut (X : ℕ) := Nat.nthRoot 3 X + 1

lemma cut_pos (X : ℕ) : 0 < cut X := Nat.succ_pos _

lemma cut_lower (X : ℕ) : X < (cut X)^3 :=
  Nat.lt_pow_nthRoot_add_one (by decide) X

private lemma cut_upper {X : ℕ} (hX : 0 < X) : (cut X)^3 ≤ 8 * X := by
  have h₁ : 1 ≤ Nat.nthRoot 3 X := (Nat.le_nthRoot_iff (by decide)).mpr (by simpa)
  have h₂ : (Nat.nthRoot 3 X)^3 ≤ X := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
  have hh : cut X ≤ 2 * Nat.nthRoot 3 X := by unfold cut; omega
  calc
    _ ≤ (2 * Nat.nthRoot 3 X)^3 := Nat.pow_le_pow_left hh _
    _ = 8 * (Nat.nthRoot 3 X)^3 := by ring
    _ ≤ 8 * X := Nat.mul_le_mul_left _ h₂

lemma rough_divisor {X x d : ℕ} (hx : rough X x)
    (hd : d ∣ x) (hd' : 1 < d) : cut X ≤ d := by
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd'.ne'
  have hcube : X < p^3 := by
    by_contra! h
    have hle := (Nat.le_self_pow (by decide : 3 ≠ 0) p).trans h
    exact hx p (Finset.mem_Icc.mpr ⟨hp.two_le, hle⟩) hp h (hpd.trans hd)
  exact le_trans ((Nat.nthRoot_lt_iff (by decide : 3 ≠ 0)).mpr hcube)
    (Nat.le_of_dvd (by omega) hpd)

lemma rough_quotient {X x p r : ℕ} (hx : rough X x) (hxX : x ≤ X)
    (hp : p.Prime) (hpr : x = p * r) (hxp : p < x) :
    r.Prime ∧ r ≤ (cut X)^2 := by
  have hp' := rough_divisor hx (show p ∣ x from ⟨r, hpr⟩) hp.one_lt
  have hlt := hxX.trans_lt (cut_lower X)
  have hr : 1 < r := by
    by_contra! h
    have hle := Nat.mul_le_mul_left p h
    omega
  constructor
  · by_contra h
    obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq hr).mp h
    have ha' : 1 < a := by
      by_contra! h₁
      have := Nat.mul_le_mul_right b h₁
      omega
    have hb' : 1 < b := by
      by_contra! h₁
      have := Nat.mul_le_mul_left a h₁
      omega
    have hrd : r ∣ x := hpr.symm ▸ dvd_mul_left _ _
    have h₁ := rough_divisor hx (dvd_trans (show a ∣ r from ⟨b, hab.symm⟩) hrd) ha'
    have h₂ := rough_divisor hx (dvd_trans (show b ∣ r from
      ⟨a, hab.symm.trans (Nat.mul_comm _ _)⟩) hrd) hb'
    have h₃ := Nat.mul_le_mul hp' (Nat.mul_le_mul h₁ h₂)
    rw [hab, ← hpr] at h₃
    exact hlt.not_ge (by simpa [pow_succ, mul_assoc] using h₃)
  · apply Nat.le_of_mul_le_mul_left _ (cut_pos X)
    calc
      cut X * r ≤ p * r := Nat.mul_le_mul_right _ hp'
      _ = x := hpr.symm
      _ ≤ (cut X)^3 := hlt.le
      _ = cut X * (cut X)^2 := by ring

private lemma excess_triple {X n q : ℕ} (hX : 16 ≤ X) (hn : n ∈ E X)
    (hq : q ∈ excess X n) :
    q ∈ Nat.primesLE (2 * X) ∧
      ∃ p ∈ Nat.primesLE (2 * cut X), ∃ r ∈ Nat.primesLE ((cut X)^2), n = q + p * r := by
  obtain ⟨hn₁,hn₂⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
  obtain ⟨hqw,hqr⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hqn,h₁,h₂,hq',h₃⟩ := Finset.mem_filter.mp hqw
  have hqn' := Finset.mem_range.mp hqn
  refine ⟨Nat.mem_primesLE.mpr ⟨by omega, hq'⟩, ?_⟩
  have h₄ : ¬ rough n (n-q) := fun h =>
    hqr (Finset.mem_filter.mpr ⟨hqn,h₁,h₂,hq',h⟩)
  unfold rough at h₄
  push Not at h₄
  obtain ⟨p,_,hp,hp3,hpd⟩ := h₄
  have hpU : p ≤ 2 * cut X := by
    apply le_of_lt
    apply (Nat.pow_lt_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [mul_pow]
    have h := cut_lower X
    omega
  have hxp : p < n-q := by
    by_contra! h
    have hc := Nat.pow_le_pow_left h 3
    have hlow : 4 ≤ n-q := by omega
    have hsq := Nat.pow_le_pow_left hlow 2
    nlinarith only [hc, hp3, show n ≤ 4*(n-q) by omega,
      Nat.mul_le_mul_right (n-q) hsq, hlow]
  obtain ⟨r,hr⟩ := hpd
  obtain ⟨hpr,hrU⟩ := rough_quotient h₃ (by omega) hp hr hxp
  exact ⟨p, Nat.mem_primesLE.mpr ⟨hpU,hp⟩, r, Nat.mem_primesLE.mpr ⟨hrU,hpr⟩, by omega⟩

private lemma excess_size {X : ℕ} (hX : 16 ≤ X) :
    (∑ n ∈ E X, (excess X n).card) ≤ (Nat.primesLE (2 * X)).card *
      ((Nat.primesLE (2 * cut X)).card * (Nat.primesLE ((cut X)^2)).card) := by
  rw [← Finset.card_sigma, ← Finset.card_product, ← Finset.card_product]
  apply Finset.card_le_card_of_surjOn (fun z => ⟨z.1 + z.2.1 * z.2.2, z.1⟩)
  rintro ⟨n,q⟩ h
  obtain ⟨hn,hq⟩ := Finset.mem_sigma.mp h
  obtain ⟨hq',p,hp,r,hr,he⟩ := excess_triple hX hn hq
  exact ⟨(q,p,r), Finset.mem_product.mpr ⟨hq',Finset.mem_product.mpr ⟨hp,hr⟩⟩,
    by change n = q + p*r at he; subst n; rfl⟩

private lemma prime_count_log :
    ∀ᶠ N : ℕ in atTop, ((Nat.primesLE N).card:ℝ) * log N ≤ 4 * N := by
  have h := tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num))
  filter_upwards [h, eventually_gt_atTop 1] with N hn hN
  have hlog := log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  rw [Nat.floor_natCast] at hn
  rw [Nat.primesLE_card_eq_primeCounting]
  refine ((le_div_iff₀ hlog).mp hn).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]

lemma prime_count_uniform :
    ∀ᶠ X : ℕ in atTop, ∀ N ≥ cut X, ((Nat.primesLE N).card:ℝ) * log X ≤ 12 * N := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp prime_count_log
  filter_upwards [eventually_ge_atTop (M^3), eventually_gt_atTop 0] with X hX hX' N hN
  have hcut : M ≤ Nat.nthRoot 3 X := (Nat.le_nthRoot_iff (by decide)).mpr hX
  have hN' : M ≤ N := le_trans (le_trans hcut (Nat.le_succ _)) hN
  have hcube : X < N^3 := (cut_lower X).trans_le (Nat.pow_le_pow_left hN _)
  have hlog := log_le_log (show (0:ℝ) < X by positivity)
    (show (X:ℝ) ≤ (N:ℝ)^3 by exact_mod_cast hcube.le)
  rw [log_pow] at hlog
  push_cast at hlog
  have h := mul_le_mul_of_nonneg_left hlog
    (Nat.cast_nonneg (Nat.primesLE N).card : (0:ℝ) ≤ (Nat.primesLE N).card)
  linarith only [h, hM N hN']

private lemma triple_real {x u s a b c l : ℝ}
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hl : 0 ≤ l)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : s ≤ a * (b * c)) (hu₃ : u^3 ≤ 8 * x)
    (h₁ : a*l ≤ 12*(2*x)) (h₂ : b*l ≤ 12*(2*u)) (h₃ : c*l ≤ 12*u^2) :
    s*l^3 ≤ 55296*x^2 := by
  calc
    _ ≤ a * (b * c) * l^3 := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = a*l * (b*l * (c*l)) := by ring
    _ ≤ 12*(2*x) * (12*(2*u) * (12*u^2)) :=
      mul_le_mul h₁ (mul_le_mul h₂ h₃ (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = (6912*x) * u^3 := by ring
    _ ≤ (6912*x) * (8*x) := mul_le_mul_of_nonneg_left hu₃ (by positivity)
    _ = 55296*x^2 := by ring

theorem rough_error_bound : ∀ᶠ X : ℕ in atTop,
    (∑ n ∈ E X, ((excess X n).card:ℝ)) * (log X)^3 ≤ 55296 * (X:ℝ)^2 := by
  filter_upwards [prime_count_uniform, eventually_ge_atTop 16] with X h hX
  have hX' : 0 < X := by omega
  have h₁ : cut X ≤ 2 * X := by
    have hh := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide : 3 ≠ 0) : 3 ≠ 0 ∨ X ≠ 0)
    have hle := (Nat.le_self_pow (by decide : 3 ≠ 0) (Nat.nthRoot 3 X)).trans hh
    unfold cut
    omega
  have h₂ : cut X ≤ 2 * cut X := by omega
  have h₃ := Nat.le_self_pow (by decide : 2 ≠ 0) (cut X)
  have hs : (∑ n ∈ E X, ((excess X n).card:ℝ)) ≤ ((Nat.primesLE (2 * X)).card:ℝ) *
      (((Nat.primesLE (2 * cut X)).card:ℝ) * ((Nat.primesLE ((cut X)^2)).card:ℝ)) := by
    exact_mod_cast excess_size hX
  refine triple_real (u := (cut X:ℝ)) (by positivity) (by positivity) (log_natCast_nonneg X)
    (by positivity) (by positivity) hs ?_ ?_ ?_ ?_
  · exact_mod_cast cut_upper hX'
  · exact_mod_cast h _ h₁
  · exact_mod_cast h _ h₂
  · exact_mod_cast h _ h₃

theorem rough_error (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
    (∑ n ∈ E X, ((excess X n).card:ℝ)) ≤ ε * X^2 / (log X)^2 := by
  filter_upwards [rough_error_bound, eventually_gt_atTop 1,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (55296/ε))] with X h hX hε
  have hlog := log_pos (show (1:ℝ) < X by exact_mod_cast hX)
  have h₁ : 55296 ≤ log X * ε := (div_le_iff₀ he).mp hε
  apply (le_div_iff₀ (by positivity : 0 < (log X)^2)).mpr
  apply le_of_mul_le_mul_right _ hlog
  linarith only [h, mul_le_mul_of_nonneg_right h₁ (sq_nonneg (X:ℝ))]

end PF
end

-- ArcBase
noncomputable section
namespace PF
open scoped Classical
open Filter

def outer (X : ℕ) := (Finset.Icc (cut X) (X / cut X)).filter Nat.Prime
def coeffB (X x : ℕ) : ℝ :=
  ∑ p ∈ outer X, if p * cut X ≤ x then 1/(p:ℝ) else 0
def discreteWeight (X x : ℕ) : ℝ := 1 / (1 + coeffB X x)
def theta (x : ℕ) : ℝ := if x.Prime then Real.log x else 0
def fiber (X p x : ℕ) : ℝ :=
  if p ∣ x ∧ p * cut X ≤ x then theta (x/p) else 0
def semi (X x : ℕ) : ℝ := ∑ p ∈ outer X, fiber X p x
def num (X x : ℕ) : ℝ := coeffB X x * theta x - semi X x
def den (X x : ℕ) : ℝ := discreteWeight X x / Real.log x
def signal (X x : ℕ) : ℝ :=
  if rough X x then (if x.Prime then 1 else 0) - discreteWeight X x else 0
def phase (α : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (2 * ↑Real.pi * ↑(α * (n:ℝ)) * Complex.I)
def arcSum (α : ℝ) (f : ℕ → ℝ) (a b : ℕ) : ℂ :=
  ∑ n ∈ Finset.Ioc a b, (f n : ℂ) * phase α n
def span (X a b : ℕ) : Prop := X/4-1 ≤ a ∧ a ≤ b ∧ b ≤ X
def appr (α : ℝ) (q : ℕ) : Prop :=
  ∃ a : ℤ, 1 ≤ q ∧ a.natAbs.Coprime q ∧ |α - a/(q:ℝ)| ≤ 1/(q:ℝ)^2
def minor (X K : ℕ) (α : ℝ) : Prop :=
  ∃ q : ℕ, appr α q ∧ (Real.log X)^K ≤ (q:ℝ) ∧ (q:ℝ)*(Real.log X)^K ≤ X
def major (X K : ℕ) (α : ℝ) : Prop :=
  ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ (q:ℝ) ≤ (Real.log X)^K ∧
    |α - a/(q:ℝ)| * X ≤ 2 * (Real.log X)^K
def save (X D : ℕ) : ℝ := (X:ℝ)/(Real.log X)^D
def minorK (D : ℕ) := 4*D+100
def ArcGoal (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ D : ℕ, ∀ᶠ X : ℕ in atTop, ∀ (α : ℝ) (a b : ℕ), span X a b →
    ‖arcSum α (f X) a b‖ ≤ save X D
end PF
end

-- ArcWeight
noncomputable section
namespace PF
open scoped Classical
open Filter

theorem coeff_nonneg (X x : ℕ) : 0 ≤ coeffB X x := by
  refine Finset.sum_nonneg fun p _ => ?_
  split <;> positivity

theorem coeff_mono (X : ℕ) : Monotone (coeffB X) := by
  intro x y hxy
  unfold coeffB
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases h : p * cut X ≤ x
  · rw [ite_eq_left h, ite_eq_left (h.trans hxy)]
  · rw [ite_eq_right h]
    split <;> positivity

theorem disc_bounds (X x : ℕ) : 0 ≤ discreteWeight X x ∧ discreteWeight X x ≤ 1 := by
  have hb := coeff_nonneg X x
  unfold discreteWeight
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem coeff_bound : ∀ᶠ X : ℕ in Filter.atTop, ∀ x : ℕ, coeffB X x ≤ (Real.log X)^2 := by
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 2)] with X hX x
  have hs : outer X ⊆ Finset.Icc 1 X := by
    intro p hp
    obtain ⟨h,hp'⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨hp'.pos, (Finset.mem_Icc.mp h).2.trans (Nat.div_le_self _ _)⟩
  calc
    _ ≤ ∑ p ∈ outer X, (p:ℝ)⁻¹ := by
      unfold coeffB
      refine Finset.sum_le_sum fun p _ => ?_
      rw [one_div]
      split
      · exact le_rfl
      · positivity
    _ ≤ ∑ p ∈ Finset.Icc 1 X, (p:ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hs fun p _ _ => by positivity
    _ = (harmonic X : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ 1 + Real.log X := harmonic_le_one_add_log X
    _ ≤ _ := by nlinarith only [hX]

end PF
end

-- ArcVariation
noncomputable section
namespace PF
open scoped Classical
open Filter

/-- Each prime missed by the cutoff at x is greater than (X / cut X) / 4. -/
private theorem coeff_shift (X x : ℕ) (hx : X/4 ≤ x) :
    (coeffB X X - coeffB X x) * ((X / cut X : ℕ):ℝ) ≤ 4 * (outer X).card := by
  unfold coeffB
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine le_trans (Finset.sum_le_card_nsmul _ _ 4 ?_) ?_
  · intro p hp
    obtain ⟨h,hp'⟩ := Finset.mem_filter.mp hp
    have hpx : p * cut X ≤ X :=
      (Nat.le_div_iff_mul_le (cut_pos X)).mp (Finset.mem_Icc.mp h).2
    rw [ite_eq_left hpx]
    by_cases hcut : p * cut X ≤ x
    · rw [ite_eq_left hcut, sub_self, zero_mul]
      norm_num
    · have hp0 : (0:ℝ) < p := by exact_mod_cast hp'.pos
      have hN : X / cut X < 4 * p := by
        rw [Nat.div_lt_iff_lt_mul (cut_pos X), Nat.mul_assoc]
        omega
      rw [ite_eq_right hcut, sub_zero, div_mul_eq_mul_div, one_mul, div_le_iff₀ hp0]
      exact_mod_cast hN.le
  · rw [nsmul_eq_mul, mul_comm]

private theorem coeff_diff_bound : ∀ᶠ X : ℕ in atTop, ∀ x : ℕ, X/4 ≤ x →
    (coeffB X X - coeffB X x) * Real.log X ≤ 48 := by
  filter_upwards [prime_count_uniform] with X hc x hx
  rcases (outer X).eq_empty_or_nonempty with h | ⟨p,hp⟩
  · simp [coeffB, h]
  let N := X / cut X
  have hN : cut X ≤ N := by
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    exact hl.trans hr
  have hN' : (0:ℝ) < N := by exact_mod_cast (cut_pos X).trans_le hN
  have hcard : ((outer X).card:ℝ) ≤ (Nat.primesLE N).card := by
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro q hq
    obtain ⟨h,hq'⟩ := Finset.mem_filter.mp hq
    exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Icc.mp h).2,hq'⟩
  have hlog := Real.log_natCast_nonneg X
  apply le_of_mul_le_mul_right _ hN'
  calc
    _ = (coeffB X X - coeffB X x) * (N:ℝ) * Real.log X := by ring
    _ ≤ 4 * (outer X).card * Real.log X :=
      mul_le_mul_of_nonneg_right (coeff_shift X x hx) hlog
    _ ≤ 48 * (N:ℝ) := by
      linarith only [mul_le_mul_of_nonneg_right hcard hlog, hc N hN]

private theorem disc_lip {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |1/(1+a) - 1/(1+b)| ≤ b-a := by
  have hb := ha.trans hab
  have he : 1/(1+a) - 1/(1+b) = (b-a)/((1+a)*(1+b)) := by
    field_simp
    ring
  rw [he, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) (by positivity))]
  exact div_le_self (sub_nonneg.mpr hab) (by nlinarith)

theorem discrete_close (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ x : ℕ, X/4 ≤ x → x ≤ X →
      |discreteWeight X x - discreteWeight X X| ≤ ε := by
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [coeff_diff_bound, ht.eventually (eventually_ge_atTop (48/ε)),
    eventually_gt_atTop 1] with X hX hε hX' x hx h
  have hl := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hX')
  refine (disc_lip (coeff_nonneg X x) (coeff_mono X h)).trans ?_
  apply le_of_mul_le_mul_right _ hl
  rw [mul_comm ε]
  exact (hX x hx).trans ((div_le_iff₀ he).mp hε)

end PF
end

-- Frame
noncomputable section
namespace PF
open scoped Classical
open Filter

def center (X : ℕ) : ℝ := discreteWeight X X
def weight := discreteWeight
def interval (n q : ℕ) : Prop := q < n ∧ n < 2*q ∧ 4*q ≤ 3*n
def residual (X n q : ℕ) : ℝ :=
  if interval n q ∧ rough X (n-q) then y n q - weight X (n-q) else 0
def window (X : ℕ) := Finset.range (2*X)
def ip (Q : Finset ℕ) (u v : ℕ → ℝ) := ∑ q ∈ Q, u q * v q
def primes (q : ℕ) : ℝ := if Nat.Prime q then 1 else 0
def vec (X n : ℕ) (U : Finset ℕ) (q : ℕ) := chi U q * residual X n q
def tw (X n : ℕ) (U : Finset ℕ) := ip (window X) primes (vec X n U)
def MaskBound : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ u : ℕ → Finset ℕ, (∀ n ∈ E X, u n ⊆ cols X n) →
    (∑ n ∈ E X, |tw X n (u n)|) ≤ (X:ℝ)^2 / (Real.log X)^3
def same (T U V : Finset ℕ) := T.filter (fun p => (p ∈ U ↔ p ∈ V))
def avoid (T U V : Finset ℕ) := T.filter (fun p => p ∉ U ∧ p ∉ V)
def share (T B : Finset ℕ) : ℝ := (B.card:ℝ) / T.card

end PF
end

-- Kernel
noncomputable section
open scoped Classical symmDiff
open Filter
namespace PF

def box (X : ℕ) (u : ℕ → Finset ℕ) (n : ℕ) := vec X n (u n)
def mask (u : ℕ → Finset ℕ) (d n : ℕ) := u n ∆ u (n+d)
def v2 (n d : ℕ) (U : Finset ℕ) (x : ℕ) : ℝ :=
  if x ≤ n ∧ interval n (n-x) ∧ interval (n+d) (n-x)
  then chi U (n-x) else 0
def f0 (X x : ℕ) : ℝ :=
  if X ≤ 4*x ∧ x ≤ X ∧ rough X x then
    (if Nat.Prime x then 1 else 0) - weight X x else 0
def prodShift (X d x : ℕ) : ℝ := f0 X x * f0 X (x+d)
def aux (u : ℕ → Finset ℕ) (d n : ℕ) := v2 n d (mask u d n)

def distance (u : ℕ → Finset ℕ) (n m : ℕ) := (u n ∆ u m).card
def band (T : Finset ℕ) (B : ℕ) (u : ℕ → Finset ℕ) (n m : ℕ) : Prop :=
  B ≤ distance u n m ∧ 3 * distance u n m ≤ 2 * T.card
def slab (N T : Finset ℕ) (B : ℕ) (u : ℕ → Finset ℕ) (d : ℕ) :=
  N.filter fun n => n+d ∈ N ∧ band T B u n (n+d)
def lightRows (N : Finset ℕ) (u : ℕ → Finset ℕ) (M : ℝ) :=
  N.filter fun n => ((N.filter fun b => u b = u n).card : ℝ) ≤ M

def effective (T V W : Finset ℕ) (n m : ℕ) :=
  T.filter (fun p => (p ∈ V ∪ W) ∧ ¬(p ∈ V ∩ W ∧ n % p = m % p))
def MinorPairs (X : ℕ) (T : Finset ℕ) (B : ℕ) (H : ℝ) : Prop :=
  ∀ d : ℕ, ∀ N : Finset ℕ, N ⊆ E X → ∀ U : ℕ → Finset ℕ,
  (∀ n ∈ N, U n ⊆ T ∧ B ≤ (U n).card) →
  (∑ n ∈ N, ∑ b ∈ N, if 20 * (U n ∪ U b).card ≤ 19*T.card then
    |ip (window X) (v2 n d (U n)) (v2 b d (U b))| else 0) ≤ (X:ℝ)^3/H^40
def LightEstimate (X : ℕ) (T : Finset ℕ) (B : ℕ) (H : ℝ) : Prop :=
  ∀ u : ℕ → Finset ℕ, (∀ n ∈ E X, u n ⊆ T) →
  ∃ N : Finset ℕ, N ⊆ E X ∧
    (∑ n ∈ E X \ N, |tw X n (u n)|) ≤ (X:ℝ)^2/H ∧
    ∀ n ∈ N, ((N.filter fun b => distance u n b < B).card : ℝ) ≤ (X:ℝ)/H^4
end PF
end

-- Weight
noncomputable section
namespace PF
open Filter
open scoped Classical

theorem weight_ok : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ X : ℕ in Filter.atTop, ∀ n ∈ E X, ∀ q ∈ wide X n,
      |weight X (n-q) - center X| ≤ ε := by
  intro ε he
  filter_upwards [discrete_close ε he] with X hX n hn q hq
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
  obtain ⟨_,h₃,h₄,_⟩ := Finset.mem_filter.mp hq
  exact hX (n-q) (by omega) (by omega)

theorem vec_abs : ∀ᶠ X : ℕ in Filter.atTop, ∀ n ∈ E X, ∀ U : Finset ℕ, ∀ q : ℕ,
    |vec X n U q| ≤ 1 := by
  refine Filter.Eventually.of_forall fun X n _ U q => ?_
  have hchi : |chi U q| = 1 := by simp [chi, abs_pow]
  rw [vec, abs_mul, hchi, one_mul, residual]
  obtain ⟨hw,h1⟩ : 0 ≤ weight X (n-q) ∧ weight X (n-q) ≤ 1 := disc_bounds _ _
  split
  · rw [abs_le, y]
    split <;> constructor <;> linarith only [hw,h1]
  · simp

end PF
end

-- Change
noncomputable section
open scoped Classical symmDiff
open Filter
namespace PF

theorem chi_symmDiff (U V : Finset ℕ) (q : ℕ) :
    chi U q * chi V q = chi (U ∆ V) q := by
  have hsub : U ∩ V ⊆ U ∪ V := Finset.inter_subset_left.trans Finset.subset_union_left
  have he : U ∆ V = (U ∪ V) \ (U ∩ V) := symmDiff_eq_sup_sdiff_inf U V
  unfold chi
  rw [← pow_add, ← Finset.sum_union_inter, ← Finset.sum_sdiff hsub, he, add_assoc, ← two_mul, pow_add, pow_mul]
  norm_num

private lemma residual_f0 {X n : ℕ} (hn : n ∈ E X) (q : ℕ) :
    residual X n q = if interval n q then f0 X (n-q) else 0 := by
  by_cases h : interval n q
  · obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
    obtain ⟨h₀,h₁,h₂⟩ := h
    have hX : X ≤ 4*(n-q) := by omega
    have hx : n-q ≤ X := by omega
    simp [residual, f0, y, interval, h₀, h₁, h₂, hX, hx]
  · simp [residual, h]

private lemma reflect_term {X n d : ℕ} (hn : n ∈ E X) (hn' : n+d ∈ E X)
    (u : ℕ → Finset ℕ) (x : ℕ) (hx : x ≤ n) :
    box X u n (n-x) * box X u (n+d) (n-x) = prodShift X d x * aux u d n x := by
  have h₁ : n - (n-x) = x := by omega
  have h₂ : n + d - (n-x) = x+d := by omega
  unfold box vec aux v2 mask prodShift
  rw [residual_f0 hn, residual_f0 hn', h₁, h₂]
  by_cases h : interval n (n-x)
  · by_cases h' : interval (n+d) (n-x)
    · rw [ite_eq_left h, ite_eq_left h', ite_eq_left ⟨hx,h,h'⟩, ← chi_symmDiff]
      ring
    · simp [h']
  · simp [h]

private lemma ip_truncate {X n : ℕ} (hn : n ∈ E X) (f g : ℕ → ℝ)
    (hz : ∀ q, n < q → f q * g q = 0) :
    ip (window X) f g = ∑ q ∈ Finset.range (n+1), f q * g q := by
  have hu := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2
  symm
  refine Finset.sum_subset (Finset.range_mono (show n+1 ≤ 2*X from hu)) ?_
  intro q _ hq
  exact hz q (by rw [Finset.mem_range] at hq; omega)

theorem change_var {X n d : ℕ} (hn : n ∈ E X) (hn' : n+d ∈ E X) (u : ℕ → Finset ℕ) :
    ip (window X) (box X u n) (box X u (n+d)) =
      ip (window X) (prodShift X d) (aux u d n) := by
  have hz : ∀ q, n < q → box X u n q * box X u (n+d) q = 0 := by
    intro q hq
    have hf : ¬ interval n q := fun h => hq.not_ge h.1.le
    simp [box, vec, residual, hf]
  have hz' : ∀ x, n < x → prodShift X d x * aux u d n x = 0 := by
    intro x hx
    simp [aux, v2, hx.not_ge]
  rw [ip_truncate hn _ _ hz, ip_truncate hn _ _ hz', ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Nat.add_sub_cancel]
  exact reflect_term hn hn' u x (Nat.le_of_lt_succ (Finset.mem_range.mp hx))

theorem f0_abs : ∀ᶠ X : ℕ in atTop, ∀ x : ℕ, |f0 X x| ≤ 1 := by
  refine Filter.Eventually.of_forall fun X x => ?_
  unfold f0
  split
  · obtain ⟨hw,h1⟩ : 0 ≤ weight X x ∧ weight X x ≤ 1 := disc_bounds _ _
    rw [abs_le]
    split <;> constructor <;> linarith only [hw,h1]
  · rw [abs_zero]
    exact zero_le_one

theorem prod_abs : ∀ᶠ X : ℕ in atTop, ∀ d x : ℕ, |prodShift X d x| ≤ 1 := by
  filter_upwards [f0_abs] with X hX
  intro d x
  rw [prodShift, abs_mul]
  exact (mul_le_mul (hX x) (hX (x+d)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

end PF
end

-- FTBase
noncomputable section
namespace PF
open scoped Classical
open Filter

def FT (X : ℕ) (f : ℕ → ℝ) (k : ZMod (4*X+1)) : ℂ :=
  ∑ x ∈ window X, (f x : ℂ) * ZMod.stdAddChar (k * (x : ZMod (4*X+1)))

def conv (X n : ℕ) (a b : ℕ → ℝ) : ℝ :=
  ∑ q ∈ window X, if q ≤ n then a q * b (n-q) else 0

def fixedVec (U : Finset ℕ) (q : ℕ) := primes q * chi U q

def slice (X m x : ℕ) := if m ≤ 4*x ∧ 2*x < m then f0 X x else 0

def FourierBound : Prop :=
  ∀ D : ℕ, ∀ᶠ X : ℕ in atTop, ∀ a b : ℕ, ∀ k : ZMod (4*X+1),
    ‖FT X (fun x => if x ∈ Finset.Ico a b then f0 X x else 0) k‖ ≤ (X:ℝ)/(Real.log X)^D

end PF
end
