import Mathlib
import Conjectures.TwinPrimes.OddtwinThickenedSawinMargin
import Conjectures.TwinPrimes.OddmarkWeightedProducts
import Conjectures.TwinPrimes.OddtwinCoprimeMeanDecay
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Basic
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure01
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Bridge01
import Conjectures.TwinPrimes.OddmarkUnitFibers
import Conjectures.TwinPrimes.OddmarkProductMean

/- Margin -/
section
open Finset Filter
noncomputable section
namespace Fruit
open OddMargin44

def firstConstant (r m d : ℕ) : ℝ :=
  ((∑ j ∈ range (d + 1), (-1 : ℤ) ^ (d - j) * m.choose j *
    (r - d + j + m - 2).choose (2 * m - 2)) -
    (if d = m - 1 then ((r - 1).choose (m - 1) : ℤ) else 0) : ℤ)

def secondConstant (r m d : ℕ) : ℝ :=
  (((m - 1).choose d * (r + m - 2).choose (2 * m - 3) : ℕ) : ℝ)

def binomial (r m d : ℕ) : ℝ :=
  (m.choose d : ℝ) * (r+m-2).choose (2*m-2)

def fluctuation (q : ℝ) (r m d : ℕ) : ℝ :=
  2 * (max (firstConstant r m d) (binomial r m d) + secondConstant r m d * Real.sqrt q) *
    q ^ (((r - m : ℕ) : ℝ) / 2)

def exponent (q : ℝ) : ℝ := if q = 625 then 1 / 100 else 1 / 10000

def times (q : ℝ) : ℕ := if q = 625 then 40 else 1

def region (q u v : ℝ) : Prop :=
  1/3 ≤ u ∧ u ≤ v ∧ v ≤ 4*u-1 ∧ 5*v+2*u ≤ 3 ∧
    ((1087 ≤ q ∧ 3/8 ≤ v) ∨ (q = 625 ∧ 1 ≤ 5*v-3*u))

def nearby (τ q : ℝ) (n r d m : ℕ) : Prop :=
  2 ≤ m ∧ m ≤ r ∧ d < m ∧ ∃ u v : ℝ, region q u v ∧
    |(r : ℝ) - n| ≤ τ*n ∧ |(d : ℝ) - u*n| ≤ τ*n ∧
    |(m : ℝ) - (1-v)*n| ≤ τ*n

def window (q : ℝ) (n r d m : ℕ) : Prop :=
  nearby (1/100000) q n r d m

lemma fitFive :
    (∀ n k : ℕ, k ≤ n → (n.choose k : ℝ) ≤
      (625 : ℝ)^((31/386:ℝ)*k+(55/386:ℝ)*((n:ℝ)-k))) ∧
    (∀ n k : ℕ, k ≤ n → (n.choose k : ℝ) ≤
      (625 : ℝ)^((18/386:ℝ)*k+(81/386:ℝ)*((n:ℝ)-k))) := by
  have hh : ((625:ℕ):ℝ) ≤ 625 := by norm_num
  constructor
  · apply OddMargin44.choose (p := 3/5) (by norm_num) (by norm_num) (by norm_num)
    · convert rational 5 3 625 31 386 (by decide) (by decide) hh (by decide +kernel) using 1
      norm_num
    · convert rational 5 2 625 55 386 (by decide) (by decide) hh (by decide +kernel) using 1
      norm_num
  · apply OddMargin44.choose (p := 20/27) (by norm_num) (by norm_num) (by norm_num)
    · convert rational 27 20 625 18 386 (by decide) (by decide) hh (by decide +kernel) using 1
      norm_num
    · convert rational 27 7 625 81 386 (by decide) (by decide) hh (by decide +kernel) using 1
      norm_num

variable {q : ℝ} {n r d m : ℕ}

lemma window.dims (hw : window q n r d m) : n ≤ 2*r ∧ 2*d ≤ r ∧ 0 < d ∧ m < r := by
  obtain ⟨hm,hr,hd,u,v,⟨hu,hv,_,hs,_⟩,hn,he,hg⟩ := hw
  have h : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have h0 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (m:ℝ) ≤ r := by exact_mod_cast hr
  have h2 := mul_le_mul_of_nonneg_right hu h
  have h3 := mul_le_mul_of_nonneg_right hv h
  have h4 := mul_le_mul_of_nonneg_right hs h
  rw [abs_le] at hn he hg
  have hn' : 0 < (n:ℝ) := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (n:ℝ) ≤ 2*r by linarith)
  · exact_mod_cast (show 2*(d:ℝ) ≤ r by linarith)
  · exact_mod_cast (show 0 < (d:ℝ) by linarith)
  · exact_mod_cast (show (m:ℝ) < r by linarith)

lemma window.bound (hw : window q n r d m) : good q r m d (times q * n) := by
  obtain ⟨hm,hr,hd,u,v,⟨_,_,hv,_,hc⟩,hn,he,hg⟩ := hw
  have h : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_right hv h
  rw [abs_le] at hn he hg
  rcases hc with ⟨hq,hv'⟩ | ⟨rfl,hv'⟩
  · apply two (by linarith) (fit1087 q hq) hd hm hr
    intro X Y hx hy hy'
    rw [cutoff,Nat.cast_sub hr,times,ite_eq_right (by linarith : q ≠ 625),one_mul]
    linarith only [hn.1,hn.2,he.1,hg.2,hx,hy',h,h2,mul_le_mul_of_nonneg_right hv' h]
  · apply two (by norm_num) fitFive hd hm hr
    intro X Y hx hy hy'
    rw [cutoff,Nat.cast_sub hr,times,ite_eq_left rfl,Nat.cast_mul]
    norm_num only [Nat.cast_ofNat]
    linarith only [hn.1,hn.2,he.1,hg.2,hx,hy',h,h2,mul_le_mul_of_nonneg_right hv' h]

lemma logSix (hq : 625 ≤ q) : 6 ≤ Real.log q := by
  apply (Real.le_log_iff_exp_le (by linarith : 0 < q)).mpr
  have h : Real.exp 1 ≤ 11/4 := by linarith [Real.exp_one_lt_d9]
  rw [show (6:ℝ) = (6:ℕ)*1 by norm_num, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le h 6).trans (by norm_num; linarith)

lemma absorb (hq : 625 ≤ q) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*((n:ℝ)+1)*q^(1-(1/20000:ℝ)*↑(times q * n)) ≤
      Real.exp (-(n:ℝ) * exponent q) / 2 := by
  have hq0 : 0 < q := by linarith
  let s := Real.log q * (times q:ℝ) / 20000 - exponent q
  have hs : 0 < s := by
    unfold s times exponent
    split <;> push_cast <;> linarith [logSix hq]
  let z := Real.exp (-s)
  have hz : |z| < 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs)
  have hz₁ := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hz
  have hz₂ := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hz
  have ht : Tendsto (fun n : ℕ => C*q*(((n:ℝ)+1)*z^n)) atTop (nhds 0) := by
    simpa only [pow_one,add_mul,one_mul,add_zero,mul_zero] using
      (hz₁.add hz₂).const_mul (C*q)
  filter_upwards [ht.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn
  change C*q*(((n:ℝ)+1)*z^n) ≤ 1/2 at hn
  have he : q^(1-(1/20000:ℝ)*↑(times q * n)) =
      q*z^n*Real.exp (-(n:ℝ)*exponent q) := by
    rw [Real.rpow_def_of_pos hq0,show z^n = Real.exp ((n:ℝ)* -s) from
      (Real.exp_nat_mul _ _).symm,mul_assoc,← Real.exp_add, Nat.cast_mul]
    conv_rhs => lhs; rw [← Real.exp_log hq0]
    rw [← Real.exp_add]
    congr 1
    unfold s
    ring
  rw [he]
  convert mul_le_mul_of_nonneg_right hn (Real.exp_pos (-(n:ℝ)*exponent q)).le using 1 <;> ring

lemma margin (hq : 625 ≤ q) :
    ∀ᶠ n : ℕ in atTop, ∀ r d m, window q n r d m →
      fluctuation q r m d / q^(r-m) ≤ Real.exp (-(n:ℝ)*exponent q)/2 := by
  have hq0 : 0 < q := by linarith
  filter_upwards [absorb hq (6*(1+Real.sqrt q))] with n hn
  intro r d m hw
  have hg := hw.bound
  have hdim := hw.dims
  have hdr : d ≤ r := hw.2.2.1.le.trans hw.2.1
  have h₁ : firstConstant r m d ≤ (d+1:ℝ)*q^cutoff r m (times q * n) := first hg
  have h₂ : secondConstant r m d ≤ q^cutoff r m (times q * n) := second hdr hg
  obtain ⟨_,_,_,u,v,_,h,_,_⟩ := hw
  have hdn : (d:ℝ)+1 ≤ 3*((n:ℝ)+1) := by
    linarith [(abs_le.mp h).2, Nat.cast_nonneg (α := ℝ) n, (Nat.cast_le.mpr hdr : (d:ℝ) ≤ r)]
  have hr1 : 1 ≤ 3*((n:ℝ)+1) := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  let z := q^cutoff r m (times q * n)
  have hz : 0 ≤ z := by unfold z; positivity
  have hbin : binomial r m d ≤ z := by
    have h' := hg d 2 le_rfl le_rfl (by decide)
    rw [Nat.sub_add_cancel hdr] at h'
    exact h'
  have h₃ : max (firstConstant r m d) (binomial r m d) + secondConstant r m d * Real.sqrt q ≤
      3*((n:ℝ)+1)*z*(1+Real.sqrt q) := by
    rw [mul_add,mul_one]
    have hh := le_mul_of_one_le_left hz hr1
    exact add_le_add (max_le (h₁.trans (mul_le_mul_of_nonneg_right hdn hz)) (hbin.trans hh))
      (mul_le_mul_of_nonneg_right (h₂.trans hh) (Real.sqrt_nonneg _))
  apply le_trans _ hn
  rw [fluctuation]
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 2))
      (by positivity : (0:ℝ) ≤ q^(((r-m:ℕ):ℝ)/2))) (by positivity))
  have he : z*q^(((r-m:ℕ):ℝ)/2)/q^(r-m) = q^(1-(1/20000:ℝ)*↑(times q * n)) := by
    rw [show z = _ from (rfl : z = q^cutoff r m (times q * n)),← Real.rpow_add hq0,
      ← Real.rpow_natCast,← Real.rpow_sub hq0]
    congr 1
    unfold cutoff
    ring
  rw [← he]
  exact le_of_eq (by ring)

end Fruit
end
end

/- Arithmetic -/
section
open Finset Polynomial
open scoped Classical
noncomputable section
namespace Fruit
open OddMonic10

variable {K : Type} [Field K] [Fintype K]

def monics (K : Type) [Field K] [Fintype K] (n : ℕ) :=
  (univ : Finset (Fin n → K)).image M

lemma mem_monics {X : K[X]} {n : ℕ} :
    X ∈ monics K n ↔ X.Monic ∧ X.natDegree = n := by
  constructor
  · rintro hx
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    exact spec x
  · rintro ⟨hp,hd⟩
    exact mem_image.mpr ⟨OddMonic10.read n X,mem_univ _,recover hp hd⟩

lemma sum_monics {A : Type} [AddCommMonoid A] (n : ℕ) (w : K[X] → A) :
    ∑ X ∈ monics K n, w X = ∑ x : Fin n → K, w (M x) := by
  unfold monics
  exact sum_image (fun _ _ _ _ h => minj h)

def mob (P : K[X]) : ℝ :=
  if Squarefree P then
    (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors P).card else 0

omit [Fintype K] in
lemma mob_eq (P : K[X]) : mob P = (UniqueFactorizationMonoid.moebius P : ℝ) := by
  simp [mob,UniqueFactorizationMonoid.moebius,UniqueFactorizationMonoid.normalizedFactors]

def mark (d : ℕ) (Y : K[X]) : ℝ :=
  ∑ J ∈ (monics K d).filter (fun J => J ∣ Y), mob (Y / J)

def vectorMark (r d : ℕ) (Y : K[X]) : ℝ :=
  ∑ x : Fin (r-d) → K,
    if M x ∣ Y then (UniqueFactorizationMonoid.moebius (M x) : ℝ) else 0

lemma quot {r d : ℕ} {Y J : K[X]} (hy : Y ∈ monics K r) (hj : J ∈ monics K d)
    (hd : J ∣ Y) :
    Y / J ∈ monics K (r-d) ∧ Y / J ∣ Y ∧ Y / (Y / J) = J := by
  obtain ⟨hy₁,hy₂⟩ := mem_monics.mp hy
  obtain ⟨hj₁,hj₂⟩ := mem_monics.mp hj
  obtain ⟨P,he⟩ := hd
  have hp := hj₁.of_mul_monic_left (he ▸ hy₁)
  have hdiv : Y / J = P := (EuclideanDomain.eq_div_of_mul_eq_right hj₁.ne_zero he.symm).symm
  rw [hdiv]
  refine ⟨mem_monics.mpr ⟨hp,?_⟩, he.symm ▸ dvd_mul_left P J, ?_⟩
  · rw [he,hj₁.natDegree_mul hp,hj₂] at hy₂
    omega
  · exact (EuclideanDomain.eq_div_of_mul_eq_left hp.ne_zero he.symm).symm

lemma mark_eq {r d : ℕ} {Y : K[X]} (hy : Y ∈ monics K r) (hdr : d ≤ r) :
    mark d Y = vectorMark r d Y := by
  have h : mark d Y = ∑ C ∈ (monics K (r-d)).filter (fun C => C ∣ Y), mob C := by
    refine sum_bij (fun J _ => Y/J) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro J hJ
      obtain ⟨hj,hd⟩ := mem_filter.mp hJ
      have hh := quot hy hj hd
      exact mem_filter.mpr ⟨hh.1,hh.2.1⟩
    · intro J hJ L hL e
      obtain ⟨hj,hd⟩ := mem_filter.mp hJ
      obtain ⟨hl,he⟩ := mem_filter.mp hL
      exact (quot hy hj hd).2.2.symm.trans
        ((congrArg (fun x => Y / x) e).trans (quot hy hl he).2.2)
    · intro C hC
      obtain ⟨hc,hd⟩ := mem_filter.mp hC
      obtain ⟨ht,ha,hb⟩ := quot hy hc hd
      rw [Nat.sub_sub_self hdr] at ht
      exact ⟨Y/C,mem_filter.mpr ⟨ht,ha⟩,hb⟩
  rw [h,sum_filter,sum_monics]
  simp only [mob_eq,vectorMark]

def ap (r d : ℕ) (g a : K[X]) : ℝ :=
  ∑ Y ∈ (monics K r).filter (fun Y => g ∣ Y - a), mark d Y

def weighted (r d : ℕ) (g a : K[X]) : ℝ :=
  ∑ c : Fin (r-d) → K, ∑ b : Fin d → K,
    if g ∣ M c * M b - a then (UniqueFactorizationMonoid.moebius (M c) : ℝ) else 0

def mean (r m d : ℕ) (g : K[X]) : ℝ :=
  let phi := ((univ : Finset (Fin m → K)).filter (fun x => IsCoprime (V x) g)).card
  (∑ x : Fin r → K, if IsCoprime (M x) g then vectorMark r d (M x) else 0) / (phi : ℝ)

lemma ap_eq {r d : ℕ} (ho : Odd (Fintype.card K)) (hd : d ≤ r) (g a : K[X]) :
    ap r d g a = weighted r d g a := by
  let w := fun Y : K[X] => if g ∣ Y - a then (1 : ℝ) else 0
  have hw := Conjectures.TwinPrimes.OddmarkWeightedProducts K ho r d w hd
  change (∑ x : Fin r → K, vectorMark r d (M x) * w (M x)) = _ at hw
  simp only [w,mul_ite,mul_one,mul_zero] at hw
  rw [ap,sum_filter,sum_monics]
  refine Eq.trans ?_ hw
  refine sum_congr rfl fun x _ => ?_
  rw [mark_eq (mem_monics.mpr (spec x)) hd]

end Fruit
end
end

/- Transfer -/
section
open Filter Finset Polynomial
open scoped Classical
noncomputable section
namespace Fruit
variable {K : Type} [Field K] [Fintype K]

def mass (K : Type) [Field K] [Fintype K] (r : ℕ) : ℝ :=
  let box := (range (2*r+1)).biUnion (monics K)
  let A := box.sup (fun T => (box.filter (fun L => L ∣ T^L.natDegree)).card)
  let B := box.sup (fun T => (box.filter (fun L => L ∣ T)).card)
  ((1+A : ℕ) : ℝ) * ((1+B : ℕ) : ℝ)

lemma mass_one (K : Type) [Field K] [Fintype K] (r : ℕ) : 1 ≤ mass K r := by
  unfold mass
  dsimp only
  exact one_le_mul_of_one_le_of_one_le
    (Nat.one_le_cast.mpr (Nat.le_add_right _ _))
    (Nat.one_le_cast.mpr (Nat.le_add_right _ _))

def q (K : Type) [Fintype K] : ℝ := Fintype.card K

omit [Field K] in
lemma q_lower (hc : 1087 ≤ Fintype.card K ∨ Fintype.card K = 625) : 625 ≤ q K := by
  unfold q
  exact_mod_cast (show 625 ≤ Fintype.card K by omega)

lemma mean_bound (ho : Odd (Fintype.card K))
    (hc : 1087 ≤ Fintype.card K ∨ Fintype.card K = 625) :
    ∀ᶠ n : ℕ in atTop, ∀ r d m, window (q K) n r d m → ∀ g ∈ monics K m,
      Squarefree g → |mean r m d g| / (q K)^(r-m) ≤ Real.exp (-(n:ℝ)*exponent (q K)) / 2 := by
  have hm := Conjectures.TwinPrimes.OddtwinCoprimeMeanDecay K ho hc 1 0 (1/2)
    (by norm_num) (by norm_num)
  obtain ⟨R,hR⟩ := eventually_atTop.1 hm
  have hq := q_lower hc
  have hq0 : 0 < q K := by linarith
  filter_upwards [eventually_ge_atTop (2*R)] with n hn
  intro r d m hw g hg hs
  obtain ⟨hp,hd⟩ := mem_monics.mp hg
  obtain ⟨h₁,h₂,_,_⟩ := hw.dims
  have hm2 := hw.1
  have hmr := hw.2.1
  have hx := hR r (by omega) r m d g (by omega) le_rfl (by omega) hm2 hmr h₂ hp hs hd
  change 1*((r:ℝ)+1)^0*(q K)^((1/100:ℝ)*r)*mass K r *
    (|mean r m d g| / (q K)^(r-m)) ≤ 1/2 at hx
  rw [pow_zero,one_mul,one_mul] at hx
  have hscale : Real.exp ((n:ℝ)*exponent (q K)) ≤
      (q K)^((1/100:ℝ)*r)*mass K r := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (mass_one K r))
    rw [Real.rpow_def_of_pos hq0]
    apply Real.exp_le_exp.mpr
    have e : exponent (q K) ≤ 1/100 := by unfold exponent; split <;> norm_num
    have h₃ : (n:ℝ) ≤ 2*r := by exact_mod_cast h₁
    linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_right (logSix hq) (Nat.cast_nonneg r)]
  have he := (mul_le_mul_of_nonneg_right hscale
    (by positivity : 0 ≤ |mean r m d g| / (q K)^(r-m))).trans hx
  rw [neg_mul,Real.exp_neg,inv_eq_one_div,div_right_comm]
  exact (le_div_iff₀' (Real.exp_pos _)).mpr he

def shortBound (K : Type) [Field K] [Fintype K] : Prop :=
  ∀ r m d : ℕ, 2 ≤ m → m < r → 0 < d → d < m →
    ∀ g ∈ monics K m, Squarefree g → ∀ a : K[X], IsCoprime a g → a.natDegree < m →
      |weighted r d g a - mean r m d g| ≤ fluctuation (q K) r m d

lemma change_residue (r d : ℕ) {g a b : K[X]} (h : g ∣ b-a) :
    ap r d g b = ap r d g a := by
  unfold ap
  have e (Y : K[X]) : g ∣ Y-b ↔ g ∣ Y-a := by
    rw [show Y-a = (Y-b)+(b-a) by ring]
    exact (dvd_add_left h).symm
  simp only [e]

lemma transfer (ho : Odd (Fintype.card K))
    (hc : 1087 ≤ Fintype.card K ∨ Fintype.card K = 625) (H : shortBound K) :
    ∀ᶠ n : ℕ in atTop, ∀ r d m, window (q K) n r d m →
      ∀ g ∈ monics K m, Squarefree g → ∀ a : K[X], IsCoprime a g →
        |ap r d g a| ≤ (q K)^(r-m)*Real.exp (-(n:ℝ)*exponent (q K)) := by
  have hq := q_lower hc
  have hq0 : 0 < q K := by linarith
  filter_upwards [mean_bound ho hc,margin hq] with n hmean hmargin
  intro r d m hw g hg hs a ha
  obtain ⟨hp,hd⟩ := mem_monics.mp hg
  have hm := hw.1
  have he := hw.2.2.1
  obtain ⟨_,_,hed,hr⟩ := hw.dims
  have hne : g ≠ 1 := by intro e; rw [e,natDegree_one] at hd; omega
  have hdeg : (a %ₘ g).natDegree < m := (natDegree_modByMonic_lt a hp hne).trans_eq hd
  have hres : g ∣ a - (a %ₘ g) := by
    rw [modByMonic_eq_sub_mul_div,sub_sub_cancel]
    exact dvd_mul_right _ _
  have hcop : IsCoprime (a %ₘ g) g := by
    obtain ⟨x,y,h⟩ := ha
    refine ⟨x,y+x*(a /ₘ g),?_⟩
    rw [modByMonic_eq_sub_mul_div]
    linear_combination h
  have ha' : |ap r d g a - mean r m d g| ≤ fluctuation (q K) r m d := by
    rw [change_residue r d hres, ap_eq ho (he.trans hr).le]
    exact H r m d hm hr hed he g hg hs _ hcop hdeg
  have hf := (div_le_div_of_nonneg_right ha'
    (by positivity : 0 ≤ (q K)^(r-m))).trans (hmargin r d m hw)
  apply (div_le_iff₀' (by positivity : 0 < (q K)^(r-m))).mp
  calc
    _ ≤ (|ap r d g a - mean r m d g| + |mean r m d g|) / (q K)^(r-m) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa only [sub_add_cancel] using
        abs_add_le (ap r d g a - mean r m d g) (mean r m d g)
    _ ≤ _ := by rw [add_div]; linarith [hmean r d m hw g hg hs]

end Fruit
end
end

/- Rows -/
section
open Finset Polynomial
open scoped Classical
noncomputable section
namespace Fruit
open OddTwin

variable {K : Type} [Field K] [Fintype K] {n m c d : ℕ} {τ : ℝ}

def onWindow (K : Type) [Field K] [Fintype K] (τ : ℝ) (n : ℕ) : Prop :=
  ∀ r d m, nearby τ (q K) n r d m →
    ∀ g ∈ monics K m, Squarefree g → ∀ a : K[X], IsCoprime a g →
      |ap r d g a| ≤ (q K)^(r-m)*Real.exp (-(n:ℝ)*exponent (q K))

def monicEquiv (K : Type) [Field K] (d : ℕ) : (Fin d → K) ≃ OddTwin.M K d where
  toFun x := ⟨OddMonic10.M x,OddMonic10.spec x⟩
  invFun P := OddMonic10.read d P.val
  left_inv x := OddMonic10.minj (OddMonic10.recover (OddMonic10.spec x).1 (OddMonic10.spec x).2)
  right_inv P := Subtype.ext (OddMonic10.recover P.2.1 P.2.2)

omit [Fintype K] in
lemma coprime_of_product {g h U V : K[X]} (hh : IsCoprime h g)
    (hd : g ∣ U * V - h) : IsCoprime U g := by
  obtain ⟨x,y,he⟩ := hh
  obtain ⟨z,hz⟩ := hd
  exact ⟨x*V,y-x*z,by linear_combination he+x*hz⟩

omit [Fintype K] in
lemma progression_class {g h U : K[X]} (hh : IsCoprime h g) (hc : IsCoprime U g) :
    ∃ a : K[X], IsCoprime a g ∧ ∀ Y : K[X], g ∣ U * Y - h ↔ g ∣ Y - a := by
  obtain ⟨x,y,he⟩ := hc
  have hm : g ∣ (x*h)*U - h := ⟨-(y*h),by linear_combination h*he⟩
  refine ⟨x*h,coprime_of_product hh hm,fun Y => ⟨?_,?_⟩⟩
  · rintro ⟨b,hb⟩
    exact ⟨b*x+y*Y,by linear_combination x*hb-Y*he⟩
  · rintro ⟨b,hb⟩
    exact ⟨U*b-y*h,by linear_combination U*hb+h*he⟩

def row (c d : ℕ) (g T h : K[X]) : ℂ :=
  ∑ C' : M K c, (moebius K C'.val : ℂ) *
    ∑ J : M K d, if g ∣ T * J.val * C'.val - h then (1 : ℂ) else 0

lemma row_eq (ho : Odd (Fintype.card K)) (c d : ℕ) (g T h a : K[X])
    (ha : ∀ Y : K[X], g ∣ T * Y - h ↔ g ∣ Y - a) :
    row c d g T h = (ap (d+c) d g a : ℂ) := by
  rw [ap_eq ho (by omega),weighted,Nat.add_sub_cancel_left]
  unfold row
  rw [← Equiv.sum_comp (monicEquiv K c)]
  push_cast
  refine sum_congr rfl fun C' _ => ?_
  rw [← Equiv.sum_comp (monicEquiv K d),mul_sum]
  refine sum_congr rfl fun J _ => ?_
  have e : g ∣ T * (monicEquiv K d J).val * (monicEquiv K c C').val - h ↔
      g ∣ OddMonic10.M C' * OddMonic10.M J - a := by
    rw [mul_assoc T, mul_comm (monicEquiv K d J).val]
    exact ha _
  by_cases hx : g ∣ OddMonic10.M C' * OddMonic10.M J - a
  · rw [ite_eq_left (e.mpr hx),ite_eq_left hx,mul_one]
    simp [monicEquiv,moebius]
  · rw [ite_eq_right (mt e.mp hx),ite_eq_right hx,mul_zero,Complex.ofReal_zero]

lemma row_bound (ho : Odd (Fintype.card K)) (hp : onWindow K τ n)
    (hw : nearby τ (q K) n (d+c) d m) {g T h : K[X]} (hg : g ∈ monics K m)
    (hsq : Squarefree g) (hh : IsCoprime h g) :
    ‖row c d g T h‖ ≤ (q K)^(d+c-m)*Real.exp (-(n:ℝ)*exponent (q K)) := by
  have hq0 : 0 < q K := Nat.cast_pos.mpr Fintype.card_pos
  by_cases ht : IsCoprime T g
  · obtain ⟨a,hc,ha⟩ := progression_class hh ht
    rw [row_eq ho c d g T h a ha,Complex.norm_real,Real.norm_eq_abs]
    exact hp _ _ _ hw g hg hsq a hc
  · have no (J C' : K[X]) : ¬ g ∣ T * J * C' - h := by
      rw [mul_assoc]
      exact fun he => ht (coprime_of_product hh he)
    simp only [row,no,↓reduceIte,sum_const_zero,mul_zero,norm_zero]
    positivity

lemma packet (ho : Odd (Fintype.card K)) (hp : onWindow K τ n)
    (hw : nearby τ (q K) n (d+c) d m) (T h : K[X])
    {Qset : Finset (M K m)} {w : M K m → ℂ}
    (hsq : ∀ Q ∈ Qset, Squarefree Q.val) (hh : ∀ Q ∈ Qset, IsCoprime h Q.val)
    (hw₁ : ∀ Q ∈ Qset, ‖w Q‖ ≤ 1) :
    ‖∑ Q ∈ Qset, w Q * row c d Q.val T h‖ ≤
      (q K)^(d+c)*Real.exp (-(n:ℝ)*exponent (q K)) := by
  have hq0 : 0 < q K := Nat.cast_pos.mpr Fintype.card_pos
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _Q ∈ Qset, (q K)^(d+c-m)*Real.exp (-(n:ℝ)*exponent (q K)) := by
      apply sum_le_sum
      intro Q hQ
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw₁ Q hQ)).trans
        (row_bound ho hp hw (mem_monics.mpr Q.2) (hsq Q hQ) (hh Q hQ))
    _ ≤ q K ^ m * ((q K)^(d+c-m)*Real.exp (-(n:ℝ)*exponent (q K))) := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold q
      exact_mod_cast (card_le_univ Qset).trans_eq (card_M K m)
    _ = _ := by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hw.2.1]

end Fruit
end
end

/- SieveRows -/
section
open Finset Polynomial
open scoped Classical
noncomputable section
namespace Fruit
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure

variable {K : Type} [Field K] [Fintype K] {n m d c s cut : ℕ} {τ : ℝ}

lemma remove_guard (c d : ℕ) {D : K[X]} (hD : D.Monic) (T h Q : K[X]) :
    (∑ C' : M K c, (if IsCoprime C'.val D then (moebius K C'.val : ℂ) else 0) *
        ∑ J : M K d, if Q ∣ T * J.val * C'.val - h then (1 : ℂ) else 0) =
    ∑ s ∈ range (c+1), ∑ L ∈ (univ : Finset (M K s)).filter (fun L => isSmooth D L.val),
      row (c-s) d Q (T*L.val) h := by
  let W := fun Y : K[X] => ∑ J : M K d, if Q ∣ T * J.val * Y - h then (1 : ℂ) else 0
  have e (Y : M K c) : (if IsCoprime Y.val D then (moebius K Y.val : ℂ) else 0) =
      coprimeMoebiusM D Y.val := by
    simp only [coprimeMoebiusM, Y.2.1, true_and]
  simp_rw [e]
  change (∑ C' : M K c, coprimeMoebiusM D C'.val * W C'.val) = _
  rw [coprimeMoebiusM_eq_dirConv_smoothInd_moebiusM hD.ne_zero,
    sum_M_dirConv_mul c (smoothInd D) (moebiusM (F:=K) (R:=ℂ)) W]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun L _ => ?_
  by_cases hl : isSmooth D L.val
  · rw [ite_eq_left hl]
    refine sum_congr rfl fun C' _ => ?_
    simp only [smoothInd,moebiusM,hl,C'.2.1,↓reduceIte,one_mul,W]
    congr 1
    refine sum_congr rfl fun J _ => ?_
    rw [show T*J.val*(L.val*C'.val) = T*L.val*J.val*C'.val by ring]
  · simp [hl,smoothInd]

omit [Fintype K] in
lemma mob_norm (P : K[X]) : ‖(moebius K P : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree P
  · simp [moebius,h.moebius_eq]
  · simp [moebius,UniqueFactorizationMonoid.moebius,h]

lemma norm_sum_monic {d : ℕ} {f : M K d → ℂ} {B : ℝ} (hf : ∀ z, ‖f z‖ ≤ B) :
    ‖∑ z, f z‖ ≤ B * q K ^ d := by
  refine (norm_sum_le _ _).trans ?_
  apply (sum_le_sum (fun z _ => hf z)).trans
  rw [sum_const,card_univ,card_M,nsmul_eq_mul,Nat.cast_pow,mul_comm]
  exact le_rfl

lemma packet_long {T h : K[X]} {Qset : Finset (M K m)} {w : M K m → ℂ}
    (hw : ∀ Q ∈ Qset, ‖w Q‖ ≤ 1) {B : ℝ}
    (hdiv : ∀ Y : K[X], Y ≠ 0 → Y.natDegree ≤ n →
       ((monicDivisors Y).card : ℝ) ≤ B)
    (hdeg : ∀ (J : M K d) (C' : M K c),
      T*J.val*C'.val-h ≠ 0 ∧ (T*J.val*C'.val-h).natDegree ≤ n)
    (hs : s ≤ c) (L : M K s) :
    ‖∑ Q ∈ Qset, w Q * row (c-s) d Q.val (T*L.val) h‖ ≤ B*q K^(d+(c-s)) := by
  simp only [row,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm,pow_add,← mul_assoc]
  apply norm_sum_monic
  intro C'
  rw [sum_comm]
  apply norm_sum_monic
  intro J
  let Y := T*L.val*J.val*C'.val-h
  have hy : Y ≠ 0 ∧ Y.natDegree ≤ n := by
    have he := hdeg J ⟨L.val*C'.val,L.2.1.mul C'.2.1,by
      rw [L.2.1.natDegree_mul C'.2.1,L.2.2,C'.2.2,Nat.add_sub_of_le hs]⟩
    dsimp only at he
    rw [show T*J.val*(L.val*C'.val) = T*L.val*J.val*C'.val by ring] at he
    exact he
  rw [← sum_filter]
  refine (norm_sum_le _ _).trans ?_
  have hc : (Qset.filter (fun Q => Q.val ∣ Y)).card ≤ (monicDivisors Y).card := by
    refine card_le_card_of_injOn Subtype.val (fun Q hQ => ?_) (fun _ _ _ _ e => Subtype.ext e)
    exact (mem_monicDivisors_iff hy.1).mpr ⟨Q.2.1,(mem_filter.mp hQ).2⟩
  apply le_trans _ (hdiv Y hy.1 hy.2)
  apply le_trans _ (Nat.cast_le.mpr hc)
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    (sum_le_sum (s:=Qset.filter (fun Q => Q.val ∣ Y)) (f:=fun Q => ‖w Q * (moebius K C'.val : ℂ)‖)
      (g:=fun _ => (1:ℝ)) (fun Q hQ => by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (mob_norm _)).trans
          (hw Q (mem_filter.mp hQ).1)))

lemma packet_bound {T h : K[X]} {Qset : Finset (M K m)} {w : M K m → ℂ}
    (ho : Odd (Fintype.card K)) (hp : onWindow K τ n)
    (hsq : ∀ Q ∈ Qset, Squarefree Q.val) (hh : ∀ Q ∈ Qset, IsCoprime h Q.val)
    (hw : ∀ Q ∈ Qset, ‖w Q‖ ≤ 1) {B : ℝ} (hB : 1 ≤ B)
    (hdiv : ∀ Y : K[X], Y ≠ 0 → Y.natDegree ≤ n →
       ((monicDivisors Y).card : ℝ) ≤ B)
    (hdeg : ∀ (J : M K d) (C' : M K c),
      T*J.val*C'.val-h ≠ 0 ∧ (T*J.val*C'.val-h).natDegree ≤ n)
    (hwindow : ∀ j ≤ cut, nearby τ (q K) n (d+(c-j)) d m)
    (hsave : q K ^ cut * Real.exp (-(n:ℝ)*exponent (q K)) ≤ 1)
    (hs : s ≤ c) (L : M K s) :
    ‖∑ Q ∈ Qset, w Q * row (c-s) d Q.val (T*L.val) h‖ ≤
      B*q K^((d+c:ℤ)-(cut:ℤ)) := by
  have hq : 1 ≤ q K := Nat.one_le_cast.mpr Fintype.card_pos
  have hq0 := zero_lt_one.trans_le hq
  by_cases hsc : s ≤ cut
  · apply (packet ho hp (hwindow s hsc) (T*L.val) h hsq hh hw).trans
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hB)
    rw [zpow_sub₀ hq0.ne',← Int.natCast_add,zpow_natCast,zpow_natCast,le_div_iff₀ (by positivity)]
    rw [mul_assoc,mul_comm (Real.exp _)]
    exact (mul_le_of_le_one_right (by positivity) hsave).trans
      (pow_le_pow_right₀ hq (by omega))
  · apply (packet_long hw hdiv hdeg hs L).trans
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ hq (by omega)

lemma factors {ε : ℝ} (hε : 0 < ε) (K : Type) [Field K] [Fintype K] :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∃ B A : ℝ, 1 ≤ B ∧ 0 < A ∧
      A*B ≤ C * q K^(ε*(n:ℝ)) ∧
      (∀ Y : K[X], Y ≠ 0 → Y.natDegree ≤ n → ((monicDivisors Y).card : ℝ) ≤ B) ∧
      (∀ D : K[X], D.Monic → D.natDegree ≤ n → ∀ s ≤ n, (smoothCount D s : ℝ) ≤ A) := by
  obtain ⟨C₁,hC₁,h₁⟩ := card_monicDivisors_le_rpow (F:=K) (show 0 < ε/3 by positivity)
  obtain ⟨C₂,hC₂,h₂⟩ := smoothCount_le_rpow (F:=K) (show 0 < ε/3 by positivity)
  have hq : 1 ≤ q K := Nat.one_le_cast.mpr Fintype.card_pos
  have hq0 := zero_lt_one.trans_le hq
  refine ⟨C₂*(C₁+1),by positivity,fun n =>
    ⟨(C₁+1)*q K^(ε/3*n),C₂*q K^(ε/3*(2*n:ℝ)),?_,by positivity,?_,?_,?_⟩⟩
  · exact one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_rpow hq (by positivity))
  · rw [mul_mul_mul_comm,← Real.rpow_add hq0,show ε/3*(2*n:ℝ)+ε/3*n=ε*n by ring]
  · intro Y hY he
    apply (h₁ Y hY).trans
    exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hq
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) (by positivity))) (by positivity) (by positivity)
  · intro D hd hdn s hs
    apply (h₂ D hd.ne_zero s).trans
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (show s+D.natDegree ≤ 2*n by omega))
        (by positivity))) hC₂.le

set_option maxHeartbeats 1300000 in
theorem signed_triple {ε : ℝ} (hε : 0 < ε) (K : Type) [Field K] [Fintype K] :
    ∃ C : ℝ, 0 < C ∧ ∀ {n m d c cut : ℕ},
      Odd (Fintype.card K) → onWindow K τ n → c ≤ n →
      (∀ j ≤ cut, nearby τ (q K) n (d+(c-j)) d m) →
      q K ^ cut * Real.exp (-(n:ℝ)*exponent (q K)) ≤ 1 →
      ∀ {D T h : K[X]}, D.Monic → D.natDegree ≤ n →
      ∀ {Qset : Finset (M K m)} {w : M K m → ℂ},
      (∀ Q ∈ Qset, Squarefree Q.val) → (∀ Q ∈ Qset, IsCoprime h Q.val) →
      (∀ Q ∈ Qset, ‖w Q‖ ≤ 1) →
      (∀ (J : M K d) (C' : M K c), T * J.val * C'.val - h ≠ 0 ∧
        (T * J.val * C'.val - h).natDegree ≤ n) →
      ‖∑ Q ∈ Qset, w Q * ∑ C' : M K c,
        (if IsCoprime C'.val D then (moebius K C'.val : ℂ) else 0) *
          ∑ J : M K d, if Q.val ∣ T * J.val * C'.val - h then (1 : ℂ) else 0‖ ≤
        C * ((n:ℝ)+1) * q K^(ε*(n:ℝ)) * q K^((d+c:ℤ)-(cut:ℤ)) := by
  obtain ⟨C,hC,haux⟩ := factors hε K
  refine ⟨C,hC,?_⟩
  intro n m d c cut ho hp hc hwin hsave D T h hD hDn Qset w hsq hh hw hdeg
  obtain ⟨B,A,hB,hA,hAB,hdiv,hsm⟩ := haux n
  have hq0 : 0 < q K := Nat.cast_pos.mpr Fintype.card_pos
  simp_rw [remove_guard c d hD T h,mul_sum]
  rw [sum_comm]
  let e := q K^((d+c:ℤ)-(cut:ℤ))
  have he : 0 < e := by unfold e; positivity
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _s ∈ range (c+1), A*(B*e) := by
      apply sum_le_sum
      intro s hs
      have hsc := Nat.le_of_lt_succ (mem_range.mp hs)
      rw [sum_comm]
      refine (norm_sum_le _ _).trans ?_
      apply (sum_le_card_nsmul _ _ _ (fun L _ =>
        packet_bound ho hp hsq hh hw hB hdiv hdeg hwin hsave hsc L)).trans
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hsm D hD hDn s (hsc.trans hc))
        (mul_nonneg (by linarith) he.le)
    _ = ((c:ℝ)+1) * (A*B) * e := by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; ring
    _ ≤ ((n:ℝ)+1) * (C*q K^(ε*(n:ℝ))) * e := by
      have hB0 : 0 < B := by linarith
      gcongr
    _ = _ := by unfold e; ring

end Fruit
end
end

/- Offsets -/
section
open Finset
noncomputable section
namespace Fruit

def offsets (τ q : ℝ) (n x y D S : ℕ) : Prop :=
  ∀ j k w s : ℕ, j ≤ D → k ≤ D → w ≤ D → s ≤ S →
    nearby τ q n ((y-j) + (n-y-k-s)) (y-j) (n-x+w)

lemma box_region {q u U v W : ℝ} (hu : 1/3 ≤ u) (huv : U ≤ v)
    (hw : W ≤ 4*u-1) (h5 : 5*W+2*U ≤ 3)
    (hq : (1087 ≤ q ∧ 3/8 ≤ v) ∨ (q = 625 ∧ 1 ≤ 5*v-3*U))
    {n x y : ℕ} (hn : 0 < n)
    (hx : v*n ≤ (x:ℝ)) (hx' : (x:ℝ) ≤ W*n)
    (hy : u*n ≤ (y:ℝ)) (hy' : (y:ℝ) ≤ U*n) :
    region q ((y:ℝ)/n) ((x:ℝ)/n) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have a := (le_div_iff₀ hn').mpr hx
  have b := (div_le_iff₀ hn').mpr hx'
  have c := (le_div_iff₀ hn').mpr hy
  have d := (div_le_iff₀ hn').mpr hy'
  refine ⟨hu.trans c,d.trans (huv.trans a),by linarith,by linarith,?_⟩
  rcases hq with ⟨hr,hv⟩ | ⟨hr,hv⟩
  · exact .inl ⟨hr,hv.trans a⟩
  · exact .inr ⟨hr,by linarith⟩

lemma thicken {τ q : ℝ} {n x y D S : ℕ} (hn : 100 ≤ n) (hx : x ≤ n) (hy : y ≤ n)
    (hreg : region q ((y:ℝ)/n) ((x:ℝ)/n))
    (hd : 2 * (D:ℝ) + S ≤ 1/100000*n)
    (hτ : 2 * (D:ℝ) + S ≤ τ*n) : offsets τ q n x y D S := by
  intro j k w s hj hk hw hs
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hy₁ := mul_le_mul_of_nonneg_right hreg.1 hp.le
  have hxy := mul_le_mul_of_nonneg_right hreg.2.1 hp.le
  have hxy' := mul_le_mul_of_nonneg_right hreg.2.2.2.1 hp.le
  rw [div_mul_cancel₀ _ hp.ne'] at hy₁
  rw [div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp.ne'] at hxy
  rw [add_mul,mul_assoc,mul_assoc (2:ℝ),div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp.ne'] at hxy'
  have hj' : (j:ℝ) ≤ D := by exact_mod_cast hj
  have hk' : (k:ℝ) ≤ D := by exact_mod_cast hk
  have hw' : (w:ℝ) ≤ D := by exact_mod_cast hw
  have hs' : (s:ℝ) ≤ S := by exact_mod_cast hs
  have hd0 := Nat.cast_nonneg (α:=ℝ) D
  have hs0 := Nat.cast_nonneg (α:=ℝ) S
  have hw0 := Nat.cast_nonneg (α:=ℝ) w
  have hj0 := Nat.cast_nonneg (α:=ℝ) j
  have hk0 := Nat.cast_nonneg (α:=ℝ) k
  have hs1 := Nat.cast_nonneg (α:=ℝ) s
  have hjy : j ≤ y := by exact_mod_cast (show (j:ℝ) ≤ y by linarith)
  have hsum : y+k+s ≤ n := by exact_mod_cast (show (y:ℝ)+k+s ≤ n by linarith)
  let r := (y-j) + (n-y-k-s)
  let m := n-x+w
  have hr : (r:ℝ) = (n:ℝ)-j-k-s := by
    unfold r
    rw [Nat.cast_add,Nat.cast_sub hjy,Nat.cast_sub (by omega : s ≤ n-y-k),
      Nat.cast_sub (by omega : k ≤ n-y),Nat.cast_sub hy]
    ring
  have hm : (m:ℝ) = (n:ℝ)-x+w := by unfold m; rw [Nat.cast_add,Nat.cast_sub hx]
  have he := Nat.cast_sub (R:=ℝ) hjy
  refine ⟨?_,?_,?_,_,_,hreg,?_,?_,?_⟩
  · exact_mod_cast (show (2:ℝ) ≤ m by linarith)
  · exact_mod_cast (show (m:ℝ) ≤ r by linarith)
  · exact_mod_cast (show ((y-j:ℕ):ℝ) < m by linarith)
  · change |(r:ℝ)-n| ≤ _
    rw [abs_le]
    constructor <;> linarith
  · rw [div_mul_cancel₀ _ hp.ne',abs_le]
    constructor <;> linarith
  · change |(m:ℝ)-(1-(x:ℝ)/n)*n| ≤ _
    rw [sub_mul,div_mul_cancel₀ _ hp.ne',abs_le]
    constructor <;> linarith

def bandwidth (τ q : ℝ) : ℝ := min (min (1/1000000) τ) (exponent q / Real.log q)

lemma width_pos {τ q : ℝ} (hτ : 0 < τ) (hq : 1 < q) : 0 < bandwidth τ q := by
  apply lt_min (lt_min (by norm_num) hτ)
  exact div_pos (by unfold exponent; split <;> norm_num) (Real.log_pos hq)

lemma enough {τ q : ℝ} {n S : ℕ} (hτ : 0 < τ) (hq : 1 < q) (hs : (S:ℝ) ≤ bandwidth τ q/16*n) :
    q^S * Real.exp (-(n:ℝ)*exponent q) ≤ 1 := by
  have hlog := Real.log_pos hq
  have hd := width_pos hτ hq
  have hb := (le_div_iff₀ hlog).mp (min_le_right (min (1/1000000) τ) (exponent q / Real.log q))
  change bandwidth τ q * Real.log q ≤ exponent q at hb
  have hl : (S:ℝ) ≤ bandwidth τ q * n :=
    hs.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (zero_lt_one.trans hq),
      ← Real.exp_add,Real.exp_le_one_iff]
  linarith only [mul_le_mul_of_nonneg_left hl hlog.le,
    mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg n)]

end Fruit
end
end

/- Upper -/
section
/-
Copyright (c) 2026 Changlong Du and Contributors. All rights reserved.
Released under the MIT License. Adapted from DswFourMarginReflectionRectangle.Bridge02
for the Section 5 sieve and its progression estimate. See the accompanying license.
-/
open scoped BigOperators Classical Polynomial
open Polynomial Finset UniqueFactorizationMonoid
open OddTwin OddTwin.AsymmetricRough
open OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open Conjectures.Goldbach.DswProp26Sieve Conjectures.Goldbach.DswProp26Analytic
open Conjectures.Goldbach.DswProp26Bridge
namespace Fruit.Box
noncomputable section

variable {K : Type} [Field K] [Fintype K]

omit [Fintype K] in
private theorem squarefree_mul_of_isCoprime {A B : K[X]} (hA : Squarefree A) (hB : Squarefree B)
    (hcop : IsCoprime A B) : Squarefree (A * B) := by
  have hAne : A ≠ 0 := hA.ne_zero
  have hBne : B ≠ 0 := hB.ne_zero
  intro r hr
  by_contra hru
  have hrne : r ≠ 0 := fun h0 => mul_ne_zero hAne hBne (zero_dvd_iff.mp (by rw [h0, zero_mul] at hr; exact hr))
  obtain ⟨q, hqi, hqr⟩ := WfDvdMonoid.exists_irreducible_factor hru hrne
  have hqp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hqi
  have hq2 : q * q ∣ A * B := (mul_dvd_mul hqr hqr).trans hr
  rcases hqp.dvd_or_dvd ((dvd_mul_right q q).trans hq2) with hqA | hqB
  · have hqnd : ¬ q ∣ B := fun hqB => hqi.not_isUnit (hcop.isUnit_of_dvd' hqA hqB)
    have hcop_q2B : IsCoprime (q * q) B :=
      (hqi.coprime_iff_not_dvd.mpr hqnd).mul_left (hqi.coprime_iff_not_dvd.mpr hqnd)
    exact hqi.not_isUnit (hA q (hcop_q2B.dvd_of_dvd_mul_right hq2))
  · have hqnd : ¬ q ∣ A := fun hqA => hqi.not_isUnit (hcop.isUnit_of_dvd' hqA hqB)
    have hcop_q2A : IsCoprime (q * q) A :=
      (hqi.coprime_iff_not_dvd.mpr hqnd).mul_left (hqi.coprime_iff_not_dvd.mpr hqnd)
    exact hqi.not_isUnit (hB q (hcop_q2A.dvd_of_dvd_mul_left hq2))

omit [Fintype K] in
private theorem moebius_mul_coprime_split {D₀ C' : K[X]} (hD₀sq : Squarefree D₀) :
    (OddTwin.moebius K (D₀ * C') : ℂ) =
      (OddTwin.moebius K D₀ : ℂ) * (if IsCoprime C' D₀ then (OddTwin.moebius K C' : ℂ) else 0) := by
  by_cases hcop : IsCoprime C' D₀
  · rw [ite_eq_left hcop]
    by_cases hCsq : Squarefree C'
    · have hsq : Squarefree (D₀ * C') := squarefree_mul_of_isCoprime hD₀sq hCsq hcop.symm
      have hmul : OddTwin.moebius K (D₀ * C') = OddTwin.moebius K D₀ * OddTwin.moebius K C' := by
        unfold OddTwin.moebius
        rw [hsq.moebius_eq, hD₀sq.moebius_eq, hCsq.moebius_eq, ← pow_add]
        congr 1
        have hne1 : D₀ ≠ 0 := hD₀sq.ne_zero
        have hne2 : C' ≠ 0 := hCsq.ne_zero
        have hnf : ∀ f : K[X], (UniqueFactorizationMonoid.factors f).card =
            (UniqueFactorizationMonoid.normalizedFactors f).card := fun f => by
          simp [UniqueFactorizationMonoid.normalizedFactors]
        rw [hnf, hnf, hnf, UniqueFactorizationMonoid.normalizedFactors_mul hne1 hne2, Multiset.card_add]
      rw [hmul]; push_cast; rfl
    · have hnsq : ¬ Squarefree (D₀ * C') := fun h => hCsq (h.squarefree_of_dvd (dvd_mul_left C' D₀))
      simp [hCsq, hnsq, OddTwin.moebius, UniqueFactorizationMonoid.moebius]
  · rw [ite_eq_right hcop, mul_zero]
    have hnsq : ¬ Squarefree (D₀ * C') := by
      intro hsq
      apply hcop
      have hg_nu : IsUnit (EuclideanDomain.gcd C' D₀) := by
        have hgd : EuclideanDomain.gcd C' D₀ * EuclideanDomain.gcd C' D₀ ∣ D₀ * C' := by
          rw [mul_comm D₀ C']
          exact mul_dvd_mul (EuclideanDomain.gcd_dvd_left C' D₀) (EuclideanDomain.gcd_dvd_right C' D₀)
        exact hsq _ hgd
      obtain ⟨u, hu⟩ := hg_nu
      refine ⟨EuclideanDomain.gcdA C' D₀ * (u⁻¹ : K[X]ˣ), EuclideanDomain.gcdB C' D₀ * (u⁻¹ : K[X]ˣ), ?_⟩
      calc
        EuclideanDomain.gcdA C' D₀ * ↑u⁻¹ * C' + EuclideanDomain.gcdB C' D₀ * ↑u⁻¹ * D₀
          = (C' * EuclideanDomain.gcdA C' D₀ + D₀ * EuclideanDomain.gcdB C' D₀) * ↑u⁻¹ := by ring
        _ = EuclideanDomain.gcd C' D₀ * ↑u⁻¹ := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
        _ = ↑u * ↑u⁻¹ := by rw [hu]
        _ = 1 := u.mul_inv
    simp [hnsq, OddTwin.moebius, UniqueFactorizationMonoid.moebius]

set_option maxHeartbeats 4000000 in
theorem signed_upper {τ ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (hq : 3 ≤ Fintype.card K)
        {n y d₁ d₂ K_sieve D_max S_cut : ℕ}
        (_hd₁ : d₁ ≤ n) (_hd₂ : d₂ ≤ n)
        (_hDmax : Fintype.card K + (4 * K_sieve + 6) * y ≤ D_max)
        (_hD_d₁ : D_max ≤ d₁) (_hD_d₂ : D_max ≤ d₂) (_hD_c₀ : D_max ≤ n - d₂)
        (ho : Odd (Fintype.card K)) (hp : onWindow K τ n)
        (hoff : offsets τ (Fruit.q K) n d₁ d₂ D_max S_cut)
        (hsave : Fruit.q K ^ S_cut * Real.exp (-(n:ℝ)*exponent (Fruit.q K)) ≤ 1)
        {a : K} (_ha : a ≠ 0) {h : K[X]} (_hh : h - Polynomial.C (1 - a) * X ^ n ∈ dswV K n),
        let R₀ := n - d₁
        let c₀ := n - d₂
        ‖∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
            if A₀.val ∣ J.val * C.val - h then
              ((OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ)) *
                (eventUpperInd (F := K) y K_sieve (badAt h) (J, C) : ℂ)
            else 0‖ ≤
          C * ((n : ℝ) + 1) * (Fintype.card K : ℝ) ^ (ε₀ * (n : ℝ)) *
            (Fintype.card K : ℝ) ^ ((n + 3 * D_max : ℤ) - (S_cut : ℤ)) := by
  obtain ⟨Csig, hCsig, hsig⟩ := signed_triple (τ:=τ) hε₀ K
  refine ⟨2 * Csig, by positivity, ?_⟩
  intro hq n y d₁ d₂ K_sieve D_max S_cut hd₁ hd₂ hDmax hD_d₁ hD_d₂ hD_c₀
    ho hp hoff hsave a ha h hh
  dsimp only
  let R₀ := n - d₁
  let c₀ := n - d₂
  let q : ℝ := Fintype.card K
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ge1 : 1 ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := K)
  have hq_ne : q ≠ 0 := hq_pos.ne'
  let Ω_all : Finset (Σ _ : OddTwin.M K R₀, OddTwin.M K d₂ × OddTwin.M K c₀) :=
    (A0Good K R₀ y h).sigma fun A₀ =>
      (Finset.univ : Finset (OddTwin.M K d₂ × OddTwin.M K c₀)).filter (fun p => A₀.val ∣ p.1.val * p.2.val - h)
  let bad_all : (Σ _ : OddTwin.M K R₀, OddTwin.M K d₂ × OddTwin.M K c₀) → K[X] → Prop :=
    fun x P => badAt h x.2 P
  let c_all : (Σ _ : OddTwin.M K R₀, OddTwin.M K d₂ × OddTwin.M K c₀) → ℂ :=
    fun x => (OddTwin.moebius K x.1.val : ℂ) * (OddTwin.moebius K x.2.2.val : ℂ)
  have hΩ_eq :
      (∑ A₀ ∈ A0Good K R₀ y h, ∑ J : OddTwin.M K d₂, ∑ C : OddTwin.M K c₀,
          if A₀.val ∣ J.val * C.val - h then
            ((OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ)) *
              (eventUpperInd (F := K) y K_sieve (badAt h) (J, C) : ℂ)
          else 0) =
        ∑ x ∈ Ω_all, c_all x * (eventUpperInd (F := K) y K_sieve bad_all x : ℂ) := by
    dsimp only [Ω_all, bad_all, c_all]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun A₀ _ => ?_
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun C _ => ?_
    by_cases hA : A₀.val ∣ J.val * C.val - h
    · rw [ite_eq_left hA, ite_eq_left hA]; rfl
    · rw [ite_eq_right hA, ite_eq_right hA]
  rw [hΩ_eq]
  refine (norm_sum_eventUpperInd_le y K_sieve Ω_all bad_all c_all).trans ?_
  have hL_bound : ∀ L ∈ validUpperSubsets K y K_sieve,
      ‖∑ x ∈ Ω_all, if ∀ P ∈ L, bad_all x P then c_all x else 0‖ ≤
        Csig * ((n : ℝ) + 1) * q ^ (ε₀ * (n : ℝ)) *
          q ^ ((n + 2 * D_max : ℤ) - (S_cut : ℤ)) := by
    intro L hL
    have hLsub : L ⊆ smallPrimes (F := K) y := (mem_validUpperSubsets.mp hL).1
    have hLdeg : (∏ P ∈ L, P).natDegree ≤ D_max := (validUpperSubsets_natDegree_le hL).trans hDmax
    have hexp_L :
        (∑ x ∈ Ω_all, if ∀ P ∈ L, bad_all x P then c_all x else 0) =
          ∑ f ∈ L.pi (primeChoices h),
            (∏ P ∈ L.attach, (choiceSign (f P.1 P.2) : ℂ)) *
              ∑ x ∈ Ω_all,
                if tripleD0 L f ∣ x.2.2.val ∧ tripleD0' L f ∣ x.2.1.val ∧
                    tripleW0 L f ∣ x.2.1.val * x.2.2.val - h
                then c_all x else 0 := by
      have hpt : ∀ x ∈ Ω_all,
          (if ∀ P ∈ L, bad_all x P then c_all x else 0) =
            ∑ f ∈ L.pi (primeChoices h),
              (∏ P ∈ L.attach, (choiceSign (f P.1 P.2) : ℂ)) *
                (if tripleD0 L f ∣ x.2.2.val ∧ tripleD0' L f ∣ x.2.1.val ∧
                    tripleW0 L f ∣ x.2.1.val * x.2.2.val - h
                 then c_all x else 0) := fun x _ => by
        have hR := congrArg (fun r : ℝ => (r : ℂ) * c_all x) (prod_badAt_eq_sum_triples hLsub h x.2)
        have hLHS : ((if ∀ P ∈ L, badAt h x.2 P then (1 : ℝ) else 0 : ℝ) : ℂ) * c_all x =
            if ∀ P ∈ L, bad_all x P then c_all x else 0 := by
          dsimp only [bad_all]; split_ifs <;> simp
        rw [hLHS] at hR
        rw [hR, Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Complex.ofReal_mul, Complex.ofReal_prod]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
      exact Finset.sum_congr rfl fun f _ => (Finset.mul_sum _ _ _).symm
    rw [hexp_L]
    refine (norm_sum_le _ _).trans ?_
    have hf_bound : ∀ f ∈ L.pi (primeChoices h),
        ‖(∏ P ∈ L.attach, (choiceSign (f P.1 P.2) : ℂ)) *
            ∑ x ∈ Ω_all,
              if tripleD0 L f ∣ x.2.2.val ∧ tripleD0' L f ∣ x.2.1.val ∧
                  tripleW0 L f ∣ x.2.1.val * x.2.2.val - h
              then c_all x else 0‖ ≤
          Csig * ((n : ℝ) + 1) * q ^ (ε₀ * (n : ℝ)) *
            q ^ ((n : ℤ) - (S_cut : ℤ)) := by
      intro f hf
      rw [norm_mul]
      have hsgn : ‖∏ P ∈ L.attach, (choiceSign (f P.1 P.2) : ℂ)‖ = 1 := by
        rw [norm_prod]
        exact Finset.prod_eq_one fun P _ => by
          rw [Complex.norm_real]; unfold choiceSign; split_ifs <;> norm_num
      rw [hsgn, one_mul]
      let D₀ := tripleD0 L f
      let D₀' := tripleD0' L f
      let W₀ := tripleW0 L f
      let T₀ := D₀ * D₀'
      have hD₀m : D₀.Monic := tripleD0_monic hLsub f
      have hD₀'m : D₀'.Monic := tripleD0'_monic hLsub f
      have hW₀m : W₀.Monic := tripleW0_monic hLsub f
      have hD₀sq : Squarefree D₀ := tripleD0_squarefree hLsub f
      have hW₀sq : Squarefree W₀ := tripleW0_squarefree hLsub f
      have hD₀deg : D₀.natDegree ≤ D_max := (tripleD0_natDegree_le hLsub f).trans hLdeg
      have hD₀'deg : D₀'.natDegree ≤ D_max := (tripleD0'_natDegree_le hLsub f).trans hLdeg
      have hW₀deg : W₀.natDegree ≤ D_max := (tripleW0_natDegree_le hLsub f).trans hLdeg
      let R' := R₀ + W₀.natDegree
      let d_J := d₂ - D₀'.natDegree
      let c' := c₀ - D₀.natDegree
      let toQ : OddTwin.M K R₀ → OddTwin.M K R' := fun A₀ =>
        ⟨A₀.val * W₀, A₀.2.1.mul hW₀m, by rw [A₀.2.1.natDegree_mul hW₀m, A₀.2.2]⟩
      let Q_set : Finset (OddTwin.M K R') := (A0Good K R₀ y h).image toQ
      let μ_wt : OddTwin.M K R' → ℂ := fun Q => (OddTwin.moebius K (Q.val / W₀) : ℂ)
      have htoQ_inj : Set.InjOn toQ (A0Good K R₀ y h : Set _) := fun A₁ _ A₂ _ heq =>
        Subtype.ext (mul_right_cancel₀ hW₀m.ne_zero (congrArg Subtype.val heq))
      have hμ_toQ : ∀ A₀ : OddTwin.M K R₀, μ_wt (toQ A₀) = (OddTwin.moebius K A₀.val : ℂ) := fun A₀ => by
        dsimp only [μ_wt, toQ]
        have hdiv_eq : A₀.val * W₀ / W₀ = A₀.val :=
          mul_right_cancel₀ hW₀m.ne_zero (by rw [mul_comm, EuclideanDomain.mul_div_cancel' hW₀m.ne_zero (dvd_mul_left W₀ A₀.val)])
        rw [hdiv_eq]
      have hrew :
          (∑ x ∈ Ω_all, if D₀ ∣ x.2.2.val ∧ D₀' ∣ x.2.1.val ∧ W₀ ∣ x.2.1.val * x.2.2.val - h then c_all x else 0) =
            (OddTwin.moebius K D₀ : ℂ) *
              ∑ Q ∈ Q_set, μ_wt Q *
                ∑ C' : OddTwin.M K c', (if IsCoprime C'.val D₀ then (OddTwin.moebius K C'.val : ℂ) else 0) *
                  ∑ J' : OddTwin.M K d_J, if Q.val ∣ T₀ * J'.val * C'.val - h then (1 : ℂ) else 0 := by
        dsimp only [Ω_all, c_all, Q_set]
        rw [Finset.sum_sigma, Finset.sum_image htoQ_inj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A₀ hA₀ => ?_
        obtain ⟨_, hA₀sq, hA₀sm, _⟩ := mem_filter.mp hA₀
        have hA₀W₀ : IsCoprime A₀.val W₀ := (tripleW0_isCoprime_of_smallAvoid hLsub f hA₀sm).symm
        rw [hμ_toQ A₀, mul_left_comm]
        have hinner :
            (∑ p ∈ (Finset.univ : Finset (OddTwin.M K d₂ × OddTwin.M K c₀)).filter
                  (fun p => A₀.val ∣ p.1.val * p.2.val - h),
                if D₀ ∣ p.2.val ∧ D₀' ∣ p.1.val ∧ W₀ ∣ p.1.val * p.2.val - h then
                  (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K p.2.val : ℂ)
                else 0) =
              (OddTwin.moebius K A₀.val : ℂ) * ((OddTwin.moebius K D₀ : ℂ) *
                ∑ C' : OddTwin.M K c', (if IsCoprime C'.val D₀ then (OddTwin.moebius K C'.val : ℂ) else 0) *
                  ∑ J' : OddTwin.M K d_J, if (toQ A₀).val ∣ T₀ * J'.val * C'.val - h then (1 : ℂ) else 0) := by
          rw [← Finset.sum_filter, Finset.filter_filter]
          have hR_col :
              (OddTwin.moebius K A₀.val : ℂ) * ((OddTwin.moebius K D₀ : ℂ) *
                  ∑ C' : OddTwin.M K c', (if IsCoprime C'.val D₀ then (OddTwin.moebius K C'.val : ℂ) else 0) *
                    ∑ J' : OddTwin.M K d_J, if (toQ A₀).val ∣ T₀ * J'.val * C'.val - h then (1 : ℂ) else 0) =
                ∑ p' ∈ (Finset.univ : Finset (OddTwin.M K d_J × OddTwin.M K c')).filter
                    (fun p' => (toQ A₀).val ∣ T₀ * p'.1.val * p'.2.val - h),
                  (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K (D₀ * p'.2.val) : ℂ) := by
            rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun C' _ => ?_
            rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun J' _ => ?_
            rw [moebius_mul_coprime_split hD₀sq]
            split_ifs <;> ring
          rw [hR_col]
          refine Finset.sum_bij
            (fun p hp =>
              have hD₀C : D₀ ∣ p.2.val := (mem_filter.mp hp).2.2.1
              have hD₀'J : D₀' ∣ p.1.val := (mem_filter.mp hp).2.2.2.1
              (⟨p.1.val / D₀',
                by
                  have hm := EuclideanDomain.mul_div_cancel' hD₀'m.ne_zero hD₀'J
                  have hlc : (D₀' * (p.1.val / D₀')).leadingCoeff = 1 := by rw [hm]; exact p.1.2.1.leadingCoeff
                  rw [Polynomial.leadingCoeff_mul, hD₀'m.leadingCoeff, one_mul] at hlc; exact hlc,
                by
                  have hm := EuclideanDomain.mul_div_cancel' hD₀'m.ne_zero hD₀'J
                  have hne : p.1.val / D₀' ≠ 0 := fun hz => p.1.2.1.ne_zero (by rw [← hm, hz, mul_zero])
                  have hd := congrArg natDegree hm
                  rw [natDegree_mul hD₀'m.ne_zero hne, p.1.2.2] at hd; omega⟩,
               ⟨p.2.val / D₀,
                by
                  have hm := EuclideanDomain.mul_div_cancel' hD₀m.ne_zero hD₀C
                  have hlc : (D₀ * (p.2.val / D₀)).leadingCoeff = 1 := by rw [hm]; exact p.2.2.1.leadingCoeff
                  rw [Polynomial.leadingCoeff_mul, hD₀m.leadingCoeff, one_mul] at hlc; exact hlc,
                by
                  have hm := EuclideanDomain.mul_div_cancel' hD₀m.ne_zero hD₀C
                  have hne : p.2.val / D₀ ≠ 0 := fun hz => p.2.2.1.ne_zero (by rw [← hm, hz, mul_zero])
                  have hd := congrArg natDegree hm
                  rw [natDegree_mul hD₀m.ne_zero hne, p.2.2.2] at hd; omega⟩))
            ?_ ?_ ?_ ?_
          · intro ⟨J, C⟩ hp
            obtain ⟨_, hA₀p, hD₀C, hD₀'J, hW₀p⟩ := mem_filter.mp hp
            have hJmul := EuclideanDomain.mul_div_cancel' hD₀'m.ne_zero hD₀'J
            have hCmul := EuclideanDomain.mul_div_cancel' hD₀m.ne_zero hD₀C
            have hprod_eq : T₀ * (J.val / D₀') * (C.val / D₀) = J.val * C.val := by
              calc
                (D₀ * D₀') * (J.val / D₀') * (C.val / D₀) = (D₀' * (J.val / D₀')) * (D₀ * (C.val / D₀)) := by ring
                _ = J.val * C.val := by rw [hJmul, hCmul]
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            change A₀.val * W₀ ∣ T₀ * (J.val / D₀') * (C.val / D₀) - h
            rw [hprod_eq]
            exact hA₀W₀.mul_dvd hA₀p hW₀p
          · intro ⟨J₁, C₁⟩ h₁ ⟨J₂, C₂⟩ h₂ heq
            have hJeq := EuclideanDomain.mul_div_cancel' hD₀'m.ne_zero (mem_filter.mp h₁).2.2.2.1
            have hJeq2 := EuclideanDomain.mul_div_cancel' hD₀'m.ne_zero (mem_filter.mp h₂).2.2.2.1
            have hCeq := EuclideanDomain.mul_div_cancel' hD₀m.ne_zero (mem_filter.mp h₁).2.2.1
            have hCeq2 := EuclideanDomain.mul_div_cancel' hD₀m.ne_zero (mem_filter.mp h₂).2.2.1
            have hv1 : J₁.val / D₀' = J₂.val / D₀' := congrArg (fun p => p.1.val) heq
            have hv2 : C₁.val / D₀ = C₂.val / D₀ := congrArg (fun p => p.2.val) heq
            exact Prod.ext (Subtype.ext (by rw [← hJeq, ← hJeq2, hv1])) (Subtype.ext (by rw [← hCeq, ← hCeq2, hv2]))
          · intro ⟨J', C'⟩ hp
            have hQp : A₀.val * W₀ ∣ T₀ * J'.val * C'.val - h := (mem_filter.mp hp).2
            let J : OddTwin.M K d₂ := ⟨D₀' * J'.val, hD₀'m.mul J'.2.1,
              by rw [hD₀'m.natDegree_mul J'.2.1, J'.2.2]; omega⟩
            let C : OddTwin.M K c₀ := ⟨D₀ * C'.val, hD₀m.mul C'.2.1,
              by rw [hD₀m.natDegree_mul C'.2.1, C'.2.2]; omega⟩
            have hJC_eq : J.val * C.val = T₀ * J'.val * C'.val := by dsimp only [J, C, T₀]; ring
            refine ⟨(J, C), mem_filter.mpr ⟨mem_univ _, hJC_eq ▸ (dvd_mul_right A₀.val W₀).trans hQp,
              dvd_mul_right D₀ C'.val, dvd_mul_right D₀' J'.val, hJC_eq ▸ (dvd_mul_left W₀ A₀.val).trans hQp⟩, ?_⟩
            refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
            · exact mul_left_cancel₀ hD₀'m.ne_zero (EuclideanDomain.mul_div_cancel' hD₀'m.ne_zero (dvd_mul_right D₀' J'.val))
            · exact mul_left_cancel₀ hD₀m.ne_zero (EuclideanDomain.mul_div_cancel' hD₀m.ne_zero (dvd_mul_right D₀ C'.val))
          · intro ⟨J, C⟩ hp
            have hD₀C : D₀ ∣ C.val := (mem_filter.mp hp).2.2.1
            show (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K C.val : ℂ) =
                (OddTwin.moebius K A₀.val : ℂ) * (OddTwin.moebius K (D₀ * (C.val / D₀)) : ℂ)
            rw [EuclideanDomain.mul_div_cancel' hD₀m.ne_zero hD₀C]
        exact hinner
      rw [hrew, norm_mul]
      have hmuD₀ : ‖(OddTwin.moebius K D₀ : ℂ)‖ ≤ 1 := by
        unfold OddTwin.moebius; rw [hD₀sq.moebius_eq]; simp
      refine (mul_le_mul_of_nonneg_right hmuD₀ (norm_nonneg _)).trans ?_
      rw [one_mul]
      have hQsq : ∀ Q ∈ Q_set, Squarefree Q.val := fun Q hQ => by
        obtain ⟨A₀, hA₀, rfl⟩ := mem_image.mp hQ
        obtain ⟨_, hA₀sq, hA₀sm, _⟩ := mem_filter.mp hA₀
        exact squarefree_mul_of_isCoprime hA₀sq hW₀sq (tripleW0_isCoprime_of_smallAvoid hLsub f hA₀sm).symm

      have hQh : ∀ Q ∈ Q_set, IsCoprime h Q.val := fun Q hQ => by
        obtain ⟨A₀, hA₀, rfl⟩ := mem_image.mp hQ
        obtain ⟨_, _, _, hA₀h⟩ := mem_filter.mp hA₀
        exact hA₀h.symm.mul_right (tripleW0_isCoprime_h hLsub hf).symm
      have hμ : ∀ Q ∈ Q_set, ‖μ_wt Q‖ ≤ 1 := fun Q _ => by
        dsimp only [μ_wt]
        by_cases hsq : Squarefree (Q.val / W₀)
        · unfold OddTwin.moebius; rw [hsq.moebius_eq]; simp
        · simp [hsq, OddTwin.moebius, UniqueFactorizationMonoid.moebius]
      have hne_deg : ∀ (J' : OddTwin.M K d_J) (C' : OddTwin.M K c'),
          T₀ * J'.val * C'.val - h ≠ 0 ∧ (T₀ * J'.val * C'.val - h).natDegree ≤ n := fun J' C' => by
        have hG : T₀ * J'.val * C'.val ∈ OddTwin.M K n := by
          have heq : T₀ * J'.val * C'.val = (D₀' * J'.val) * (D₀ * C'.val) := by dsimp only [T₀]; ring
          rw [heq]
          refine ⟨(hD₀'m.mul J'.2.1).mul (hD₀m.mul C'.2.1), ?_⟩
          rw [(hD₀'m.mul J'.2.1).natDegree_mul (hD₀m.mul C'.2.1),
            hD₀'m.natDegree_mul J'.2.1, hD₀m.natDegree_mul C'.2.1, J'.2.2, C'.2.2]
          dsimp only [d_J, c', c₀]; omega
        have hsub := sub_h_ne_zero_and_deg ha hh hG
        exact ⟨hsub.1, hsub.2.le⟩
      have hwin : ∀ s ≤ S_cut, nearby τ (Fruit.q K) n (d_J+(c'-s)) d_J R' :=
        fun s hs => hoff _ _ _ s hD₀'deg hD₀deg hW₀deg hs
      have hbd := hsig ho hp (by dsimp only [c',c₀]; omega : c' ≤ n) hwin hsave
        hD₀m (by omega) hQsq hQh hμ hne_deg
      refine hbd.trans ?_
      have hpow_le : q ^ ((d_J + c' : ℤ) - (S_cut : ℤ)) ≤
          q ^ ((n : ℤ) - (S_cut : ℤ)) :=
        zpow_le_zpow_right₀ hq_ge1 (by dsimp only [d_J, c', c₀]; omega)
      exact mul_le_mul_of_nonneg_left hpow_le
        (by positivity : 0 ≤ Csig * ((n:ℝ)+1) * q^(ε₀*(n:ℝ)))
    calc
      ∑ f ∈ L.pi (primeChoices h), ‖_‖
        ≤ ∑ _f ∈ L.pi (primeChoices h),
            (Csig * ((n : ℝ) + 1) * q ^ (ε₀ * (n : ℝ)) *
              q ^ ((n : ℤ) - (S_cut : ℤ))) := Finset.sum_le_sum hf_bound
      _ = ((L.pi (primeChoices h)).card : ℝ) *
            (Csig * ((n : ℝ) + 1) * q ^ (ε₀ * (n : ℝ)) *
              q ^ ((n : ℤ) - (S_cut : ℤ))) := by simp
      _ ≤ q ^ (2 * D_max) *
            (Csig * ((n : ℝ) + 1) * q ^ (ε₀ * (n : ℝ)) *
              q ^ ((n : ℤ) - (S_cut : ℤ))) :=
          mul_le_mul_of_nonneg_right (card_pi_primeChoices_le hLsub hLdeg hq h) (by positivity)
      _ = Csig * ((n : ℝ) + 1) * q ^ (ε₀ * (n : ℝ)) *
            q ^ ((n + 2 * D_max : ℤ) - (S_cut : ℤ)) := by
          have hpow : q ^ (2 * D_max) * q ^ ((n : ℤ) - (S_cut : ℤ)) =
              q ^ ((n + 2 * D_max : ℤ) - (S_cut : ℤ)) := by
            rw [← zpow_natCast q (2 * D_max), ← zpow_add₀ hq_ne]; congr 1; omega
          calc
            q ^ (2 * D_max) * (Csig * ((n : ℝ) + 1) * q ^ (ε₀ * (n : ℝ)) *
                q ^ ((n : ℤ) - (S_cut : ℤ)))
              = Csig * ((n : ℝ) + 1) * q ^ (ε₀ * (n : ℝ)) *
                  (q ^ (2 * D_max) * q ^ ((n : ℤ) - (S_cut : ℤ))) := by ring
            _ = _ := by rw [hpow]
  have hcard_L : ((validUpperSubsets K y K_sieve).card : ℝ) ≤ 2 * q ^ D_max := by
    have hsub : validUpperSubsets K y K_sieve ⊆
        (smallPrimes (F := K) y).powerset.filter (fun L => (∏ P ∈ L, P).natDegree ≤ D_max) :=
      fun L hL => mem_filter.mpr ⟨mem_powerset.mpr (mem_validUpperSubsets.mp hL).1,
        (validUpperSubsets_natDegree_le hL).trans hDmax⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : ((validUpperSubsets K y K_sieve).card : ℝ) ≤ _).trans
      card_smallPrimes_subsets_deg_le
  calc
    ∑ L ∈ validUpperSubsets K y K_sieve, ‖_‖
      ≤ ∑ _L ∈ validUpperSubsets K y K_sieve,
          (Csig * ((n : ℝ) + 1) * q ^ (ε₀ * (n : ℝ)) *
            q ^ ((n + 2 * D_max : ℤ) - (S_cut : ℤ))) := Finset.sum_le_sum hL_bound
    _ = ((validUpperSubsets K y K_sieve).card : ℝ) *
          (Csig * ((n : ℝ) + 1) * q ^ (ε₀ * (n : ℝ)) *
            q ^ ((n + 2 * D_max : ℤ) - (S_cut : ℤ))) := by simp
    _ ≤ (2 * q ^ D_max) *
          (Csig * ((n : ℝ) + 1) * q ^ (ε₀ * (n : ℝ)) *
            q ^ ((n + 2 * D_max : ℤ) - (S_cut : ℤ))) :=
        mul_le_mul_of_nonneg_right hcard_L (by positivity)
    _ = 2 * Csig * ((n : ℝ) + 1) * q ^ (ε₀ * (n : ℝ)) *
          q ^ ((n + 3 * D_max : ℤ) - (S_cut : ℤ)) := by
        have hpow : q ^ D_max * q ^ ((n + 2 * D_max : ℤ) - (S_cut : ℤ)) =
            q ^ ((n + 3 * D_max : ℤ) - (S_cut : ℤ)) := by
          rw [← zpow_natCast q D_max, ← zpow_add₀ hq_ne]; congr 1; omega
        calc
          2 * q ^ D_max * (Csig * ((n : ℝ) + 1) * q ^ (ε₀ * (n : ℝ)) *
              q ^ ((n + 2 * D_max : ℤ) - (S_cut : ℤ)))
            = 2 * Csig * ((n : ℝ) + 1) * q ^ (ε₀ * (n : ℝ)) *
                (q ^ D_max * q ^ ((n + 2 * D_max : ℤ) - (S_cut : ℤ))) := by ring
          _ = _ := by rw [hpow]

end
end Fruit.Box
end

/- Inputs -/
section
open Finset Polynomial
open scoped Classical
noncomputable section
namespace Fruit
open OddMonic10

def GammaProgression : Prop := (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun a => (Polynomial.X : Polynomial K) ^ n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val)
    let U := fun n : ℕ => (Finset.range (n+1)).biUnion M
    let mu := fun F : Polynomial K => if Squarefree F then
      (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card else 0
    let G := fun (d : ℕ) (Y : Polynomial K) => ∑ J ∈ (M d).filter (fun J => J ∣ Y), mu (Y / J)
    let phi := fun g : Polynomial K => ((M g.natDegree).filter (fun Y => IsCoprime Y g)).card
    let mean := fun (n d : ℕ) (g : Polynomial K) =>
      (∑ Y ∈ (M n).filter (fun Y => IsCoprime Y g), G d Y) / (phi g : ℝ)
    let prog := fun (n d : ℕ) (g a : Polynomial K) =>
      ∑ Y ∈ (M n).filter (fun Y => g ∣ Y - a), G d Y
    ∀ n m d : ℕ, 2 ≤ m → m ≤ n → d < m → ∀ g ∈ M m, Squarefree g →
    ∀ a : Polynomial K, IsCoprime a g →
      |prog n d g a - mean n d g| ≤
      2 * ((m.choose d : ℝ) * (n+m-2).choose (2*m-2) +
        Real.sqrt q * (m-1).choose d * (n+m-2).choose (2*m-3)) * Real.sqrt (q ^ (n-m)))

def PositiveMarkFiber : Prop := (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let mu : Polynomial F → ℤ := fun f => UniqueFactorizationMonoid.moebius f
      ∀ (N m d : ℕ) (g a : Polynomial F),
        2 ≤ m → m < N → 0 < d → d < m →
        g.Monic → Squarefree g → g.natDegree = m → IsCoprime a g → a.natDegree < m →
        let phi : ℝ := ((Finset.univ : Finset (Fin m → F)).filter
          (fun r => IsCoprime (mkV m r) g)).card
        let atRes := ∑ C : Fin (N-d) → F, ∑ B : Fin d → F,
          if g ∣ mkM _ C * mkM _ B - a then (mu (mkM _ C) : ℝ) else 0
        let totCop := (∑ C : Fin (N-d) → F, if IsCoprime (mkM _ C) g then (mu (mkM _ C) : ℝ) else 0) *
          (((Finset.univ : Finset (Fin d → F)).filter (fun B => IsCoprime (mkM _ B) g)).card : ℝ)
        let C1 : ℝ := ((∑ j ∈ Finset.range (d + 1),
            (-1 : ℤ) ^ (d - j) * m.choose j * (N - d + j + m - 2).choose (2 * m - 2)) -
          (if d = m - 1 then ((N - 1).choose (m - 1) : ℤ) else 0) : ℤ)
        let C2 : ℝ := (((m - 1).choose d * (N + m - 2).choose (2 * m - 3) : ℕ) : ℝ)
        |atRes - totCop / phi| ≤
          2 * (C1 + C2 * Real.sqrt q) * q ^ (((N - m : ℕ) : ℝ) / 2))

variable {K : Type} [Field K] [Fintype K]

def totient (g : K[X]) : ℕ :=
  ((monics K g.natDegree).filter (fun Y => IsCoprime Y g)).card

def average (r d : ℕ) (g : K[X]) : ℝ :=
  (∑ Y ∈ (monics K r).filter (fun Y => IsCoprime Y g), mark d Y) / (totient g : ℝ)

lemma average_eq {r m d : ℕ} (ho : Odd (Fintype.card K)) (hm : 2 ≤ m)
    (hd : d ≤ r) {g : K[X]} (hg : g ∈ monics K m) :
    average r d g = mean r m d g := by
  obtain ⟨hp,he⟩ := mem_monics.mp hg
  have hphi := (Conjectures.TwinPrimes.OddmarkUnitFibers K ho m m g
    (by omega) le_rfl hp he).2.1
  have hc : (totient g : ℝ) =
      ((univ : Finset (Fin m → K)).filter (fun x => IsCoprime (V x) g)).card := by
    rw [totient,he,monics,filter_image,card_image_of_injOn (fun _ _ _ _ h => minj h)]
    rw [Nat.sub_self,pow_zero,mul_one] at hphi
    exact hphi
  rw [average,hc,mean,sum_filter,sum_monics]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [mark_eq (mem_monics.mpr (spec x)) hd]

lemma of_gamma (H : GammaProgression) (ho : Odd (Fintype.card K)) : shortBound K := by
  intro r m d hm hr _ hd g hg hs a ha _
  have hdr : d ≤ r := by omega
  have hx : |ap r d g a - average r d g| ≤
      2 * (binomial r m d + Real.sqrt (q K) * ((m-1).choose d:ℝ) * (r+m-2).choose (2*m-3)) *
        Real.sqrt (q K ^ (r-m)) := H K r m d hm hr.le hd g hg hs a ha
  rw [ap_eq ho hdr,average_eq ho hm hdr hg] at hx
  have hq : 0 < q K := Nat.cast_pos.mpr Fintype.card_pos
  have he : Real.sqrt (q K ^ (r-m)) = q K ^ (((r-m:ℕ):ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul hq.le]
    congr 1
    ring
  rw [he] at hx
  refine hx.trans ?_
  unfold fluctuation secondConstant
  rw [Nat.cast_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact add_le_add (le_max_right _ _) (le_of_eq (by ring))

lemma of_positive (H : PositiveMarkFiber) (ho : Odd (Fintype.card K)) : shortBound K := by
  intro r m d hm hr he hd g hg hs a ha ha'
  obtain ⟨hp,hg'⟩ := mem_monics.mp hg
  have e : (∑ x : Fin r → K, if IsCoprime (M x) g then vectorMark r d (M x) else 0) =
      (∑ c : Fin (r-d) → K, if IsCoprime (M c) g then
        (UniqueFactorizationMonoid.moebius (M c) : ℝ) else 0) *
      (((univ : Finset (Fin d → K)).filter (fun b => IsCoprime (M b) g)).card : ℝ) :=
    Conjectures.TwinPrimes.OddmarkProductMean K ho r d g (by omega)
  have hx : |weighted r d g a - mean r m d g| ≤
      2 * (firstConstant r m d + secondConstant r m d * Real.sqrt (q K)) *
        (q K)^(((r-m:ℕ):ℝ)/2) := by
    rw [mean,e]
    exact H K ho r m d g a hm hr he hd hp hs hg' ha ha'
  have hq : 0 < q K := Nat.cast_pos.mpr Fintype.card_pos
  refine hx.trans ?_
  unfold fluctuation
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (le_max_left _ _) le_rfl) (by norm_num)) (by positivity)

end Fruit
end
end

/- RealMarks -/
section
open Polynomial Finset
open scoped Classical
noncomputable section
namespace Fruit

variable {K : Type} [Field K] [Fintype K]

def upto (K : Type) [Field K] [Fintype K] (n : ℕ) := (range (n+1)).biUnion (monics K)

def primes (K : Type) [Field K] [Fintype K] (y : ℕ) := (upto K y).filter Irreducible

def avoid (y : ℕ) (P : K[X]) : Prop :=
  Squarefree P ∧ ∀ D ∈ primes K y, ¬D ∣ P

def density (y : ℕ) (h : K[X]) : ℝ :=
  ∏ P ∈ primes K y, (1 - (if P ∣ h then 1 else 2 : ℝ) / (Fintype.card K:ℝ)^P.natDegree)

def Z (n : ℕ) (l r : ℝ) (P : K[X]) : ℝ :=
  ∑ d ∈ (range (n+1)).filter (fun (d : ℕ) => l*n ≤ (d:ℝ) ∧ (d:ℝ) ≤ r*n), mark d P

def complexZ (n : ℕ) (l r : ℝ) (P : K[X]) : ℂ :=
  ∑ J ∈ (upto K n).filter (fun J =>
    J ∣ P ∧ l*n ≤ (J.natDegree:ℝ) ∧ (J.natDegree:ℝ) ≤ r*n),
    (if 2 * J.natDegree = n then (1/2:ℂ) else 1) *
      (-1 : ℂ) ^ (UniqueFactorizationMonoid.normalizedFactors (P/J)).card

lemma upto_iff {P : K[X]} {n : ℕ} : P ∈ upto K n ↔ P.Monic ∧ P.natDegree ≤ n := by
  simp only [upto,mem_biUnion,mem_range,mem_monics]
  constructor
  · rintro ⟨i,hi,hp,e⟩
    exact ⟨hp,e.symm ▸ Nat.le_of_lt_succ hi⟩
  · exact fun ⟨hp,h⟩ => ⟨_,Nat.lt_succ_of_le h,hp,rfl⟩

lemma real_mark {n : ℕ} (hn : 0 < n) {l r : ℝ} (hr : r < 1/2) {P : K[X]}
    (hsq : Squarefree P) : (Z n l r P : ℂ) = complexZ n l r P := by
  let D := (range (n+1)).filter (fun (d : ℕ) => l*n ≤ (d:ℝ) ∧ (d:ℝ) ≤ r*n)
  let F := fun d => (monics K d).filter (fun J => J ∣ P)
  have key {d : ℕ} {J : K[X]} (hd : d ∈ D) (hJ : J ∈ F d) :
      J.Monic ∧ J.natDegree = d ∧ J ∣ P ∧ 2*J.natDegree ≠ n := by
    obtain ⟨hm,hv⟩ := mem_filter.mp hJ
    obtain ⟨hj,hdeg⟩ := mem_monics.mp hm
    refine ⟨hj,hdeg,hv,?_⟩
    have h₁ := (mem_filter.mp hd).2.2
    have h₂ := mul_lt_mul_of_pos_right hr (Nat.cast_pos.mpr hn : 0 < (n:ℝ))
    have h₃ : 2*d < n := by exact_mod_cast (show 2*(d:ℝ) < n by linarith)
    omega
  unfold complexZ
  change (↑(∑ d ∈ D, ∑ J ∈ F d, mob (P/J)) : ℂ) = _
  simp only [Complex.ofReal_sum]
  rw [sum_sigma']
  refine sum_bij (fun t _ => t.2) ?_ ?_ ?_ ?_
  · rintro ⟨i,J⟩ h
    obtain ⟨hd,hJ⟩ := mem_sigma.mp h
    obtain ⟨hj,hdeg,hv,_⟩ := key hd hJ
    obtain ⟨hi,ha,hb⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨upto_iff.mpr ⟨hj,hdeg.symm ▸ Nat.le_of_lt_succ (mem_range.mp hi)⟩,
      hv,hdeg.symm ▸ ha,hdeg.symm ▸ hb⟩
  · rintro ⟨i,J⟩ h ⟨j,L⟩ h' e
    change J=L at e
    subst L
    have a := (mem_monics.mp (mem_filter.mp (mem_sigma.mp h).2).1).2
    have b := (mem_monics.mp (mem_filter.mp (mem_sigma.mp h').2).1).2
    have he : i=j := a.symm.trans b
    subst j
    rfl
  · intro J hJ
    obtain ⟨ht,hv,ha,hb⟩ := mem_filter.mp hJ
    obtain ⟨hp,hd⟩ := upto_iff.mp ht
    exact ⟨⟨J.natDegree,J⟩,mem_sigma.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hd),ha,hb⟩,mem_filter.mpr
        ⟨mem_monics.mpr ⟨hp,rfl⟩,hv⟩⟩,rfl⟩
  · rintro ⟨i,J⟩ h
    obtain ⟨hd,hJ⟩ := mem_sigma.mp h
    obtain ⟨hj,_,hv,he⟩ := key hd hJ
    have hp : Squarefree (P/J) := hsq.squarefree_of_dvd
      ⟨J,by rw [mul_comm]; exact (EuclideanDomain.mul_div_cancel' hj.ne_zero hv).symm⟩
    simp [mob,hp,he]

def boxSum (n y : ℕ) (a : K) (h : K[X]) (u U v W : ℝ) :=
  ∑ F ∈ monics K n,
    let Y := C a * F + h
    if avoid y (F*Y) then Z n v W F * Z n u U Y else 0

lemma boxSum_cast {n : ℕ} (hn : 0 < n) (y : ℕ) (a : K) (h : K[X])
    {u U v W : ℝ} (hU : U < 1/2) (hW : W < 1/2) :
    (boxSum n y a h u U v W : ℂ) =
      ∑ F ∈ monics K n, let Y := C a * F + h
        if avoid y (F*Y) then complexZ n v W F * complexZ n u U Y else 0 := by
  rw [boxSum,Complex.ofReal_sum]
  refine sum_congr rfl fun F _ => ?_
  dsimp only
  split_ifs with hg
  · rw [Complex.ofReal_mul,real_mark hn hW (hg.1.squarefree_of_dvd (dvd_mul_right _ _)),
      real_mark hn hU (hg.1.squarefree_of_dvd (dvd_mul_left _ _))]
  · exact Complex.ofReal_zero

end Fruit
end
end
