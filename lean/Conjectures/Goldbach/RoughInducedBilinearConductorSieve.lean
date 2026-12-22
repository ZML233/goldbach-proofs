import Mathlib
import Conjectures.Goldbach.RoughFiniteProductFourierSeparation
import Conjectures.Goldbach.Bombieri1965MultiplicativeLargeSievePrimitive
noncomputable section
namespace Bi
open Finset
open scoped Classical
def period (N : ℕ) := ⌈6 * (N : ℝ) ^ 6 * Real.log N⌉₊ + 1
def idx (N v : ℕ) := ⌊(N : ℝ) ^ 6 * Real.log v⌋₊
def phase (N r v : ℕ) :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (idx N v : ℂ) / (period N : ℂ))
def env (N r : ℕ) : ℝ := 4 / (1 + (min r (period N - r) : ℝ))
def Sep : Prop :=
    ∀ (N k : ℕ), 2 ≤ N → 1 ≤ k → k ≤ 4 →
      ∀ F : ℕ → ℂ,
        (∀ n ∈ Finset.Icc 1 (N ^ k),
          ‖F n‖ + (∑ m ∈ Finset.Ico 1 (N ^ k), ‖F (m + 1) - F m‖) ≤ 1) →
        ∃ a : ℕ → ℂ,
          (∀ r ∈ Finset.range (period N),
            ‖a r‖ ≤ 4 / (1 + (min r (period N - r) : ℝ))) ∧
          ∀ v : Fin k → ℕ, (∀ i, 1 ≤ v i ∧ v i ≤ N) →
            F (∏ i, v i) =
              ∑ r ∈ Finset.range (period N), a r * ∏ i, phase N r (v i)
def Sieve : Prop :=
∀ N Q : ℕ, 1 ≤ N → 1 ≤ Q →
  ∀ k : ℕ → ℕ,
    ∀ χ : (q : ℕ) → Fin (k q) → ℕ → ℂ,
      (∀ q : ℕ, 1 ≤ q → q ≤ Q →
        (∀ i j : Fin (k q), i ≠ j → ∃ n : ℕ, χ q i n ≠ χ q j n) ∧
        ∀ i : Fin (k q),
          χ q i 1 = 1 ∧
          (∀ m n : ℕ, χ q i (m * n) = χ q i m * χ q i n) ∧
          (∀ n : ℕ, χ q i (n + q) = χ q i n) ∧
          (∀ n : ℕ, Nat.Coprime n q → ‖χ q i n‖ = 1) ∧
          (∀ n : ℕ, ¬Nat.Coprime n q → χ q i n = 0) ∧
          (∀ d : ℕ, 1 ≤ d → d ∣ q → d < q →
            ∃ a : ℕ, Nat.Coprime a q ∧ a % d = 1 % d ∧ χ q i a ≠ 1)) →
      ∀ a : ℕ → ℂ,
        Finset.sum (Finset.Icc 1 Q) (fun q : ℕ =>
          ((q : ℝ) / (Nat.totient q : ℝ)) *
            Finset.sum Finset.univ (fun i : Fin (k q) =>
              ‖Finset.sum (Finset.Icc 1 N) (fun n : ℕ => a n * χ q i n)‖ ^ 2)) ≤
          ((N - 1 + Q ^ 2 : ℕ) : ℝ) * Finset.sum (Finset.Icc 1 N) (fun n : ℕ => ‖a n‖ ^ 2)
abbrev Family (k : ℕ → ℕ) := (r : ℕ) → Fin (k r) → ℕ → ℂ

def Chars (R : ℕ) {k : ℕ → ℕ} (χ : Family k) : Prop :=
      (∀ r : ℕ, 1 ≤ r → r ≤ 2*R →
        (∀ i j : Fin (k r), i ≠ j → ∃ n : ℕ, χ r i n ≠ χ r j n) ∧
        ∀ i : Fin (k r),
          χ r i 1 = 1 ∧
          (∀ m n : ℕ, χ r i (m*n) = χ r i m * χ r i n) ∧
          (∀ n : ℕ, χ r i (n+r) = χ r i n) ∧
          (∀ n : ℕ, Nat.Coprime n r → ‖χ r i n‖ = 1) ∧
          (∀ n : ℕ, ¬ Nat.Coprime n r → χ r i n = 0) ∧
          (∀ d : ℕ, 1 ≤ d → d ∣ r → d < r →
            ∃ a : ℕ, Nat.Coprime a r ∧ a % d = 1 % d ∧ χ r i a ≠ 1))
def D (N R c : ℕ) := (Ico R (2*R)).filter fun r => r*c ≤ N
def L (N : ℕ) := 1 + Real.log N
def U (R X : ℕ) := Real.sqrt X * (Real.sqrt X + 2 * R)
def twist (N c l : ℕ) (a : ℕ → ℂ) (m : ℕ) :=
  if m.Coprime c then a m * phase N l m else 0
def row (X : ℕ) (a χ : ℕ → ℂ) := ∑ m ∈ Icc 1 X, a m * χ m
def bil (A B c : ℕ) (a b χ F : ℕ → ℂ) :=
  ∑ m ∈ Icc 1 A, ∑ n ∈ Icc 1 B, if (m*n).Coprime c then a m * b n * χ (m*n) * F (m*n) else 0

lemma L_ge (N : ℕ) : 1 ≤ L N := by
  by_cases h : N = 0
  · simp [h,L]
  exact le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))

lemma L_mono {A N : ℕ} (ha : 1 ≤ A) (h : A ≤ N) : L A ≤ L N :=
  by exact add_le_add le_rfl (Real.log_le_log (by positivity) (by exact_mod_cast h))

lemma U_pos {R X : ℕ} (hx : 1 ≤ X) : 0 < U R X := by unfold U; positivity

lemma phase_norm (N l m : ℕ) : ‖phase N l m‖ = 1 := by
  rw [phase,Complex.norm_exp]
  simp [Complex.div_re,Complex.mul_re,Complex.mul_im]

end Bi
end

namespace Bi
open Finset
noncomputable section

lemma phi_mul (r c : ℕ) (_hr : 1 ≤ r) (_hc : 1 ≤ c) :
    r.totient * c.totient ≤ (r*c).totient := Nat.totient_super_multiplicative _ _

private lemma four_eq (n d e : ℕ) (hd : d ∈ n.divisors) (he : e ∈ n.divisors) :
    let g := d.gcd e
    let x := d/g
    let y := e/g
    let z := n/(d.lcm e)
    g*x = d ∧ g*y = e ∧ g*x*y*z = n := by
  intro g x y z
  have h1 : g*x = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h2 : g*y = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have h3 : g*x*y = d.lcm e := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < g from Nat.gcd_pos_of_pos_left _ (Nat.pos_of_mem_divisors hd))
    calc
      _ = g*x*(g*y) := by ring
      _ = d*e := by rw [h1,h2]
      _ = _ := (Nat.gcd_mul_lcm _ _).symm
  exact ⟨h1,h2,by rw [h3];exact Nat.mul_div_cancel' (Nat.lcm_dvd (Nat.mem_divisors.mp hd).1
    (Nat.mem_divisors.mp he).1)⟩

set_option maxHeartbeats 800000 in
lemma tau (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (n.divisors.card:ℝ)^2) ≤ 10 * (1 + Real.log N)^3 * N := by
  let I := Icc 1 N
  let U := I.sigma fun n => n.divisors ×ˢ n.divisors
  let V := I.sigma fun g => I.sigma fun x => I.sigma fun y => Icc 1 (N/(g*x*y))
  let f : (Σ _ : ℕ, ℕ × ℕ) → (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
    fun ⟨n,d,e⟩ => ⟨d.gcd e,d/(d.gcd e),e/(d.gcd e),n/(d.lcm e)⟩
  let g : (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ × ℕ) :=
    fun ⟨a,x,y,z⟩ => ⟨a*x*y*z,a*x,a*y⟩
  have h (i) (hi : i ∈ U) : f i ∈ V ∧ g (f i) = i := by
    rcases i with ⟨n,d,e⟩
    obtain ⟨hn,hh⟩ := mem_sigma.mp hi
    obtain ⟨hd,he⟩ := mem_product.mp hh
    obtain ⟨h1,h2,h3⟩ := four_eq n d e hd he
    obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
    constructor
    · dsimp only [V,f]
      generalize d.gcd e = a, d.lcm e = b at *
      have hp : 0 < a*(d/a)*(e/a)*(n/b) := by rw [h3];exact hn1
      have mulpos {a b : ℕ} (h : 0 < a*b) : 0 < a ∧ 0 < b :=
        ⟨Nat.pos_of_ne_zero (fun ha => by simp [ha] at h),Nat.pos_of_ne_zero (fun hb => by simp [hb] at h)⟩
      obtain ⟨hxy,hz⟩ := mulpos hp
      obtain ⟨hx,hy⟩ := mulpos hxy
      obtain ⟨ha,hdx⟩ := mulpos hx
      have ha' : a*(d/a) ≤ N := h1.le.trans ((Nat.le_of_dvd hn1 (Nat.mem_divisors.mp hd).1).trans hn2)
      refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨ha,(Nat.le_mul_of_pos_right _ hdx).trans ha'⟩,?_⟩
      refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hdx,(Nat.le_mul_of_pos_left _ ha).trans ha'⟩,?_⟩
      refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hy,(Nat.div_le_self _ _).trans
        ((Nat.le_of_dvd hn1 (Nat.mem_divisors.mp he).1).trans hn2)⟩,?_⟩
      exact mem_Icc.mpr ⟨hz,(Nat.le_div_iff_mul_le hxy).mpr (by rw [mul_comm,h3];exact hn2)⟩
    · dsimp only [g,f]
      rw [h3,h1,h2]
  have hc : U.card ≤ V.card := card_le_card_of_injOn f (fun i hi => (h i hi).1)
    (fun i hi j hj he => (h i hi).2.symm.trans ((congrArg g he).trans (h j hj).2))
  have HH := harmonic_le_one_add_log N
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at HH
  have H0 : 0 ≤ ∑ i ∈ I, (i:ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
  have H1 : 0 ≤ 1 + Real.log N := H0.trans HH
  calc
    _ = (U.card:ℝ) := by simp [U,I,card_sigma,card_product,sq]
    _ ≤ (V.card:ℝ) := by exact_mod_cast hc
    _ = ∑ a ∈ I, ∑ x ∈ I, ∑ y ∈ I, ((N/(a*x*y):ℕ):ℝ) := by
      simp [V,card_sigma,Nat.card_Icc]
    _ ≤ (∑ i ∈ I, (i:ℝ)⁻¹)^3 * N := by
      rw [pow_succ,sq]
      simp only [sum_mul,mul_sum]
      refine sum_le_sum fun a _ => sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      refine Nat.cast_div_le.trans ?_
      rw [Nat.cast_mul,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,mul_inv_rev]
      exact le_of_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ H0 HH 3).trans (by nlinarith [pow_nonneg H1 3])) (by positivity)
private lemma recover (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hpnot ih =>
    have hp := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (mem_insert_of_mem hq)
    have hpos : 0 < ∏ q ∈ s, q := prod_pos (fun q hq => (hs q hq).pos)
    rw [prod_insert hpnot, Nat.primeFactors_mul hp.ne_zero hpos.ne',hp.primeFactors,ih hs]
    ext q; simp

private lemma sum_pf (c : ℕ) (hc : 1 ≤ c) :
    ∏ p ∈ c.primeFactors, (1 + (p:ℝ)⁻¹) ≤ 1 + Real.log c := by
  let f := fun s : Finset ℕ => ∏ p ∈ s, p
  have hf (s : Finset ℕ) (hs : s ∈ c.primeFactors.powerset) :
      f s ∈ Icc 1 c ∧ (f s).primeFactors = s := by
    have ht := mem_powerset.mp hs
    have hp (p) (h : p ∈ s) := Nat.prime_of_mem_primeFactors (ht h)
    have hpos : 0 < f s := prod_pos fun p h => (hp p h).pos
    exact ⟨mem_Icc.mpr ⟨hpos,Nat.le_of_dvd hc ((Finset.prod_dvd_prod_of_subset _ _ (fun p => p) ht).trans
      (Nat.prod_primeFactors_dvd c))⟩,recover s hp⟩
  have HH := harmonic_le_one_add_log c
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at HH
  rw [Finset.prod_one_add]
  refine le_trans ?_ HH
  have hi : Set.InjOn f ↑c.primeFactors.powerset := by
    intro s hs t ht he
    exact (hf s hs).2.symm.trans ((congrArg Nat.primeFactors he).trans (hf t ht).2)
  trans ∑ i ∈ c.primeFactors.powerset.image f, (i:ℝ)⁻¹
  · rw [sum_image hi]
    simp only [f,Nat.cast_prod,Finset.prod_inv_distrib]
    exact le_rfl
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro i hi
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    exact (hf s hs).1

private lemma telescope (n : ℕ) (hn : 1 ≤ n) :
    ∏ i ∈ Icc 2 n, (1 - ((i:ℝ)⁻¹)^2) = ((n:ℝ)+1)/(2*n) := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n h ih =>
    rw [prod_Icc_succ_top (by omega : 2 ≤ n+1),ih,Nat.cast_add,Nat.cast_one]
    have h0 : (0:ℝ) < n := by exact_mod_cast h
    field_simp
    ring

lemma phi (c : ℕ) (hc : 1 ≤ c) : (c:ℝ) ≤ 10 * (1 + Real.log c) * c.totient := by
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have hprod : (1:ℝ)/2 ≤ ∏ p ∈ c.primeFactors, (1 - ((p:ℝ)⁻¹)^2) := by
    trans ∏ p ∈ Icc 2 c, (1 - ((p:ℝ)⁻¹)^2)
    · rw [telescope c hc]
      apply (le_div_iff₀ (by positivity : (0:ℝ)<2*c)).mpr
      linarith
    · refine prod_le_prod_of_subset_of_le_one₀ ?_ ?_ (fun i _ _ => sub_le_self _ (sq_nonneg _))
      · intro i hi
        exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hi).two_le,
          Nat.le_of_dvd hc (Nat.dvd_of_mem_primeFactors hi)⟩
      · intro i hi
        have h2 : (2:ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
        have h0 : 0 < (i:ℝ) := by linarith
        have h1 : (i:ℝ)⁻¹ ≤ 1 := (inv_le_one_of_one_le₀ (by linarith : (1:ℝ) ≤ i))
        nlinarith [inv_nonneg.mpr h0.le]
  have hphi := congrArg (fun r : ℚ => (r:ℝ)) (Nat.totient_eq_mul_prod_factors c)
  simp only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,Rat.cast_inv] at hphi
  have ht : (c:ℝ) * (1/2) ≤ (c.totient:ℝ) * (1 + Real.log c) := by
    calc
      _ ≤ (c:ℝ) * ∏ p ∈ c.primeFactors, (1 - ((p:ℝ)⁻¹)^2) := mul_le_mul_of_nonneg_left hprod hc0.le
      _ = (c.totient:ℝ) * ∏ p ∈ c.primeFactors, (1+(p:ℝ)⁻¹) := by
        rw [hphi,mul_assoc,← Finset.prod_mul_distrib]
        congr 1
        exact prod_congr rfl fun p _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_pf c hc) (by positivity)
  linarith

end
end Bi

namespace Bi
open Finset Real
lemma freq (N : ℕ) (hN : 2 ≤ N) :
    let p := ⌈6 * (N : ℝ) ^ 6 * Real.log N⌉₊ + 1
    (∑ r ∈ Finset.range p, 4 / (1 + (min r (p-r):ℝ))) ≤ 1000 * (1 + Real.log N) := by
  intro p
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hl : 0 ≤ log (N:ℝ) := log_nonneg (by linarith)
  have hp : 0 < (p:ℝ) := by unfold p; positivity
  have hu : (p:ℝ) ≤ (N:ℝ)^10 := by
    have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ 6 * (N:ℝ)^6 * log N)
    have he : 8 ≤ (N:ℝ)^3 := by exact_mod_cast (show 8 ≤ N^3 from Nat.pow_le_pow_left hN 3)
    have h7 : 1 ≤ (N:ℝ)^7 := one_le_pow₀ (by linarith)
    unfold p
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (log_le_self (by positivity : 0 ≤ (N:ℝ))) (by positivity : 0 ≤ 6*(N:ℝ)^6),
      mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (N:ℝ)^7)]
  let w (i : ℕ) := ((i:ℝ)+1)⁻¹
  have hw : ∑ i ∈ range p, w i ≤ 1 + 10 * log N := by
    have he := harmonic_le_one_add_log p
    simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,Nat.cast_one] at he
    have hlog := log_le_log hp hu
    rw [log_pow] at hlog
    norm_num at hlog
    exact he.trans (by linarith)
  have he (i : ℕ) (hi : i ∈ range p) :
      4 / (1 + (min i (p-i) : ℝ)) ≤ 4 * (w i + w (p-1-i)) := by
    have hip := mem_range.mp hi
    have hpos : 0 ≤ w i := by unfold w; positivity
    have hpos' : 0 ≤ w (p-1-i) := by unfold w; positivity
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rcases le_total (i:ℝ) ((p:ℝ)-i) with l|l
    · rw [min_eq_left l,add_comm 1]
      exact le_add_of_nonneg_right hpos'
    · rw [min_eq_right l]
      apply le_add_of_nonneg_of_le hpos
      unfold w
      rw [← one_div, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      have hcast : ((p-1-i:ℕ):ℝ) ≤ (p:ℝ)-i := by
        rw [← Nat.cast_sub hip.le]
        exact_mod_cast (show p-1-i ≤ p-i by omega)
      linarith
  apply le_trans (sum_le_sum he)
  rw [← mul_sum,sum_add_distrib,sum_range_reflect]
  linarith
end Bi

noncomputable section
namespace Bi
open Finset
open scoped Classical

lemma separate (hs : Sep) {N A B : ℕ} (hN : 2 ≤ N) (hA : A ≤ N) (hB : B ≤ N)
    (c : ℕ) (a b χ F : ℕ → ℂ) (hχ : ∀ m n, χ (m*n) = χ m * χ n)
    (hF : ∀ j ∈ Icc 1 (N^2), ‖F j‖ + (∑ u ∈ Ico 1 (N^2), ‖F (u+1) - F u‖) ≤ 1) :
    ‖bil A B c a b χ F‖ ≤ ∑ l ∈ range (period N), env N l *
      (‖row A (twist N c l a) χ‖ * ‖row B (twist N c l b) χ‖) := by
  obtain ⟨u,hu,he⟩ := hs N 2 hN (by decide) (by decide) F hF
  have eq : bil A B c a b χ F = ∑ l ∈ range (period N), u l *
      (row A (twist N c l a) χ * row B (twist N c l b) χ) := by
    unfold bil row
    conv_rhs =>
      simp only [sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
    refine sum_congr rfl fun m hm => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    have ht := he ![m,n] (by
      intro i
      fin_cases i
      · exact ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans hA⟩
      · exact ⟨(mem_Icc.mp hn).1, (mem_Icc.mp hn).2.trans hB⟩)
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero,Matrix.cons_val_one] at ht
    by_cases hmc : m.Coprime c
    · by_cases hnc : n.Coprime c
      · rw [if_pos (Nat.coprime_mul_iff_left.mpr ⟨hmc,hnc⟩),ht,hχ,mul_sum]
        refine sum_congr rfl fun l _ => ?_
        unfold twist
        rw [if_pos hmc,if_pos hnc]
        ring
      · rw [if_neg (fun h => hnc (Nat.coprime_mul_iff_left.mp h).2)]
        simp [twist,hnc]
    · rw [if_neg (fun h => hmc (Nat.coprime_mul_iff_left.mp h).1)]
      simp [twist,hmc]
  rw [eq]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l hl => ?_)
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (hu l hl) (by positivity)
end Bi
end

noncomputable section
namespace Bi
open Finset
open scoped Classical

def Tau : Prop := ∀ X : ℕ, 1 ≤ X → (∑ n ∈ Icc 1 X, (n.divisors.card:ℝ)^2) ≤ 10 * L X^3 * X
def Phi : Prop := ∀ c : ℕ, 1 ≤ c → (c:ℝ) ≤ 10 * L c * c.totient
def PhiMul : Prop := ∀ r c : ℕ, 1 ≤ r → 1 ≤ c → r.totient * c.totient ≤ (r*c).totient
def Freq : Prop := ∀ N : ℕ, 2 ≤ N → ∑ r ∈ range (period N), env N r ≤ 1000 * L N

lemma large (sv : Sieve) (ht : Tau) {N X R c : ℕ} (hX : X ∈ Icc 1 N) (hR : 1 ≤ R)
    {k : ℕ → ℕ} {χ : Family k} (hχ : Chars R χ) (a : ℕ → ℂ)
    (ha : ∀ m ∈ Icc 1 X, ‖a m‖ ≤ (m.divisors.card:ℝ)) (l : ℕ) :
    (∑ r ∈ D N R c, ((r:ℝ) / r.totient) * ∑ i : Fin (k r), ‖row X (twist N c l a) (χ r i)‖^2) ≤
    10 * L N^3 * U R X ^ 2 := by
  obtain ⟨hx,hxn⟩ := mem_Icc.mp hX
  have hp : 0 < L N := lt_of_lt_of_le zero_lt_one (L_ge N)
  have hc : ∑ n ∈ Icc 1 X, ‖twist N c l a n‖^2 ≤ 10 * L N^3 * X := by
    refine le_trans (sum_le_sum ?_) ((ht X hx).trans ?_)
    · intro n hn
      unfold twist
      split
      · rw [norm_mul,phase_norm,mul_one]
        exact pow_le_pow_left₀ (norm_nonneg _) (ha n hn) 2
      · simp
    · have hx' := L_ge X
      have hle := L_mono hx hxn
      gcongr
  have hD : D N R c ⊆ Icc 1 (2*R) := fun r hr =>
    let h := mem_Ico.mp (mem_filter.mp hr).1
    mem_Icc.mpr ⟨hR.trans h.1,h.2.le⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg hD (by intros; positivity))
    ((sv X (2*R) hx (by omega) k χ hχ (twist N c l a)).trans ?_)
  refine le_trans (mul_le_mul_of_nonneg_left hc (by positivity)) ?_
  have he : ((X-1+(2*R)^2 : ℕ):ℝ) ≤ (Real.sqrt X + 2 * R)^2 := by
    push_cast
    have hsub : ((X-1:ℕ):ℝ) ≤ X := by exact_mod_cast (Nat.sub_le X 1)
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg X),
      mul_nonneg (Real.sqrt_nonneg (X:ℝ)) (Nat.cast_nonneg (α:=ℝ) R)]
  refine le_trans (mul_le_mul_of_nonneg_right he (by positivity)) ?_
  unfold U
  rw [mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

lemma div_bound (hf : Phi) (hm : PhiMul) {N r c R : ℕ} (hr : R ≤ r) (hR : 1 ≤ R)
    (hc : c ∈ Icc 1 N) :
    1 / ((r*c).totient:ℝ) ≤ (10 * L N / ((c:ℝ)*R)) * ((r:ℝ)/r.totient) := by
  obtain ⟨hc,hcn⟩ := mem_Icc.mp hc
  have hpr := Nat.totient_pos.mpr (hR.trans hr)
  have hpc := Nat.totient_pos.mpr hc
  have hmul : (r.totient:ℝ)*c.totient ≤ (r*c).totient := by exact_mod_cast hm r c (hR.trans hr) hc
  have he : (c:ℝ) ≤ 10 * L N * c.totient :=
    (hf c hc).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (L_mono hc hcn)
      (by norm_num)) (by positivity))
  have hL := L_ge N
  refine (one_div_le_one_div_of_le (by positivity) hmul).trans ?_
  field_simp
  nlinarith [mul_le_mul he (show (R:ℝ) ≤ r by exact_mod_cast hr) (by positivity)
    (by positivity)]
end Bi
end

noncomputable section
namespace Bi
open Finset
open scoped Classical

lemma pair (x y u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    x*y ≤ v/u*x^2 + u/v*y^2 := by
  field_simp
  nlinarith [sq_nonneg (x*v-y*u),sq_nonneg (x*v),sq_nonneg (y*u)]

set_option maxHeartbeats 1200000 in
lemma both (sv : Sieve) (ht : Tau) (hf : Phi) (hm : PhiMul)
    {N A B R c : ℕ} (hA : A ∈ Icc 1 N) (hB : B ∈ Icc 1 N) (hR : 1 ≤ R)
    (hc : c ∈ Icc 1 N)
    {k : ℕ → ℕ} {χ : Family k} (hχ : Chars R χ) (a b : ℕ → ℂ)
    (ha : ∀ m ∈ Icc 1 A, ‖a m‖ ≤ (m.divisors.card:ℝ))
    (hb : ∀ n ∈ Icc 1 B, ‖b n‖ ≤ (n.divisors.card:ℝ)) (l : ℕ) :
    (∑ r ∈ D N R c, (∑ i : Fin (k r), ‖row A (twist N c l a) (χ r i)‖ *
      ‖row B (twist N c l b) (χ r i)‖) / ((r*c).totient:ℝ)) ≤
    (10 * L N / ((c:ℝ)*R)) * (20 * L N^3 * U R A * U R B) := by
  let x := fun (r : ℕ) (i : Fin (k r)) => ‖row A (twist N c l a) (χ r i)‖
  let y := fun (r : ℕ) (i : Fin (k r)) => ‖row B (twist N c l b) (χ r i)‖
  let z := fun r : ℕ => (r:ℝ)/r.totient
  let t := 10 * L N / ((c:ℝ)*R)
  have hl := L_ge N
  have ht0 : 0 ≤ t := by unfold t; positivity
  have hu := U_pos (R:=R) (mem_Icc.mp hA).1
  have hv := U_pos (R:=R) (mem_Icc.mp hB).1
  trans t * (U R B/U R A * (∑ r ∈ D N R c, z r * ∑ i, x r i ^2) +
    U R A/U R B * (∑ r ∈ D N R c, z r * ∑ i, y r i ^2))
  · simp only [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun r hr => ?_
    let X := ∑ i, x r i * y r i
    have hX : 0 ≤ X := by unfold X x y; positivity
    have hz : 0 ≤ z r := by unfold z; positivity
    have he := div_bound hf hm (mem_Ico.mp (mem_filter.mp hr).1).1 hR hc
    change X / _ ≤ _
    rw [div_eq_mul_one_div]
    refine (mul_le_mul_of_nonneg_left he hX).trans ?_
    rw [mul_comm X]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun i _ => pair (x r i) (y r i) _ _ hu hv))
      (mul_nonneg ht0 hz)).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun i _ => le_of_eq (by unfold t z; ring)
  apply mul_le_mul_of_nonneg_left _ ht0
  refine (add_le_add (mul_le_mul_of_nonneg_left (large (c:=c) sv ht hA hR hχ a ha l)
    (show 0 ≤ U R B/U R A by positivity))
    (mul_le_mul_of_nonneg_left (large (c:=c) sv ht hB hR hχ b hb l)
      (show 0 ≤ U R A/U R B by positivity))).trans ?_
  exact le_of_eq (by field_simp;ring)
end Bi
end

noncomputable section
namespace Bi
open Finset
open scoped Classical

lemma algebra (a b c r l : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hr : 0 < r) (hl : 1 ≤ l) :
    1000 * l * (10*l/(c*r) * (20*l^3*(a*(a+2*r))*(b*(b+2*r)))) ≤
    800000 * l^6 * (a^2*b^2) / c * (1/r + 1/a + 1/b + r/(a*b)) := by
  have he : 0 < l := by linarith
  apply le_trans (b := 800000 * l^5 * (a^2*b^2) / c * (1/r + 1/a + 1/b + r/(a*b)))
  · field_simp
    ring_nf
    gcongr <;> norm_num
  · have hl' : l ^ 5 ≤ l ^ 6 := pow_le_pow_right₀ hl (by decide)
    gcongr

set_option maxHeartbeats 1500000 in
lemma finish (sep : Sep) (sv : Sieve) (ht : Tau) (hf : Phi) (hm : PhiMul) (hq : Freq)
    (N A B R c : ℕ) (hN : 2 ≤ N) (hA : A ∈ Icc 1 N) (hB : B ∈ Icc 1 N)
    (hR : R ∈ Icc 1 N) (hc : c ∈ Icc 1 N)
    (k : ℕ → ℕ) (χ : Family k) (hχ : Chars R χ) (a b : ℕ → ℂ)
    (ha : ∀ m ∈ Icc 1 A, ‖a m‖ ≤ (m.divisors.card:ℝ))
    (hb : ∀ n ∈ Icc 1 B, ‖b n‖ ≤ (n.divisors.card:ℝ))
    (F : Family k)
    (hF : ∀ r ∈ D N R c, ∀ i : Fin (k r), ∀ j ∈ Icc 1 (N^2),
        ‖F r i j‖ + (∑ u ∈ Ico 1 (N^2), ‖F r i (u+1) - F r i u‖) ≤ 1) :
    (∑ r ∈ D N R c, (∑ i : Fin (k r), ‖bil A B c a b (χ r i) (F r i)‖) / ((r*c).totient:ℝ)) ≤
      800000 * (1 + Real.log N)^6 * ((A:ℝ)*B) / c *
        (1/(R:ℝ) + 1/Real.sqrt A + 1/Real.sqrt B + (R:ℝ)/Real.sqrt ((A:ℝ)*B)) := by
  let Y (l r : ℕ) (i : Fin (k r)) :=
    ‖row A (twist N c l a) (χ r i)‖ * ‖row B (twist N c l b) (χ r i)‖
  let Z := 10 * L N / ((c:ℝ)*R) * (20 * L N^3 * U R A * U R B)
  have hr := (mem_Icc.mp hR).1
  have hp := (mem_Icc.mp hc).1
  have hxa := (mem_Icc.mp hA).1
  have hxb := (mem_Icc.mp hB).1
  have hu := U_pos (R:=R) hxa
  have hv := U_pos (R:=R) hxb
  have hl := L_ge N
  have hz : 0 ≤ Z := by unfold Z; positivity
  trans ∑ l ∈ range (period N), env N l *
    (∑ r ∈ D N R c, (∑ i, Y l r i) / ((r*c).totient:ℝ))
  · simp only [mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun r hr' => ?_
    obtain ⟨hr1,hr2⟩ := mem_Ico.mp (mem_filter.mp hr').1
    have hs (i : Fin (k r)) := separate sep hN (mem_Icc.mp hA).2 (mem_Icc.mp hB).2 c a b
      (χ r i) (F r i) ((hχ r (hr.trans hr1) hr2.le).2 i).2.1 (hF r hr' i)
    refine (div_le_div_of_nonneg_right (sum_le_sum (fun i _ => hs i)) (by positivity)).trans ?_
    rw [sum_comm,div_eq_mul_inv,sum_mul]
    exact sum_le_sum fun l _ => le_of_eq (by rw [← mul_sum,div_eq_mul_inv,mul_assoc])
  trans 1000 * L N * Z
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (hq N hN) hz)
    rw [sum_mul]
    refine sum_le_sum fun l hl' => mul_le_mul_of_nonneg_left
      (both sv ht hf hm hA hB hr hc hχ a b ha hb l) ?_
    have hs : (l:ℝ) ≤ period N := by exact_mod_cast (mem_range.mp hl').le
    unfold env
    positivity
  have h := algebra (Real.sqrt A) (Real.sqrt B) c R (L N) (by positivity) (by positivity)
    (by positivity) (by positivity) hl
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)] at h
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  exact h
end Bi
end

theorem Conjectures.Goldbach.RoughInducedBilinearConductorSieve : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧
    ∀ N A B R c : ℕ, 2 ≤ N → A ∈ Finset.Icc 1 N → B ∈ Finset.Icc 1 N →
      R ∈ Finset.Icc 1 N → c ∈ Finset.Icc 1 N →
    ∀ (k : ℕ → ℕ) (χ : (r : ℕ) → Fin (k r) → ℕ → ℂ),
      (∀ r : ℕ, 1 ≤ r → r ≤ 2*R →
        (∀ i j : Fin (k r), i ≠ j → ∃ n : ℕ, χ r i n ≠ χ r j n) ∧
        ∀ i : Fin (k r),
          χ r i 1 = 1 ∧
          (∀ m n : ℕ, χ r i (m*n) = χ r i m * χ r i n) ∧
          (∀ n : ℕ, χ r i (n+r) = χ r i n) ∧
          (∀ n : ℕ, Nat.Coprime n r → ‖χ r i n‖ = 1) ∧
          (∀ n : ℕ, ¬ Nat.Coprime n r → χ r i n = 0) ∧
          (∀ d : ℕ, 1 ≤ d → d ∣ r → d < r →
            ∃ a : ℕ, Nat.Coprime a r ∧ a % d = 1 % d ∧ χ r i a ≠ 1)) →
    ∀ a b : ℕ → ℂ,
      (∀ m ∈ Finset.Icc 1 A, ‖a m‖ ≤ (m.divisors.card:ℝ)) →
      (∀ n ∈ Finset.Icc 1 B, ‖b n‖ ≤ (n.divisors.card:ℝ)) →
    let D := (Finset.Ico R (2*R)).filter fun r => r*c ≤ N
    ∀ F : (r : ℕ) → Fin (k r) → ℕ → ℂ,
      (∀ r ∈ D, ∀ i : Fin (k r), ∀ j ∈ Finset.Icc 1 (N^2),
        ‖F r i j‖ + (∑ u ∈ Finset.Ico 1 (N^2), ‖F r i (u+1) - F r i u‖) ≤ 1) →
    let V := fun (r : ℕ) (i : Fin (k r)) =>
      ∑ m ∈ Finset.Icc 1 A, ∑ n ∈ Finset.Icc 1 B,
        if (m*n).Coprime c then a m * b n * χ r i (m*n) * F r i (m*n) else 0
    (∑ r ∈ D, (∑ i : Fin (k r), ‖V r i‖) / ((r*c).totient:ℝ)) ≤
      C * (1 + Real.log N)^6 * ((A:ℝ)*B) / c *
        (1/(R:ℝ) + 1/Real.sqrt A + 1/Real.sqrt B + (R:ℝ)/Real.sqrt ((A:ℝ)*B))) := by
  refine ⟨800000, by norm_num, ?_⟩
  intro N A B R c hN hA hB hR hc k χ hχ a b ha hb D F hF V
  exact Bi.finish Conjectures.Goldbach.RoughFiniteProductFourierSeparation Conjectures.Goldbach.Bombieri1965MultiplicativeLargeSievePrimitive Bi.tau Bi.phi Bi.phi_mul Bi.freq N A B R c hN hA hB hR hc k χ hχ a b ha hb F hF
