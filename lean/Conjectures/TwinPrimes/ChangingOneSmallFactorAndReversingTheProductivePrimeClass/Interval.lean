import Mathlib

open Filter Finset Topology
noncomputable section
namespace ProductiveT70

def SW : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ N q a : ℕ, 3 ≤ N → 1 ≤ q →
    (q : ℝ) ≤ (Real.log (N : ℝ)) ^ A → Nat.Coprime a q →
    |(∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => n % q = a % q),
      ArithmeticFunction.vonMangoldt n) - ((N : ℝ) / (Nat.totient q : ℝ))| ≤
      C * (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))

def ps (x y : ℝ) := (Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime

def ap (x y : ℝ) := (ps x y).filter fun p => p % 3 = 1

private def psiAP (n : ℕ) :=
  ∑ i ∈ (Icc 1 n).filter (fun i => i % 3 = 1), ArithmeticFunction.vonMangoldt i

private def thetaAP (n : ℕ) :=
  ∑ i ∈ ((Icc 1 n).filter Nat.Prime).filter (fun i => i % 3 = 1), Real.log i

private lemma gapAP (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ psiAP n - thetaAP n ∧
    psiAP n - thetaAP n ≤ 2 * Real.sqrt n * Real.log n := by
  have h := Chebyshev.psi_sub_theta_le (x := (n:ℝ)) (by exact_mod_cast hn)
  have hi : Ioc 0 n = Icc 1 n := by ext i; simp; omega
  unfold Chebyshev.psi Chebyshev.theta at h
  rw [Nat.floor_natCast, hi, sum_filter, ← sum_sub_distrib] at h
  unfold psiAP thetaAP
  rw [sum_filter, sum_filter, sum_filter, ← sum_sub_distrib]
  constructor
  · apply sum_nonneg
    intro i _
    by_cases hp : Nat.Prime i
    · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp only [hp, ite_false, sub_zero]
      split
      · exact ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl
  · refine le_trans (sum_le_sum ?_) h
    intro i _
    by_cases hp : Nat.Prime i
    · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp only [hp, ite_false, sub_zero]
      split
      · exact le_rfl
      · exact ArithmeticFunction.vonMangoldt_nonneg

private lemma thetaAP_est (sw : SW) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, |thetaAP n - (n:ℝ)/2| ≤ η * n := by
  obtain ⟨C,c,hC,hc,H⟩ := sw 1 one_pos
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun n : ℕ => C * Real.exp (-c * Real.sqrt (Real.log n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((Real.tendsto_sqrt_atTop.comp hlog).const_mul_atTop hc)).const_mul C
  have hl := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound
      (show 0 < η/4 by positivity)
  filter_upwards [eventually_ge_atTop 3, hlog.eventually_ge_atTop 3,
      hexp.eventually_le_const (show 0 < η/2 by positivity),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hl] with n hn hL hsmall hlg
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hL0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  simp only [Real.norm_eq_abs, abs_of_nonneg hL0, ← Real.sqrt_eq_rpow,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hlg
  have hb := mul_le_mul_of_nonneg_left hlg (Real.sqrt_nonneg (n:ℝ))
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
  have ht := gapAP n (by omega)
  have hh := H n 3 1 hn (by decide) (by norm_num; exact hL) (by decide)
  have ht3 : Nat.totient 3 = 2 := by decide
  rw [ht3] at hh
  norm_num only [Nat.cast_ofNat, show 1 % 3 = 1 from rfl] at hh
  change |psiAP n - (n:ℝ)/2| ≤ _ at hh
  have hpsi : |psiAP n - (n:ℝ)/2| ≤ (η/2) * n := by
    refine hh.trans ?_
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α := ℝ) n)
  have hgap : psiAP n - thetaAP n ≤ (η/2) * n := by
    nlinarith [ht.2, congrArg (fun t : ℝ => η * t) hs]
  rw [abs_le] at hpsi ⊢
  constructor <;> nlinarith [ht.1]

lemma ap_lower (sw : SW) {b : ℝ} (h1 : 1 < b) (h2 : b ≤ 2) :
    ∀ᶠ x : ℝ in atTop, ((b-1)/8) * x ≤ ((ap x (b*x)).card:ℝ) * Real.log x := by
  have hd : 0 < b - 1 := by linarith
  obtain ⟨m,hm⟩ := eventually_atTop.mp (thetaAP_est sw (η := (b-1)/16) (by positivity))
  filter_upwards [eventually_ge_atTop (m:ℝ),eventually_ge_atTop (8/(b-1)),
      eventually_ge_atTop (2:ℝ)] with x hxm hlarge hx
  have hx0 : 0 < x := by linarith
  have hb : x ≤ b*x := by nlinarith
  let n := ⌊x⌋₊
  let N := ⌊b*x⌋₊
  have hNn : n ≤ N := Nat.floor_mono hb
  have hmn : m ≤ n := Nat.le_floor hxm
  have hw : (b-1)*x/4 ≤ thetaAP N - thetaAP n := by
    have hn : (n:ℝ) ≤ x := Nat.floor_le hx0.le
    have hN : (N:ℝ) ≤ 2*x := (Nat.floor_le (by linarith : 0 ≤ b*x)).trans (by nlinarith)
    have hN' : b*x < (N:ℝ)+1 := Nat.lt_floor_add_one (b*x)
    have hw1 := (abs_le.mp (hm n hmn)).2
    have hw2 := (abs_le.mp (hm N (hmn.trans hNn))).1
    have hpos := (div_le_iff₀ hd).mp hlarge
    nlinarith [mul_le_mul_of_nonneg_left hn hd.le, mul_le_mul_of_nonneg_left hN hd.le]
  have step : (b-1)*x/4 ≤ (ap x (b*x)).card * (2*Real.log x) := by
    unfold thetaAP at hw
    have hsub : ((Icc 1 n).filter Nat.Prime).filter (fun i => i % 3 = 1) ⊆
        ((Icc 1 N).filter Nat.Prime).filter (fun i => i % 3 = 1) := by
      intro i hi
      simp only [mem_filter, mem_Icc] at *
      exact ⟨⟨⟨hi.1.1.1, hi.1.1.2.trans hNn⟩,hi.1.2⟩,hi.2⟩
    have heq : ((Icc 1 N).filter Nat.Prime).filter (fun i => i % 3 = 1) \
        ((Icc 1 n).filter Nat.Prime).filter (fun i => i % 3 = 1) = ap x (b*x) := by
      apply Finset.ext
      intro i
      rw [Finset.mem_sdiff]
      simp only [ap,ps,mem_filter,mem_Icc,mem_Ioc,n,N]
      grind
    have hsum := sum_sdiff (f := fun i : ℕ => Real.log i) hsub
    rw [heq] at hsum
    have hu : (∑ i ∈ ap x (b*x), Real.log i) ≤ (ap x (b*x)).card * (2*Real.log x) := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro i hi
      obtain ⟨hi1,hi2⟩ := mem_filter.mp (mem_filter.mp hi).1
      have hle : (i:ℝ) ≤ b*x :=
        (Nat.cast_le.mpr (mem_Ioc.mp hi1).2).trans (Nat.floor_le (by linarith))
      have hl : b*x ≤ x*x := by nlinarith
      calc Real.log i ≤ Real.log (x*x) :=
             Real.log_le_log (by exact_mod_cast hi2.pos) (hle.trans hl)
           _ = 2 * Real.log x := by rw [Real.log_mul hx0.ne' hx0.ne']; ring
    linarith
  linarith



def cf (p : ℕ) : ℝ := if p.Prime ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1

private lemma cfm : Multipliable cf := by
  let d : ℕ → ℝ := fun p => if p.Prime ∧ 2 < p then 1/((p:ℝ)-1)^2 else 0
  have hd : Summable d := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le ?_ ?_
      ((Real.summable_nat_pow_inv (p := 2)).mpr (by decide))
    · intro i
      unfold d
      split <;> positivity
    · intro i
      unfold d
      split
      · simp [one_div]
      · positivity
  have he : cf = fun p => 1 + (-d) p := by
    ext p
    simp only [cf,d,Pi.neg_apply]
    split <;> ring
  rw [he]
  exact Real.multipliable_one_add_of_summable hd.neg

private lemma cfPrefix (k : ℕ) :
    ((k:ℝ)+2)/(2*((k:ℝ)+1)) ≤ ∏ i ∈ range (k+3), cf i := by
  induction k with
  | zero => norm_num [prod_range_succ,cf]
  | succ k ih =>
    rw [show k+1+3 = k+3+1 by omega, prod_range_succ]
    have h : 1 - 1/((k:ℝ)+2)^2 ≤ cf (k+3) := by
      unfold cf
      split
      · push_cast; ring_nf; exact le_rfl
      · exact sub_le_self _ (by positivity)
    have hn : 0 ≤ 1 - 1/((k:ℝ)+2)^2 := by
      apply sub_nonneg.mpr
      rw [div_le_iff₀ (by positivity)]
      nlinarith [(Nat.cast_nonneg (α:=ℝ) k)]
    have he : ((↑(k+1:ℕ):ℝ)+2)/(2*((↑(k+1:ℕ):ℝ)+1)) =
        ((k:ℝ)+2)/(2*((k:ℝ)+1)) * (1 - 1/((k:ℝ)+2)^2) := by
      push_cast
      field_simp
      ring
    rw [he]
    exact mul_le_mul ih h hn ((by positivity : 0 ≤ ((k:ℝ)+2)/(2*((k:ℝ)+1))).trans ih)

lemma cf_lb : 1/2 ≤ ∏' p : ℕ, cf p := by
  apply ge_of_tendsto (cfm.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 3))
  exact Eventually.of_forall fun k => le_trans (by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)];linarith) (cfPrefix k)

def localProd (a : ℕ) : ℝ :=
  ∏ p ∈ a.primeFactors, if 2 < p then ((p:ℝ)-1)/((p:ℝ)-2) else 1

lemma localProd_lb (a : ℕ) : 1 ≤ localProd a := by
  rw [show (1:ℝ) = ∏ _ ∈ a.primeFactors, (1:ℝ) by simp]
  apply Finset.prod_le_prod₀ (by intros; exact zero_le_one)
  intro i _
  split
  · have hi : (2:ℝ) < i := by exact_mod_cast (by assumption : 2 < i)
    rw [le_div_iff₀ (by linarith)]
    linarith
  · exact le_rfl

def rho (N : ℤ) (a : ℕ) : ℝ := 2 * (∏' p : ℕ, cf p) * localProd N.natAbs * localProd a

lemma rho_lb (N : ℤ) (a : ℕ) : 1 ≤ rho N a := by
  unfold rho
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith [cf_lb]) (localProd_lb _)) (localProd_lb _)

end ProductiveT70
