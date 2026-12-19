import QuarterWeighted13
namespace QuarterFifth.Dyadic11
open Finset Filter
open scoped Classical
noncomputable section

def sf13 (N : ℕ) := (Icc 1 N).filter Squarefree
def local13 (f : ℕ → ℝ) (n : ℕ) := ∏ p ∈ n.primeFactors, f p
def series13 (N : ℕ) (f : ℕ → ℝ) := ∑ n ∈ sf13 N, local13 f n

theorem conv13 (N : ℕ) (f g : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) (hg : ∀ p, 0 ≤ g p) :
    series13 N (fun p => f p + g p) ≤ series13 N f * series13 N g := by
  let S := sf13 N
  let F := fun z : ℕ × ℕ => local13 f z.1 * local13 g z.2
  have hF (z : ℕ × ℕ) : 0 ≤ F z :=
    mul_nonneg (prod_nonneg fun p _ => hf p) (prod_nonneg fun p _ => hg p)
  unfold series13
  rw [sum_mul_sum]
  change _ ≤ ∑ i ∈ S, ∑ j ∈ S, F (i,j)
  rw [← sum_product]
  refine le_trans ?_ (sum_fiberwise_le_sum_of_sum_fiber_nonneg
    (s := S ×ˢ S) (t := S) (g := fun z : ℕ × ℕ => z.1*z.2) (f := F)
    (fun _ _ => sum_nonneg fun z _ => hF z))
  refine sum_le_sum fun n hn => ?_
  obtain ⟨h,hs⟩ := mem_filter.mp hn
  obtain ⟨hn1,hn2⟩ := mem_Icc.mp h
  let P := n.primeFactors
  let d := fun A : Finset ℕ => ∏ p ∈ A, p
  let j := fun A : Finset ℕ => (d A, d (P \ A))
  have hd (A : Finset ℕ) (ha : A ⊆ P) : (d A).primeFactors = A :=
    Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (ha hp)
  have hm (a : ℕ) (ha : a ∣ n) : a ∈ S :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos ha hn1,(Nat.le_of_dvd hn1 ha).trans hn2⟩,
      hs.squarefree_of_dvd ha⟩
  have hj : Set.InjOn j (P.powerset : Set (Finset ℕ)) := by
    intro A ha B hb he
    exact (hd A (mem_powerset.mp ha)).symm.trans
      ((congrArg Nat.primeFactors (congrArg Prod.fst he)).trans (hd B (mem_powerset.mp hb)))
  have sub : P.powerset.image j ⊆ (S ×ˢ S).filter (fun z => z.1*z.2 = n) := by
    intro z hz
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hz
    have he : d A * d (P \ A) = n := by
      unfold d
      rw [mul_comm,prod_sdiff (mem_powerset.mp ha)]
      exact Nat.prod_primeFactors_of_squarefree hs
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hm _ (dvd_of_mul_right_eq _ he),
      hm _ (dvd_of_mul_left_eq _ he)⟩,he⟩
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => hF z))
  rw [local13,prod_add,sum_image hj]
  refine sum_congr rfl fun A ha => ?_
  simp only [F,j,local13,hd A (mem_powerset.mp ha),hd (P \ A) sdiff_subset,P]

def harmonic13 (p : ℕ) : ℝ := 1 / p
def square13 (p : ℕ) : ℝ := 1 / (p:ℝ)^2

theorem harmonic_local13 {n : ℕ} (hs : Squarefree n) : local13 harmonic13 n = 1/(n:ℝ) := by
  unfold local13 harmonic13
  rw [prod_div_distrib,prod_const_one,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]

theorem square_local13 {n : ℕ} (hs : Squarefree n) : local13 square13 n = 1/(n:ℝ)^2 := by
  unfold local13 square13
  rw [prod_div_distrib,prod_const_one,prod_pow,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
private lemma totient_of_squarefree {d : ℕ} (hsq : Squarefree d) (_hd : d ≠ 0) :
    (d.totient : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
  have hprod_eq : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hsq
  suffices ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      ((∏ p ∈ s, p).totient : ℝ) = ∏ p ∈ s, ((p : ℝ) - 1) by
    conv_lhs => rw [← hprod_eq]
    exact this d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  classical
  intro s hs
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : a.Prime := hs a (Finset.mem_insert_self a t)
    have ht_pr : ∀ p ∈ t, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ t, p) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes ha (ht_pr q hq)).mpr (fun heq => hat (heq ▸ hq))
    rw [Finset.prod_insert hat, Finset.prod_insert hat, Nat.totient_mul hcop, Nat.cast_mul,
      Nat.totient_prime ha, Nat.cast_sub ha.one_le, Nat.cast_one, ih ht_pr]

def major13 (p : ℕ) := harmonic13 p + (square13 p + square13 p)
def z13 := 1 + ∑' n : ℕ, square13 n

lemma major_nonneg13 (p : ℕ) : 0 ≤ major13 p := by
  unfold major13 square13 harmonic13
  positivity

lemma series_pos13 (N : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) : 0 ≤ series13 N f :=
  sum_nonneg fun _ _ => prod_nonneg fun i _ => hf i

lemma z_pos13 : 0 < z13 := by
  have : 0 ≤ ∑' n : ℕ, square13 n := tsum_nonneg fun _ => by unfold square13; positivity
  unfold z13
  linarith

theorem major_series13 (N : ℕ) :
    series13 N major13 ≤ (1+Real.log N) * z13^2 := by
  have hh (p : ℕ) : 0 ≤ harmonic13 p := by unfold harmonic13; positivity
  have hs (p : ℕ) : 0 ≤ square13 p := by unfold square13; positivity
  have h1 : series13 N harmonic13 ≤ 1+Real.log N := by
    have he : (∑ i ∈ Icc 1 N, (i:ℝ)⁻¹) ≤ 1+Real.log N := by
      simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
        using harmonic_le_one_add_log N
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (filter_subset Squarefree _)
      (fun i _ _ => by positivity)).trans he)
    exact sum_le_sum fun n hn => (harmonic_local13 (mem_filter.mp hn).2).le.trans_eq (one_div _)
  have h2 : series13 N square13 ≤ z13 := by
    have ht : Summable square13 := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
    refine le_trans ?_ ((ht.sum_le_tsum (sf13 N) (fun n _ => hs n)).trans
      (le_add_of_nonneg_left zero_le_one))
    exact sum_le_sum fun n hn => (square_local13 (mem_filter.mp hn).2).le
  refine (conv13 N harmonic13 (fun p => square13 p + square13 p) hh
    (fun p => add_nonneg (hs p) (hs p))).trans ?_
  rw [sq]
  exact mul_le_mul h1 ((conv13 N square13 square13 hs hs).trans
    (mul_le_mul h2 h2 (series_pos13 N _ hs) z_pos13.le))
    (series_pos13 N _ (fun p => add_nonneg (hs p) (hs p)))
    (add_nonneg zero_le_one (Real.log_natCast_nonneg _))

theorem repeat13 (N k : ℕ) :
    series13 N (fun p => ((k:ℝ)+1)*major13 p) ≤ (series13 N major13)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : (fun p => (((k+1 : ℕ):ℝ)+1)*major13 p) =
        (fun p => ((k:ℝ)+1)*major13 p + major13 p) := by
      funext p
      push_cast
      ring
    rw [he,pow_succ _ (k+1)]
    exact (conv13 N _ major13 (fun p => mul_nonneg (by positivity) (major_nonneg13 p))
      major_nonneg13).trans (mul_le_mul_of_nonneg_right ih (series_pos13 _ _ major_nonneg13))

theorem moment_bound13 (N : ℕ) (T : Finset ℕ) (ht : T ⊆ sf13 N) :
    moment13 T ≤ ((1+Real.log N)*z13^2)^9 := by
  have hr := repeat13 N 8
  norm_num at hr
  refine le_trans ?_ (hr.trans (pow_le_pow_left₀ (series_pos13 _ _ major_nonneg13)
    (major_series13 N) 9))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht
    (fun n _ _ => prod_nonneg fun p _ => mul_nonneg (by norm_num : (0:ℝ) ≤ 9) (major_nonneg13 p)))
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hn0,hs⟩ := mem_filter.mp (ht hn)
  rw [invPhi, totient_of_squarefree hs (Nat.ne_of_gt (mem_Icc.mp hn0).1),
    ← prod_const, ← prod_const_one (s := n.primeFactors), ← prod_div_distrib,
    ← prod_mul_distrib, prod_const_one]
  refine Finset.prod_le_prod₀ ?_ ?_
  · intro p hp
    have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact mul_nonneg (by norm_num) (one_div_nonneg.mpr (by linarith))
  · intro p hp
    have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 9)
    unfold major13 harmonic13 square13
    have hp' : 0 < (p:ℝ)-1 := by linarith
    have hp0 : 0 < (p:ℝ) := by linarith
    field_simp
    linarith

theorem grhWeightedSF13 (hg : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (X : ℕ) (T : Finset ℕ) (b : ℕ → ℝ),
      T ⊆ sf13 (level12 N) → (∀ q ∈ T, N.Coprime q) →
      (∀ q ∈ T, |b q| ≤ (3:ℝ)^q.primeFactors.card) →
      |∑ q ∈ T, b q * delta13 N X q| ≤ C*N / Real.log N^8 := by
  have hz := z_pos13
  obtain ⟨C,hc,h⟩ := conditional13 hg ((2*z13^2)^9) (by positivity)
  refine ⟨C,hc,?_⟩
  filter_upwards [h,parameters12] with N he hp
  obtain ⟨_,hl,_,_,_,_,_,hu,_⟩ := hp
  intro X T b ht hcop hb
  refine he X T b (ht.trans (filter_subset _ _)) hcop hb ?_
  refine (moment_bound13 N T ?_).trans ?_
  · intro q hq
    obtain ⟨hi,hs⟩ := mem_filter.mp (ht hq)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hu⟩,hs⟩
  · rw [← mul_pow]
    have hl0 : 0 < Real.log N := by linarith
    exact pow_le_pow_left₀ (by positivity)
      (by linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg z13)]) 9

#print axioms conv13
#print axioms moment_bound13
#print axioms grhWeightedSF13
end
end QuarterFifth.Dyadic11
