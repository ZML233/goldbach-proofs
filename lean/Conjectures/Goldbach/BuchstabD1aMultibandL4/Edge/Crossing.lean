import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Separate

/- A first crossing of M gives a balanced convolution. Small primes
   cancel in pairs. Each large marked prime enters the coefficient of
   its own divisor, with no extra choice of an ordering. -/
noncomputable section
namespace L4Edge
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

def shade (N : ℕ) (m : ℝ) (p : ℕ) : ℝ :=
  if expo N p < floorExp m then 1 else unit N m p

def factor (N : ℕ) (m : ℝ) (d : ℕ) : ℝ :=
  (μ d : ℝ) * ∏ p ∈ d.primeFactors, shade N m p

def Pass (N : ℕ) (m : ℝ) (d : ℕ) : Prop :=
  Squarefree d ∧ ∀ p ∈ d.primeFactors, expo N p < m

def Cross (N : ℕ) (m : ℝ) (d : ℕ) : Prop :=
  m ≤ expo N d ∧ expo N d.minFac < floorExp m ∧ expo N (d / d.minFac) < m

def After (p f : ℕ) : Prop := ∀ q ∈ f.primeFactors, p ≤ q

def chosen (N : ℕ) (m : ℝ) (n : ℕ) : Finset ℕ :=
  n.divisors.filter fun d => Pass N m d ∧
    (expo N d < m ∨ Cross N m d ∧ After d.minFac (n / d))

variable {N n p d q : ℕ} {m : ℝ}

theorem mem_chosen : d ∈ chosen N m n ↔ d ∣ n ∧ n ≠ 0 ∧ Pass N m d ∧
    (expo N d < m ∨ Cross N m d ∧ After d.minFac (n / d)) := by
  simp only [chosen,mem_filter,Nat.mem_divisors,and_assoc]

theorem pass_mul (hp : p.Prime) (hd : 0 < d) :
    Pass N m (p*d) ↔ ¬p ∣ d ∧ expo N p < m ∧ Pass N m d := by
  rw [Pass,Nat.squarefree_mul_iff,hp.coprime_iff_not_dvd,
    Nat.primeFactors_mul hp.ne_zero hd.ne',primeFac hp,singleton_union,forall_mem_insert]
  simp only [hp.squarefree,true_and,Pass,and_left_comm,and_assoc]

theorem factor_mul (hp : p.Prime) (hs : expo N p < floorExp m)
    (hd : 0 < d) (he : ¬ p ∣ d) :
    factor N m (p*d) = -factor N m d := by
  have hv : p ∉ d.primeFactors := fun h => he (Nat.dvd_of_mem_primeFactors h)
  rw [factor,Nat.primeFactors_mul hp.ne_zero hd.ne',primeFac hp,singleton_union,
    prod_insert hv,isMultiplicative_moebius.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr he),
    moebius_apply_prime hp,shade,ite_eq_left hs]
  simp [factor,shade]

theorem after_dvd (hn : 0 < n) (ha : After p n) (hd : d ∣ n) : After p d :=
  fun _ h => ha _ (Nat.primeFactors_mono hd hn.ne' h)

theorem min_after (ha : After p d) (hd : 0 < d) (hd' : d ≠ 1) :
    p ≤ d.minFac := ha _ ((Nat.minFac_prime hd').mem_primeFactors (Nat.minFac_dvd d) hd.ne')

theorem min_mul (hp : p.Prime) (hd : 0 < d) (ha : After p d) :
    (p*d).minFac = p := by
  apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right _ _))
  apply min_after _ (Nat.mul_pos hp.pos hd) (by nlinarith [hp.one_lt])
  rw [After,Nat.primeFactors_mul hp.ne_zero hd.ne',primeFac hp,singleton_union,forall_mem_insert]
  exact ⟨le_rfl,ha⟩

theorem choose_low (hn : 0 < n) (hp : p.Prime) (ha : After p n)
    (hp' : p ∣ n) (hd : d ∈ chosen N m n) (he : ¬ p ∣ d) : expo N d < m := by
  obtain ⟨hdn,_,_,h⟩ := mem_chosen.mp hd
  rcases h with h | ⟨hc,hs⟩
  · exact h
  by_cases hd' : d = 1
  · rw [hd'] at hc ⊢
    simpa using hc.2.2
  have h₀ := Nat.pos_of_dvd_of_pos hdn hn
  have hc' := hp.coprime_iff_not_dvd.mpr he
  have hv : p ∣ n / d := Nat.dvd_div_of_mul_dvd (hc'.symm.mul_dvd_of_dvd_of_dvd hdn hp')
  have h₁ := Nat.div_pos (Nat.le_of_dvd hn hdn) h₀
  have h₂ := hs p (hp.mem_primeFactors hv h₁.ne')
  have heq := (min_after (after_dvd hn ha hdn) h₀ hd').antisymm h₂
  exact (he (heq.symm ▸ Nat.minFac_dvd d)).elim

theorem choose_mul (h : Level N m) (hn : 0 < n) (hp : p.Prime) (ha : After p n)
    (hp' : p ∣ n) (hs : expo N p < floorExp m)
    (hd : d ∈ chosen N m n) (he : ¬ p ∣ d) : p*d ∈ chosen N m n := by
  have hx := choose_low hn hp ha hp' hd he
  obtain ⟨hdn,_,hf,_⟩ := mem_chosen.mp hd
  have hd₀ := Nat.pos_of_dvd_of_pos hdn hn
  have hv := (hp.coprime_iff_not_dvd.mpr he).mul_dvd_of_dvd_of_dvd hp' hdn
  have ht := min_mul hp hd₀ (after_dvd hn ha hdn)
  refine mem_chosen.mpr ⟨hv,hn.ne',(pass_mul hp hd₀).mpr ⟨he,hs.trans (floor_lt h),hf⟩,?_⟩
  rcases lt_or_ge (expo N (p*d)) m with hu|hu
  · exact Or.inl hu
  right
  rw [Cross,ht,Nat.mul_div_cancel_left _ hp.pos]
  exact ⟨⟨hu,hs,hx⟩,after_dvd hn ha (Nat.div_dvd_of_dvd hv)⟩

theorem choose_div (hn : 0 < n) (hp : p.Prime) (ha : After p n)
    (hd : p*d ∈ chosen N m n) : d ∈ chosen N m n ∧ ¬ p ∣ d := by
  obtain ⟨hv,_,hf,hx⟩ := mem_chosen.mp hd
  have hdn := (dvd_mul_left d p).trans hv
  have hd₀ := Nat.pos_of_dvd_of_pos hdn hn
  obtain ⟨he,_,hd'⟩ := (pass_mul hp hd₀).mp hf
  refine ⟨mem_chosen.mpr ⟨hdn,hn.ne',hd',Or.inl ?_⟩,he⟩
  rcases hx with hx | ⟨hc,_⟩
  · exact (expo_mono N hd₀ (Nat.le_mul_of_pos_left d hp.pos)).trans_lt hx
  have ht := hc.2.2
  rwa [min_mul hp hd₀ (after_dvd hn ha hdn),Nat.mul_div_cancel_left _ hp.pos] at ht

theorem cancel (h : Level N m) (hn : 0 < n) (hp : p.Prime) (ha : After p n)
    (hp' : p ∣ n) (hs : expo N p < floorExp m) :
    ∑ d ∈ chosen N m n, factor N m d = 0 := by
  let t := (chosen N m n).filter fun d => ¬ p ∣ d
  have he : (chosen N m n).filter (fun d => p ∣ d) = t.image (p * ·) := by
    ext d
    simp only [t,mem_filter,mem_image]
    constructor
    · rintro ⟨hd,⟨q,rfl⟩⟩
      exact ⟨q,choose_div hn hp ha hd,rfl⟩
    · rintro ⟨q,⟨hq,hq'⟩,rfl⟩
      exact ⟨choose_mul h hn hp ha hp' hs hq hq',dvd_mul_right _ _⟩
  have hfin : ∑ d ∈ t, factor N m (p*d) = ∑ d ∈ t, -factor N m d := by
    apply sum_congr rfl
    intro d hd
    obtain ⟨hh,ht⟩ := mem_filter.mp hd
    exact factor_mul hp hs (Nat.pos_of_dvd_of_pos (mem_chosen.mp hh).1 hn) ht
  rw [← sum_filter_add_sum_filter_not (chosen N m n) (fun d => p ∣ d),he,
      sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he),hfin,sum_neg_distrib]
  exact neg_add_cancel _

end L4Edge
end
