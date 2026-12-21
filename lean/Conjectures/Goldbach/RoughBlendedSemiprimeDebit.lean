import Mathlib

import Conjectures.Goldbach.FixedEvenReflectedPrimesOnFixedFactorSimplex.FSSelberg
import Conjectures.Goldbach.RoughUniformSelbergDenominator

namespace BlendDebit
noncomputable section
open Finset Filter Real
open scoped Classical Topology
open ChenG3SwitchedUpper

def Cfac (p : ℕ) : ℝ := if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
def c := ∏' p, Cfac p
def S := fun N : ℕ => 2*c*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))
def Y := fun N : ℕ => S N*N/(Real.log (N:ℝ))^2
def A := fun (η : ℝ) (N : ℕ) => (Finset.Ico (2:ℕ) N).filter (fun n : ℕ =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧ (N:ℝ)^η ≤ (n.minFac:ℝ))
def D := fun N T : ℕ => (Finset.Icc 1 T).filter (fun d => Squarefree d ∧ d.Coprime N)
def ψ := fun d : ℕ => ∏ p ∈ d.primeFactors, ((p:ℝ)-2)
def Z := fun N T : ℕ => ∑ k ∈ D N T, (ψ k)⁻¹
def rank := fun n : ℕ => n.primeFactorsList.length
def W := fun n : ℕ => max (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d:ℝ) *
      (max (1-2*Real.log (d:ℝ)/Real.log (n:ℝ)) 0)^2) 0
def U := fun (η : ℝ) (N : ℕ) => (A η N).filter (fun n => rank n = 2 ∨ rank n = 3)
def M := fun (η : ℝ) (N : ℕ) => Real.log N / N * ∑ n ∈ U η N, W n
def Δ := fun (η : ℝ) (N q : ℕ) =>
      (∑ n ∈ (U η N).filter (fun n => q ∣ N-n), W n) -
        (∑ n ∈ U η N, W n)/(q.totient:ℝ)
def coeff := fun N rad d : ℕ => (ArithmeticFunction.moebius d:ℝ)*(d.totient:ℝ)/Z N rad *
      ∑ k ∈ (D N rad).filter (fun k => d ∣ k), (ψ k)⁻¹
def rad := fun (N : ℕ) (u : ℝ) => ⌊(N:ℝ)^u⌋₊
def sector := fun (η : ℝ) (N : ℕ) =>
      (U η N).filter (fun n => N-n ∈ A η N ∧ 2 ≤ rank (N-n))
def T := fun (η : ℝ) (N : ℕ) => ∑ n ∈ (U η N).filter (fun n => (N-n).Prime), W n
def E := fun (η : ℝ) (N : ℕ) (a b : ℝ) =>
      ∑ d ∈ D N (rad N a), ∑ e ∈ (D N (rad N b)).filter
        (fun e => ⌊(N:ℝ)^(0.499:ℝ)⌋₊ < Nat.lcm d e),
          coeff N (rad N a) d * coeff N (rad N b) e * Δ η N (Nat.lcm d e)
def J := fun m : ℕ =>
      let x := Real.log (m.minFac:ℝ) / Real.log (m:ℝ)
      (0.2*min (x/0.249) 1 + 1.6*x)^2
def Mbound : Prop :=
      ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ η : ℝ, 0 < η → η ≤ 0.01 →
        ∃ K : ℕ, ∀ N : ℕ, K ≤ N → Even N → M η N ≤ B₀
def Level : Prop :=
      ∀ η : ℝ, 0 < η → η ≤ 0.01 →
      ∃ K : ℕ, ∀ N : ℕ, K ≤ N → Even N →
        (∑ q ∈ (Finset.Icc 1 ⌊(N:ℝ)^((0.499):ℝ)⌋₊).filter (fun q : ℕ => q.Coprime N),
          (q.divisors.card:ℝ)^3 * |Δ η N q|) ≤ (N:ℝ)/(Real.log N)^4

def hit (N r n : ℕ) := ∑ d ∈ (D N r).filter (fun d => d ∣ n), coeff N r d
def payment (g : ℝ) (N n : ℕ) := hit N (rad N g) n
def Den : Prop :=
      ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
        let B := 1 + Real.log (Real.log N)
        S N ≤ c * B ∧ ∀ T : ℕ, 1 ≤ T → T ≤ N →
          |Z N T - Real.log T / S N| ≤ c * B^2

lemma verified : Den := Conjectures.Goldbach.RoughUniformSelbergDenominator

def v (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)^2

lemma v_nonneg (p : ℕ) : 0 ≤ v p := by unfold v; positivity

lemma v_sum : Summable v := by
  rw [← summable_nat_add_iff 1]
  simp [v]

lemma Cfac_pos (p : ℕ) : 0 < Cfac p := by
  unfold Cfac
  split
  · rename_i h
    have hp : 2 < (p:ℝ) := by exact_mod_cast h.2
    exact sub_pos.mpr ((div_lt_one (pow_pos (by linarith : 0 < (p:ℝ)-1) _)).mpr
      (by nlinarith))
  · norm_num

lemma Cfac_prod : HasProd Cfac c ∧ 0 < c := by
  let f := fun p => Cfac p - 1
  have hs : Summable (fun p => ‖f p‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ v_sum
    intro p
    change ‖(if p.Prime ∧ 2 < p then 1-v p else 1) - 1‖ ≤ v p
    split <;> simp [abs_of_nonneg (v_nonneg p),v_nonneg p]
  have he : Cfac = fun p => 1 + f p := by ext p; simp [f]
  have hm : Multipliable Cfac := he.symm ▸ multipliable_one_add_of_summable hs
  refine ⟨hm.hasProd,lt_of_le_of_ne (tprod_nonneg (fun p => (Cfac_pos p).le)) ?_⟩
  symm
  rw [c,he]
  exact tprod_one_add_ne_zero_of_summable (fun p => by simpa [f] using (Cfac_pos p).ne') hs



lemma Spos (N : ℕ) : 0 < S N := by
  unfold S
  refine mul_pos (mul_pos (by norm_num) Cfac_prod.2) (prod_pos fun p hp => ?_)
  have he : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  exact div_pos (by linarith) (by linarith)

lemma Ynn (N : ℕ) : 0 ≤ Y N := div_nonneg
  (mul_nonneg (Spos N).le (Nat.cast_nonneg _)) (sq_nonneg _)

variable {N d k R m : ℕ}

lemma large (he : Even N) (hc : d.Coprime N) {p : ℕ} (hp : p ∈ d.primeFactors) :
    2 < p := by
  obtain ⟨h,hp',-⟩ := Nat.mem_primeFactors.mp hp
  exact lt_of_le_of_ne h.two_le fun e => by
    subst p
    have := Nat.eq_one_of_dvd_coprimes hc hp' (even_iff_two_dvd.mp he)
    omega

lemma psi_pos (he : Even N) (hc : d.Coprime N) : 0 < ψ d := by
  refine prod_pos fun p hp => sub_pos.mpr ?_
  exact_mod_cast large he hc hp

lemma Zpos (he : Even N) (hr : 1 ≤ R) : 0 < Z N R := by
  refine sum_pos (fun k hk => inv_pos.mpr (psi_pos he (mem_filter.mp hk).2.2)) ?_
  exact ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hr⟩,squarefree_one,Nat.coprime_one_left _⟩⟩

set_option maxHeartbeats 1650000 in
lemma corr (hn : 0 < N) (he : Even N) (hd : Squarefree d) (hc : d.Coprime N) :
    S (N*d) = S N * ((d.totient:ℝ) / ψ d) := by
  have hφ : (d.totient:ℝ) = ∏ p ∈ d.primeFactors, ((p:ℝ)-1) := by
    rw [Nat.totient_eq_prod_factorization hd.ne_zero, Finsupp.prod,
      Nat.support_factorization, Nat.cast_prod]
    apply prod_congr rfl
    intro p hp
    obtain ⟨h,hp',-⟩ := Nat.mem_primeFactors.mp hp
    rw [Nat.factorization_eq_one_of_squarefree hd h hp']
    simp [Nat.cast_sub h.one_le]
  have hf : d.primeFactors.filter (fun p => 2 < p) = d.primeFactors :=
    filter_true_of_mem fun p hp => large he hc hp
  have hdj := (Nat.disjoint_primeFactors hn.ne' hd.ne_zero).mpr hc.symm
  rw [hφ,ψ,← prod_div_distrib,S,S,Nat.primeFactors_mul hn.ne' hd.ne_zero,
    filter_union,hf,prod_union (Disjoint.mono_left (filter_subset _ _) hdj)]
  ring

set_option maxHeartbeats 1650000 in
lemma inner_sum (hd : Squarefree d) (hc : d.Coprime N) (R : ℕ) :
    (∑ k ∈ (D N R).filter (fun k => d ∣ k), (ψ k)⁻¹) = (ψ d)⁻¹ * Z (N*d) (R/d) := by
  have dp : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  rw [Z,mul_sum]
  symm
  refine sum_nbij' (fun j => d*j) (fun k => k/d) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [D,mem_filter,mem_Icc,Nat.coprime_mul_iff_right] at hj
    obtain ⟨⟨hj,hjr⟩,hs,hn,hc'⟩ := hj
    have hle := (Nat.le_div_iff_mul_le dp).mp hjr
    rw [mul_comm] at hle
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos dp hj,hle⟩,
      (Nat.squarefree_mul hc'.symm).mpr ⟨hd,hs⟩,Nat.coprime_mul_iff_left.mpr ⟨hc,hn⟩⟩,
      dvd_mul_right _ _⟩
  · intro k hk
    simp only [D,mem_filter,mem_Icc] at hk
    obtain ⟨⟨⟨hkp,hkr⟩,hs,hn⟩,hk⟩ := hk
    obtain ⟨j,rfl⟩ := hk
    have hj : 0 < j := Nat.pos_of_ne_zero fun h => by simp [h] at hkp
    rw [Nat.mul_div_cancel_left _ dp]
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨hj,(Nat.le_div_iff_mul_le dp).mpr (by rwa [mul_comm])⟩,
      hs.squarefree_of_dvd (dvd_mul_left _ _),Nat.coprime_mul_iff_right.mpr ⟨?_,?_⟩⟩
    · exact (Nat.coprime_mul_iff_left.mp hn).2
    · exact (Nat.coprime_of_squarefree_mul hs).symm
  · exact fun _ _ => Nat.mul_div_cancel_left _ dp
  · exact fun _ hk => Nat.mul_div_cancel' (mem_filter.mp hk).2
  · intro j hj
    obtain ⟨_,hj',hcop⟩ := mem_filter.mp hj
    have h := (Nat.coprime_mul_iff_right.mp hcop).2.symm
    rw [ψ,ψ,ψ,Nat.primeFactors_mul dp.ne' hj'.ne_zero,
      prod_union ((Nat.disjoint_primeFactors dp.ne' hj'.ne_zero).mpr h),mul_inv]

variable {η g : ℝ}

/- Compensating each truncated sum by its own singular series eliminates
   the local Euler factors before taking any limits. -/
def K (g : ℝ) (N d : ℕ) := S (N*d) * Z (N*d) (⌊(N:ℝ)^g⌋₊/d)
def μ (d : ℕ) := (ArithmeticFunction.moebius d:ℝ)
def amp (g : ℝ) (N m : ℕ) := ∑ d ∈ m.divisors, μ d * (K g N d / K g N 1)

lemma K_one (N : ℕ) (g : ℝ) : K g N 1 = S N * Z N ⌊(N:ℝ)^g⌋₊ := by simp [K]

lemma K_zero (h : ⌊(N:ℝ)^g⌋₊ < d) : K g N d = 0 := by
  simp [K, Nat.div_eq_of_lt h, Z,D]

lemma cutoff (hn : 0 < N) (hg : 0 < g) : 1 ≤ ⌊(N:ℝ)^g⌋₊ := by
  exact Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast hn) hg.le)

lemma K_pos (hn : 0 < N) (he : Even N) (hg : 0 < g) : 0 < K g N 1 := by
  rw [K_one]
  exact mul_pos (Spos N) (Zpos he (cutoff hn hg))

set_option maxHeartbeats 1650000 in
lemma rep (hn : 0 < N) (he : Even N) (hg : 0 < g) (hm : Squarefree m) (hc : m.Coprime N) :
    payment g N m = amp g N m := by
  let R := ⌊(N:ℝ)^g⌋₊
  have sub : ((D N R).filter fun d => d ∣ m) ⊆ m.divisors :=
    fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hm.ne_zero⟩
  unfold payment hit rad coeff amp
  rw [← sum_subset sub (f := fun d => μ d * (K g N d / K g N 1)) (by
    intro d hd hno
    have dvd := (Nat.mem_divisors.mp hd).1
    have hd' := hm.squarefree_of_dvd dvd
    have hc' := hc.of_dvd_left dvd
    have h : R < d := lt_of_not_ge fun hle => hno (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd'.ne_zero,hle⟩,hd',hc'⟩,dvd⟩)
    rw [K_zero h,zero_div,mul_zero])]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hs,hc'⟩ := (mem_filter.mp (mem_filter.mp hd).1).2
  rw [inner_sum hs hc',K_one,K,corr hn he hs hc']
  unfold μ
  have hsn := Spos N
  have hz := Zpos he (cutoff hn hg)
  have hp := psi_pos he hc'
  field_simp



variable {r t e : ℕ} {a b : ℝ}


/- The longer Selberg coefficient annihilates all the shorter rows except
   the unit row. The divisor transform used here is from FSSelberg. -/
set_option maxHeartbeats 1650000 in
lemma row (he : Even N) (hr : 1 ≤ r) (hd : d ∈ D N r) :
    (∑ j ∈ D N r, coeff N r j / ((Nat.lcm d j).totient:ℝ)) =
      (if d = 1 then (Z N r)⁻¹ else 0) := by
  obtain ⟨dp,_,ds,dc⟩ := mem_Dset_iff.mp (show d ∈ Dset N r from hd)
  have dz : d ≠ 0 := ds.ne_zero
  have ht : (d.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr dp).ne'
  have aux (j) (hj : j ∈ D N r) : coeff N r j / ((Nat.lcm d j).totient:ℝ) =
      ∑ l ∈ d.divisors, if l ∣ j then (ψ l / d.totient) * (coeff N r j / j.totient) else 0 := by
    obtain ⟨jp,_,js,_⟩ := mem_Dset_iff.mp (show j ∈ Dset N r from hj)
    have gs := ds.squarefree_of_dvd (Nat.gcd_dvd_left d j)
    have ef : d.divisors.filter (fun l => l ∣ j) = (d.gcd j).divisors := by
      ext l
      simp [Nat.mem_divisors,Nat.dvd_gcd_iff,dz,gs.ne_zero]
    have h1 : ((d.gcd j).totient:ℝ) = ∑ l ∈ (d.gcd j).divisors, ψ l :=
      totient_eq_sum_psiSieve_divisors gs gs.ne_zero
    have h2 := totient_lcm_mul_gcd_of_squarefree ds js dz js.ne_zero
    have hj' : (j.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr jp).ne'
    have hl : ((d.lcm j).totient:ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero dz js.ne_zero))).ne'
    rw [← sum_filter,ef,← sum_mul,← Finset.sum_div,← h1]
    field_simp
    linear_combination -coeff N r j * h2
  rw [sum_congr rfl aux,sum_comm]
  trans (∑ l ∈ d.divisors, (ArithmeticFunction.moebius l:ℝ)) / (d.totient * Z N r)
  · rw [Finset.sum_div]
    apply sum_congr rfl
    intro l hl
    have ld := (Nat.mem_divisors.mp hl).1
    have hv : l ∈ Dset N r := dvd_mem_Dset hd ld
    have hp := psi_pos he (dc.of_dvd_left ld)
    have hz := Zpos he hr
    have eq : (∑ j ∈ (D N r).filter (fun j => l ∣ j), coeff N r j / (j.totient:ℝ)) =
        (ArithmeticFunction.moebius l:ℝ) / (Z N r * ψ l) :=
      sum_div_totient_eq_mu_div_psi he hr hv
    rw [← sum_filter,← mul_sum,eq]
    field_simp
  rw [sum_divisors_moebius_real d dp]
  split
  · subst d; simp
  · simp

lemma main_form (he : Even N) (hr : 1 ≤ r) (ht : r ≤ t) :
    (∑ d ∈ D N r, ∑ j ∈ D N t,
      coeff N r d * coeff N t j / ((Nat.lcm d j).totient:ℝ)) = (Z N t)⁻¹ := by
  have sub (d) (hd : d ∈ D N r) : d ∈ D N t := by
    obtain ⟨h,hs⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans ht⟩,hs⟩
  simp_rw [mul_div_assoc,← mul_sum]
  rw [sum_eq_single 1]
  · rw [row he (hr.trans ht) (one_mem_Dset (hr.trans ht)),show coeff N r 1 = 1 from lambda_one hr]
    simp
  · intro d hd hd'
    rw [row he (hr.trans ht) (sub d hd),if_neg hd',mul_zero]
  · exact fun h => False.elim (h (one_mem_Dset hr))



def strip (N : ℕ) := (Icc 1 (rad N 0.499)).filter (fun q => q.Coprime N)
def near (η : ℝ) (N r t : ℕ) := ∑ d ∈ D N r, ∑ j ∈ (D N t).filter
    (fun j => ¬rad N 0.499 < Nat.lcm d j), coeff N r d * coeff N t j * Δ η N (Nat.lcm d j)
def levelCost (η : ℝ) (N : ℕ) := ∑ q ∈ strip N, (q.divisors.card:ℝ)^3 * |Δ η N q|

set_option maxHeartbeats 1650000 in
lemma near_le (he : Even N) (hr : 1 ≤ r) (ht : 1 ≤ t) (η : ℝ) :
    |near η N r t| ≤ levelCost η N := by
  let B := ((D N r) ×ˢ (D N t)).filter (fun z => ¬rad N 0.499 < Nat.lcm z.1 z.2)
  let L : ℕ × ℕ → ℕ := fun z => Nat.lcm z.1 z.2
  have mem (z) (hz : z ∈ B) : L z ∈ strip N := by
    obtain ⟨hpq,hl⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hpq
    obtain ⟨hx₁,hx₂⟩ := mem_filter.mp hx
    obtain ⟨hy₁,hy₂⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Nat.lcm_ne_zero
      hx₂.1.ne_zero hy₂.1.ne_zero),le_of_not_gt hl⟩,
      (Nat.coprime_mul_iff_left.mpr ⟨hx₂.2,hy₂.2⟩).of_dvd_left
        (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))⟩
  let f := fun z : ℕ × ℕ => coeff N r z.1 * coeff N t z.2 * Δ η N (L z)
  have h : near η N r t = ∑ z ∈ B, f z := by
    unfold B near
    rw [sum_filter,sum_product]
    simp only [sum_filter,L,f]
  rw [h,← sum_fiberwise_of_maps_to (g := L) mem]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
  have hq' := (mem_Icc.mp (mem_filter.mp hq).1).1
  let Bq := B.filter (fun z => L z = q)
  have sub : Bq ⊆ q.divisors ×ˢ q.divisors := by
    intro z hz
    have eq := (mem_filter.mp hz).2
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr
      ⟨eq ▸ Nat.dvd_lcm_left _ _,by omega⟩,Nat.mem_divisors.mpr
      ⟨eq ▸ Nat.dvd_lcm_right _ _,by omega⟩⟩
  have hc : Bq.card ≤ q.divisors.card ^ 3 := by
    have hx : 1 ≤ q.divisors.card := card_pos.mpr
      ⟨1,Nat.mem_divisors.mpr ⟨one_dvd q,by omega⟩⟩
    refine (card_le_card sub).trans ?_
    rw [card_product,pow_succ,sq]
    exact Nat.le_mul_of_pos_right _ hx
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _z ∈ Bq, |Δ η N q| := by
      apply sum_le_sum
      intro z hz
      obtain ⟨hz,eq⟩ := mem_filter.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hz).1
      have hh : |coeff N r z.1| ≤ 1 := abs_lambda_le_one he hr hx
      have hh' : |coeff N t z.2| ≤ 1 := abs_lambda_le_one he ht hy
      unfold f
      rw [eq,abs_mul,abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ hh (abs_nonneg _) hh')
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (abs_nonneg _)



def bil (η : ℝ) (N : ℕ) (a b : ℝ) :=
  ∑ n ∈ U η N, W n * (payment a N (N-n) * payment b N (N-n))

set_option maxHeartbeats 1650000 in
lemma expanded (η : ℝ) (N r t : ℕ) :
    (∑ n ∈ U η N, W n * (hit N r (N-n) * hit N t (N-n))) =
    ∑ d ∈ D N r, ∑ j ∈ D N t, coeff N r d * coeff N t j *
      ∑ n ∈ (U η N).filter (fun n => Nat.lcm d j ∣ N-n), W n := by
  have eq (n) : W n * (hit N r (N-n) * hit N t (N-n)) =
      ∑ d ∈ D N r, ∑ j ∈ D N t, coeff N r d * coeff N t j *
        (if Nat.lcm d j ∣ N-n then W n else 0) := by
    unfold hit
    rw [sum_filter,sum_filter, sum_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun d _ => sum_congr rfl fun j _ => ?_
    simp only [Nat.lcm_dvd_iff]
    split_ifs <;> first | ring1 | tauto
  simp_rw [eq]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  simp only [sum_filter,mul_sum]

set_option maxHeartbeats 1650000 in
lemma eval_bil (he : Even N) (ha : 1 ≤ rad N a) (hab : rad N a ≤ rad N b) (η : ℝ) :
    bil η N a b = (∑ n ∈ U η N, W n) / Z N (rad N b) + E η N a b +
      near η N (rad N a) (rad N b) := by
  have main := main_form he ha hab
  unfold bil payment
  rw [expanded, div_eq_mul_inv _ (Z N _),← main]
  unfold E near
  simp only [mul_sum]
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [add_assoc]
  have eq : (∑ j ∈ (D N (rad N b)).filter (fun j => ⌊(N:ℝ)^(0.499:ℝ)⌋₊ < Nat.lcm d j),
        coeff N (rad N a) d * coeff N (rad N b) j * Δ η N (Nat.lcm d j)) +
      (∑ j ∈ (D N (rad N b)).filter (fun j => ¬rad N 0.499 < Nat.lcm d j),
        coeff N (rad N a) d * coeff N (rad N b) j * Δ η N (Nat.lcm d j)) =
       ∑ j ∈ D N (rad N b), coeff N (rad N a) d * coeff N (rad N b) j * Δ η N (Nat.lcm d j) :=
    sum_filter_add_sum_filter_not _ _ _
  rw [eq,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold Δ
  rw [← mul_sum]
  ring

lemma rad_mono (hn : 0 < N) (hab : a ≤ b) : rad N a ≤ rad N b :=
  Nat.floor_mono (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hab)

lemma small_err (η : ℝ) (hn : 0 < N) (ha : 0 < a) (hb : 0 < b) (hab : a+b ≤ 0.499) :
    E η N a b = 0 := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  refine sum_eq_zero fun d hd => sum_eq_zero fun j hj => ?_
  obtain ⟨hj,hgt⟩ := mem_filter.mp hj
  obtain ⟨hdp,hdr⟩ := mem_Icc.mp (mem_filter.mp hd).1
  obtain ⟨hjp,hjr⟩ := mem_Icc.mp (mem_filter.mp hj).1
  have hl : (Nat.lcm d j:ℝ) ≤ (N:ℝ)^(0.499:ℝ) := calc
    _ ≤ (d:ℝ)*j := by exact_mod_cast Nat.lcm_le_mul hdp hjp
    _ ≤ (N:ℝ)^a * (N:ℝ)^b := by
      apply mul_le_mul ((Nat.le_floor_iff (by positivity)).mp hdr)
        ((Nat.le_floor_iff (by positivity)).mp hjr) <;> positivity
    _ ≤ _ := by rw [← rpow_add (by positivity)]; exact rpow_le_rpow_of_exponent_le hn' hab
  exact False.elim ((not_lt.mpr (Nat.le_floor hl)) hgt)



def L (N : ℕ) := log (log N)
lemma floor_error {x : ℝ} (hx : 0 < x) :
    |log ⌊x⌋₊ - max (log x) 0| ≤ 1 := by
  by_cases h : x < 1
  · rw [Nat.floor_eq_zero.mpr h,Nat.cast_zero,log_zero,max_eq_right (log_nonpos hx.le h.le)]
    norm_num
  have h1 := le_of_not_gt h
  have hp : 1 ≤ (⌊x⌋₊:ℝ) := by exact_mod_cast (Nat.floor_pos.mpr h1 : 1 ≤ ⌊x⌋₊)
  have hp' : 0 < (⌊x⌋₊:ℝ) := by linarith
  rw [max_eq_left (log_nonneg h1),abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (log_le_log hp' (Nat.floor_le hx.le)))]
  have h' := log_le_log hx (by linarith [Nat.lt_floor_add_one x] : x ≤ 2*⌊x⌋₊)
  rw [log_mul (by norm_num) hp'.ne'] at h'
  linarith [log_two_lt_d9]

lemma Lbound (hn : 1 < N) (hl : 1 ≤ L N) (hd : 0 < d) (hdn : d ≤ N) :
    1 + L (N*d) ≤ 3 * L N := by
  have hn' : (1:ℝ) < N := by exact_mod_cast hn
  have hp : (0:ℝ) < N := by linarith
  have h : log ((N:ℝ)*d) ≤ 2*log N := by
    rw [log_mul hp.ne' (by positivity)]
    linarith [log_le_log (by positivity : (0:ℝ) < d) (by exact_mod_cast hdn : (d:ℝ) ≤ N)]
  have hu : (1:ℝ) < (N:ℝ)*d := hn'.trans_le
    (le_mul_of_one_le_right hp.le (by exact_mod_cast hd))
  have hw := log_le_log (log_pos hu) h
  rw [log_mul (by norm_num) (log_pos hn').ne'] at hw
  unfold L at *
  rw [Nat.cast_mul]
  linarith [log_two_lt_d9]

def Bound (b : ℝ) (M : ℕ) := ∀ N : ℕ, M ≤ N → Even N →
    S N ≤ b * (1+L N) ∧ ∀ T : ℕ, 1 ≤ T → T ≤ N →
      |Z N T - log T/S N| ≤ b * (1+L N)^2

set_option maxHeartbeats 1650000 in
lemma denom {b : ℝ} (hb : 0 < b) {M : ℕ} (h : Bound b M)
    (hn : M ≤ N) (he : Even N) (hr : R ≤ N) :
    |S N * Z N R - log R| ≤ b^2 * (1+L N)^3 := by
  obtain ⟨hu,hv⟩ := h N hn he
  have hp := Spos N
  have hl : 0 < 1+L N := pos_of_mul_pos_right (hp.trans_le hu) hb.le
  by_cases hr' : R = 0
  · subst R
    simp [Z,D]
    positivity
  calc
    _ = S N * |Z N R - log R / S N| := by
      rw [← abs_of_pos hp, ← abs_mul,abs_of_pos hp,mul_sub,mul_div_cancel₀ _ hp.ne']
    _ ≤ (b*(1+L N)) * (b*(1+L N)^2) :=
      mul_le_mul hu (hv R (by omega) hr) (abs_nonneg _) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1650000 in
lemma mainK (hg : g ≤ 1) {b : ℝ} (hb : 0 < b) {M : ℕ} (h : Bound b M)
    (hn : 1 < N) (hn' : M ≤ N) (hl : 1 ≤ L N) (he : Even N)
    (hd : 0 < d) (hdn : d ≤ N) :
    |K g N d - max (g * log N - log d) 0| ≤ 27*b^2*(L N)^3+1 := by
  have hlo : (1:ℝ) < N := by exact_mod_cast hn
  have nd : N ≤ N*d := Nat.le_mul_of_pos_right _ hd
  have hcut : ⌊(N:ℝ)^g⌋₊/d ≤ N*d := by
    refine (Nat.div_le_self _ _).trans (le_trans ?_ nd)
    have hle := rpow_le_rpow_of_exponent_le hlo.le hg
    rw [rpow_one] at hle
    exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^g)).trans hle
  have hK := denom hb h (hn'.trans nd) (he.mul_right d) hcut
  have hB := Lbound hn hl hd hdn
  have hpow : (1+L (N*d))^3 ≤ (3*L N)^3 :=
    pow_le_pow_left₀ (pos_of_mul_pos_right ((Spos _).trans_le
      (h _ (hn'.trans nd) (he.mul_right d)).1) hb.le).le hB _
  have hs := floor_error (by positivity : 0 < (N:ℝ)^g/d)
  rw [Nat.floor_div_natCast,log_div (by positivity) (by positivity),
    log_rpow (by positivity)] at hs
  exact (abs_sub_le _ _ _).trans (add_le_add
    (hK.trans ((mul_le_mul_of_nonneg_left hpow (sq_nonneg b)).trans_eq (by ring))) hs)


lemma small (b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (27*b^2+7)*(L N)^3 ≤ δ * log N := by
  have ha : (fun x : ℝ => log x ^ (3:ℕ)) =o[atTop] (fun x => x) := by
    simpa using (isLittleO_log_rpow_rpow_atTop (3:ℕ) zero_lt_one)
  have ev := ((ha.const_mul_left (27*b^2+7)).bound hδ)
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually ev] with N h
  simp only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (log_natCast_nonneg _)] at h
  exact (le_abs_self _).trans h


lemma estimate (hg : g ≤ 1) {δ : ℝ} (hp : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ d : ℕ, 0 < d → d ≤ N →
      |K g N d - max (g * log N - log d) 0| ≤ δ * log N := by
  obtain ⟨b,hb,M,h⟩ := verified
  have hlim : Tendsto L atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop M,
    hlim.eventually (eventually_ge_atTop 1),small b hp] with N hn hm hL hs
  intro he d hd hd'
  have hi := mainK hg hb h hn hm hL he hd hd'
  have e : L N ≤ (L N)^3 := le_self_pow₀ hL (by decide)
  exact hi.trans (le_trans (by linarith : 27*b^2*(L N)^3+1 ≤ (27*b^2+7)*(L N)^3) hs)



def V (g : ℝ) (m d : ℕ) := max (1-log d/(g*log m)) 0
def Vsum (g : ℝ) (m : ℕ) := ∑ d ∈ m.divisors, μ d * V g m d


lemma Vabs (hgp : 0 < g) (m d : ℕ) : |V g m d| ≤ 1 := by
  have e := div_nonneg (log_natCast_nonneg d) (mul_nonneg hgp.le (log_natCast_nonneg m))
  rw [V,abs_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ e) zero_le_one

set_option maxHeartbeats 1650000 in
lemma shift (hgp : 0 < g) (hg : g ≤ 1) (hn : 1 < N) (hm : m ∈ A η N) (d : ℕ) :
    |max (g * log N - log d) 0 - g * log N * V g m d| ≤ 6 * L N := by
  obtain ⟨hmn,_,_,ht,_,_⟩ := mem_filter.mp hm
  obtain ⟨hp,hlt⟩ := mem_Ico.mp hmn
  have hn' : (1:ℝ) < N := by exact_mod_cast hn
  have hmp : (1:ℝ) < m := by exact_mod_cast hp
  have hnp := log_pos hn'
  have hm' := log_pos hmp
  have ha := log_le_log (by positivity) ht
  rw [log_mul (by positivity) (by positivity),log_pow] at ha
  have hl := log_le_log (by positivity : (0:ℝ) < m)
    (by exact_mod_cast hlt.le : (m:ℝ) ≤ N)
  have hdif : |g * log N - g * log m| ≤ 3 * L N := by
    rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hl hgp.le))]
    unfold L
    norm_num at ha
    nlinarith
  have eq : g * log m * V g m d = max (g * log m - log d) 0 := by
    rw [V,mul_max_of_nonneg _ _ (mul_pos hgp hm').le,mul_zero,mul_sub,
      mul_one,mul_div_cancel₀ _ (mul_pos hgp hm').ne']
  have h₁ : |max (g * log N - log d) 0 - g * log m * V g m d| ≤ 3 * L N := by
    rw [eq]
    exact (abs_max_sub_max_le_abs _ _ _).trans (by rwa [sub_sub_sub_cancel_right])
  have h₂ : |g * log m * V g m d - g * log N * V g m d| ≤ 3 * L N := by
    rw [← sub_mul, abs_mul, abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Vabs hgp _ _)).trans hdif
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

lemma nearK (hgp : 0 < g) (hg : g ≤ 1) {b δ : ℝ} (hb : 0 < b) {M : ℕ} (h : Bound b M)
    (hn : 1 < N) (hn' : M ≤ N) (hl : 1 ≤ L N) (he : Even N)
    (hδ : (27*b^2+7)*(L N)^3 ≤ δ * log N)
    (hm : m ∈ A η N) (hd : 0 < d) (hdn : d ≤ N) :
    |K g N d - g * log N * V g m d| ≤ δ * log N := by
  have ha := mainK hg hb h hn hn' hl he hd hdn
  have hi := shift hgp hg hn hm d
  have e : L N ≤ (L N)^3 := le_self_pow₀ hl (by decide)
  exact (abs_sub_le _ _ _).trans ((add_le_add ha hi).trans ((by linarith :
    27*b^2*(L N)^3+1+6*L N ≤ (27*b^2+7)*(L N)^3).trans hδ))

lemma divide (hg : 0.2 ≤ g) {x y v δ t : ℝ} (ht : 0 < t) (hδ : δ ≤ 1/10) (hv : |v| ≤ 1)
    (hx : |x - g*t*v| ≤ δ*t) (hy : |y - g*t| ≤ δ*t) :
    |x/y - v| ≤ 20*δ := by
  have hδ' := mul_le_mul_of_nonneg_right hδ ht.le
  have hy' := (abs_le.mp hy).1
  have hp : t/10 ≤ y := by linarith [mul_le_mul_of_nonneg_right hg ht.le]
  have hpy : 0 < y := by linarith
  have hd := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hy) ht
  rw [div_sub' hpy.ne', abs_div,abs_of_pos hpy,div_le_iff₀ hpy]
  have he : |g*t*v - y*v| ≤ δ*t := by
    rw [← sub_mul, abs_mul, abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans hy
  have e := (abs_sub_le _ _ _).trans (add_le_add hx he)
  linarith [mul_le_mul_of_nonneg_left hp hd]

set_option maxHeartbeats 1650000 in
lemma close_coeff (hg' : 0.2 ≤ g) (hg : g ≤ 1) (η : ℝ) {δ : ℝ} (hp : 0 < δ) (hl : δ ≤ 1/10) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ m ∈ A η N, ∀ d ∈ m.divisors,
      |K g N d / K g N 1 - V g m d| ≤ 20*δ := by
  obtain ⟨b,hb,M,h⟩ := verified
  have hgp : 0 < g := by linarith
  have hlim : Tendsto L atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop M,
    hlim.eventually (eventually_ge_atTop 1),small b hp] with N hn hm hL hs
  intro he m hma d hd
  have hmn := (mem_Ico.mp (mem_filter.mp hma).1).2.le
  have e := nearK hgp hg hb h hn hm hL he hs hma (d := 1) zero_lt_one hn.le
  have e' : V g m 1 = 1 := by simp [V]
  rw [e',mul_one] at e
  exact divide hg' (log_pos (by exact_mod_cast hn)) hl (Vabs hgp m d)
    (nearK hgp hg hb h hn hm hL he hs hma (Nat.pos_of_mem_divisors hd)
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1).trans hmn)) e


lemma rough_one (hn : 1 < N) (he : Even N) (hg : 0 < g) (hge : g < η)
    (hm : m ∈ A η N) : payment g N m = 1 := by
  obtain ⟨hmn,hs,hc,_,_,hf⟩ := mem_filter.mp hm
  rw [rep (by omega) he hg hs hc,amp,sum_eq_single 1]
  · rw [μ,ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul,
      div_self (K_pos (by omega) he hg).ne']
  · intro d hd hd'
    have hdpos := Nat.pos_of_mem_divisors hd
    have h' := Nat.minFac_le_of_dvd (by omega : 2 ≤ d) (Nat.mem_divisors.mp hd).1
    have h : (N:ℝ)^g < d :=
      (rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hn) hge).trans_le
        (hf.trans (by exact_mod_cast h'))
    rw [K_zero (Nat.floor_lt (by positivity) |>.mpr h),zero_div,mul_zero]
  · exact fun h => False.elim (h (Nat.mem_divisors.mpr ⟨one_dvd _,hs.ne_zero⟩))

lemma divisor_size (hs : Squarefree m) : m.divisors.card = 2^(rank m) := by
  have h : m.primeFactors.card = rank m := by
    rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup
      ((Nat.squarefree_iff_nodup_primeFactorsList hs.ne_zero).mp hs)]
    rfl
  rw [Nat.card_divisors hs.ne_zero, ← h, ← prod_const]
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨hp,hp',-⟩ := Nat.mem_primeFactors.mp hp
  rw [Nat.factorization_eq_one_of_squarefree hs hp hp']

lemma μabs (d : ℕ) : |μ d| ≤ 1 := by
  unfold μ
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))

lemma divsum (m : ℕ) {f : ℕ → ℝ} {t : ℝ} (h : ∀ d ∈ m.divisors, |f d| ≤ t) :
    |∑ d ∈ m.divisors, μ d * f d| ≤ (m.divisors.card:ℝ)*t := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun d hd => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (μabs d)).trans (h d hd)

lemma W_nn (m : ℕ) : 0 ≤ W m := le_max_right _ _

lemma sqdiff {x y δ b : ℝ} (hb : 0 < b) (hδ : δ ≤ 1/20)
    (h : |x-y| ≤ b*(20*δ)) (hy : |y| ≤ b) :
    |x^2-y^2| ≤ δ*(60*b^2) := by
  have hl : |x-y| ≤ b := h.trans (mul_le_of_le_one_right hb.le (by linarith))
  have ha : |x+y| ≤ 3*b := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hl,abs_le.mp hy]
  rw [sq_sub_sq,abs_mul]
  exact (mul_le_mul ha h (abs_nonneg _) (by positivity)).trans_eq (by ring)





def x (m : ℕ) := log m.minFac / log m

set_option maxHeartbeats 1650000 in
lemma factors (hs : Squarefree m) (hk : rank m = 2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ m = p*q ∧ m.minFac = p ∧
      m.divisors = {1,p,q,m} := by
  obtain ⟨p,q,h⟩ := List.length_eq_two.mp (show m.primeFactorsList.length = 2 from hk)
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (n := m) (by simp [h])
  have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (n := m) (by simp [h])
  have hu := (Nat.primeFactorsList_sorted m).pairwise
  have hv := (Nat.squarefree_iff_nodup_primeFactorsList hs.ne_zero).mp hs
  simp [h] at hu hv
  have hm : m = p*q := by simpa [h] using (Nat.prod_primeFactorsList hs.ne_zero).symm
  have hp1 := hp.one_lt
  have hq1 := hq.one_lt
  have hqm : q < m := hm.symm ▸ (by nlinarith : q < p*q)
  refine ⟨p,q,hp,hq,by omega,hm,?_,?_⟩
  · have hi := (Nat.mem_primeFactorsList hs.ne_zero).mpr
      ⟨Nat.minFac_prime (show m ≠ 1 by omega),Nat.minFac_dvd m⟩
    have hj := Nat.minFac_le_of_dvd hp.two_le (show p ∣ m by rw [hm]; exact dvd_mul_right _ _)
    simp [h] at hi
    omega
  · symm
    apply eq_of_subset_of_card_le
    · intro d hd
      simp only [mem_insert,mem_singleton] at hd
      refine Nat.mem_divisors.mpr ⟨?_,hs.ne_zero⟩
      rcases hd with rfl|rfl|rfl|rfl
      · exact one_dvd _
      · rw [hm]; exact dvd_mul_right _ _
      · rw [hm]; exact dvd_mul_left _ _
      · exact dvd_refl _
    · rw [divisor_size hs,hk]
      simp [hv,ne_of_lt (show 1 < p by omega),ne_of_lt (show 1 < q by omega),
        ne_of_lt (show 1 < m by omega),ne_of_lt (show p < m by omega),hqm.ne]

set_option maxHeartbeats 1650000 in
lemma val_pair (hs : Squarefree m) (hk : rank m = 2) (hg : 0 < g) (hg' : g ≤ 0.5) :
    Vsum g m = min (x m / g) 1 ∧ x m ≤ 0.5 := by
  obtain ⟨p,q,hp,hq,hlt,hm,hmin,hd⟩ := factors hs hk
  have hp1 := hp.one_lt
  have hq1 := hq.one_lt
  have hqm : q < m := hm.symm ▸ (by nlinarith : q < p*q)
  have hp' : (1:ℝ) < p := by exact_mod_cast hp1
  have hq' : (p:ℝ) < q := by exact_mod_cast hlt
  have hm' := log_pos (by exact_mod_cast (show 1 < m by omega) : (1:ℝ) < m)
  have hl := log_le_log (by positivity) hq'.le
  have he : log m = log p + log q := by rw [hm,Nat.cast_mul,log_mul (by positivity) (by positivity)]
  have hq0 : V g m q = 0 := by
    apply max_eq_right
    rw [sub_nonpos,le_div_iff₀ (by positivity)]
    nlinarith
  have hm0 : V g m m = 0 := by
    apply max_eq_right
    rw [sub_nonpos,le_div_iff₀ (by positivity)]
    nlinarith
  unfold x
  rw [hmin]
  refine ⟨?_,(div_le_iff₀ hm').mpr (by linarith)⟩
  unfold Vsum
  rw [hd,sum_insert (by simp; omega),sum_insert (by simp; omega),sum_insert (by simp; omega),
    sum_singleton,hq0,hm0,show V g m 1 = 1 by simp [V],μ,μ,ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime hp]
  simp only [Int.cast_one,Int.cast_neg,mul_zero,add_zero,one_mul,neg_mul]
  rw [V,show log p / log m / g = log p / (g * log m) by rw [div_div, mul_comm (log m)]]
  grind



def mix (N m : ℕ) := 0.2 * payment 0.249 N m + 0.8 * payment 0.5 N m

lemma approx (hg : 0.2 ≤ g) (hg' : g ≤ 0.5) (η : ℝ) {δ : ℝ} (hp : 0 < δ) (hl : δ ≤ 1/10) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ m ∈ A η N, rank m = 2 →
      |payment g N m - min (x m / g) 1| ≤ 4*(20*δ) := by
  filter_upwards [eventually_gt_atTop 0,close_coeff hg (by linarith) η hp hl] with N hn h
  intro he m hm hk
  obtain ⟨_,hs,hc,_⟩ := mem_filter.mp hm
  have hgp : 0 < g := by linarith
  rw [rep hn he hgp hs hc,← (val_pair hs hk hgp hg').1,amp,Vsum,← sum_sub_distrib]
  simp_rw [← mul_sub]
  have hj := divsum m (f := fun d => K g N d / K g N 1 - V g m d) (h he m hm)
  rw [divisor_size hs,hk] at hj
  norm_num at hj ⊢
  exact hj

set_option maxHeartbeats 1650000 in
lemma approx_mix (η : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ m ∈ A η N, rank m = 2 →
      J m ≤ mix N m ^ 2 + ε := by
  let δ := min (ε/960) (1/20)
  have hp : 0 < δ := by unfold δ; positivity
  have hl : δ ≤ 1/20 := min_le_right _ _
  have hl' : δ ≤ ε/960 := min_le_left _ _
  filter_upwards [approx (g := 0.249) (by norm_num) (by norm_num) η hp (by linarith),
    approx (g := 0.5) (by norm_num) (by norm_num) η hp (by linarith)] with N h h'
  intro he m hm hk
  have hx := (val_pair (mem_filter.mp hm).2.1 hk (by norm_num : (0:ℝ) < 0.5) le_rfl).2
  have hx' : 0 ≤ x m := div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)
  have h1 := abs_le.mp (h he m hm hk)
  have h2 := abs_le.mp (h' he m hm hk)
  rw [show x m / 0.5 = 2 * x m by norm_num; ring, min_eq_left (by linarith : 2*x m ≤ 1)] at h2
  let v := 0.2 * min (x m / 0.249) 1 + 1.6 * x m
  have ht : |mix N m - v| ≤ 4*(20*δ) := by
    unfold mix v
    rw [abs_le]; constructor <;> linarith
  have hv : |v| ≤ 4 := by
    unfold v
    rw [abs_of_nonneg (by positivity)]
    linarith [min_le_right (x m/0.249) 1]
  have hs := (abs_le.mp (sqdiff (by norm_num : (0:ℝ) < 4) hl ht hv)).1
  change v^2 ≤ _
  linarith




set_option maxHeartbeats 1650000 in
lemma invK (hb : 0 < b) (hb' : b ≤ 1) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ N : ℕ in atTop, Even N → log N / K b N 1 ≤ 1/b + u := by
  let δ := b*u / (1/b+u)
  have hd : 0 < δ := by unfold δ; positivity
  have eq : (1/b+u) * (b-δ) = 1 := by
    unfold δ
    rw [mul_sub,mul_div_cancel₀ _ (by positivity)]
    field_simp; ring
  filter_upwards [eventually_gt_atTop 1,estimate hb' hd] with N hn h
  intro he
  have hl := log_natCast_nonneg N
  have he' := (abs_le.mp (h he 1 one_pos hn.le)).1
  rw [Nat.cast_one,log_one,sub_zero,max_eq_left (by positivity)] at he'
  rw [div_le_iff₀ (K_pos (by omega) he hb)]
  calc
    _ = (1/b+u) * ((b-δ) * log N) := by rw [← mul_assoc,eq,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

set_option maxHeartbeats 1650000 in
lemma levelSmall (l : Level) (hη : 0 < η) (hη' : η ≤ 0.01) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ N : ℕ in atTop, Even N → levelCost η N ≤ u * Y N := by
  obtain ⟨k,hk⟩ := l η hη hη'
  have hc := Cfac_prod.2
  have hlim : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop k,eventually_gt_atTop 1,
    hlim.eventually (eventually_ge_atTop (1/(u*(2*c)))),
    hlim.eventually (eventually_ge_atTop 1)] with N hn hn' hlog h1
  intro he
  have hs : 2*c ≤ S N := by
    unfold S
    apply le_mul_of_one_le_right (by positivity)
    refine one_le_prod₀ fun p hp => ?_
    have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    rw [le_div_iff₀ (by linarith : (0:ℝ) < p-2)]
    linarith
  have hp := log_pos (by exact_mod_cast hn' : (1:ℝ) < N)
  have he' : 1 ≤ u * S N * (log N)^2 := calc
    _ ≤ u*(2*c) * log N := by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hlog
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hs hu.le) (le_self_pow₀ h1 (by decide)) hp.le
      (mul_pos hu (Spos N)).le
  refine (show levelCost η N ≤ (N:ℝ)/(log N)^4 from hk N hn he).trans ?_
  unfold Y
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg (α := ℝ) N)]

lemma main_eq (η : ℝ) (hn : 1 < N) (he : Even N) (hb : 0 < b) :
    (∑ n ∈ U η N, W n) / Z N (rad N b) = (M η N * (log N / K b N 1)) * Y N := by
  have hz := Zpos he (cutoff (by omega : 0 < N) hb)
  have hs := Spos N
  have hl := log_pos (by exact_mod_cast hn : (1:ℝ) < N)
  unfold M Y rad
  rw [K_one]
  field_simp




set_option maxHeartbeats 1650000 in
lemma bil_upper (l : Level) (hη : 0 < η) (hη' : η ≤ 0.01)
    {B : ℝ} (hB : 0 < B) (hM : ∀ᶠ N : ℕ in atTop, Even N → M η N ≤ B)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      bil η N a b ≤ (M η N / b + ε)*Y N + E η N a b := by
  have hp := ha.trans_le hab
  filter_upwards [eventually_gt_atTop 1,hM,invK hp hb (show 0 < ε/(2*B) by positivity),
    levelSmall l hη hη' (show 0 < ε/2 by positivity)] with N hn hm hi hs
  intro he
  have hn0 : 0 < N := by omega
  have hr : 1 ≤ rad N a := cutoff hn0 ha
  have ht := rad_mono hn0 hab
  have hx := (le_abs_self _).trans ((near_le he hr (hr.trans ht) η).trans (hs he))
  have hnn : 0 ≤ M η N := mul_nonneg (div_nonneg (log_natCast_nonneg _) (by positivity))
    (sum_nonneg fun i _ => W_nn i)
  have hm' : M η N * (log N / K b N 1) ≤ M η N / b + ε/2 := calc
    _ ≤ M η N * (1/b + ε/(2*B)) := mul_le_mul_of_nonneg_left (hi he) hnn
    _ = M η N / b + M η N * (ε/(2*B)) := by ring
    _ ≤ M η N / b + B * (ε/(2*B)) := add_le_add_right
      (mul_le_mul_of_nonneg_right (hm he) (by positivity)) _
    _ = _ := by field_simp
  rw [eval_bil he hr ht,main_eq η hn he hp]
  linarith only [hx,mul_le_mul_of_nonneg_right hm' (Ynn N)]

def semi (η : ℝ) (N : ℕ) := (sector η N).filter (fun n => rank (N-n) = 2)
lemma inc (h : m ∈ semi η N) : m ∈ U η N ∧ N-m ∈ A η N ∧ rank (N-m) = 2 := by
  obtain ⟨hm,hk⟩ := mem_filter.mp h
  exact ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2.1,hk⟩

set_option maxHeartbeats 1650000 in
lemma mass (l : Level) (hη : 0 < η) (hη' : η ≤ 0.01)
    {B : ℝ} (hB : 0 < B) (hM : ∀ᶠ N : ℕ in atTop, Even N → M η N ≤ B) :
    ∀ᶠ N : ℕ in atTop, Even N →
      (∑ n ∈ semi η N, W n) ≤ (B/(η/2) + 1)*Y N := by
  have h : 0 < η/2 := by linarith
  filter_upwards [eventually_gt_atTop 1,hM,bil_upper l hη hη' hB hM h le_rfl
    (by linarith) zero_lt_one] with N hn hm hu
  intro he
  have hu' := hu he
  rw [small_err η (by omega) h h (by linarith),add_zero] at hu'
  calc
    _ = ∑ n ∈ semi η N, W n * (payment (η/2) N (N-n) * payment (η/2) N (N-n)) := by
      refine sum_congr rfl fun n h' => ?_
      rw [rough_one hn he h (show η/2 < η by linarith) (inc h').2.1,one_mul,mul_one]
    _ ≤ bil η N (η/2) (η/2) := sum_le_sum_of_subset_of_nonneg
      (fun _ hx => (inc hx).1) fun i _ _ => mul_nonneg (W_nn i) (mul_self_nonneg _)
    _ ≤ _ := hu'.trans (mul_le_mul_of_nonneg_right
      (add_le_add_left (div_le_div_of_nonneg_right (hm he) h.le) _) (Ynn N))



lemma endpoint {g : ℝ} (hg : g < 0.6) :
    ∀ᶠ N : ℕ in atTop, ∀ n ∈ A η N, (N:ℝ)^g < ((N-n:ℕ):ℝ) := by
  have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/10 by norm_num)).bound (show (0:ℝ) < 1 by norm_num)
  filter_upwards [eventually_gt_atTop 1, tendsto_natCast_atTop_atTop.eventually h] with N hn hb
  have hn' : (1:ℝ) < N := by exact_mod_cast hn
  have hp := Real.log_pos hn'
  rw [Real.norm_of_nonneg hp.le, Real.norm_of_nonneg (by positivity),one_mul] at hb
  intro n h
  have u := (mem_filter.mp h).2.2.2.2.1
  by_contra! h'
  have e : (N:ℝ) ≤ (N:ℝ)^g * ((N:ℝ)^((1:ℝ)/10))^3 :=
    u.trans (mul_le_mul h' (pow_le_pow_left₀ hp.le hb _) (by positivity) (by positivity))
  rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_add (by positivity)] at e
  exact (not_le.mpr ((Real.rpow_lt_rpow_of_exponent_lt hn' (show g+1/10*(↑(3:ℕ)) < 1 by push_cast; linarith)).trans_eq (Real.rpow_one _))) e


lemma right (hn : 0 < N) (hp : m.Prime) (hg : 0 < g) (hgt : (N:ℝ)^g < m) :
    payment g N m = 1 := by
  have h : 1 ≤ rad N g := cutoff hn hg
  unfold payment hit
  rw [sum_eq_single 1]
  · exact lambda_one h
  · intro d hd hne
    obtain ⟨hd,hd'⟩ := mem_filter.mp hd
    have he := ((Nat.dvd_prime hp).mp hd').resolve_left hne
    have hl := (mem_Icc.mp (mem_filter.mp hd).1).2
    rw [he] at hl
    exact False.elim ((not_le.mpr ((Nat.floor_lt (by positivity)).mpr hgt)) hl)
  · exact fun h' => False.elim (h' (mem_filter.mpr ⟨one_mem_Dset h, one_dvd _⟩))

def total (η : ℝ) (N : ℕ) := ∑ n ∈ U η N, W n * (mix N (N-n))^2

lemma decomp (η : ℝ) (N : ℕ) :
    total η N = 0.04*bil η N 0.249 0.249 + 0.32*bil η N 0.249 0.5 +
      0.64*bil η N 0.5 0.5 := by
  unfold total bil mix
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  ring

set_option maxHeartbeats 1650000 in
lemma debit (η : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      T η N + (∑ n ∈ semi η N, W n * J (N-n)) ≤
      total η N + ε * ∑ n ∈ semi η N, W n := by
  filter_upwards [eventually_gt_atTop 1,approx_mix η hε,
    endpoint (η := η) (g := 0.249) (by norm_num),endpoint (η := η) (g := 0.5) (by norm_num)]
    with N hn hm h1 h2
  intro he
  let P := (U η N).filter (fun n => (N-n).Prime)
  let f (n : ℕ) := W n * mix N (N-n)^2
  have hd : Disjoint P (semi η N) := by
    refine disjoint_left.mpr fun n h h' => ?_
    have hk := (inc h').2.2
    simp [rank,Nat.primeFactorsList_prime (mem_filter.mp h).2] at hk
  have heq : T η N = ∑ n ∈ P, f n := by
    refine sum_congr rfl fun n h => ?_
    obtain ⟨hu,hp⟩ := mem_filter.mp h
    have ha := (mem_filter.mp hu).1
    unfold f mix
    rw [right (by omega) hp (by norm_num) (h1 n ha),right (by omega) hp (by norm_num) (h2 n ha)]
    ring
  have hle : (∑ n ∈ semi η N, W n * J (N-n)) ≤ (∑ n ∈ semi η N, f n) +
      ε * ∑ n ∈ semi η N, W n := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun n h => ?_
    obtain ⟨_,ha,hk⟩ := inc h
    unfold f
    linarith only [mul_le_mul_of_nonneg_left (hm he _ ha hk) (W_nn n)]
  have ht : (∑ n ∈ P, f n) + ∑ n ∈ semi η N, f n ≤ total η N := by
    rw [← sum_union hd]
    exact sum_le_sum_of_subset_of_nonneg
      (union_subset (filter_subset _ _) fun _ h => (inc h).1)
      fun n _ _ => mul_nonneg (W_nn n) (sq_nonneg _)
  linarith only [heq,hle,ht]




set_option maxHeartbeats 1650000 in
lemma finish : Mbound → Level →
    ∀ η : ℝ, 0 < η → η ≤ 0.01 →
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ N : ℕ, K ≤ N → Even N →
      T η N + (∑ n ∈ semi η N, W n * J (N-n)) ≤
        (M η N*(0.04/0.249+1.92)+ε)*Y N + 0.32*E η N 0.249 0.5 + 0.64*E η N 0.5 0.5 := by
  rintro ⟨B,hB,H⟩ l η hη hη' ε hε
  obtain ⟨k,hk⟩ := H η hη hη'
  have hM : ∀ᶠ N : ℕ in atTop, Even N → M η N ≤ B := eventually_atTop.mpr ⟨k,hk⟩
  have hε' : 0 < ε/2 := by linarith
  let u := ε/2 / (B/(η/2)+1)
  have hu : 0 < u := by unfold u; positivity
  apply eventually_atTop.mp
  filter_upwards [eventually_gt_atTop 1,mass l hη hη' hB hM,debit η hu,
    bil_upper l hη hη' hB hM (a := 0.249) (b := 0.249) (by norm_num) le_rfl (by norm_num) hε',
    bil_upper l hη hη' hB hM (a := 0.249) (b := 0.5) (by norm_num) (by norm_num) (by norm_num) hε',
    bil_upper l hη hη' hB hM (a := 0.5) (b := 0.5) (by norm_num) le_rfl (by norm_num) hε']
      with N hn hm hd h1 h2 h3
  intro he
  refine (hd he).trans ?_
  have hmul := mul_le_mul_of_nonneg_left (hm he) hu.le
  rw [← mul_assoc,show u*(B/(η/2)+1) = ε/2 from div_mul_cancel₀ _ (by positivity)] at hmul
  have h1' := h1 he
  rw [small_err η (by omega) (by norm_num) (by norm_num) (by norm_num)] at h1'
  rw [decomp]
  have eq (w y : ℝ) :
      (w*(0.04/0.249+1.92)+ε)*y =
      0.04*((w/0.249+ε/2)*y) + 0.32*((w/0.5+ε/2)*y) +
        0.64*((w/0.5+ε/2)*y) + ε/2*y := by norm_num; ring
  rw [eq]
  linarith only [hmul,h1',h2 he,h3 he]


end
end BlendDebit

theorem Conjectures.Goldbach.RoughBlendedSemiprimeDebit : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let S := fun N : ℕ => 2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))
    let Y := fun N : ℕ => S N*N/(Real.log (N:ℝ))^2
    let A := fun (η : ℝ) (N : ℕ) => (Finset.Ico (2:ℕ) N).filter (fun n : ℕ =>
      Squarefree n ∧ n.Coprime N ∧ (N:ℝ) ≤ (n:ℝ)*(Real.log (N:ℝ))^3 ∧
      (N:ℝ) ≤ ((N-n:ℕ):ℝ)*(Real.log (N:ℝ))^3 ∧ (N:ℝ)^η ≤ (n.minFac:ℝ))
    let rank := fun n : ℕ => n.primeFactorsList.length
    let W := fun n : ℕ => max (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d:ℝ) *
      (max (1-2*Real.log (d:ℝ)/Real.log (n:ℝ)) 0)^2) 0
    let U := fun (η : ℝ) (N : ℕ) => (A η N).filter (fun n => rank n = 2 ∨ rank n = 3)
    let M := fun (η : ℝ) (N : ℕ) => Real.log N / N * ∑ n ∈ U η N, W n
    let Δ := fun (η : ℝ) (N q : ℕ) =>
      (∑ n ∈ (U η N).filter (fun n => q ∣ N-n), W n) -
        (∑ n ∈ U η N, W n)/(q.totient:ℝ)
    let D := fun N T : ℕ => (Finset.Icc 1 T).filter (fun d => Squarefree d ∧ d.Coprime N)
    let ψ := fun d : ℕ => ∏ p ∈ d.primeFactors, ((p:ℝ)-2)
    let Z := fun N T : ℕ => ∑ k ∈ D N T, (ψ k)⁻¹
    let c := fun N R d : ℕ => (ArithmeticFunction.moebius d:ℝ)*(d.totient:ℝ)/Z N R *
      ∑ k ∈ (D N R).filter (fun k => d ∣ k), (ψ k)⁻¹
    let R := fun (N : ℕ) (u : ℝ) => ⌊(N:ℝ)^u⌋₊
    let V := fun (η : ℝ) (N : ℕ) =>
      (U η N).filter (fun n => N-n ∈ A η N ∧ 2 ≤ rank (N-n))
    let T := fun (η : ℝ) (N : ℕ) => ∑ n ∈ (U η N).filter (fun n => (N-n).Prime), W n
    let E := fun (η : ℝ) (N : ℕ) (a b : ℝ) =>
      ∑ d ∈ D N (R N a), ∑ e ∈ (D N (R N b)).filter
        (fun e => ⌊(N:ℝ)^(0.499:ℝ)⌋₊ < Nat.lcm d e),
          c N (R N a) d * c N (R N b) e * Δ η N (Nat.lcm d e)
    let J := fun m : ℕ =>
      let x := Real.log (m.minFac:ℝ) / Real.log (m:ℝ)
      (0.2*min (x/0.249) 1 + 1.6*x)^2
    let Bound : Prop :=
      ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ η : ℝ, 0 < η → η ≤ 0.01 →
        ∃ K : ℕ, ∀ N : ℕ, K ≤ N → Even N → M η N ≤ B₀
    let Level : Prop :=
      ∀ η : ℝ, 0 < η → η ≤ 0.01 →
      ∃ K : ℕ, ∀ N : ℕ, K ≤ N → Even N →
        (∑ q ∈ (Finset.Icc 1 ⌊(N:ℝ)^((0.499):ℝ)⌋₊).filter (fun q : ℕ => q.Coprime N),
          (q.divisors.card:ℝ)^3 * |Δ η N q|) ≤ (N:ℝ)/(Real.log N)^4
    Bound → Level →
    ∀ η : ℝ, 0 < η → η ≤ 0.01 →
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ N : ℕ, K ≤ N → Even N →
      T η N + (∑ n ∈ (V η N).filter (fun n => rank (N-n)=2), W n * J (N-n)) ≤
        (M η N*(0.04/0.249+1.92)+ε)*Y N + 0.32*E η N 0.249 0.5 + 0.64*E η N 0.5 0.5) := by
  intro C S Y A rank W U M Δ D ψ Z c R V T E J Bound Level
  exact BlendDebit.finish
