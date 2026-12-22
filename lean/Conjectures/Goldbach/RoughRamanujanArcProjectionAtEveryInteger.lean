import Mathlib
import Conjectures.Goldbach.RamanujanCoprimeMoebius

/- Group the reduced fractions by the common divisor with the target.
The Euler factor estimate gives a coprimality density. Pairing terms at
each prime of the target absorbs that density into the allowed error.
Two Dirichlet kernels control the two endpoints of the arc integral. -/
section
open Finset
noncomputable section
namespace RP
def e (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
def mu (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℝ)
def c (q n : ℕ) : ℂ := ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        e (-(a : ℝ) * n / q)
def wt (q n : ℕ) : ℂ := (mu q : ℂ) * c q n / (q.totient : ℂ)
def F (n r : ℕ) : ℝ := if r.Coprime n ∧ Squarefree r then 1 / (r.totient:ℝ) else 0
end RP
end
end

section
noncomputable section
namespace RP
open Finset
open scoped Classical

private def rset (q : ℕ) := (range q).filter (fun a => a.Coprime q)

private lemma rcard (q : ℕ) : (rset q).card = q.totient := by
  unfold rset Nat.totient
  congr 1
  exact filter_congr fun _ _ => Nat.coprime_comm

private lemma c_red {r t : ℕ} (hr : 1 ≤ r) (ht : r.Coprime t) :
    c r t = (mu r : ℂ) := by
  have h : (∑ b ∈ rset r, e ((t:ℝ) * b / r)) = (mu r : ℂ) := by
    rw [mu,Complex.ofReal_intCast]
    exact Conjectures.Goldbach.RamanujanCoprimeMoebius r t hr ht.symm
  have hh := congrArg (starRingEnd ℂ) h
  rw [map_sum,Complex.conj_ofReal] at hh
  refine Eq.trans ?_ hh
  refine sum_congr rfl fun b _ => ?_
  unfold e
  rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  ring

private lemma cr_per {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (t a : ℕ) :
    e (-(a:ℝ) * ↑(d*t) / ↑(d*r)) = e (-((a % r:ℕ):ℝ) * t / r) := by
  have ha : (a:ℝ) = ((a % r:ℕ):ℝ) + r * ((a/r:ℕ):ℝ) := by
    exact_mod_cast (Nat.mod_add_div a r).symm
  have hx : -(a:ℝ) * ↑(d*t) / ↑(d*r) = -((a % r:ℕ):ℝ) * t / r - ↑((a/r)*t) := by
    conv_lhs => rw [ha]
    push_cast
    field_simp
    ring
  rw [hx,e,e,mul_sub,Complex.ofReal_sub,sub_mul,Complex.exp_sub]
  rw [show (((2 * Real.pi * ↑((a/r)*t) : ℝ):ℂ) * Complex.I) =
    (↑((a/r)*t:ℕ):ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_nat_mul_two_pi_mul_I, div_one]

private lemma c_lift {d r t : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hdr : d.Coprime r)
    (ht : r.Coprime t) :
    c (d*r) (d*t) = (d.totient:ℂ) * (mu r:ℂ) := by
  let f (a : ℕ) := (a % d,a % r)
  have inj : Set.InjOn f ↑(rset (d*r)) := by
    intro x hx y hy h
    exact ((Nat.modEq_and_modEq_iff_modEq_mul hdr).mp ⟨congrArg Prod.fst h,
      congrArg Prod.snd h⟩).eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hx).1)
        (mem_range.mp (mem_filter.mp hy).1)
  have sub : (rset (d*r)).image f ⊆ rset d ×ˢ rset r := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨h1,h2⟩ := Nat.coprime_mul_iff_right.mp (mem_filter.mp ha).2
    have red (k : ℕ) (hk : 1 ≤ k) (hc : a.Coprime k) : a % k ∈ rset k := by
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hk),
        Nat.coprime_iff_gcd_eq_one.mpr (by rw [← Nat.gcd_rec]; exact hc.symm.gcd_eq_one)⟩
    exact mem_product.mpr ⟨red _ hd h1,red _ hr h2⟩
  have he : (rset (d*r)).image f = rset d ×ˢ rset r := by
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injOn inj,card_product,rcard,rcard,rcard,Nat.totient_mul hdr]
  calc
    c (d*r) (d*t) = ∑ p ∈ (rset (d*r)).image f, e (-(p.2:ℝ) * t / r) := by
      rw [sum_image inj]
      exact sum_congr rfl fun a _ => cr_per hd hr t a
    _ = _ := by
      rw [he,sum_product]
      change (∑ _ ∈ rset d, c r t) = _
      rw [sum_const,rcard,nsmul_eq_mul,c_red hr ht]

private lemma wt_product {d r t : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (ht : r.Coprime t) :
    wt (d*r) (d*t) = (mu d : ℂ) * (F (d*t) r : ℂ) := by
  by_cases h : r.Coprime (d*t) ∧ Squarefree r
  · have hdr := (Nat.coprime_mul_iff_right.mp h.1).1.symm
    have hm : mu (d*r) = mu d * mu r := by
      unfold mu
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hdr.gcd_eq_one,
        Int.cast_mul]
    have hs : (mu r:ℂ)^2 = 1 := by
      have hh : |mu r| = 1 := by
        unfold mu
        exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree h.2
      have hsq : (mu r)^2 = 1 := by rw [← sq_abs,hh,one_pow]
      exact_mod_cast hsq
    have hdp : (d.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd).ne'
    rw [wt,hm,c_lift hd hr hdr ht,Nat.totient_mul hdr,F,ite_eq_left h]
    push_cast
    calc
      _ = (mu d:ℂ) * (mu r:ℂ)^2 * (1 / (r.totient:ℂ)) := by
        rw [show (mu d:ℂ) * (mu r:ℂ) * ((d.totient:ℂ) * (mu r:ℂ)) =
          d.totient * ((mu d:ℂ) * (mu r:ℂ)^2) by ring,mul_div_mul_left _ _ hdp]
        ring
      _ = _ := by rw [hs,mul_one]
  · have hs : ¬ Squarefree (d*r) := by
      intro hsq
      have hdr := Nat.coprime_iff_isRelPrime.mpr (squarefree_mul_iff.mp hsq).1
      exact h ⟨hdr.symm.mul_right ht,((Nat.squarefree_mul hdr).mp hsq).2⟩
    simp [wt,mu,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs,F,h]

private lemma r_fiber (Q d t : ℕ) (hd : 1 ≤ d) :
    (Icc 1 Q).filter (fun q => Nat.gcd q (d*t) = d) =
      ((Icc 1 (Q/d)).filter (fun r => r.Coprime t)).image (fun r => d*r) := by
  ext q
  constructor
  · intro h
    obtain ⟨h,hg⟩ := mem_filter.mp h
    obtain ⟨hp,hq⟩ := mem_Icc.mp h
    have hdq : d ∣ q := hg ▸ Nat.gcd_dvd_left q (d*t)
    obtain ⟨r,rfl⟩ := hdq
    rw [Nat.gcd_mul_left] at hg
    have hrt : r.Coprime t := Nat.coprime_iff_gcd_eq_one.mpr
      (Nat.eq_of_mul_eq_mul_left hd (hg.trans (mul_one d).symm))
    refine mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hp,?_⟩,hrt⟩,rfl⟩
    exact (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])
  · intro h
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    obtain ⟨hr,hc⟩ := mem_filter.mp hr
    obtain ⟨hp,hq⟩ := mem_Icc.mp hr
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hp,by
      rw [mul_comm];exact (Nat.le_div_iff_mul_le hd).mp hq⟩,
      by rw [Nat.gcd_mul_left,hc.gcd_eq_one,mul_one]⟩

theorem transform (Q n : ℕ) (hn : 1 ≤ n) (v : ℕ → ℂ) :
    (∑ q ∈ Finset.Icc 1 Q, wt q n * v q) =
      ∑ d ∈ n.divisors, (mu d : ℂ) * ∑ r ∈ Finset.Icc 1 (Q/d), (F n r:ℂ)*v (d*r) := by
  have maps : ∀ q ∈ Icc 1 Q, Nat.gcd q n ∈ n.divisors :=
    fun q _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,Nat.ne_of_gt hn⟩
  rw [← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun d hd => ?_
  have hp := Nat.pos_of_mem_divisors hd
  obtain ⟨t,rfl⟩ := Nat.dvd_of_mem_divisors hd
  rw [r_fiber Q d t hp, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h),mul_sum]
  refine Eq.trans ?_ (sum_subset (filter_subset (fun r => r.Coprime t) _) ?_)
  · refine sum_congr rfl fun r hr => ?_
    obtain ⟨hr,ht⟩ := mem_filter.mp hr
    rw [wt_product hp (mem_Icc.mp hr).1 ht, mul_assoc]
  · intro r hr h
    have he : ¬(r.Coprime (d*t) ∧ Squarefree r) := fun hh =>
      h (mem_filter.mpr ⟨hr, (Nat.coprime_mul_iff_right.mp hh.1).2⟩)
    simp [F, he]

end RP
end
end

section
open ArithmeticFunction Finset
noncomputable section
namespace RP
def LQ (Q d : ℕ) := max (Real.log ((Q:ℝ) / d)) 0
def mass (n Q : ℕ) : ℝ := ∑ d ∈ n.divisors, mu d * LQ Q d
lemma mu_norm (d : ℕ) : |mu d| ≤ 1 := by
  unfold mu
  exact_mod_cast (abs_moebius_le_one (n := d))

lemma mass_le {n p Q : ℕ} (hp : p ∈ n.primeFactors) (hQ : 1 ≤ Q) :
    |mass n Q| ≤ (n.divisors.card:ℝ) * p := by
  classical
  obtain ⟨pp,pn,hn⟩ := Nat.mem_primeFactors.mp hp
  have pp0 := pp.pos
  let T := n.divisors.filter fun d => ¬p ∣ d
  let S := n.divisors.filter fun d => p ∣ d
  let f := fun d => mu d * LQ Q d
  have hi : (∑ d ∈ T, f (p*d)) = ∑ d ∈ S, f d := by
    rw [← Finset.sum_image (f := f) (g := fun d => p*d) (by
      intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left pp0 h)]
    refine Finset.sum_subset ?_ ?_
    · intro y hy
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
      obtain ⟨hd,hd'⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨(pp.coprime_iff_not_dvd.mpr hd').mul_dvd_of_dvd_of_dvd pn
          (Nat.dvd_of_mem_divisors hd), hn⟩, dvd_mul_right _ _⟩
    · intro y hy hy'
      obtain ⟨hy,hpy⟩ := mem_filter.mp hy
      have hh : ¬ Squarefree y := by
        intro hs
        apply hy'
        refine mem_image.mpr ⟨y/p, mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨dvd_trans (Nat.div_dvd_of_dvd hpy) (Nat.dvd_of_mem_divisors hy), hn⟩, ?_⟩,
          Nat.mul_div_cancel' hpy⟩
        exact pp.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul (by
          rw [Nat.mul_div_cancel' hpy]
          exact hs))
      simp [f, mu, moebius_eq_zero_of_not_squarefree hh]
  have he : mass n Q = ∑ d ∈ T, (f (p*d)+f d) := by
    rw [sum_add_distrib, hi]
    exact (sum_filter_add_sum_filter_not n.divisors (fun d => p ∣ d) f).symm
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ T, (p:ℝ) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hd,nd⟩ := mem_filter.mp hd
      have dp := Nat.pos_of_mem_divisors hd
      have hm : mu (p*d) = - mu d := by
        simp [mu, isMultiplicative_moebius.map_mul_of_coprime (pp.coprime_iff_not_dvd.mpr nd),
          moebius_apply_prime pp]
      have hlog : Real.log ((Q:ℝ)/↑(p*d)) = Real.log ((Q:ℝ)/d) - Real.log p := by
        push_cast
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_div (by positivity) (by positivity)]
        ring
      have hle : |LQ Q d - LQ Q (p*d)| ≤ (p:ℝ) := by
        refine (abs_max_sub_max_le_abs _ _ _).trans ?_
        rw [hlog, sub_sub_cancel, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast pp0))]
        exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      dsimp [f]
      rw [hm, show -mu d * LQ Q (p*d) + mu d * LQ Q d =
        mu d * (LQ Q d - LQ Q (p*d)) by ring, abs_mul]
      exact (mul_le_mul (mu_norm d) hle (abs_nonneg _) zero_le_one).trans (by simp)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le _ _) (by positivity)

lemma mass_adj {n Q : ℕ} (hn : 1 ≤ n) (hQ : 1 ≤ Q) :
    |(n.totient:ℝ) / n * mass n Q - mass n Q| ≤ (n.divisors.card:ℝ)^2 := by
  have he : (n.totient:ℝ) / n = ∏ p ∈ n.primeFactors, (1 - (p:ℝ)⁻¹) := by
    have h := congrArg (fun a : ℚ => (a:ℝ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at h
    apply (div_eq_iff (by positivity : (n:ℝ) ≠ 0)).mpr
    rw [mul_comm]
    exact h
  rw [he]
  suffices hs : ∀ S ⊆ n.primeFactors,
      |(∏ p ∈ S, (1 - (p:ℝ)⁻¹)) * mass n Q - mass n Q| ≤
        (S.card:ℝ) * n.divisors.card by
    refine (hs _ (Subset.refl _)).trans ?_
    have sub : n.primeFactors ⊆ n.divisors := fun p hp =>
      Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp,by omega⟩
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sub) (by positivity)
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    intro sub
    have hp' := sub (mem_insert_self p S)
    have pp : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp').pos
    have hi := ih (fun x hx => sub (mem_insert_of_mem hx))
    have hb : |(p:ℝ)⁻¹ * mass n Q| ≤ n.divisors.card := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)⁻¹), inv_mul_eq_div]
      exact (div_le_iff₀ (by linarith)).mpr (mass_le hp' hQ)
    rw [prod_insert hp, card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one]
    set z := ∏ x ∈ S, (1 - (x:ℝ)⁻¹)
    have h1 : 0 ≤ 1 - (p:ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ pp)
    rw [show (1 - (p:ℝ)⁻¹)*z*mass n Q - mass n Q =
      (1 - (p:ℝ)⁻¹)*(z*mass n Q - mass n Q) - (p:ℝ)⁻¹*mass n Q by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg h1, add_mul, one_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (by simp)).trans hi) hb
end RP
end
end

section
open Finset
noncomputable section
namespace RP
def Mcond (C : ℝ) := ∀ n X : ℕ, 1 ≤ n → 1 ≤ X →
  |(∑ r ∈ Finset.Icc 1 X, F n r) - (n.totient:ℝ) / n * Real.log X| ≤ C * (n.divisors.card:ℝ)
lemma nb_div {n : ℕ} (hn : 1 ≤ n) : (1:ℝ) ≤ n.divisors.card := by
  exact_mod_cast (card_pos.mpr ⟨n, Nat.mem_divisors_self n (by omega)⟩)

lemma sum_d_err {C : ℝ} (hc : 0 < C) (he : Mcond C)
    {n Q d : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ Q) (hd : 1 ≤ d) :
    |(∑ r ∈ Icc 1 (Q/d), F n r) - (n.totient:ℝ)/n * LQ Q d| ≤
      (C+1) * n.divisors.card := by
  have hn' := nb_div hn
  have hd' : (0:ℝ) < d := by positivity
  by_cases h : Q < d
  · rw [Nat.div_eq_of_lt h, Icc_eq_empty_of_lt (by decide : (0:ℕ) < 1), sum_empty]
    have hl : Real.log ((Q:ℝ)/d) ≤ 0 :=
      Real.log_nonpos (by positivity) ((div_le_one hd').mpr (by exact_mod_cast h.le))
    rw [LQ, max_eq_right hl, mul_zero, sub_zero, abs_zero]
    positivity
  have hx : 1 ≤ Q/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have hay : (↑(Q/d):ℝ) ≤ (Q:ℝ)/d := Nat.cast_div_le
  have xa : (1:ℝ) ≤ ↑(Q/d) := by exact_mod_cast hx
  have hx' : (0:ℝ) < ↑(Q/d) := by linarith
  have hby : (Q:ℝ)/d ≤ 2 * ↑(Q/d) := by
    have hu : (Q:ℝ) < d * ((↑(Q/d):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ Q hd
    rw [div_le_iff₀ hd']
    nlinarith
  rw [LQ, max_eq_left (Real.log_nonneg (xa.trans hay))]
  let t := (n.totient:ℝ)/n
  let s := ∑ r ∈ Icc 1 (Q/d), F n r
  calc
    _ ≤ |s - t * Real.log (Q/d:ℕ)| +
          |t * Real.log (Q/d:ℕ) - t*Real.log ((Q:ℝ)/d)| := abs_sub_le _ _ _
    _ ≤ C * (n.divisors.card:ℝ) + 1 := by
      refine add_le_add (he n _ hn hx) ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (by dsimp [t]; positivity : 0 ≤ t)]
      have ht : t ≤ 1 := (div_le_one (by positivity : (0:ℝ) < n)).mpr
        (by exact_mod_cast Nat.totient_le n)
      refine (mul_le_of_le_one_left (abs_nonneg _) ht).trans ?_
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx' hay))]
      have hle := Real.log_le_log (by positivity) hby
      rw [Real.log_mul (by norm_num) (by positivity)] at hle
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    _ ≤ _ := by linarith

theorem arithmetic_est {C : ℝ} (hc : 0 < C) (he : Mcond C)
    {n Q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ Q) :
    |(∑ d ∈ n.divisors, mu d * ∑ r ∈ Icc 1 (Q/d), F n r) - mass n Q| ≤
      (C+2) * (n.divisors.card:ℝ)^2 := by
  let t := (n.totient:ℝ)/n
  refine (abs_sub_le _ (t * mass n Q) _).trans ?_
  rw [show (C+2)*(n.divisors.card:ℝ)^2 =
    (n.divisors.card:ℝ)*((C+1)*n.divisors.card)+(n.divisors.card:ℝ)^2 by ring]
  refine add_le_add ?_ (mass_adj hn hq)
  rw [mass, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ n.divisors, ((C+1)*(n.divisors.card:ℝ)) := by
      refine sum_le_sum fun d hd => ?_
      rw [mul_left_comm t, ← mul_sub, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (mu_norm d)).trans
        (sum_d_err hc he hn hq (Nat.pos_of_mem_divisors hd))
    _ = _ := by rw [sum_const,nsmul_eq_mul]
end RP
end
end

section
/- The finite Euler factor expansion, its uniform truncation bound and the
   summable comparison are adapted from carl-joseph-lee's verified
   RoughUniformSelbergDenominator (5e6aa3bc2), using 1/(p-1) here. -/
noncomputable section
namespace RP.RhoEuler
open Finset Real Filter
open scoped Classical

def ψ (d : ℕ) := ∏ p ∈ d.primeFactors, ((p:ℝ)-1)
def a (N p : ℕ) : ℝ := if p ∣ N then 0 else ((p:ℝ)-1)⁻¹
def b (N p : ℕ) := a N p - (p:ℝ)⁻¹
def d (N p : ℕ) := -a N p/p
def m (N p : ℕ) := 1 + b N p + d N p
def e (N p : ℕ) := |b N p| + |d N p|
def E (N : ℕ) (P : Finset ℕ) := ∏ p ∈ P, (1+e N p)
def W (N : ℕ) (P : Finset ℕ) := 1+∑ p ∈ P, (2*e N p*log p)
def M (N : ℕ) (P : Finset ℕ) := ∏ p ∈ P, m N p
def L (x : ℝ) := max (log x) 0

def fac (N p k : ℕ) : ℝ :=
  if p ∣ k then (if p*p ∣ k then 0 else (p:ℝ)*a N p) else 1
def f (N : ℕ) (P : Finset ℕ) (k : ℕ) := (∏ p ∈ P, fac N p k)/(k:ℝ)
def F (N : ℕ) (P : Finset ℕ) (x : ℝ) := ∑ k ∈ Icc 1 ⌊x⌋₊, f N P k

variable {N p k r : ℕ} {P : Finset ℕ} {x : ℝ}

lemma f_mul (hr : ∀ q ∈ P, q.Coprime r) :
    f N P (r*k) = f N P k / r := by
  have he (q : ℕ) (hq : q ∈ P) : fac N q (r*k) = fac N q k := by
    have h1 := hr q hq
    have h2 : (q*q).Coprime r := by simpa [pow_two] using h1.pow_left 2
    simp only [fac,h1.dvd_mul_left,h2.dvd_mul_left]
  rw [f,f,prod_congr rfl he,Nat.cast_mul]
  ring

set_option maxHeartbeats 1000000 in
lemma multiples (N : ℕ) (hx : 0 < x) (hr : 0 < r) (hc : ∀ q ∈ P, q.Coprime r) :
    (∑ k ∈ (Icc 1 ⌊x⌋₊).filter (r ∣ ·), f N P k) = F N P (x/r)/r := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have hpre (j : ℕ) :
      j ∈ Icc 1 ⌊x/r⌋₊ ↔ r*j ∈ Icc 1 ⌊x⌋₊ := by
    rw [mem_Icc,mem_Icc,Nat.le_floor_iff (by positivity),Nat.le_floor_iff hx.le,
      le_div_iff₀ hp,Nat.cast_mul,mul_comm (j:ℝ)]
    exact and_congr (show 0 < j ↔ 0 < r*j from ⟨fun h => Nat.mul_pos hr h,
      fun h => Nat.pos_of_mul_pos_left h⟩) Iff.rfl
  rw [F,sum_div]
  symm
  apply sum_bij (fun j _ => r*j)
  · intro j hj
    exact mem_filter.mpr ⟨(hpre j).mp hj,dvd_mul_right _ _⟩
  · intro j _ k _ he
    exact Nat.eq_of_mul_eq_mul_left hr he
  · intro k hk
    obtain ⟨h,⟨j,rfl⟩⟩ := mem_filter.mp hk
    exact ⟨j,(hpre j).mpr h,rfl⟩
  · intro j _
    exact (f_mul hc).symm


lemma step_f (hn : p ∉ P) (N k : ℕ) :
    f N (insert p P) k = f N P k +
      ((p:ℝ)*a N p-1)*(if p ∣ k then f N P k else 0) -
      ((p:ℝ)*a N p)*(if p*p ∣ k then f N P k else 0) := by
  rw [show f N (insert p P) k = fac N p k * f N P k by rw [f,prod_insert hn,f,mul_div_assoc]]
  unfold fac
  by_cases h2 : p*p ∣ k
  · simp only [h2,dvd_trans (dvd_mul_right _ _) h2, ↓reduceIte]
    ring
  by_cases h : p ∣ k <;> simp only [h,h2,↓reduceIte] <;> ring

lemma step (N : ℕ) (hp : p.Prime) (hn : p ∉ P) (hP : ∀ q ∈ P, Nat.Prime q) (hx : 0 < x) :
    F N (insert p P) x = F N P x + b N p * F N P (x/p) + d N p * F N P (x/(p*p:ℕ)) := by
  have h1 (q : ℕ) (hq : q ∈ P) := (Nat.coprime_primes (hP q hq) hp).mpr (by rintro rfl; contradiction)
  have h2 (q : ℕ) (hq : q ∈ P) : q.Coprime (p*p) := by simpa [pow_two] using (h1 q hq).pow_right 2
  unfold F
  simp only [step_f hn, sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_filter]
  rw [multiples N hx hp.pos h1,multiples N hx (Nat.mul_pos hp.pos hp.pos) h2]
  simp only [b,d,F,Nat.cast_mul]
  have : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp
  ring

set_option maxHeartbeats 1000000 in
lemma initial (N : ℕ) (hx : 0 < x) : |F N ∅ x - L x| ≤ 1 := by
  have hf : F N ∅ x = (harmonic ⌊x⌋₊:ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp [F,f]
  rw [hf]
  rcases le_total 1 x with h|h
  · have h1 : 1 ≤ (⌊x⌋₊:ℝ) := by
      exact_mod_cast (Nat.le_floor (by exact_mod_cast h : ((1:ℕ):ℝ) ≤ x))
    have h2 : log x ≤ (harmonic ⌊x⌋₊:ℝ) := by
      apply le_trans _ (log_add_one_le_harmonic _)
      exact log_le_log hx (by push_cast; exact (Nat.lt_floor_add_one _).le)
    rw [L,max_eq_left (log_nonneg h)]
    rw [abs_of_nonneg (sub_nonneg.mpr h2)]
    linarith [harmonic_le_one_add_log ⌊x⌋₊,log_le_log (zero_lt_one.trans_le h1)
      (Nat.floor_le hx.le)]
  · rw [L,max_eq_right (Real.log_nonpos hx.le h), sub_zero,abs_of_nonneg ((log_natCast_nonneg _).trans (log_add_one_le_harmonic _))]
    have h1 := harmonic_le_one_add_log ⌊x⌋₊
    linarith [log_nonpos (Nat.cast_nonneg ⌊x⌋₊) ((Nat.floor_le hx.le).trans h)]


lemma ep (N p : ℕ) : 0 ≤ e N p := by unfold e; positivity
lemma Ep (N : ℕ) (P : Finset ℕ) : 0 ≤ E N P :=
  prod_nonneg fun p _ => add_nonneg zero_le_one (ep N p)
lemma Wp (N : ℕ) (P : Finset ℕ) : 0 ≤ W N P :=
  by exact add_nonneg zero_le_one (sum_nonneg fun p _ => mul_nonneg
    (mul_nonneg (by norm_num) (ep N p)) (log_natCast_nonneg p))

lemma abs_main (N : ℕ) (P : Finset ℕ) : |M N P| ≤ E N P := by
  rw [M,abs_prod]
  apply prod_le_prod₀ fun _ _ => abs_nonneg _
  intro p _
  unfold m e
  linarith only [abs_add_le (1+b N p) (d N p),abs_add_le 1 (b N p),abs_one (α:=ℝ)]

lemma err_shift {B H : ℝ} (hx : 0 < x) (hr : 0 < r)
    (hf : |B - M N P * L (x/r)| ≤ H) :
    |B - M N P * L x| ≤ H + E N P*log r := by
  have rh : 0 < (r:ℝ) := by exact_mod_cast hr
  have h : |L (x/r)-L x| ≤ log r := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [Real.log_div hx.ne' rh.ne',sub_right_comm,sub_self,zero_sub,abs_neg,
      abs_of_nonneg (log_natCast_nonneg _)]
  refine (abs_sub_le _ (M N P * L (x/r)) _).trans (add_le_add hf ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul (abs_main N P) h (abs_nonneg _) (Ep _ _)

set_option maxHeartbeats 1000000 in
lemma approx (N : ℕ) (hP : ∀ q ∈ P, Nat.Prime q) (hx : 0 < x) :
    |F N P x - M N P * L x| ≤ E N P * W N P := by
  induction P using Finset.induction_on generalizing x with
  | empty => simpa [E,M,W] using initial N hx
  | @insert p P hn ih =>
    have hp := hP p (mem_insert_self _ _)
    have hh (q : ℕ) (hq : q ∈ P) := hP q (mem_insert_of_mem hq)
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have ih0 := ih hh hx
    have ih1 := err_shift (r:=p) hx hp.pos (ih hh (div_pos hx hp0))
    have ih2 := err_shift (r:=p*p) hx (Nat.mul_pos hp.pos hp.pos) (ih hh (div_pos hx
      (by push_cast; positivity)))
    rw [Nat.cast_mul,log_mul hp0.ne' hp0.ne'] at ih2
    have h1 := mul_le_mul_of_nonneg_left ih1 (abs_nonneg (b N p))
    have h2 := mul_le_mul_of_nonneg_left ih2 (abs_nonneg (d N p))
    rw [← abs_mul] at h1 h2
    rw [step N hp hn hh hx,Nat.cast_mul]
    rw [show M N (insert p P) = (1+b N p+d N p)*M N P from prod_insert hn,
      show E N (insert p P) = (1+e N p)*E N P from prod_insert hn,
      show W N (insert p P) = W N P+2*e N p*log p by
        unfold W; rw [sum_insert hn]; ring]
    have he := mul_nonneg (mul_nonneg (Ep N P) (log_natCast_nonneg p)) (ep N p)
    have hb := mul_nonneg (mul_nonneg (Ep N P) (log_natCast_nonneg p)) (abs_nonneg (b N p))
    have he2 := mul_nonneg he (ep N p)
    unfold e at he2 ⊢
    rw [abs_le] at ih0 h1 h2 ⊢
    constructor <;> linarith only [ih0.1,ih0.2,h1.1,h1.2,h2.1,h2.2,hb,he2]


set_option maxHeartbeats 1000000 in
lemma f_pos_eq (hP : ∀ p ∈ P, Nat.Prime p) (hk : k ≠ 0)
    (hs : k.primeFactors ⊆ P) (hq : Squarefree k) (hc : k.Coprime N) :
    f N P k = (ψ k)⁻¹ := by
  have he : ∏ p ∈ P, fac N p k = ∏ p ∈ k.primeFactors, fac N p k := by
    symm
    apply prod_subset hs
    intro p hp hn
    exact ite_eq_right (show ¬p ∣ k from fun h =>
      hn (Nat.mem_primeFactors.mpr ⟨hP p hp,h,hk⟩))
  have hf (p : ℕ) (hp : p ∈ k.primeFactors) :
      fac N p k = (p:ℝ)*((p:ℝ)-1)⁻¹ := by
    obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
    have h3 : ¬ p ∣ N := fun h => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,h1,h2,h⟩) hc
    simp [fac,h2,Nat.squarefree_iff_prime_squarefree.mp hq p h1,a,h3]
  rw [f, he,prod_congr rfl hf,prod_mul_distrib,← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hq,
    prod_inv_distrib,ψ, mul_div_cancel_left₀ _ (by exact_mod_cast hk : (k:ℝ) ≠ 0)]

lemma f_zero (hk : k ≠ 0) (hs : k.primeFactors ⊆ P) (h : ¬ (Squarefree k ∧ k.Coprime N)) :
    f N P k = 0 := by
  suffices (∏ p ∈ P, fac N p k) = 0 by rw [f,this,zero_div]
  by_cases hs' : Squarefree k
  · have hnc := Nat.Prime.not_coprime_iff_dvd.mp (show ¬k.Coprime N from fun hc => h ⟨hs',hc⟩)
    obtain ⟨p,hp,hpk,hpn⟩ := hnc
    apply prod_eq_zero (hs (Nat.mem_primeFactors.mpr ⟨hp,hpk,hk⟩))
    simp [fac,hpk,a,hpn]
  · rw [Nat.squarefree_iff_prime_squarefree] at hs'
    push Not at hs'
    obtain ⟨p,hp,hpp⟩ := hs'
    have hpk := dvd_trans (dvd_mul_right p p) hpp
    apply prod_eq_zero (hs (Nat.mem_primeFactors.mpr ⟨hp,hpk,hk⟩))
    simp [fac,hpk,hpp]

end RP.RhoEuler
end
end

section
noncomputable section
namespace RP.RhoEuler
open Finset Real Filter
open scoped Classical

lemma prime_sub {k U : ℕ} (hk : k ≤ U) : k.primeFactors ⊆ U.primesLE := by
  intro p hp
  obtain ⟨hp,hpd,hk'⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hk') hpd).trans hk,hp⟩

lemma f_real {N X U : ℕ} (hx : X ≤ U) :
    F N U.primesLE X = ∑ k ∈ Icc 1 X, RP.F N k := by
  rw [F,Nat.floor_natCast]
  refine sum_congr rfl fun k hk => ?_
  have hk0 : 0 < k := (mem_Icc.mp hk).1
  have hs := prime_sub ((mem_Icc.mp hk).2.trans hx)
  unfold RP.F
  split
  · rename_i h
    rw [f_pos_eq (fun p hp => (Nat.mem_primesLE.mp hp).2) hk0.ne' hs h.2 h.1, one_div]
    congr 1
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree h.2,
      Nat.div_self hk0, Nat.one_mul, Nat.cast_prod, ψ]
    refine prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).pos, Nat.cast_one]
  · rename_i h
    exact f_zero hk0.ne' hs (fun q => h ⟨q.2,q.1⟩)

lemma m_real {N U : ℕ} (hn : 1 ≤ N) (hnu : N ≤ U) :
    M N U.primesLE = (N.totient:ℝ) / N := by
  have hprod : (N.totient:ℝ) = (N:ℝ) * ∏ p ∈ N.primeFactors, (1 - (p:ℝ)⁻¹) := by
    have hh := congrArg (fun q : ℚ => (q:ℝ)) (Nat.totient_eq_mul_prod_factors N)
    simpa using hh
  rw [hprod, mul_div_cancel_left₀ _ (by positivity : (N:ℝ) ≠ 0)]
  unfold M
  trans ∏ p ∈ N.primeFactors, m N p
  · symm
    refine prod_subset (prime_sub hnu) fun p hp hpn => ?_
    have hpr := (Nat.mem_primesLE.mp hp).2
    have hpd : ¬p ∣ N := fun h => hpn (Nat.mem_primeFactors.mpr ⟨hpr,h,by omega⟩)
    have hp' : 1 < (p:ℝ) := by exact_mod_cast hpr.one_lt
    simp only [m,b,d,a,ite_eq_right hpd]
    field_simp
    ring
  · refine prod_congr rfl fun p hp => ?_
    simp [m,b,d,a,(Nat.mem_primeFactors.mp hp).2.1,sub_eq_add_neg]

lemma div_prod {n : ℕ} (hn : 1 ≤ n) :
    (2:ℝ)^n.primeFactors.card ≤ (n.divisors.card : ℝ) := by
  have h : 2^n.primeFactors.card ≤ n.divisors.card := by
    rw [Nat.card_divisors (by omega), ← prod_const]
    refine prod_le_prod ?_
    intro p hp
    have hpn : p ∈ n.factorization.support := by rwa [Nat.support_factorization]
    have hpos : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hpn)
    exact Nat.succ_le_succ hpos
  exact_mod_cast h

end RP.RhoEuler
end
end

section
noncomputable section
namespace RP.RhoEuler
open Finset Real Filter
open scoped Classical

def T (p : ℕ) : ℝ := (9/(p:ℝ)^2)*(1+log p)
def R := ∑' p : ℕ, T p

lemma T_nn (p : ℕ) : 0 ≤ T p :=
  mul_nonneg (by positivity) (add_nonneg zero_le_one (log_natCast_nonneg p))
lemma R_nn : 0 ≤ R := tsum_nonneg T_nn

lemma T_sum : Summable T := by
  have hs := Real.summable_nat_rpow.mpr (by norm_num : (-3/2:ℝ) < -1)
  apply Summable.of_nonneg_of_le T_nn _ (hs.mul_left 27)
  intro n
  by_cases h : n = 0
  · norm_num [h,T]
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have h1 := log_le_rpow_div hp.le (by norm_num : 0 < (1/2:ℝ))
  have h2 := one_le_rpow (show 1 ≤ (n:ℝ) by exact_mod_cast Nat.pos_of_ne_zero h)
    (by norm_num : 0 ≤ (1/2:ℝ))
  rw [show (-3/2:ℝ) = 1/2 - (2:ℕ) by norm_num,rpow_sub hp,rpow_natCast,T]
  field_simp
  linarith

lemma local_est {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) :
    1 + e n p ≤ Real.exp (T p) * (if p ∈ n.primeFactors then 3/2 else 1) ∧
    2*e n p * log p ≤ T p + (if p ∈ n.primeFactors then 2 else 0) := by
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have hpp : 0 < (p:ℝ) - 1 := by linarith
  have hl := log_natCast_nonneg p
  by_cases h : p ∣ n
  · have hmem := Nat.mem_primeFactors.mpr ⟨hp,h,by omega⟩
    have he : e n p = (p:ℝ)⁻¹ := by simp [e,b,d,a,h]
    rw [he,ite_eq_left hmem,ite_eq_left hmem]
    constructor
    · apply le_trans _ (le_mul_of_one_le_left (by norm_num) (Real.one_le_exp (T_nn _)))
      rw [← one_div]
      linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hp2]
    · refine le_trans ?_ (le_add_of_nonneg_left (T_nn p))
      rw [mul_assoc, ← div_eq_inv_mul]
      exact mul_le_of_le_one_right (by norm_num) ((div_le_one hp0).mpr
        ((log_le_sub_one_of_pos hp0).trans (by linarith)))
  · have hmem : p ∉ n.primeFactors := fun hm => h (Nat.mem_primeFactors.mp hm).2.1
    have hb : b n p = 1 / ((p:ℝ)*((p:ℝ)-1)) := by
      simp only [b,a,ite_eq_right h]
      field_simp
      ring
    have hd : d n p = -(1 / ((p:ℝ)*((p:ℝ)-1))) := by
      simp only [d,a,ite_eq_right h]
      field_simp
    have he : e n p ≤ 4/(p:ℝ)^2 := by
      rw [e,hb,hd,abs_neg,abs_of_nonneg (by positivity),← add_div]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hte : 2 * e n p ≤ 9 / (p:ℝ)^2 := by
      refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    rw [ite_eq_right hmem,ite_eq_right hmem,mul_one,add_zero]
    constructor
    · rw [add_comm]
      refine le_trans ?_ (Real.add_one_le_exp (T p))
      exact add_le_add_left (le_trans (by linarith [ep n p]) (hte.trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hl)))) _
    · exact mul_le_mul hte (le_add_of_nonneg_left zero_le_one) hl (by positivity)

lemma error_weight {n U : ℕ} (hn : 1 ≤ n) (hu : n ≤ U) :
    E n U.primesLE * W n U.primesLE ≤ exp R * (6+R) * (n.divisors.card:ℝ) := by
  let P := U.primesLE
  have hR := R_nn
  have hT : ∑ p ∈ P, T p ≤ R := Summable.sum_le_tsum P (fun p _ => T_nn p) T_sum
  have hsub : P.filter (fun p => p ∈ n.primeFactors) = n.primeFactors := by
    ext p
    exact mem_filter.trans (and_iff_right_of_imp (fun h => prime_sub hu h))
  have hE : E n P ≤ exp R * (3/2)^n.primeFactors.card := by
    refine (prod_le_prod₀ (s := P) (fun p _ => add_nonneg zero_le_one (ep n p))
      (fun p hp => (local_est hn (Nat.mem_primesLE.mp hp).2).1)).trans ?_
    rw [prod_mul_distrib, ← Real.exp_sum, ← prod_filter, hsub, prod_const]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hT) (by positivity)
  have hW : W n P ≤ 6 + R + 2*n.primeFactors.card := by
    have hs := sum_le_sum (s := P) fun p hp => (local_est hn (Nat.mem_primesLE.mp hp).2).2
    rw [sum_add_distrib, ← sum_filter, hsub, sum_const, nsmul_eq_mul] at hs
    unfold W
    linarith only [hs,hT]
  have hi (k : ℕ) : (3/2 : ℝ)^k * (6+R+2*k) ≤ (6+R)*2^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,pow_succ,Nat.cast_succ]
      have h : (3/2:ℝ) * (6+R+2*(k+1)) ≤ (6+R+2*k)*2 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
      rw [mul_assoc,← mul_assoc (6+R)]
      refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ih (by norm_num)
  refine (mul_le_mul hE hW (Wp n P) (by positivity)).trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hi _).trans ?_) (exp_pos _).le
  exact mul_le_mul_of_nonneg_left (div_prod hn) (by positivity)

end RP.RhoEuler
end
end

section
noncomputable section
namespace RP
open Finset Real
open scoped Classical

theorem mean_est : ∃ C : ℝ, 0 < C ∧ ∀ n X : ℕ, 1 ≤ n → 1 ≤ X →
    |(∑ r ∈ Finset.Icc 1 X, F n r) - (n.totient:ℝ) / n * Real.log X| ≤ C * (n.divisors.card:ℝ) := by
  have hR := RhoEuler.R_nn
  refine ⟨exp RhoEuler.R * (6+RhoEuler.R),by positivity,?_⟩
  intro n X hn hX
  let U := max n X
  have hnu : n ≤ U := le_max_left _ _
  have hxu : X ≤ U := le_max_right _ _
  have hP : ∀ p ∈ U.primesLE, Nat.Prime p := fun p hp => (Nat.mem_primesLE.mp hp).2
  have h := RhoEuler.approx n hP (show 0 < (X:ℝ) by positivity)
  rw [RhoEuler.f_real hxu, RhoEuler.m_real hn hnu, RhoEuler.L,
      max_eq_left (Real.log_natCast_nonneg _)] at h
  exact h.trans (RhoEuler.error_weight hn hnu)

end RP
end
end

section
noncomputable section
namespace RP
open Finset
open scoped Classical

private lemma fen (n r : ℕ) : 0 ≤ F n r := by
  unfold F
  split <;> positivity

private lemma fe1 (n r : ℕ) : F n r ≤ F 1 r := by
  unfold F
  split
  · rename_i h
    rw [ite_eq_left ⟨Nat.coprime_one_right _,h.2⟩]
  · exact fen 1 r

private lemma fe_interval {C : ℝ}
    (he : ∀ X : ℕ, 1 ≤ X → |(∑ r ∈ Icc 1 X, F 1 r) - Real.log X| ≤ C)
    (Y X : ℕ) (hy : 1 ≤ Y) (hx : Y ≤ X) :
    (∑ r ∈ Icc (Y+1) X, F 1 r) ≤ 2*C + Real.log ((X:ℝ)/Y) := by
  have hx1 := hy.trans hx
  have hu := (abs_le.mp (he X hx1)).2
  have hv := (abs_le.mp (he Y hy)).1
  rw [Real.log_div (by positivity) (by positivity)]
  have hh : (∑ r ∈ Icc 1 X, F 1 r) =
      (∑ r ∈ Icc 1 Y, F 1 r) + ∑ r ∈ Icc (Y+1) X, F 1 r := by
    rw [← sum_union]
    · congr 1
      ext r
      simp only [mem_union, mem_Icc];omega
    · exact disjoint_left.mpr fun r hr hr' =>
        (Nat.not_succ_le_self Y) ((mem_Icc.mp hr').1.trans (mem_Icc.mp hr).2)
  linarith

private lemma fe_moment {C : ℝ} (hc : 0 < C)
    (he : ∀ X : ℕ, 1 ≤ X → |(∑ r ∈ Icc 1 X, F 1 r) - Real.log X| ≤ C)
    (X : ℕ) : (∑ r ∈ Icc 1 X, F 1 r * r) ≤ 4 * (C+1) * X := by
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    by_cases hx : X ≤ 1
    · interval_cases X
      · simp
      · have h := (abs_le.mp (he 1 le_rfl)).2
        simp at h ⊢
        linarith
    let Y := X/2
    have hy : 1 ≤ Y := by unfold Y; omega
    have hxy : Y < X := by unfold Y; omega
    have h1 : (X:ℝ) ≤ 3*Y := by exact_mod_cast (show X ≤ 3*Y by unfold Y; omega)
    have h2 : (Y:ℝ)*2 ≤ X := by exact_mod_cast (show Y*2 ≤ X by unfold Y; omega)
    have hx0 : 0 < X := by omega
    have hlog : Real.log ((X:ℝ)/Y) ≤ 2 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans
        (by linarith [(div_le_iff₀ (by positivity : 0 < (Y:ℝ))).mpr h1])
    have hh : Icc 1 X = Icc 1 Y ∪ Icc (Y+1) X := by
      ext r
      simp only [mem_union,mem_Icc];omega
    have hdis : Disjoint (Icc 1 Y) (Icc (Y+1) X) := by
      exact disjoint_left.mpr fun r hr hr' =>
        (Nat.not_succ_le_self Y) ((mem_Icc.mp hr').1.trans (mem_Icc.mp hr).2)
    rw [hh, sum_union hdis]
    have hr : (∑ r ∈ Icc (Y+1) X, F 1 r * r) ≤ (2*C + 2)*X := by
      calc
        _ ≤ ∑ r ∈ Icc (Y+1) X, F 1 r * X := sum_le_sum fun r h =>
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Icc.mp h).2) (fen _ _)
        _ ≤ _ := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right
            ((fe_interval he Y X hy hxy.le).trans (add_le_add le_rfl hlog)) (by positivity)
    refine (add_le_add (ih Y hxy) hr).trans ?_
    linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C+1)]

private lemma fe_average {C T : ℝ} (hc : 0 < C)
    (he : ∀ X : ℕ, 1 ≤ X → |(∑ r ∈ Icc 1 X, F 1 r) - Real.log X| ≤ C)
    (X n : ℕ) (ht : 1 ≤ T) (w : ℕ → ℝ)
    (hw : ∀ r ∈ Icc 1 X, w r ≤ 1 ∧ w r * (X:ℝ) ≤ (r:ℝ) * T) :
    (∑ r ∈ Icc 1 X, F n r * w r) ≤ 100 * (C+1) * (1+Real.log T) := by
  have ht0 : 0 < T := by positivity
  have ht1 := Real.log_nonneg ht
  have hsub (Y : ℕ) : (∑ r ∈ Icc Y X, F n r * w r) ≤ ∑ r ∈ Icc Y X, F 1 r := by
    refine sum_le_sum fun r hr => ?_
    by_cases h : 1 ≤ r
    · exact (mul_le_of_le_one_right (fen n r) (hw r (mem_Icc.mpr ⟨h,(mem_Icc.mp hr).2⟩)).1).trans
        (fe1 n r)
    · have : r = 0 := by omega
      simp [F,this]
  by_cases hX : X = 0
  · rw [hX]
    simp only [Icc_eq_empty_of_lt (by decide : 0 < (1:ℕ)),sum_empty]
    positivity
  have hx : 1 ≤ X := Nat.pos_of_ne_zero hX
  let Y := ⌊(X:ℝ)/T⌋₊
  have h1 : (Y:ℝ)*T ≤ X := (le_div_iff₀ ht0).mp (Nat.floor_le (by positivity))
  have h2 : (X:ℝ) < (Y+1:ℝ)*T := (div_lt_iff₀ ht0).mp (Nat.lt_floor_add_one _)
  have hyx : Y ≤ X := Nat.cast_le.mp
    ((le_mul_of_one_le_right (Nat.cast_nonneg Y) ht).trans h1)
  by_cases hy : 1 ≤ Y
  · have hlog : Real.log ((X:ℝ)/Y) ≤ 1 + Real.log T := by
      calc
        _ ≤ Real.log (2*T) := Real.log_le_log (by positivity) ((div_le_iff₀ (by positivity)).mpr (by
          have hy' : 1 ≤ (Y:ℝ) := by exact_mod_cast hy
          nlinarith [mul_le_mul_of_nonneg_right hy' ht0.le]))
        _ ≤ _ := by rw [Real.log_mul (by norm_num) ht0.ne']; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hlow : (∑ r ∈ Icc 1 Y, F n r * w r) ≤ 4*(C+1) := by
      apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < (X:ℝ))).mp
      rw [sum_mul]
      calc
        _ ≤ ∑ r ∈ Icc 1 Y, F 1 r * r * T := by
          refine sum_le_sum fun r hr => ?_
          rw [mul_assoc,mul_assoc]
          exact (mul_le_mul_of_nonneg_left (hw r (Icc_subset_Icc_right hyx hr)).2 (fen _ _)).trans
            (mul_le_mul_of_nonneg_right (fe1 n r) (by positivity))
        _ ≤ _ := by
          rw [← sum_mul]
          refine (mul_le_mul_of_nonneg_right (fe_moment hc he Y) ht0.le).trans ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hhi := (hsub (Y+1)).trans ((fe_interval he Y X hy hyx).trans (add_le_add le_rfl hlog))
    have hh : Icc 1 X = Icc 1 Y ∪ Icc (Y+1) X := by
      ext r
      simp only [mem_union,mem_Icc];omega
    have hdis : Disjoint (Icc 1 Y) (Icc (Y+1) X) := by
      exact disjoint_left.mpr fun r hr hr' =>
        (Nat.not_succ_le_self Y) ((mem_Icc.mp hr').1.trans (mem_Icc.mp hr).2)
    rw [hh,sum_union hdis]
    refine (add_le_add hlow hhi).trans ?_
    nlinarith [mul_nonneg hc.le ht1]
  · have hy0 : Y=0 := by omega
    rw [hy0,Nat.cast_zero,zero_add,one_mul] at h2
    have hlog := Real.log_le_log (by positivity) h2.le
    refine (hsub 1).trans ?_
    nlinarith [(abs_le.mp (he X hx)).2,mul_nonneg hc.le ht1]

theorem int_sum (C : ℝ) (hc : 0 < C)
    (he : ∀ X : ℕ, 1 ≤ X → |(∑ r ∈ Finset.Icc 1 X, F 1 r) - Real.log X| ≤ C)
    (n Q d N m : ℕ) (hq : 1 ≤ Q) (hd : 1 ≤ d) (hm : 1 ≤ m) (hmn : m ≤ N) :
    (∑ r ∈ Finset.Icc 1 (Q/d),
      F n r * min 1 (1 / ((m:ℝ) * ((Q:ℝ) / ((↑(d*r):ℝ) * N))))) ≤
      100 * (C+1) * (1 + Real.log ((N:ℝ) / m)) := by
  have hn : 1 ≤ N := hm.trans hmn
  have ht : 1 ≤ (N:ℝ)/m := (one_le_div (by positivity)).mpr (Nat.cast_le.mpr hmn)
  refine fe_average hc he (Q/d) n ht
    (fun r => min 1 (1 / ((m:ℝ) * ((Q:ℝ) / ((↑(d*r):ℝ) * N))))) ?_
  intro r hr
  have hp := (mem_Icc.mp hr).1
  refine ⟨min_le_left _ _,?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  refine (mul_le_mul_of_nonneg_left (Nat.cast_div_le (m := Q) (n := d)) (by positivity)).trans ?_
  right
  rw [Nat.cast_mul]
  field_simp

end RP
end
end

section
noncomputable section
namespace RP
open Finset MeasureTheory Real

def J (N n : ℕ) (h : ℝ) : ℂ := ∫ β in (-h)..h, (∑ j ∈ Finset.Icc 1 N, e ((j : ℝ) * β)) * e (-(n : ℝ) * β)

def Dk (k : ℕ) (x : ℝ) : ℝ := 1 + ∑ j ∈ Icc 1 k, 2 * cos (2 * π * j * x)
def om (k : ℕ) : ℝ := (2 * k + 1) * π
def DT (k : ℕ) (h : ℝ) := ∫ x in h..(1/2:ℝ), Dk k x

lemma dc (k : ℕ) : Continuous (Dk k) := by unfold Dk; fun_prop

lemma dk_succ (k : ℕ) (x : ℝ) :
    Dk (k+1) x = Dk k x + 2 * cos (2 * π * (↑(k+1:ℕ)) * x) := by
  rw [Dk, Dk, sum_Icc_succ_top (by omega), add_assoc]

lemma dk_mul (k : ℕ) (x : ℝ) :
    Dk k x * sin (π*x) = sin (om k * x) := by
  induction k with
  | zero => simp [Dk, om]
  | succ k ih =>
    rw [dk_succ, add_mul, ih]
    have a : om k * x = 2 * π * (↑(k+1:ℕ)) * x - π*x := by unfold om; push_cast; ring
    have b : om (k+1) * x = 2 * π * (↑(k+1:ℕ)) * x + π*x := by unfold om; push_cast; ring
    rw [a, b, sin_sub, sin_add]
    ring

lemma dk_abs (k : ℕ) (x : ℝ) : |Dk k x| ≤ 2*((k:ℝ)+1) := by
  unfold Dk
  refine (abs_add_le _ _).trans ?_
  rw [abs_one]
  have h : |∑ j ∈ Icc 1 k, 2 * cos (2 * π * j * x)| ≤ ∑ _j ∈ Icc 1 k, (2:ℝ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j _
    rw [abs_mul, abs_of_pos (show (0:ℝ)<2 by norm_num)]
    exact mul_le_of_le_one_right (by norm_num) (abs_cos_le_one _)
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h
  linarith

lemma dk_full (k : ℕ) : (∫ x in (0:ℝ)..(1/2:ℝ), Dk k x) = 1/2 := by
  induction k with
  | zero => simp [Dk, intervalIntegral.integral_const]
  | succ k ih =>
    have h : (2*π*↑(k+1:ℕ):ℝ) ≠ 0 := by positivity
    simp_rw [dk_succ]
    rw [intervalIntegral.integral_add ((dc k).intervalIntegrable ..)
      (Continuous.intervalIntegrable (by fun_prop) ..), ih, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left cos h, integral_cos,
      show (2*π*↑(k+1:ℕ):ℝ)*(1/2) = ↑(k+1:ℕ)*π by ring, sin_nat_mul_pi]
    simp
end RP
end
end

section
noncomputable section
namespace RP
open Finset MeasureTheory Real

def Jf (N n : ℕ) (x : ℝ) := (∑ j ∈ Icc 1 N, e ((j:ℝ)*x))*e (-(n:ℝ)*x)

lemma j_pair (j n : ℕ) (x : ℝ) :
    e ((j:ℝ)*x) * e (-(n:ℝ)*x) + e ((j:ℝ)* -x) * e (-(n:ℝ)* -x) =
      ((2*cos (2*π*((j:ℝ)-n)*x):ℝ):ℂ) := by
  unfold e
  rw [← Complex.exp_add, ← Complex.exp_add]
  push_cast
  rw [Complex.cos]
  ring_nf

lemma j_cos (N n : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) (x : ℝ) :
    (∑ j ∈ Icc 1 N, 2*cos (2*π*((j:ℝ)-n)*x)) = Dk (n-1) x + Dk (N-n) x := by
  induction N, hN using Nat.le_induction with
  | base =>
    have he : (∑ j ∈ Icc 1 (n-1), 2*cos (2*π*((j:ℝ)-n)*x)) =
        ∑ j ∈ Icc 1 (n-1), 2*cos (2*π*j*x) := by
      apply sum_bij (fun j _ => n-j)
      · intro j hj
        simp only [mem_Icc] at hj ⊢
        omega
      · intro i hi j hj hij
        simp only [mem_Icc] at hi hj
        omega
      · intro j hj
        refine ⟨n-j, ?_, ?_⟩ <;> simp only [mem_Icc] at hj ⊢ <;> omega
      · intro j hj
        simp only [mem_Icc] at hj
        rw [Nat.cast_sub (by omega : j ≤ n), show 2*π*((j:ℝ)-n)*x = -(2*π*((n:ℝ)-j)*x) by ring,cos_neg]
    have hs := sum_Icc_succ_top (a:=1) (b:=n-1) (by omega) (fun j => 2*cos (2*π*((j:ℝ)-n)*x))
    rw [Nat.sub_add_cancel hn, he] at hs
    rw [hs]
    simp [Dk]
    ring
  | succ m hm ih =>
    rw [sum_Icc_succ_top (by omega), ih, Nat.succ_sub hm, dk_succ, Nat.cast_succ,
      Nat.cast_succ, Nat.cast_sub hm]
    ring_nf

lemma j_link (N n : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) (h : ℝ) :
    J N n h = (( (∫ x in (0:ℝ)..h, Dk (n-1) x) + (∫ x in (0:ℝ)..h, Dk (N-n) x) : ℝ):ℂ) := by
  have hs (x : ℝ) : Jf N n x + Jf N n (-x) = ((Dk (n-1) x + Dk (N-n) x : ℝ):ℂ) := by
    rw [Jf,Jf,sum_mul,sum_mul,← sum_add_distrib,← j_cos N n hn hN,Complex.ofReal_sum]
    exact sum_congr rfl fun j _ => j_pair j n x
  have hc : Continuous (Jf N n) := by unfold Jf e; fun_prop
  have hd : Continuous fun x => Jf N n (-x) := by fun_prop
  change (∫ x in (-h)..h, Jf N n x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-h) 0)
    (hc.intervalIntegrable 0 h), add_comm, ← intervalIntegral.integral_add
    ((dc _).intervalIntegrable ..) ((dc _).intervalIntegrable ..), ← intervalIntegral.integral_ofReal]
  have hh := intervalIntegral.integral_comp_neg (a:=0) (b:=h) (Jf N n)
  rw [neg_zero] at hh
  rw [← hh, ← intervalIntegral.integral_add (hc.intervalIntegrable ..) (hd.intervalIntegrable ..)]
  simp_rw [hs]

end RP
end
end

section
noncomputable section
namespace RP
open Finset MeasureTheory Real

set_option maxHeartbeats 900000 in
lemma dk_raw (k : ℕ) (h : ℝ) (hh : 0 < h) (hb : h ≤ 1/2) :
    |DT k h| ≤ 1 / (((k:ℝ)+1)*h) := by
  let b : ℝ := 1/2
  let u := fun x : ℝ => (sin (π*x))⁻¹
  let v := fun x : ℝ => -cos (om k*x)
  let u' := fun x : ℝ => -(cos (π*x) * π) / sin (π*x)^2
  let v' := fun x : ℝ => om k * sin (om k*x)
  have hangle (x : ℝ) (hx : x ∈ Set.uIcc h b) : 0 < π*x ∧ π*x ≤ π/2 := by
    rw [Set.uIcc_of_le hb] at hx
    exact ⟨mul_pos pi_pos (hh.trans_le hx.1), by
      rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left hx.2 pi_pos.le⟩
  have hsin (x : ℝ) (hx : x ∈ Set.uIcc h b) : 0 < sin (π*x) := by
    obtain ⟨h1,h2⟩ := hangle x hx
    exact sin_pos_of_pos_of_lt_pi h1 (by linarith)
  have hu (x : ℝ) (hx : x ∈ Set.uIcc h b) : HasDerivAt u (u' x) x := by
    simpa only [u,u',Pi.inv_def,mul_one] using
      (((hasDerivAt_id' x).const_mul π).sin.inv (hsin x hx).ne')
  have hv (x : ℝ) (_ : x ∈ Set.uIcc h b) : HasDerivAt v (v' x) x := by
    simpa only [v,v',Pi.neg_def,mul_one,neg_mul,neg_neg,mul_comm (sin _)] using
      (((hasDerivAt_id' x).const_mul (om k)).cos.neg)
  have ui : IntervalIntegrable u' volume h b := by
    apply ContinuousOn.intervalIntegrable
    have hc1 : Continuous fun x : ℝ => -(cos (π*x)*π) := by fun_prop
    have hc2 : Continuous fun x : ℝ => sin (π*x)^2 := by fun_prop
    exact hc1.continuousOn.div hc2.continuousOn (fun x hx => pow_ne_zero 2 (hsin x hx).ne')
  have vi : IntervalIntegrable v' volume h b :=
    Continuous.intervalIntegrable (by unfold v'; fun_prop) ..
  have he : om k * DT k h = u b*v b-u h*v h - ∫ x in h..b, u' x*v x := by
    rw [← intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv ui vi, DT,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    change om k * Dk k x = (sin (π*x))⁻¹ * (om k * sin (om k*x))
    rw [← dk_mul]
    field_simp [(hsin x hx).ne']
  have hres : |∫ x in h..b, u' x*v x| ≤ u h-u b := by
    have hin : ‖∫ x in h..b, u' x*v x‖ ≤ ∫ x in h..b, -u' x := by
      apply intervalIntegral.norm_integral_le_of_norm_le (show h ≤ b from hb) _ ui.neg
      filter_upwards with x hx
      have hg : x ∈ Set.uIcc h b := (Set.uIcc_of_le hb).symm ▸ ⟨hx.1.le,hx.2⟩
      obtain ⟨h1,h2⟩ := hangle x hg
      have hu0 : u' x ≤ 0 := by
        have hcos : 0 ≤ cos (π*x) := cos_nonneg_of_mem_Icc ⟨by linarith,h2⟩
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hcos pi_pos.le)) (sq_nonneg _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos hu0]
      exact mul_le_of_le_one_right (neg_nonneg.mpr hu0) (by simp only [v,abs_neg]; apply abs_cos_le_one)
    rw [Real.norm_eq_abs, intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hu ui, neg_sub] at hin
    exact hin
  have huv (x : ℝ) (hx : x ∈ Set.uIcc h b) : |u x*v x| ≤ u x := by
    have hu0 : 0 ≤ u x := (inv_pos.mpr (hsin x hx)).le
    rw [abs_mul, abs_of_nonneg hu0]
    exact mul_le_of_le_one_right hu0 (by simp only [v, abs_neg]; apply abs_cos_le_one)
  have hom : (k:ℝ)+1 ≤ om k := by
    unfold om
    nlinarith [pi_gt_three, Nat.cast_nonneg (α:=ℝ) k]
  have hop : 0 < om k := lt_of_lt_of_le (by positivity) hom
  have htail : om k * |DT k h| ≤ 2*u h := by
    rw [← abs_of_pos hop, ← abs_mul, he]
    refine (abs_sub _ _).trans ?_
    linarith [abs_sub (u b*v b) (u h*v h), huv b Set.right_mem_uIcc, huv h Set.left_mem_uIcc]
  have h2 : 2*h ≤ sin (π*h) := by
    obtain ⟨h1,h2⟩ := hangle h Set.left_mem_uIcc
    convert mul_le_sin h1.le h2 using 1
    field_simp
  rw [le_div_iff₀ (by positivity : 0 < ((k:ℝ)+1)*h)]
  calc
    _ = ((k:ℝ)+1)*|DT k h| *h := by ring
    _ ≤ 2*u h*h := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hom (abs_nonneg _)).trans htail) hh.le
    _ = 2*h / sin (π*h) := by unfold u; ring
    _ ≤ 1 := (div_le_one (hsin h Set.left_mem_uIcc)).mpr h2

end RP
end
end

section
noncomputable section
namespace RP
open Finset MeasureTheory Real

lemma dk_flat (k : ℕ) (h : ℝ) (hh : 0 < h) (hb : h ≤ 1/2) :
    |DT k h| ≤ 3 := by
  let d : ℝ := 2*((k:ℝ)+1)
  have dp : 0 < d := by unfold d; positivity
  have one : 1 / d ≤ 1 / (2:ℝ) := one_div_le_one_div_of_le (by norm_num)
    (by unfold d; linarith [Nat.cast_nonneg (α:=ℝ) k])
  have hz : 1 / (((k:ℝ)+1)*(1 / d)) = 2 := by unfold d; field_simp
  by_cases hc : 1 / d ≤ h
  · refine (dk_raw k h hh hb).trans ?_
    rw [← show 2+(1:ℝ) = 3 by norm_num]
    apply le_add_of_le_of_nonneg _ zero_le_one
    exact (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (k:ℝ)+1))).trans_eq hz
  have hf : |∫ x in h..(1/d), Dk k x| ≤ 1 := by
    have hb' := intervalIntegral.norm_integral_le_of_norm_le (f:=Dk k) (g:=fun _ => d)
      (μ:=volume) (le_of_not_ge hc) (by
        filter_upwards with x _
        rw [Real.norm_eq_abs]
        exact dk_abs k x) intervalIntegrable_const
    rw [Real.norm_eq_abs,intervalIntegral.integral_const, smul_eq_mul, sub_mul,one_div,
      inv_mul_cancel₀ dp.ne'] at hb'
    rw [one_div]
    exact hb'.trans (sub_le_self _ (mul_nonneg hh.le dp.le))
  unfold DT
  rw [← intervalIntegral.integral_add_adjacent_intervals ((dc k).intervalIntegrable h (1/d))
    ((dc k).intervalIntegrable ..)]
  refine (abs_add_le _ _).trans ?_
  have hg := dk_raw k (1/d) (by positivity) one
  rw [hz,DT] at hg
  linarith

lemma j_abs (N n : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) (h : ℝ) :
    ‖J N n h - 1‖ ≤ |DT (n-1) h| + |DT (N-n) h| := by
  have hj (k : ℕ) : (∫ x in (0:ℝ)..h,Dk k x) + DT k h = 1/2 := by
    rw [DT, intervalIntegral.integral_add_adjacent_intervals ((dc k).intervalIntegrable ..)
      ((dc k).intervalIntegrable ..), dk_full]
  rw [norm_sub_rev, j_link N n hn hN, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  have he : 1 - ((∫ x in (0:ℝ)..h, Dk (n-1) x) + (∫ x in (0:ℝ)..h,Dk (N-n) x)) =
      DT (n-1) h + DT (N-n) h := by linarith [hj (n-1), hj (N-n)]
  rw [he]
  exact abs_add_le _ _

theorem integral_est : ∃ C : ℝ, 0 < C ∧ ∀ N n : ℕ, 1 ≤ n → n ≤ N →
    ∀ h : ℝ, 0 < h → h ≤ 1/2 →
      ‖J N n h - 1‖ ≤ C * min 1 (1 / ((min n (N + 1 - n) : ℕ) * h : ℝ)) := by
  refine ⟨6,by norm_num,?_⟩
  intro N n hn hN h hh hb
  let m := min n (N+1-n)
  have mp : 0 < m := by unfold m; omega
  have hmc : 0 < (m:ℝ) := by exact_mod_cast mp
  have hr (k : ℕ) (hk : m ≤ k+1) : |DT k h| ≤ 3 * min 1 (1/((m:ℝ)*h)) := by
    by_cases ht : 1/((m:ℝ)*h) ≤ 1
    · rw [min_eq_right ht]
      refine (dk_raw k h hh hb).trans ?_
      refine (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ k+1 by exact_mod_cast hk) hh.le)).trans ?_
      linarith [show 0 < 1 / ((m:ℝ)*h) by positivity]
    · rw [min_eq_left (le_of_not_ge ht), mul_one]
      exact dk_flat k h hh hb
  refine (j_abs N n hn hN h).trans ?_
  change _ ≤ 6*min 1 (1/((m:ℝ)*h))
  linarith [hr (n-1) (by unfold m; omega), hr (N-n) (by unfold m; omega)]

end RP
end
end

section
noncomputable section
namespace RP
open Finset
def Icond (A : ℝ) := ∀ N n : ℕ, 1 ≤ n → n ≤ N → ∀ h : ℝ, 0 < h → h ≤ 1/2 →
  ‖J N n h - 1‖ ≤ A * min 1 (1 / ((min n (N + 1 - n) : ℕ) * h : ℝ))
def Econd := ∀ C : ℝ, 0 < C →
    (∀ X : ℕ, 1 ≤ X → |(∑ r ∈ Finset.Icc 1 X, F 1 r) - Real.log X| ≤ C) →
    ∀ n Q d N m : ℕ, 1 ≤ Q → 1 ≤ d → 1 ≤ m → m ≤ N →
    (∑ r ∈ Finset.Icc 1 (Q/d), F n r * min 1 (1 / ((m:ℝ) * ((Q:ℝ) / ((↑(d*r):ℝ) * N))))) ≤
      100 * (C+1) * (1 + Real.log ((N:ℝ) / m))

def V (N Q n q : ℕ) := J N n ((Q:ℝ) / ((q:ℝ) * N))
def Dloss (N n : ℕ) : ℝ := 1 + Real.log ((N:ℝ)/↑(min n (N+1-n)))
lemma loss_ge {n N : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) : 1 ≤ Dloss N n := by
  have hm : 1 ≤ min n (N+1-n) := by omega
  have hs : min n (N+1-n) ≤ N := by omega
  exact le_add_of_nonneg_right (Real.log_nonneg ((one_le_div (by positivity)).mpr
    (by exact_mod_cast hs)))

lemma row_est (he : Econd) {A C : ℝ} (ha : 0 < A) (hc : 0 < C)
    (hi : Icond A) (hf : Mcond C) {n Q N d : ℕ}
    (hn : 1 ≤ n) (hnN : n ≤ N) (hq : 1 ≤ Q) (hqN : 2 * Q ≤ N) (hd : 1 ≤ d) :
    ‖(∑ r ∈ Icc 1 (Q/d), (F n r:ℂ)*V N Q n (d*r)) -
      ((∑ r ∈ Icc 1 (Q/d), F n r:ℝ) : ℂ)‖ ≤ A * (100 * (C+1) * Dloss N n) := by
  have h1 : ∀ X : ℕ, 1 ≤ X → |(∑ r ∈ Icc 1 X, F 1 r) - Real.log X| ≤ C :=
    fun X hx => by simpa using hf 1 X le_rfl hx
  have hN := hn.trans hnN
  let m := min n (N+1-n)
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hmn : m ≤ N := by dsimp [m];omega
  rw [Complex.ofReal_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (he C hc h1 n Q d N m hq hd hm hmn) ha.le))
  rw [mul_sum]
  apply sum_le_sum
  intro r hr
  have hp := (mem_Icc.mp hr).1
  have hd' : (1:ℝ) ≤ ↑(d*r) := by exact_mod_cast Nat.mul_pos hd hp
  have hQ' : (2:ℝ) * Q ≤ N := by exact_mod_cast hqN
  have hle : (Q:ℝ) / ((↑(d*r):ℝ) * N) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [show (0:ℝ) ≤ N by positivity]
  have hpF : 0 ≤ F n r := by unfold F;split <;> positivity
  rw [← mul_sub_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpF, mul_left_comm A]
  exact mul_le_mul_of_nonneg_left (hi N n hn hnN _ (by positivity) hle) hpF

lemma total_est (he : Econd) {A C : ℝ} (ha : 0 < A) (hc : 0 < C)
    (hi : Icond A) (hf : Mcond C) {n Q N : ℕ}
    (hn : 1 ≤ n) (hnN : n ≤ N) (hq : 1 ≤ Q) (hqN : 2 * Q ≤ N) :
    ‖(∑ q ∈ Icc 1 Q, wt q n * V N Q n q) - (mass n Q : ℂ)‖ ≤
      (A * (100 * (C+1)) + (C+2)) * (n.divisors.card:ℝ)^2 * Dloss N n := by
  rw [transform Q n hn, add_mul, add_mul]
  let S := ∑ d ∈ n.divisors, mu d * ∑ r ∈ Icc 1 (Q/d), F n r
  have hl := loss_ge hn hnN
  refine ((show ∀ x y : ℂ, ‖x-y‖ ≤ ‖x-(S:ℂ)‖ + ‖(S:ℂ)-y‖ from fun x y => by simpa only [dist_eq_norm] using dist_triangle x (S:ℂ) y) _ _).trans (add_le_add ?_ ?_)
  · dsimp only [S]
    rw [Complex.ofReal_sum, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _d ∈ n.divisors, A * (100 * (C+1) * Dloss N n) := by
        refine sum_le_sum fun d hd => ?_
        rw [Complex.ofReal_mul, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (mu_norm d)).trans
          (row_est he ha hc hi hf hn hnN hq hqN (Nat.pos_of_mem_divisors hd))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul, ← mul_assoc A, ← mul_assoc, mul_comm (n.divisors.card:ℝ)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_self_pow₀ (nb_div hn) (by decide : (2:ℕ) ≠ 0)) (by positivity)) (by linarith)
  · rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (arithmetic_est hc hf hn hq).trans (le_mul_of_one_le_right (by positivity) hl)
end RP
end


theorem Conjectures.Goldbach.RoughRamanujanArcProjectionAtEveryInteger : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let μ := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ)
    let D := fun (N : ℕ) (β : ℝ) => ∑ j ∈ Finset.Icc 1 N, e ((j : ℝ) * β)
    ∃ C : ℝ, 0 < C ∧
    ∀ N Q n : ℕ, 1 ≤ Q → 2 * Q ≤ N → 1 ≤ n → n ≤ N →
    let K := ∑ q ∈ Finset.Icc 1 Q,
      let c := ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        e (-(a : ℝ) * n / q)
      let h := (Q : ℝ) / ((q : ℝ) * N)
      (μ q : ℂ) * c / (q.totient : ℂ) *
        (∫ β in (-h)..h, D N β * e (-(n : ℝ) * β))
    let A := ∑ d ∈ n.divisors, μ d * max (Real.log ((Q : ℝ) / d)) 0
    let m := min n (N + 1 - n)
    ‖K - (A : ℂ)‖ ≤ C * (n.divisors.card : ℝ)^2 *
      (1 + Real.log ((N : ℝ) / m))) := by
  classical
  obtain ⟨C,hc,hf⟩ := RP.mean_est
  obtain ⟨A,ha,hi⟩ := RP.integral_est
  refine ⟨A * (100 * (C+1)) + (C+2), by positivity, ?_⟩
  intro N Q n hq hqN hn hnN
  exact RP.total_est RP.int_sum ha hc hi hf hn hnN hq hqN
end
