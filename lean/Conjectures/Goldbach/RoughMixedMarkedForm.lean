import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Squarefree
noncomputable section
namespace Mix
open Finset
open scoped Classical
def D := fun N T : ℕ => (Finset.Icc 1 T).filter (fun d => Squarefree d ∧ d.Coprime N)
def ψ := fun d : ℕ => ∏ p ∈ d.primeFactors, ((p:ℝ)-2)
def Z := fun N T : ℕ => ∑ k ∈ D N T, (ψ k)⁻¹
def c := fun N R d : ℕ => (ArithmeticFunction.moebius d:ℝ)*(d.totient:ℝ)/Z N R *
      ∑ k ∈ (D N R).filter (fun k => d ∣ k), (ψ k)⁻¹
def R := fun (N : ℕ) (u : ℝ) => ⌊(N:ℝ)^u⌋₊
def B := fun (N r p : ℕ) =>
      ∑ d ∈ D N r, ∑ e ∈ D N r, c N r d*c N r e / ((Nat.lcm (Nat.lcm d e) p).totient:ℝ)
def a (d : ℕ) : ℝ := (ArithmeticFunction.moebius d:ℝ)*(d.totient:ℝ)
def K (u v p : ℕ) : ℝ := ∑ d ∈ u.divisors, ∑ e ∈ v.divisors, a d * a e / ((Nat.lcm (Nat.lcm d e) p).totient:ℝ)
def L (N r t p : ℕ) : ℝ := ∑ d ∈ D N r, ∑ e ∈ D N t, c N r d*c N t e / ((Nat.lcm (Nat.lcm d e) p).totient:ℝ)
def U (N r p : ℕ) := (D N r).filter (fun l => ¬p ∣ l)
def w (p r l : ℕ) : ℝ := if r < p*l then (ψ l)⁻¹ else 0

lemma splitU (N r p : ℕ) (hp : p.Prime) (hN : ¬p ∣ N) (F : ℕ → ℝ) :
    (∑ u ∈ D N r, F u) = ∑ u ∈ U N r p, (F u + if r < p*u then 0 else F (p*u)) := by
  have h : (∑ u ∈ (U N r p).filter (fun u => p*u ≤ r), F (p*u)) =
      ∑ d ∈ (D N r).filter (fun d => p ∣ d), F d := by
    refine Finset.sum_bij (fun u _ => p*u) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro u hu
      simp only [U,D,mem_filter,mem_Icc] at hu ⊢
      obtain ⟨⟨⟨⟨hpos,_⟩,hs,hc⟩,hpu⟩,hle⟩ := hu
      exact ⟨⟨⟨Nat.mul_pos hp.pos hpos,hle⟩,Nat.squarefree_mul_iff.mpr
        ⟨hp.coprime_iff_not_dvd.mpr hpu,hp.squarefree,hs⟩,
        Nat.coprime_mul_iff_left.mpr ⟨hp.coprime_iff_not_dvd.mpr hN,hc⟩⟩,dvd_mul_right p u⟩
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left hp.pos hab
    · intro d hd
      simp only [D,mem_filter,mem_Icc] at hd
      obtain ⟨⟨⟨hd,hle⟩,hs,hc⟩,⟨u,rfl⟩⟩ := hd
      obtain ⟨hpu,_,hsu⟩ := Nat.squarefree_mul_iff.mp hs
      refine ⟨u,?_,rfl⟩
      simp only [U,D,mem_filter,mem_Icc]
      exact ⟨⟨⟨⟨Nat.pos_of_ne_zero (by intro e; simp [e] at hd),
        (Nat.le_mul_of_pos_left u hp.pos).trans hle⟩,hsu,(Nat.coprime_mul_iff_left.mp hc).2⟩,
        hp.coprime_iff_not_dvd.mp hpu⟩,hle⟩
  rw [sum_add_distrib, ← sum_filter_add_sum_filter_not (D N r) (fun d => p ∣ d) F,
    ← h, add_comm]
  simp only [U, sum_filter, ← not_le, ite_not]

lemma psiMul (u p : ℕ) (hp : p.Prime) (hn : ¬p ∣ u) :
    ψ (p*u) = ((p:ℝ)-2)*ψ u := by
  have hu : u ≠ 0 := by intro h; exact hn (h ▸ dvd_zero _)
  have hc := hp.coprime_iff_not_dvd.mpr hn
  unfold ψ
  rw [Nat.primeFactors_mul hp.ne_zero hu, prod_union hc.disjoint_primeFactors,
    hp.primeFactors,prod_singleton]


lemma phiSum (n : ℕ) (hn : Squarefree n) :
    ∑ l ∈ n.divisors, ψ l = (n.totient:ℝ) := by
  rw [← Nat.divisors_filter_squarefree_of_squarefree hn,
    Nat.sum_divisors_filter_squarefree hn.ne_zero, Nat.factors_eq]
  change (∑ J ∈ n.primeFactors.powerset, ψ J.val.prod) = _
  trans ∑ J ∈ n.primeFactors.powerset, ∏ p ∈ J, ((p:ℝ)-2)
  · refine sum_congr rfl fun J hJ => ?_
    have hp : ∀ p ∈ J, p.Prime :=
      fun _ h => Nat.prime_of_mem_primeFactors (mem_powerset.mp hJ h)
    rw [Finset.prod_val, Function.id_def, ψ, Nat.primeFactors_prod hp]
  · rw [← Finset.prod_one_add, Nat.totient_eq_div_primeFactors_mul,
      Nat.prod_primeFactors_of_squarefree hn, Nat.div_self (Nat.pos_of_ne_zero hn.ne_zero),
      one_mul, Nat.cast_prod]
    refine prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
    ring

lemma muSum (u l : ℕ) (hu : Squarefree u) (hl : l ∣ u) :
    (∑ d ∈ u.divisors.filter (fun d => l ∣ d), (ArithmeticFunction.moebius d:ℝ)) =
      if l = u then (ArithmeticFunction.moebius u:ℝ) else 0 := by
  obtain ⟨m,rfl⟩ := hl
  have hl0 : 0 < l := Nat.pos_of_ne_zero (left_ne_zero_of_mul hu.ne_zero)
  have hm0 : m ≠ 0 := right_ne_zero_of_mul hu.ne_zero
  have hs : (∑ q ∈ m.divisors, ArithmeticFunction.moebius q) =
      if m = 1 then (1:ℤ) else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  trans (ArithmeticFunction.moebius l : ℝ) *
    (∑ q ∈ m.divisors, (ArithmeticFunction.moebius q:ℝ))
  · rw [mul_sum]
    symm
    refine sum_bij (fun q _ => l*q) ?_ ?_ ?_ ?_
    · intro q hq
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul_left l (Nat.dvd_of_mem_divisors hq),hu.ne_zero⟩, dvd_mul_right l q⟩
    · intro q _ r _ h
      exact Nat.eq_of_mul_eq_mul_left hl0 h
    · intro d hd
      obtain ⟨h,hd'⟩ := mem_filter.mp hd
      obtain ⟨q,rfl⟩ := hd'
      exact ⟨q, Nat.mem_divisors.mpr
        ⟨(Nat.mul_dvd_mul_iff_left hl0).mp (Nat.dvd_of_mem_divisors h),hm0⟩,rfl⟩
    · intro q hq
      have hc := (Nat.coprime_of_squarefree_mul hu).of_dvd_right (Nat.dvd_of_mem_divisors hq)
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc, Int.cast_mul]
  · rw [← Int.cast_sum, hs]
    by_cases h : m = 1
    · simp [h]
    · have hne : l ≠ l*m := fun he => h (Nat.eq_of_mul_eq_mul_left hl0
        (show l*m = l*1 by rw [mul_one, ← he]))
      simp [h,hne]


private lemma geoExpand (N r : ℕ) (F : ℕ → ℝ) :
    (∑ d ∈ D N r, c N r d * F d) = ∑ u ∈ D N r, (ψ u)⁻¹ / Z N r *
      ∑ d ∈ u.divisors, a d * F d := by
  unfold c
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu => ?_
  obtain ⟨hmem, hs, hc⟩ := mem_filter.mp hu
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hmem
  have eq : (D N r).filter (fun d => d ∣ u) = u.divisors := by
    ext d
    rw [mem_filter, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,Nat.ne_of_gt hlo⟩, fun h => ⟨mem_filter.mpr
      ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h.1 hlo,(Nat.le_of_dvd hlo h.1).trans hhi⟩,
        hs.squarefree_of_dvd h.1,hc.of_dvd_left h.1⟩,h.1⟩⟩
  rw [← eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  split
  · unfold a
    ring
  · ring

lemma expand (N r t p : ℕ) : L N r t p = (∑ u ∈ D N r, ∑ v ∈ D N t,
    (ψ u)⁻¹ * (ψ v)⁻¹ * K u v p) / (Z N r * Z N t) := by
  let F := fun (d e : ℕ) => (1:ℝ) / ((Nat.lcm (Nat.lcm d e) p).totient:ℝ)
  have step : L N r t p = ∑ d ∈ D N r, c N r d * ∑ e ∈ D N t, c N t e * F d e := by
    simp only [L, F, Finset.mul_sum, ← mul_div_assoc, mul_one]
  rw [step, geoExpand]
  simp_rw [geoExpand N t]
  simp only [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul, K]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun e _ => ?_
  unfold F
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring


private lemma algSplit (p u : ℕ) (hp : p.Prime) (hn : ¬p ∣ u) (hu : u ≠ 0)
    (F : ℕ → ℝ) : ∑ d ∈ (p*u).divisors, F d =
      ∑ d ∈ u.divisors, (F (p*d) + F d) := by
  have hne := mul_ne_zero hp.ne_zero hu
  have h : ((p*u).divisors.filter (fun d => ¬p ∣ d)) = u.divisors := by
    ext d
    rw [mem_filter, Nat.mem_divisors,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd,_⟩,hnd⟩
      exact ⟨(hp.coprime_iff_not_dvd.mpr hnd).symm.dvd_of_dvd_mul_left hd,hu⟩
    · rintro ⟨hd,_⟩
      exact ⟨⟨hd.trans (dvd_mul_left u p),hne⟩,fun h => hn (h.trans hd)⟩
  rw [← sum_filter_add_sum_filter_not (p*u).divisors (fun d => p ∣ d),h,sum_add_distrib]
  congr 1
  symm
  apply sum_bij (fun d _ => p*d)
  · intro d hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left p (Nat.mem_divisors.mp hd).1,hne⟩,dvd_mul_right _ _⟩
  · intro x hx y hy hxy
    exact Nat.eq_of_mul_eq_mul_left hp.pos hxy
  · intro x hx
    obtain ⟨hxu,hpx⟩ := mem_filter.mp hx
    obtain ⟨d,rfl⟩ := hpx
    exact ⟨d,Nat.mem_divisors.mpr
      ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos (Nat.mem_divisors.mp hxu).1,hu⟩,rfl⟩
  · intros; rfl

private lemma algL (d e p : ℕ) (hc : p.Coprime d) :
    Nat.lcm (Nat.lcm (p*d) e) p = Nat.lcm (Nat.lcm d e) p := by
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd (Nat.lcm_dvd (hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_right _ _)
      ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)))
      ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _))) (Nat.dvd_lcm_right _ _)
  · exact Nat.lcm_dvd (Nat.lcm_dvd ((dvd_mul_left d p).trans
      ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)))
      ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _))) (Nat.dvd_lcm_right _ _)

private lemma algA (d p : ℕ) (hp : p.Prime) (hc : p.Coprime d) :
    a (p*d) = -((p:ℝ)-1)*a d := by
  unfold a
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
    ArithmeticFunction.moebius_apply_prime hp, Nat.totient_mul hc, Nat.totient_prime hp,
    Nat.cast_mul, Nat.cast_sub hp.pos]
  push_cast
  ring

lemma kMul (u v p : ℕ) (hp : p.Prime) (hn : ¬p ∣ u) (hu : Squarefree u) :
    K (p*u) v p = -((p:ℝ)-2) * K u v p := by
  unfold K
  rw [algSplit p u hp hn hu.ne_zero, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hc : p.Coprime d := hp.coprime_iff_not_dvd.mpr
    (fun h => hn (h.trans (Nat.mem_divisors.mp hd).1))
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [algL d e p hc,algA d p hp hc]
  ring

lemma kSwap (u v p : ℕ) : K u v p = K v u p := by
  unfold K
  rw [sum_comm]
  refine sum_congr rfl fun e _ => sum_congr rfl fun d _ => ?_
  rw [Nat.lcm_comm d e,mul_comm (a d)]

lemma kFree (u v p : ℕ) (hp : p.Prime) (hu : ¬p ∣ u) (hv : ¬p ∣ v) :
    K u v p = K u v 1 / ((p:ℝ)-1) := by
  unfold K
  rw [div_eq_mul_inv _ ((p:ℝ)-1),sum_mul]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_mul]
  refine sum_congr rfl fun e he => ?_
  have hc : (Nat.lcm d e).Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have hz := h.trans (Nat.lcm_dvd (dvd_mul_right d e) (dvd_mul_left e d))
    exact (hp.dvd_mul.mp hz).elim
      (fun h => hu (h.trans (Nat.mem_divisors.mp hd).1))
      (fun h => hv (h.trans (Nat.mem_divisors.mp he).1))
  rw [Nat.lcm_one_right, hc.lcm_eq_mul,Nat.totient_mul hc,Nat.totient_prime hp,
    Nat.cast_mul, Nat.cast_sub hp.pos, Nat.cast_one,div_mul_eq_div_div,div_eq_mul_inv _ ((p:ℝ)-1)]

private lemma totPair (d e : ℕ) (hd : d ≠ 0) (he : e ≠ 0) :
    a d * a e / ((Nat.lcm (Nat.lcm d e) 1).totient:ℝ) =
    (ArithmeticFunction.moebius d:ℝ) * (Nat.gcd d e).totient * (ArithmeticFunction.moebius e:ℝ) := by
  have dg : Nat.gcd d e ∣ Nat.lcm d e := (Nat.gcd_dvd_left d e).trans (Nat.dvd_lcm_left d e)
  have hn := Nat.gcd_pos_of_pos_left e (Nat.pos_of_ne_zero hd)
  have h := Nat.totient_gcd_mul_totient_mul d e
  rw [← Nat.gcd_mul_lcm d e, Nat.totient_mul_of_dvd dg, mul_comm (Nat.gcd d e),
    ← mul_assoc] at h
  have hh : ((Nat.gcd d e).totient:ℝ) * (Nat.lcm d e).totient =
      (d.totient:ℝ) * e.totient := by exact_mod_cast mul_right_cancel₀ hn.ne' h
  have ht : ((Nat.lcm d e).totient:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd he))).ne'
  unfold a
  rw [Nat.lcm_one_right, div_eq_iff ht]
  linear_combination -(ArithmeticFunction.moebius d:ℝ) * (ArithmeticFunction.moebius e:ℝ) * hh

private lemma sumKrow (u e : ℕ) (hu : Squarefree u) (he : e ≠ 0) :
    (∑ d ∈ u.divisors, (ArithmeticFunction.moebius d:ℝ) * (Nat.gcd d e).totient) =
      if u ∣ e then ψ u * (ArithmeticFunction.moebius u:ℝ) else 0 := by
  let W := fun l : ℕ => if l ∣ e then ψ l else 0
  calc
    _ = ∑ d ∈ u.divisors, ∑ l ∈ u.divisors, W l *
        (if l ∣ d then (ArithmeticFunction.moebius d:ℝ) else 0) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd' := (Nat.mem_divisors.mp hd).1
      have hg : Squarefree (Nat.gcd d e) := fun x hx => hu x (hx.trans ((Nat.gcd_dvd_left d e).trans hd'))
      have deq : (Nat.gcd d e).divisors = u.divisors.filter (fun l => l ∣ d ∧ l ∣ e) := by
        ext l
        constructor
        · intro hm
          have hdv := Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hm).1
          exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdv.1.trans hd',hu.ne_zero⟩,hdv⟩
        · intro hm
          exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd_iff.mpr (Finset.mem_filter.mp hm).2,hg.ne_zero⟩
      rw [← phiSum _ hg, deq, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases h₁ : l ∣ d <;> by_cases h₂ : l ∣ e <;> simp [W,h₁,h₂,mul_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Finset.sum_filter]
      rw [Finset.sum_congr (s₂ := u.divisors) (f := fun l => W l *
        ∑ d ∈ u.divisors.filter (fun d => l ∣ d), (ArithmeticFunction.moebius d:ℝ))
        (g := fun l => W l * (if l = u then (ArithmeticFunction.moebius u:ℝ) else 0))
        rfl (fun l hl => by rw [muSum u l hu (Nat.mem_divisors.mp hl).1])]
      simp [mul_ite, Nat.mem_divisors, hu.ne_zero, W, ite_mul]

lemma kDiag (u v : ℕ) (hu : Squarefree u) (hv : Squarefree v) :
    K u v 1 = if u = v then ψ u else 0 := by
  unfold K
  rw [Finset.sum_comm]
  calc
    _ = ∑ e ∈ v.divisors, if u ∣ e then ψ u * (ArithmeticFunction.moebius u:ℝ) *
        (ArithmeticFunction.moebius e:ℝ) else 0 := by
      refine Finset.sum_congr rfl fun e he => ?_
      have he' := ne_zero_of_dvd_ne_zero hv.ne_zero (Nat.mem_divisors.mp he).1
      rw [show (if u ∣ e then ψ u * (ArithmeticFunction.moebius u:ℝ) * (ArithmeticFunction.moebius e:ℝ) else 0) = (if u ∣ e then ψ u * (ArithmeticFunction.moebius u:ℝ) else 0) * (ArithmeticFunction.moebius e:ℝ) by rw [ite_mul,zero_mul], ← sumKrow u e hu he', Finset.sum_mul]
      exact Finset.sum_congr rfl (fun d hd => totPair d e
        (ne_zero_of_dvd_ne_zero hu.ne_zero (Nat.mem_divisors.mp hd).1) he')
    _ = _ := by
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      by_cases huv : u ∣ v
      · rw [muSum v u hv huv]
        split
        · subst v
          have h : (ArithmeticFunction.moebius u:ℝ)^2 = 1 := by
            exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hu
          rw [mul_assoc, ← sq, h, mul_one]
        · exact mul_zero _
      · have hem : v.divisors.filter (fun d => u ∣ d) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr (fun d h =>
            huv ((Finset.mem_filter.mp h).2.trans (Nat.mem_divisors.mp (Finset.mem_filter.mp h).1).1))
        simp [hem, show u ≠ v from fun h => huv (h ▸ dvd_refl _)]
lemma psiPos (N r u : ℕ) (he : Even N) (hu : u ∈ D N r) : 0 < ψ u := by
  apply Finset.prod_pos
  intro p hp
  have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hdiv := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (even_iff_two_dvd.mp he)
    rw [(Finset.mem_filter.mp hu).2.2.gcd_eq_one] at hdiv
    norm_num at hdiv
  apply sub_pos.mpr
  exact_mod_cast show 2 < p by omega

lemma zPos (N r : ℕ) (he : Even N) (hr : 1 ≤ r) : 0 < Z N r := by
  have h1 : 1 ∈ D N r := by simp [D,hr]
  have hh := single_le_sum (f := fun j => (ψ j)⁻¹)
    (fun j hj => inv_nonneg.mpr (psiPos N r j he hj).le) h1
  exact lt_of_lt_of_le (inv_pos.mpr (psiPos N r 1 he h1)) hh

lemma first (N r t : ℕ) (he : Even N) (hr : 1 ≤ r) (ht : r ≤ t) : L N r t 1 = (Z N t)⁻¹ := by
  have hs : (∑ u ∈ D N r, ∑ v ∈ D N t, (ψ u)⁻¹ * (ψ v)⁻¹ * K u v 1) = Z N r := by
    apply Finset.sum_congr rfl
    intro u hu
    obtain ⟨hI,hsq,hc⟩ := Finset.mem_filter.mp hu
    have hu' : u ∈ D N t := by
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hI
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1,h2.trans ht⟩,hsq,hc⟩
    rw [Finset.sum_eq_single_of_mem u hu']
    · rw [kDiag u u hsq hsq, if_pos rfl, mul_assoc, inv_mul_cancel₀ (psiPos N r u he hu).ne', mul_one]
    · intro v hv hne
      rw [kDiag u v hsq (Finset.mem_filter.mp hv).2.1, if_neg (Ne.symm hne), mul_zero]
  rw [expand,hs,← div_div, div_self (zPos N r he hr).ne',one_div]
lemma zap (N r p v : ℕ) (hp : p.Prime) (hN : ¬p ∣ N) (he : Even N) :
    (∑ u ∈ D N r, (ψ u)⁻¹ * K u v p) = ∑ u ∈ U N r p, w p r u * K u v p := by
  rw [splitU N r p hp hN]
  refine sum_congr rfl fun u hu => ?_
  obtain ⟨hu,hn⟩ := mem_filter.mp hu
  have hs := (mem_filter.mp hu).2.1
  unfold w
  split
  · simp
  · rw [psiMul u p hp hn, kMul u v p hp hn hs]
    have h2 : 2 < p := lt_of_le_of_ne hp.two_le (by rintro rfl; exact hN (even_iff_two_dvd.mp he))
    have hm : (p:ℝ) - 2 ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast h2))
    rw [mul_inv_rev]
    field_simp
    <;> ring

lemma second (N r p : ℕ) (he : Even N) (hp : p.Prime) (hN : ¬p ∣ N) :
    B N r p = (∑ l ∈ (D N r).filter (fun l => ¬p ∣ l ∧ r < p*l), (ψ l)⁻¹) /
          (((p:ℝ)-1)*(Z N r)^2) := by
  change L N r r p = _
  rw [expand]
  have eq1 : (∑ u ∈ D N r, ∑ v ∈ D N r, (ψ u)⁻¹ * (ψ v)⁻¹ * K u v p) =
      ∑ u ∈ U N r p, ∑ v ∈ U N r p, w p r u * (w p r v * K v u p) := by
    rw [sum_comm]
    calc
      _ = ∑ v ∈ D N r, ∑ u ∈ U N r p, w p r u * ((ψ v)⁻¹ * K v u p) := by
        refine sum_congr rfl fun v _ => ?_
        calc
          _ = (ψ v)⁻¹ * (∑ u ∈ D N r, (ψ u)⁻¹ * K u v p) := by
            rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
          _ = _ := by
            rw [zap N r p v hp hN he, mul_sum]
            exact sum_congr rfl fun u _ => by rw [kSwap u v]; ring
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun u _ => ?_
        rw [← mul_sum, ← mul_sum, zap N r p u hp hN he]
  rw [eq1, ← sq, ← div_div]
  congr 1
  have fil : (D N r).filter (fun l => ¬p ∣ l ∧ r < p*l) =
      (U N r p).filter (fun l => r < p*l) := by
    ext; simp [U,and_assoc]
  rw [fil, sum_filter, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun u hu => ?_
  obtain ⟨hdu,hpu⟩ := mem_filter.mp hu
  have hsu := (mem_filter.mp hdu).2.1
  rw [sum_eq_single_of_mem u hu]
  · rw [kFree u u p hp hpu hpu, kDiag u u hsu hsu, if_pos rfl]
    have hpψ := (psiPos N r u he hdu).ne'
    unfold w
    split
    · field_simp <;> ring
    · simp
  · intro v hv hne
    obtain ⟨hdv,hpv⟩ := mem_filter.mp hv
    rw [kFree v u p hp hpv hpu, kDiag v u (mem_filter.mp hdv).2.1 hsu, if_neg hne]
    simp
end Mix
end
open Mix
theorem Conjectures.Goldbach.RoughMixedMarkedForm : (by
  classical
  exact
    let D := fun N T : ℕ => (Finset.Icc 1 T).filter (fun d => Squarefree d ∧ d.Coprime N)
    let ψ := fun d : ℕ => ∏ p ∈ d.primeFactors, ((p:ℝ)-2)
    let Z := fun N T : ℕ => ∑ k ∈ D N T, (ψ k)⁻¹
    let c := fun N R d : ℕ => (ArithmeticFunction.moebius d:ℝ)*(d.totient:ℝ)/Z N R *
      ∑ k ∈ (D N R).filter (fun k => d ∣ k), (ψ k)⁻¹
    let R := fun (N : ℕ) (u : ℝ) => ⌊(N:ℝ)^u⌋₊
    let B := fun (N r p : ℕ) =>
      ∑ d ∈ D N r, ∑ e ∈ D N r, c N r d*c N r e / ((Nat.lcm (Nat.lcm d e) p).totient:ℝ)
    ∀ N r : ℕ, 0 < N → Even N → 1 ≤ r →
      (∀ t : ℕ, r ≤ t →
        (∑ d ∈ D N r, ∑ e ∈ D N t,
          c N r d*c N t e / ((Nat.lcm d e).totient:ℝ)) = (Z N t)⁻¹) ∧
      (∀ p : ℕ, p.Prime → ¬p ∣ N →
        B N r p = (∑ l ∈ (D N r).filter (fun l => ¬p ∣ l ∧ r < p*l), (ψ l)⁻¹) /
          (((p:ℝ)-1)*(Z N r)^2))) := by
  intro D ψ Z c R B N r hN he hr
  constructor
  · intro t ht
    have h := Mix.first N r t he hr ht
    simp only [Mix.L, Nat.lcm_one_right] at h
    exact h
  · exact fun p hp hn => Mix.second N r p he hp hn
