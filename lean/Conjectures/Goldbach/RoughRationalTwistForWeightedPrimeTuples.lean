import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.GrhPrimeAP
import Conjectures.Goldbach.RamanujanCoprimeMoebius
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionChebyshev

/- Use the site GRH library and GrhProgressionError with the verified CaiGrhPrimeAP
initial segment bound. Removing the constant AP mean by RamanujanCoprimeMoebius leaves an
error along the distinguished coordinate, summed by parts. For the other coordinates
the product of the normalized Mertens first moments stays bounded uniformly, since
a nonempty row forces the number of factors to be at most logarithmic in N. -/

section
noncomputable section
namespace Tw
open Finset
open scoped Classical
def e (t : ℝ) := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
def avg (q : ℕ) := ((ArithmeticFunction.moebius q : ℝ) : ℂ) / ((q.totient : ℝ) : ℂ)
def B (N : ℕ) (η : ℝ) :=
  (Icc 1 N).filter (fun p : ℕ => Nat.Prime p ∧ (N : ℝ)^η ≤ (p : ℝ))
def sl (N : ℕ) (η : ℝ) (t : ℕ) := (B N η).filter (fun p => p ≤ t)
def diff (q a h p : ℕ) := e ((h:ℝ) * p * ((a:ℝ)/q)) - avg q
def bare (N : ℕ) (η : ℝ) (q a h t : ℕ) :=
  ∑ p ∈ sl N η t, (Real.log p : ℂ) * diff q a h p
def Axis (C : ℝ) : Prop :=
  ∀ (N : ℕ) (η : ℝ) (q a h : ℕ), 2 ≤ N → 0 < η → η ≤ 1 → 1 ≤ q →
  (q:ℝ) < (N:ℝ)^η → a.Coprime q → 1 ≤ h → h ≤ N → h.Coprime q →
  ∀ t : ℕ, t ≤ N → ‖bare N η q a h t‖ ≤ C * q * Real.sqrt t * (Real.log N)^2

def line (N : ℕ) (η : ℝ) (q a h j : ℕ) (w : ℕ → ℂ) (β : ℝ) :=
  ∑ p ∈ sl N η (N/h), w p * (((Real.log p / Real.log N) ^ (1+j) : ℝ) : ℂ) *
    e ((h:ℝ)*p*β) * diff q a h p

def rowSet {k : ℕ} (N : ℕ) (η : ℝ) (r : Fin k) :=
  Fintype.piFinset fun i : Fin k => if i=r then ({1} : Finset ℕ) else B N η
def mulRest {k : ℕ} (r : Fin k) (x : Fin k → ℕ) :=
  ∏ i ∈ univ.erase r, x i
def mass {k : ℕ} (N : ℕ) (j : Fin k → ℕ) (r : Fin k) (x : Fin k → ℕ) :=
  ∏ i ∈ univ.erase r, (Real.log (x i) / Real.log N) ^ (1+j i)
def rows {k : ℕ} (N : ℕ) (η : ℝ) (r : Fin k) :=
  (rowSet N η r).filter fun x => mulRest r x ≤ N
end Tw
end
end

section
noncomputable section
namespace Tw
open Finset
open scoped Classical

def AP : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (η : ℝ) (q t : ℕ), 2 ≤ N → 0 < η → η ≤ 1 →
    1 ≤ q → (q : ℝ) < (N : ℝ)^η → t ≤ N →
    ∃ z : ℝ, ∀ b ∈ (range q).filter (fun i => i.Coprime q),
      |(∑ p ∈ (sl N η t).filter (fun p => p % q = b), Real.log p) - z| ≤
        C * Real.sqrt t * (Real.log N)^2

end Tw
end
end

section
open Finset
noncomputable section
namespace Tw
open scoped Classical

def progression (q a X : ℕ) :=
  (range (X + 1)).filter (fun p => p.Prime ∧ p % q = a % q)

lemma slice_eq {N q b t : ℕ} (η : ℝ) (ht : t ≤ N) (hb : b < q)
    (d : ℕ) (hd : d = min t (⌈(N:ℝ)^η⌉₊ - 1)) (hN : 2 ≤ N) :
    (sl N η t).filter (fun p => p % q = b) = progression q b t \ progression q b d := by
  have hk : 0 < ⌈(N:ℝ)^η⌉₊ := Nat.ceil_pos.mpr (by positivity)
  ext p
  simp only [mem_filter, mem_sdiff, sl, B, mem_Icc, progression, mem_range, Nat.mod_eq_of_lt hb,
    ← Nat.ceil_le]
  by_cases hp : p.Prime
  · have h := hp.pos
    by_cases he : p % q = b
    · simp only [he, hp, and_true, true_and]; omega
    · simp [he]
  · simp [hp]

lemma of_theta (h :
    ∃ C : ℝ, 0 < C ∧ ∀ q a X n : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X → n ≤ X →
      |(∑ p ∈ progression q a n, Real.log p) - (n:ℝ)/(q.totient:ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) : AP := by
  obtain ⟨C,hC,hθ⟩ := h
  refine ⟨18*C,by positivity,?_⟩
  intro N η q t hN _ hη hq hQ ht
  by_cases ht' : 2 ≤ t
  · let d := min t (⌈(N:ℝ)^η⌉₊ - 1)
    have hd : d ≤ t := min_le_left _ _
    have hN' : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
    have hq' : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
    have ht0 : (2:ℝ) ≤ (t:ℝ) := by exact_mod_cast ht'
    have htl : (t:ℝ) ≤ (N:ℝ) := by exact_mod_cast ht
    have hql : (q:ℝ) ≤ (N:ℝ) := by
      simpa using hQ.le.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hη)
    have hL : 0 ≤ Real.log (2*(q:ℝ)*t) :=
      Real.log_nonneg (by nlinarith [mul_le_mul hq' ht0 (by norm_num) (by positivity)])
    have hU : Real.log (2*(q:ℝ)*t) ≤ 3 * Real.log N := by
      have m := mul_le_mul (mul_le_mul hN' hql (by positivity) (by positivity)) htl
        (by positivity) (by positivity)
      have p := Real.log_le_log (by positivity) m
      rwa [show (N:ℝ)*N*N=(N:ℝ)^3 by ring,Real.log_pow, Nat.cast_ofNat] at p
    refine ⟨(t:ℝ)/(q.totient:ℝ) - (d:ℝ)/(q.totient:ℝ), ?_⟩
    intro b hb
    obtain ⟨hb,hbq⟩ := mem_filter.mp hb
    have hh : progression q b d ⊆ progression q b t :=
      filter_subset_filter _ (range_mono (Nat.add_le_add_right hd _))
    rw [slice_eq η ht (mem_range.mp hb) d rfl hN, sum_sdiff_eq_sub hh, sub_sub_sub_comm]
    refine (abs_sub _ _).trans ((add_le_add (hθ q b t t hq hbq ht' le_rfl)
        (hθ q b t d hq hbq ht' hd)).trans ?_)
    rw [← two_mul]
    have w := pow_le_pow_left₀ hL hU 2
    calc
      _ ≤ 2 * (C * Real.sqrt (t:ℝ) * (3 * Real.log N)^2) := by gcongr
      _ = _ := by ring
  · have he : sl N η t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hs,hpt⟩ := mem_filter.mp hp
      have h2 := (mem_filter.mp hs).2.1.two_le
      omega
    exact ⟨0,fun b _ => by simp only [he, filter_empty, sum_empty, sub_zero, abs_zero]; positivity⟩
end Tw
end
end

section
namespace Tw
theorem access : AP := by
  apply of_theta
  apply CaiGrhPrimeAP.grh_thetaAP_error_le_of_le
  exact Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
end Tw
end

section
noncomputable section
namespace Tw
open Finset
open scoped Classical

namespace Ax

def residues (q : ℕ) := (range q).filter fun i => i.Coprime q

lemma res_card (q : ℕ) : (residues q).card = q.totient := by
  unfold residues Nat.totient
  congr 1
  exact filter_congr fun i _ => Nat.coprime_comm

lemma res_mem {N q t : ℕ} {η : ℝ} (hq : 1 ≤ q) (hQ : (q : ℝ) < (N : ℝ)^η)
    (p : ℕ) (hp : p ∈ sl N η t) : p % q ∈ residues q := by
  obtain ⟨_,hpr,hp'⟩ := mem_filter.mp (mem_filter.mp hp).1
  have hqp : q < p := by exact_mod_cast (hQ.trans_le hp')
  have hc : p.Coprime q :=
    hpr.coprime_iff_not_dvd.mpr (fun h => hqp.not_ge (Nat.le_of_dvd hq h))
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),
    Nat.coprime_iff_gcd_eq_one.mpr (by rw [← Nat.gcd_rec]; exact hc.symm.gcd_eq_one)⟩

lemma per (q a h p : ℕ) (hq : 1 ≤ q) : diff q a h p = diff q a h (p % q) := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have hp : (p : ℝ) = (↑(p % q) : ℝ) + q * ↑(p / q) := by
    exact_mod_cast (Nat.mod_add_div p q).symm
  have e₁ : (h:ℝ) * p * (a / (q:ℝ)) =
      h * (↑(p % q) : ℝ) * (a / (q:ℝ)) + ↑(h * a * (p / q)) := by
    conv_lhs => rw [hp]
    push_cast
    field_simp
  unfold diff e
  rw [e₁, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  have e₂ (n : ℕ) : Complex.exp (((2 * Real.pi * n : ℝ) : ℂ) * Complex.I) = 1 := by
    convert Complex.exp_nat_mul_two_pi_mul_I n using 2
    push_cast
    ring
  rw [e₂, mul_one]

lemma diff_bound (q a h b : ℕ) (hq : 1 ≤ q) : ‖diff q a h b‖ ≤ 2 := by
  have hφ : 1 ≤ (q.totient : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hq)
  have hμ : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := q))
  have hav : ‖avg q‖ ≤ 1 := by
    rw [avg, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg q.totient : 0 ≤ (q.totient : ℝ)), div_le_iff₀ (by linarith : 0 < (q.totient:ℝ)), one_mul]
    exact hμ.trans hφ
  unfold diff e
  exact (norm_sub_le _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I]; linarith)

-- The complete reduced-residue sum is the verified RamanujanCoprimeMoebius theorem.
lemma zero (q a h : ℕ) (hq : 1 ≤ q) (ha : a.Coprime q) (hh : h.Coprime q) :
    (∑ b ∈ residues q, diff q a h b) = 0 := by
  have ram : (∑ b ∈ residues q, e ((h:ℝ)*b*((a:ℝ)/q))) =
      ((ArithmeticFunction.moebius q : ℝ) : ℂ) := by
    rw [Complex.ofReal_intCast]
    refine Eq.trans ?_ (Conjectures.Goldbach.RamanujanCoprimeMoebius q (h*a) hq
      (Nat.coprime_mul_iff_left.mpr ⟨hh, ha⟩))
    refine sum_congr rfl fun b _ => ?_
    change e _ = e _
    congr 1
    push_cast
    ring
  have hφ : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  simp only [diff, sum_sub_distrib, ram, sum_const, res_card, nsmul_eq_mul, avg]
  rw [← Complex.ofReal_natCast q.totient, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hφ),
    sub_self]

lemma decomp (N : ℕ) (η : ℝ) (q a h t : ℕ) (hq : 1 ≤ q) (hQ : (q:ℝ) < (N:ℝ)^η)
    (ha : a.Coprime q) (hh : h.Coprime q) (z : ℝ) :
    bare N η q a h t = ∑ b ∈ residues q,
      (((∑ p ∈ (sl N η t).filter (fun p => p % q = b), Real.log p) - z : ℝ) : ℂ) *
        diff q a h b := by
  unfold bare
  rw [← sum_fiberwise_of_maps_to (res_mem (t := t) hq hQ)]
  simp only [Complex.ofReal_sub, sub_mul, sum_sub_distrib, ← mul_sum, zero q a h hq ha hh,
    mul_zero, sub_zero]
  refine sum_congr rfl fun b _ => ?_
  rw [Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [per _ _ _ p hq, (mem_filter.mp hp).2]

end Ax

theorem axis_bound (hap : AP) : ∃ C : ℝ, 0 < C ∧ Axis C := by
  obtain ⟨C,hc,h⟩ := hap
  refine ⟨2*C, by positivity, ?_⟩
  intro N η q a m hN hη hη' hq hQ ha _ _ hm t ht
  obtain ⟨z,hz⟩ := h N η q t hN hη hη' hq hQ ht
  rw [Ax.decomp N η q a m t hq hQ ha hm z]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _b ∈ Ax.residues q, C * Real.sqrt t * (Real.log N)^2 * 2 := by
      refine sum_le_sum fun b hb => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hz b hb) (Ax.diff_bound q a m b hq) (norm_nonneg _) (by positivity)
    _ ≤ (q : ℝ) * (C * Real.sqrt t * (Real.log N)^2 * 2) := by
      rw [sum_const, nsmul_eq_mul, Ax.res_card]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le q)) (by positivity)
    _ = _ := by ring

end Tw
end
end

section
noncomputable section
namespace Tw
open Finset Function
open scoped Classical

def R (N : ℕ) (η : ℝ) {k : ℕ} (j : Fin k → ℕ) (w : (Fin k → ℕ) → ℂ) (β : ℝ) :=
  let T := (Fintype.piFinset (fun _ : Fin k => B N η)).filter
    (fun p : Fin k → ℕ => (∏ i, p i) ≤ N)
  ∑ p ∈ T, w p *
    ((∏ i, (Real.log (p i) / Real.log N) ^ (1 + j i) : ℝ) : ℂ) * e (((∏ i, p i : ℕ) : ℝ) * β)

private lemma rest_upd {k : ℕ} (r : Fin k) (x : Fin k → ℕ) (n : ℕ) :
    mulRest r (update x r n) = mulRest r x :=
  prod_congr rfl fun _ hi ↦ update_of_ne (mem_erase.mp hi).1 n x

private lemma prod_upd {k : ℕ} (r : Fin k) (x : Fin k → ℕ) (n : ℕ) :
    (∏ i, update x r n i) = mulRest r x * n := by
  rw [← prod_erase_mul _ _ (mem_univ r), update_self]
  exact congrArg (· * n) (rest_upd r x n)

private lemma weight_upd {k : ℕ} (N : ℕ) (j : Fin k → ℕ)
    (r : Fin k) (x : Fin k → ℕ) (n : ℕ) :
    (∏ i, (Real.log (update x r n i) / Real.log N) ^ (1 + j i)) =
      mass N j r x * (Real.log n / Real.log N) ^ (1+j r) := by
  rw [← prod_erase_mul _ _ (mem_univ r), update_self]
  congr 1
  exact prod_congr rfl fun i hi ↦ by rw [update_of_ne (mem_erase.mp hi).1]

private lemma rest_row_pos {N k : ℕ} {η : ℝ} {r : Fin k} {x : Fin k → ℕ}
    (hx : x ∈ rowSet N η r) : 0 < mulRest r x := by
  refine prod_pos fun i hi ↦ ?_
  have h := Fintype.mem_piFinset.mp hx i
  rw [ite_eq_right (mem_erase.mp hi).1] at h
  exact (mem_Icc.mp (mem_filter.mp h).1).1

private lemma axis_sum (N : ℕ) (η : ℝ) {k : ℕ} (r : Fin k) (f : (Fin k → ℕ) → ℂ) :
    (∑ x ∈ (Fintype.piFinset (fun _ : Fin k ↦ B N η)).filter
        (fun x : Fin k → ℕ ↦ (∏ i, x i) ≤ N), f x) =
    ∑ x ∈ rows N η r, ∑ n ∈ sl N η (N / mulRest r x), f (update x r n) := by
  rw [sum_sigma']
  refine sum_bij' (fun x _ ↦ ⟨update x r 1, x r⟩) (fun y _ ↦ update y.1 r y.2)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hpi,hprod⟩ := mem_filter.mp hx
    have hp : ∀ i, x i ∈ B N η := Fintype.mem_piFinset.mp hpi
    have hrow : update x r 1 ∈ rowSet N η r := by
      refine Fintype.mem_piFinset.mpr fun i ↦ ?_
      by_cases hi : i = r
      · simp [hi]
      · rw [ite_eq_right hi, update_of_ne hi]
        exact hp i
    have hr : 0 < mulRest r x := by simpa only [rest_upd] using rest_row_pos hrow
    have hxr : 0 < x r := (mem_Icc.mp (mem_filter.mp (hp r)).1).1
    have hmul : mulRest r x * x r ≤ N := by
      rw [mulRest, prod_erase_mul _ _ (mem_univ r)]
      exact hprod
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨hrow, ?_⟩, mem_filter.mpr ⟨hp r, ?_⟩⟩
    · rw [rest_upd]
      exact (Nat.le_mul_of_pos_right _ hxr).trans hmul
    · rw [rest_upd, Nat.le_div_iff_mul_le hr, mul_comm]
      exact hmul
  · rintro ⟨x,n⟩ hy
    obtain ⟨hx,hn⟩ := mem_sigma.mp hy
    have hrow : x ∈ rowSet N η r := (mem_filter.mp hx).1
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩
    · by_cases hi : i = r
      · rw [hi, update_self]
        exact (mem_filter.mp hn).1
      rw [update_of_ne hi]
      have hi' := Fintype.mem_piFinset.mp hrow i
      rw [ite_eq_right hi] at hi'
      exact hi'
    · rw [prod_upd, mul_comm]
      exact (Nat.le_div_iff_mul_le (rest_row_pos hrow)).mp (mem_filter.mp hn).2
  · intro x _
    simp only [update_idem, update_eq_self]
  · rintro ⟨x,n⟩ hy
    have hx : x ∈ rowSet N η r := (mem_filter.mp (mem_sigma.mp hy).1).1
    have h1 : x r = 1 := by simpa using Fintype.mem_piFinset.mp hx r
    have h : update x r 1 = x := by rw [← h1, update_eq_self]
    simp only [update_self, update_idem, h]
  · intro x _
    simp only [update_idem, update_eq_self]

private lemma phase_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem reindex (N : ℕ) (η : ℝ) (q a k : ℕ) (j : Fin k → ℕ) (r : Fin k)
    (w : (Fin k → ℕ) → ℂ) (β : ℝ) :
    R N η j w ((a:ℝ)/q+β) - avg q * R N η j w β =
    ∑ x ∈ rows N η r, (mass N j r x : ℂ) *
      line N η q a (mulRest r x) (j r) (fun p => w (Function.update x r p)) β := by
  unfold R
  dsimp only
  rw [mul_sum, ← sum_sub_distrib, axis_sum N η r]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [line, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [prod_upd, weight_upd, Nat.cast_mul, Complex.ofReal_mul, mul_add, phase_add, diff]
  ring

end Tw
end
end

section
noncomputable section
namespace TwAxis
open AnalyticNumberTheory.PrimeDistribution Finset Real

-- Apply the verified first Mertens estimate from lixiang90's
-- AnalyticNumberTheory.PrimeDistribution.Chebyshev.
lemma mer (N : ℕ) (hN : 2 ≤ N) (B : Finset ℕ) (hB : B ⊆ Nat.primesLE N) (d : ℕ) :
    (∑ p ∈ B, (log (p : ℝ) / log N)^(1+d) / (p : ℝ)) ≤ exp (mertensOneBound / log N) := by
  have hm : (1 : ℝ) < N := by exact_mod_cast hN
  have hl := Real.log_pos hm
  have he := (le_abs_self _).trans (abs_mertens_one_sub_log_le hm.le)
  rw [Nat.floor_natCast] at he
  calc
    _ ≤ ∑ p ∈ B, log (p : ℝ) / (p : ℝ) / log N := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hpN,hpr⟩ := Nat.mem_primesLE.mp (hB hp)
      have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_lt.le
      rw [div_right_comm (log (p : ℝ)) (p : ℝ)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine pow_le_of_le_one (div_nonneg (log_nonneg h1) hl.le) ?_ (by omega)
      exact (div_le_one hl).mpr (log_le_log (by linarith) (by exact_mod_cast hpN))
    _ ≤ ∑ p ∈ Nat.primesLE N, log (p : ℝ) / (p : ℝ) / log N := by
      refine sum_le_sum_of_subset_of_nonneg hB (fun p hp _ ↦ ?_)
      have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le
      exact div_nonneg (div_nonneg (log_nonneg h1) (by positivity)) hl.le
    _ ≤ mertensOneBound / log N + 1 := by
      rw [← sum_div, ← sub_le_iff_le_add, div_sub_one hl.ne']
      exact div_le_div_of_nonneg_right he hl.le
    _ ≤ _ := add_one_le_exp _

lemma axis_total {k : ℕ} (r : Fin k) (N : ℕ) (hN : 2 ≤ N)
    (B : Finset ℕ) (hB : B ⊆ Nat.primesLE N) (j : Fin k → ℕ)
    (G : Finset (Fin k → ℕ))
    (hs : G ⊆ Fintype.piFinset (fun i : Fin k ↦ if i = r then {1} else B))
    (hprod : ∀ g ∈ G, ∏ i ∈ univ.erase r, g i ≤ N) :
    (∑ g ∈ G, (∏ i ∈ univ.erase r, (log (g i : ℝ) / log N) ^ (1+j i)) /
      ((∏ i ∈ univ.erase r, g i : ℕ) : ℝ)) ≤ exp (2 * mertensOneBound) := by
  rcases G.eq_empty_or_nonempty with h|⟨g,hg⟩
  · rw [h, sum_empty]; exact (exp_pos _).le
  let X := fun i : Fin k ↦ if i = r then ({1} : Finset ℕ) else B
  let f (i : Fin k) (p : ℕ) := if i = r then (1 : ℝ)
    else (log (p : ℝ) / log N)^(1+j i) / (p : ℝ)
  have hL := log_pos (show (1 : ℝ) < N by exact_mod_cast hN)
  have h0 (i : Fin k) (p : ℕ) (hp : p ∈ X i) : 0 ≤ f i p := by
    by_cases hi : i = r
    · simp [f, hi]
    simp only [X, hi, ite_false] at hp
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp (hB hp)).2.one_lt.le
    simp only [f, hi, ite_false]
    exact div_nonneg (pow_nonneg (div_nonneg (log_nonneg h1) hL.le) _) (Nat.cast_nonneg p)
  have h2 : 2 ^ (univ.erase r).card ≤ N := by
    refine le_trans ?_ (hprod g hg)
    rw [← prod_const]
    refine prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun i hi ↦ ?_
    have hgi := Fintype.mem_piFinset.mp (hs hg) i
    rw [ite_eq_right (mem_erase.mp hi).1] at hgi
    exact (Nat.mem_primesLE.mp (hB hgi)).2.two_le
  have hl := log_le_log (by positivity : (0 : ℝ) < 2 ^ (univ.erase r).card)
    (show (2 : ℝ) ^ (univ.erase r).card ≤ N by exact_mod_cast h2)
  rw [Real.log_pow] at hl
  have hc : ((univ.erase r).card : ℝ) ≤ 2 * log N := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (univ.erase r).card, Real.log_two_gt_d9]
  calc
    _ = ∑ g ∈ G, ∏ i, f i (g i) := by
      refine sum_congr rfl fun t _ ↦ ?_
      rw [Nat.cast_prod, ← prod_div_distrib, ← prod_erase_mul _ _ (mem_univ r)]
      simp only [f, ite_true, mul_one]
      exact prod_congr rfl fun i hi ↦ (ite_eq_right (mem_erase.mp hi).1).symm
    _ ≤ ∑ g ∈ Fintype.piFinset X, ∏ i, f i (g i) :=
      sum_le_sum_of_subset_of_nonneg hs fun t ht _ ↦
        prod_nonneg fun i _ ↦ h0 i _ (Fintype.mem_piFinset.mp ht i)
    _ = ∏ i ∈ univ.erase r, ∑ p ∈ X i, f i p := by
      rw [← Finset.prod_univ_sum X f, ← prod_erase_mul _ _ (mem_univ r)]
      simp [X, f]
    _ ≤ ∏ _i ∈ univ.erase r, exp (mertensOneBound / log N) := by
      refine prod_le_prod₀ (fun i _ ↦ sum_nonneg (h0 i)) fun i hi ↦ ?_
      simp only [X, f, (mem_erase.mp hi).1, ite_false]
      exact mer N hN B hB (j i)
    _ ≤ _ := by
      rw [prod_const, ← exp_nat_mul, exp_le_exp, ← mul_div_assoc, div_le_iff₀ hL]
      linarith only [mul_le_mul_of_nonneg_right hc mertensOneBound_pos.le]
end TwAxis
end

noncomputable section
namespace Tw
open Finset AnalyticNumberTheory.PrimeDistribution
theorem mass_bound : ∃ D : ℝ, 0 < D ∧
    ∀ (N : ℕ) (η : ℝ) (k : ℕ) (j : Fin k → ℕ) (r : Fin k),
    2 ≤ N → 0 < η → η ≤ 1 →
    (∑ x ∈ rows N η r, mass N j r x / (mulRest r x : ℝ)) ≤ D := by
  refine ⟨Real.exp (2 * mertensOneBound), Real.exp_pos _, ?_⟩
  intro N η k j r hN _ _
  have hB : B N η ⊆ Nat.primesLE N := by
    intro p hp
    obtain ⟨hp',hpr,_⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(mem_Icc.mp hp').2, hpr⟩
  exact TwAxis.axis_total r N hN (B N η) hB j (rows N η r) (filter_subset _ _)
    (fun _ h ↦ (mem_filter.mp h).2)
end Tw
end
end

section
noncomputable section
namespace Tw
open Finset
open scoped Classical

private lemma abel_id (f g : ℕ → ℂ) (T : ℕ) (hT : 1 ≤ T) :
    (∑ i ∈ Icc 1 T, f i * g i) =
      (∑ i ∈ Icc 1 T, f i) * g T -
      ∑ i ∈ Ico 1 T, (∑ n ∈ Icc 1 i, f n) * (g (i+1) - g i) := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ T ht ih =>
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega),
      sum_Ico_succ_top ht, ih]
    ring

private lemma abel_est (f g : ℕ → ℂ) (T : ℕ) (hT : 1 ≤ T) (D : ℝ)
    (hD : 0 ≤ D) (hf : ∀ i ≤ T, ‖∑ n ∈ Icc 1 i, f n‖ ≤ D) (hg : ‖g T‖ ≤ 1) :
    ‖∑ i ∈ Icc 1 T, f i * g i‖ ≤
      D * (1 + ∑ i ∈ Ico 1 T, ‖g (i+1) - g i‖) := by
  rw [abel_id f g T hT, mul_add, mul_sum]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (hf T le_rfl) hg (norm_nonneg _) hD
  · refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hf i (mem_Ico.mp hi).2.le) (norm_nonneg _)

private lemma phase_unit (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma phase_inc (h i : ℕ) (β : ℝ) :
    ‖e ((h:ℝ)*(i+1:ℕ)*β) - e ((h:ℝ)*i*β)‖ ≤ 8*h*|β| := by
  have hadd (x y : ℝ) : e (x+y) = e x * e y := by
    rw [e, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
    rfl
  rw [show (h:ℝ)*(i+1:ℕ)*β = (h:ℝ)*i*β + (h:ℝ)*β by push_cast; ring,
      hadd, ← mul_sub_one, norm_mul, phase_unit, one_mul, e, mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg Real.two_pi_pos.le, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg h), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (Nat.cast_nonneg _)) (abs_nonneg _)

private lemma prod_inc (a b c d : ℂ) (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖a*b-c*d‖ ≤ ‖a-c‖ + ‖b-d‖ := by
  rw [show a*b-c*d = (a-c)*d+a*(b-d) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hd)
    (mul_le_of_le_one_left (norm_nonneg _) ha)

private def taper (N j i : ℕ) := (Real.log i / Real.log N)^j

private lemma taper_bounds (N j : ℕ) (hN : 2 ≤ N) (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ N) :
    0 ≤ taper N j i ∧ taper N j i ≤ 1 := by
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N from hN))
  have hl' : 0 ≤ Real.log i := Real.log_nonneg (by exact_mod_cast hi)
  have hle := Real.log_le_log (show (0:ℝ) < i by exact_mod_cast hi)
    (show (i:ℝ) ≤ N by exact_mod_cast hi')
  exact ⟨pow_nonneg (div_nonneg hl' hl.le) _,
    pow_le_one₀ (div_nonneg hl' hl.le) ((div_le_one hl).mpr hle)⟩

private def amp (N h j : ℕ) (w : ℕ → ℂ) (β : ℝ) (i : ℕ) :=
  w i * (taper N j i : ℂ) * e ((h:ℝ)*i*β)

private lemma amp_est (N h j : ℕ) (w : ℕ → ℂ) (β V : ℝ)
    (hN : 2 ≤ N) (hh : 1 ≤ h) (hh' : h ≤ N)
    (hw : ∀ i, ‖w i‖ ≤ 1) (htv : (∑ n ∈ Ico 1 N, ‖w (n+1) - w n‖) ≤ V) :
    ‖amp N h j w β (N/h)‖ ≤ 1 ∧
    (∑ i ∈ Ico 1 (N/h), ‖amp N h j w β (i+1) - amp N h j w β i‖) ≤
      V + 1 + 8*(N:ℝ)*|β| := by
  let T := N/h
  have hT : 1 ≤ T := Nat.div_pos hh' hh
  have hTN : T ≤ N := Nat.div_le_self _ _
  have hb := taper_bounds N j hN
  have hnorm (i : ℕ) (hi : 1 ≤ i) (hle : i ≤ N) : ‖(taper N j i : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hb i hi hle).1]
    exact (hb i hi hle).2
  have hprod (i : ℕ) (hi : 1 ≤ i) (hle : i ≤ N) : ‖w i * (taper N j i : ℂ)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw i)).trans (hnorm i hi hle)
  constructor
  · rw [amp, norm_mul, phase_unit, mul_one]
    exact hprod _ hT hTN
  calc
    _ ≤ ∑ i ∈ Ico 1 T, ((‖w (i+1) - w i‖ + (taper N j (i+1) - taper N j i)) +
        8*(h:ℝ)*|β|) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hi, hi'⟩ := mem_Ico.mp hi
      have hm : taper N j i ≤ taper N j (i+1) := by
        have hli := Real.log_nonneg (by exact_mod_cast hi : (1:ℝ) ≤ i)
        have hlN := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1:ℝ) ≤ N)
        exact pow_le_pow_left₀ (div_nonneg hli hlN)
          (div_le_div_of_nonneg_right (Real.log_le_log
            (by exact_mod_cast hi : (0:ℝ) < i)
            (by exact_mod_cast (Nat.le_succ i) : (i:ℝ) ≤ ((i+1:ℕ):ℝ))) hlN) _
      unfold amp
      refine (prod_inc _ _ _ _ (hprod _ (by omega) (by omega)) (phase_unit _).le).trans
        (add_le_add ?_ (phase_inc h i β))
      refine (prod_inc _ _ _ _ (hw _) (hnorm _ hi (by omega))).trans ?_
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hm)]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, sum_Ico_sub _ hT, sum_const, nsmul_eq_mul]
      refine add_le_add (add_le_add ?_ ?_) ?_
      · exact (sum_le_sum_of_subset_of_nonneg
          (fun i hi => mem_Ico.mpr ⟨(mem_Ico.mp hi).1, (mem_Ico.mp hi).2.trans_le hTN⟩)
          (fun _ _ _ => norm_nonneg _)).trans htv
      · exact (sub_le_self _ (hb 1 le_rfl (by omega)).1).trans (hb T hT hTN).2
      · have hcnt : ((Ico 1 T).card:ℝ) * (h:ℝ) ≤ N := by
          have ha : (Ico 1 T).card ≤ T := by rw [Nat.card_Ico]; omega
          exact_mod_cast (Nat.mul_le_mul_right h ha).trans (Nat.div_mul_le_self N h)
        calc
          _ = 8 * (((Ico 1 T).card:ℝ) * (h:ℝ)) * |β| := by ring
          _ ≤ _ := by gcongr

private lemma coeff_sum (N : ℕ) (η : ℝ) (t : ℕ) (f : ℕ → ℂ) :
    (∑ i ∈ Icc 1 t, if i ∈ B N η then f i else 0) =
      ∑ i ∈ sl N η t, f i := by
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [mem_filter, sl, B, mem_Icc]
  tauto

set_option maxRecDepth 4000 in
theorem line_bound {C : ℝ} (hc : 0 < C) (hax : Axis C) (N : ℕ) (η : ℝ) (q a h j : ℕ)
    (w : ℕ → ℂ) (β V : ℝ) (hN : 2 ≤ N) (he : 0 < η) (he' : η ≤ 1)
    (hq : 1 ≤ q) (hQ : (q:ℝ) < (N:ℝ)^η) (ha : a.Coprime q) (hh : 1 ≤ h) (hh' : h ≤ N)
    (hcp : h.Coprime q) (hv : 0 ≤ V) (hw : ∀ p, ‖w p‖ ≤ 1)
    (htv : (∑ n ∈ Ico 1 N, ‖w (n+1) - w n‖) ≤ V) :
    ‖line N η q a h j w β‖ ≤ 12*C*q*Real.sqrt ((N:ℝ)/h)*Real.log N*(1+V+(N:ℝ)*|β|) := by
  let T := N/h
  let f := fun p : ℕ => if p ∈ B N η then (Real.log p : ℂ) * diff q a h p else 0
  let D := C*q*Real.sqrt ((N:ℝ)/h)*(Real.log N)^2
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N from hN))
  have hD : 0 ≤ D := by unfold D; positivity
  have hf (i : ℕ) (hi : i ≤ T) : ‖∑ n ∈ Icc 1 i, f n‖ ≤ D := by
    unfold f
    rw [coeff_sum]
    refine (hax N η q a h hN he he' hq hQ ha hh hh' hcp i
      (hi.trans (Nat.div_le_self N h))).trans ?_
    have hi' : (i:ℝ) ≤ (N:ℝ)/h := (Nat.cast_le.mpr hi).trans Nat.cast_div_le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hi') (by positivity)) (sq_nonneg _)
  have hline : line N η q a h j w β * (Real.log N : ℂ) =
      ∑ i ∈ Icc 1 T, f i * amp N h j w β i := by
    simp only [line, f, ite_mul, zero_mul, sum_mul]
    rw [coeff_sum]
    refine sum_congr rfl fun p _ => ?_
    simp only [amp, taper, pow_add, pow_one, Complex.ofReal_mul, Complex.ofReal_div]
    have hl : (Real.log N : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp
  obtain ⟨hamp, hvar⟩ := amp_est N h j w β V hN hh hh' hw htv
  apply le_of_mul_le_mul_right _ hL
  conv_lhs => rw [← Real.norm_of_nonneg hL.le, ← Complex.norm_real, ← norm_mul, hline]
  refine (abel_est f _ T (Nat.div_pos hh' hh) D hD hf hamp).trans ?_
  calc
    _ ≤ D * (12*(1+V+(N:ℝ)*|β|)) := by
      apply mul_le_mul_of_nonneg_left _ hD
      linarith only [hvar,hv,show 0 ≤ (N:ℝ)*|β| by positivity]
    _ = _ := by unfold D; ring

end Tw
end
end

section
noncomputable section
namespace Tw
open Finset
open scoped Classical

theorem pay {N h : ℕ} {η : ℝ} (hN : 2 ≤ N) (hh : 1 ≤ h) (he : 0 < η)
    (ha : (h:ℝ)*(N:ℝ)^η ≤ N) :
    Real.sqrt ((N:ℝ)/h) ≤ ((N:ℝ)/Real.sqrt ((N:ℝ)^η)) / h := by
  have _ := he
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hq : 0 < (h:ℝ) := by exact_mod_cast hh
  rw [Real.sqrt_le_iff, div_pow, div_pow, Real.sq_sqrt (by positivity)]
  refine ⟨by positivity, ?_⟩
  field_simp
  exact ha

private lemma pay_row_mem {N k : ℕ} {η : ℝ} {r : Fin k} {x : Fin k → ℕ}
    (hx : x ∈ rows N η r) (i : Fin k) (hi : i ∈ univ.erase r) : x i ∈ B N η := by
  have h := Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i
  rwa [ite_eq_right (mem_erase.mp hi).1] at h

theorem row_cop {N q k : ℕ} {η : ℝ} {r : Fin k} {x : Fin k → ℕ}
    (hx : x ∈ rows N η r) (hQ : (q:ℝ) < (N:ℝ)^η) (hq : 1 ≤ q) :
    1 ≤ mulRest r x ∧ (mulRest r x).Coprime q := by
  unfold mulRest
  refine ⟨prod_pos fun i hi => (mem_filter.mp (pay_row_mem hx i hi)).2.1.pos, ?_⟩
  refine Nat.Coprime.prod_left fun i hi => ?_
  obtain ⟨_,hp,hx'⟩ := mem_filter.mp (pay_row_mem hx i hi)
  have hlt : q < x i := by exact_mod_cast hQ.trans_le hx'
  exact hp.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd hq h).not_gt hlt)

theorem mass_nonneg {N k : ℕ} {η : ℝ} {r : Fin k} {x : Fin k → ℕ}
    (hx : x ∈ rows N η r) (j : Fin k → ℕ) (hN : 2 ≤ N) : 0 ≤ mass N j r x := by
  unfold mass
  refine prod_nonneg fun i hi => pow_nonneg (div_nonneg (Real.log_nonneg ?_)
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))) _
  exact_mod_cast (mem_filter.mp (pay_row_mem hx i hi)).2.1.one_lt.le

end Tw
end
end

theorem Conjectures.Goldbach.RoughRationalTwistForWeightedPrimeTuples : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, 2 ≤ N → ∀ η : ℝ, 0 < η → η ≤ 1 →
    ∀ q a : ℕ, 1 ≤ q → (q : ℝ) < (N : ℝ)^η → a.Coprime q →
    ∀ (k : ℕ) (j : Fin k → ℕ) (r : Fin k) (w : (Fin k → ℕ) → ℂ) (V : ℝ),
      0 ≤ V → (∀ p, ‖w p‖ ≤ 1) →
      (∀ p, (∑ m ∈ Finset.Ico 1 N,
        ‖w (Function.update p r (m+1)) - w (Function.update p r m)‖) ≤ V) →
    let L := Real.log N
    let B := (Finset.Icc 1 N).filter (fun p : ℕ => Nat.Prime p ∧ (N : ℝ)^η ≤ (p : ℝ))
    let T := (Fintype.piFinset (fun _ : Fin k => B)).filter (fun p : Fin k → ℕ => (∏ i, p i) ≤ N)
    let R := fun β : ℝ => ∑ p ∈ T, w p *
      ((∏ i, (Real.log (p i) / L) ^ (1 + j i) : ℝ) : ℂ) * e (((∏ i, p i : ℕ) : ℝ) * β)
    ∀ β : ℝ,
      ‖R ((a : ℝ) / q + β) -
        ((ArithmeticFunction.moebius q : ℝ) : ℂ) / ((q.totient : ℝ) : ℂ) * R β‖ ≤
        C * (q : ℝ) * (1 + V + (N : ℝ) * |β|) * L * (N : ℝ) / Real.sqrt ((N : ℝ)^η)) := by
  classical
  obtain ⟨C,hC,hax⟩ := Tw.axis_bound Tw.access
  obtain ⟨D,hD,hmer⟩ := Tw.mass_bound
  refine ⟨12*C*D, by positivity, ?_⟩
  intro N hN η he he' q a hq hQ ha k j r w V hv hw htv L B T R β
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  change ‖Tw.R N η j w ((a:ℝ)/q+β) - Tw.avg q * Tw.R N η j w β‖ ≤ _
  rw [Tw.reindex N η q a k j r w β]
  let G := 12*C*q*(1+V+(N:ℝ)*|β|)*Real.log N*(N:ℝ)/Real.sqrt ((N:ℝ)^η)
  have hG : 0 ≤ G := by unfold G; positivity
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ Tw.rows N η r, Tw.mass N j r x / (Tw.mulRest r x : ℝ) * G := by
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨hh,hcp⟩ := Tw.row_cop hx hQ hq
      have hh' := (Finset.mem_filter.mp hx).2
      have hmn := Tw.mass_nonneg hx j hN
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmn]
      let h := Tw.mulRest r x
      let f := fun p => w (Function.update x r p)
      by_cases H : (h:ℝ)*(N:ℝ)^η ≤ N
      · have b := Tw.line_bound hC hax N η q a h (j r) f β V hN he he' hq hQ ha
            hh hh' hcp hv (fun p => hw _) (htv x)
        refine (mul_le_mul_of_nonneg_left b hmn).trans ?_
        have pa := Tw.pay hN hh he H
        calc
          _ ≤ Tw.mass N j r x * (12*C*q*(((N:ℝ)/Real.sqrt ((N:ℝ)^η))/h) *
               Real.log N*(1+V+(N:ℝ)*|β|)) := by gcongr
          _ = _ := by unfold G h; ring
      · have hsl : Tw.sl N η (N/h) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro p hp
          obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
          have hl := (Finset.mem_filter.mp h1).2.2
          have h3 : h*p ≤ N := (Nat.mul_comm h p).le.trans ((Nat.le_div_iff_mul_le hh).mp h2)
          exact H ((mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg h)).trans (by exact_mod_cast h3))
        change Tw.mass N j r x * ‖Tw.line N η q a h (j r) f β‖ ≤ _
        rw [Tw.line,hsl,Finset.sum_empty,norm_zero,mul_zero]
        positivity
    _ ≤ D * G := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hmer N η k j r hN he he') hG
    _ = _ := by unfold G L; ring
