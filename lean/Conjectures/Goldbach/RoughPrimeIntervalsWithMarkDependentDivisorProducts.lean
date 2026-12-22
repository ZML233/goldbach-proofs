import Mathlib
import Main
import Conjectures.Goldbach.RoughLargeSieveWithCharacterDependentPrimeTwists

/- Apply the character interval bound from our proof of
   RoughLargeSieveWithCharacterDependentPrimeTwists and sum the resulting
   uniform progression error by the harmonic divisor moment.  Neither
   endpoints nor divisor coefficients need to be shared among marks. -/

section
/- SPDX-License-Identifier: Apache-2.0
   Divisor-moment helpers adapted from PortHarmonicDivisorMoment by pravda-86,
   upstream commit 46be97d24cf9084b5e794722e30265b1b07d3fec.
   Local namespace and omission of the standalone task statement. -/

open Finset Real

namespace M3Harmonic

noncomputable def tau (k : ℕ) : ℝ := (k.divisors.card : ℝ)

theorem tau_nonneg (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _

theorem tau_mul_le (a b : ℕ) : tau (a * b) ≤ tau a * tau b := by
  unfold tau
  rw [Nat.divisors_mul]
  exact_mod_cast Finset.card_mul_le

theorem harmonic_le_one_add_log (N : ℕ) :
    ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (max 1 (N : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases N with _ | N
    · simp
    · have hN1 : 1 ≤ N + 1 := by omega
      have hNpos : (0 : ℝ) < (N + 1 : ℕ) := by exact_mod_cast hN1
      have hN2pos : (0 : ℝ) < (N + 2 : ℕ) := by positivity
      have hset : Icc 1 (N + 2) = insert (N + 2) (Icc 1 (N + 1)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnot : N + 2 ∉ Icc 1 (N + 1) := by simp
      rw [hset, Finset.sum_insert hnot]
      have hmax1 : max (1 : ℝ) ((N + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast hN1)
      have hmax2 : max (1 : ℝ) ((N + 2 : ℕ) : ℝ) = ((N + 2 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast (show 1 ≤ N + 2 by omega))
      rw [hmax1] at ih
      rw [hmax2]
      have hlog_step : (1 : ℝ) / ((N + 2 : ℕ) : ℝ) ≤
          Real.log ((N + 2 : ℕ) : ℝ) - Real.log ((N + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div hN2pos.ne' hNpos.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hN2pos hNpos)
        have h2 : 1 - (((N + 2 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))⁻¹ =
            1 / ((N + 2 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith

theorem sum_dvd_Icc_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, tau n * f n =
      ∑ d ∈ Icc 1 N, ∑ k ∈ Icc 1 (N / d), f (d * k) := by
  have h1 : ∑ n ∈ Icc 1 N, tau n * f n =
      ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ n then f n else 0 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnpos : 0 < n := by simp only [mem_Icc] at hn; omega
    have hNle : n ≤ N := (mem_Icc.1 hn).2
    have hsub : n.divisors = (Icc 1 N).filter (fun d => d ∣ n) := by
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Icc, hnpos.ne', and_true, ne_eq,
        not_false_eq_true]
      exact ⟨fun hd => ⟨⟨Nat.pos_of_dvd_of_pos hd hnpos, (Nat.le_of_dvd hnpos hd).trans hNle⟩, hd⟩,
        fun h => h.2⟩
    rw [← Finset.sum_filter, ← hsub, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdpos : 0 < d := by simp only [mem_Icc] at hd; omega
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) hdpos, Nat.div_le_div_right hn.1.2⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [mem_filter] at hn₁ hn₂
    rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, heq]
  · intro k hk
    simp only [mem_Icc] at hk
    refine ⟨d * k, ?_, Nat.mul_div_cancel_left k hdpos⟩
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨Nat.mul_pos hdpos hk.1, ?_⟩, dvd_mul_right d k⟩
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hdpos).1 hk.2
  · intro n hn
    simp only [mem_filter] at hn
    rw [Nat.mul_div_cancel' hn.2]

theorem sum_tau_pow_div_le (r N : ℕ) :
    ∑ n ∈ Icc 1 N, tau n ^ r / (n : ℝ) ≤ (1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ r) := by
  induction r generalizing N with
  | zero =>
    simpa only [pow_zero, pow_one] using harmonic_le_one_add_log N
  | succ r ih =>
    have hsplit : ∑ n ∈ Icc 1 N, tau n ^ (r + 1) / (n : ℝ) =
        ∑ n ∈ Icc 1 N, tau n * (tau n ^ r / (n : ℝ)) :=
      Finset.sum_congr rfl fun n _ => by ring
    rw [hsplit, sum_dvd_Icc_eq N (fun n => tau n ^ r / (n : ℝ))]
    calc ∑ d ∈ Icc 1 N, ∑ k ∈ Icc 1 (N / d), tau (d * k) ^ r / ((d * k : ℕ) : ℝ)
        ≤ ∑ d ∈ Icc 1 N, (tau d ^ r / (d : ℝ)) * ∑ k ∈ Icc 1 N, tau k ^ r / (k : ℝ) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [Finset.mul_sum]
          have hsub : Icc 1 (N / d) ⊆ Icc 1 N := Finset.Icc_subset_Icc_right (Nat.div_le_self N d)
          refine le_trans (Finset.sum_le_sum fun k _ => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
              mul_nonneg (div_nonneg (pow_nonneg (tau_nonneg _) _) (Nat.cast_nonneg _))
                (div_nonneg (pow_nonneg (tau_nonneg _) _) (Nat.cast_nonneg _)))
          have hτ : tau (d * k) ^ r ≤ tau d ^ r * tau k ^ r := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (tau_nonneg _) (tau_mul_le d k) r
          rw [Nat.cast_mul, show tau d ^ r / (d : ℝ) * (tau k ^ r / (k : ℝ)) =
            (tau d ^ r * tau k ^ r) / ((d : ℝ) * (k : ℝ)) by ring]
          exact div_le_div_of_nonneg_right hτ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ = (∑ d ∈ Icc 1 N, tau d ^ r / (d : ℝ)) ^ 2 := by rw [← Finset.sum_mul, sq]
      _ ≤ ((1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ r)) ^ 2 :=
          pow_le_pow_left₀
            (Finset.sum_nonneg fun _ _ => div_nonneg (pow_nonneg (tau_nonneg _) _) (Nat.cast_nonneg _))
            (ih N) 2
      _ = (1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ (r + 1)) := by rw [← pow_mul, pow_succ]

end M3Harmonic
end

section
noncomputable section
namespace MD
open Finset M3Harmonic

def D (N R : ℕ) := (Icc 1 R).filter (fun d => d.Coprime N)
def W (N m r : ℕ) (c : ℕ → ℂ) (p : ℕ) :=
  ∑ d ∈ (D N r).filter (fun d => d ∣ (N-p)/m), c d
def card (N q : ℕ) (S : Finset ℕ) : ℂ := ((S.filter (fun p => q ∣ N-p)).card : ℂ)
def cost (N h R : ℕ) := ∑ d ∈ D N R, tau d ^ h

lemma cost_le {N R h : ℕ} (hr : R ≤ N) (hn : 1 ≤ N) :
    cost N h R ≤ (R:ℝ) * (1 + Real.log N) ^ (2 ^ h) := by
  have hm := sum_tau_pow_div_le h N
  rw [max_eq_right (by exact_mod_cast hn : 1 ≤ (N:ℝ))] at hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg R))
  rw [mul_sum]
  refine le_trans (b := ∑ d ∈ D N R, (R:ℝ) * (tau d ^ h / (d:ℝ))) ?_ (sum_le_sum_of_subset_of_nonneg ?_ ?_)
  rotate_left
  · intro d hd
    exact Icc_subset_Icc le_rfl hr (mem_filter.mp hd).1
  · intro d _ _
    have := tau_nonneg d
    positivity
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hd,hd'⟩ := mem_Icc.mp (mem_filter.mp hd).1
  have ht := tau_nonneg d
  rw [← mul_div_assoc]
  exact (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm];gcongr)

lemma split_sum (N m R T : ℕ) (S : Finset ℕ) (c b : ℕ → ℂ) :
    (∑ p ∈ S.filter (fun p => m ∣ N-p), W N m R c p * W N m T b p) =
    ∑ d ∈ D N R, ∑ e ∈ D N T, c d * b e * card N (m*Nat.lcm d e) S := by
  have w (r : ℕ) (v : ℕ → ℂ) (p : ℕ) : W N m r v p =
      ∑ d ∈ D N r, if d ∣ (N-p)/m then v d else 0 := by rw [W,sum_filter]
  simp only [w]; simp only [sum_mul]; simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [card,mul_comm,← nsmul_eq_mul,← sum_const, sum_filter, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : m ∣ N-p
  · have he : m * d.lcm e ∣ N-p ↔ d ∣ (N-p)/m ∧ e ∣ (N-p)/m := (Nat.dvd_div_iff_mul_dvd hp).symm.trans Nat.lcm_dvd_iff
    by_cases h₁ : d ∣ (N-p)/m <;> by_cases h₂ : e ∣ (N-p)/m <;> simp [he,hp,h₁,h₂]
  · rw [ite_eq_right hp,ite_eq_right (fun h => hp (dvd_trans (dvd_mul_right _ _) h))]
end MD
end
end

section
noncomputable section
namespace MD
open Finset
open scoped Classical

def P (l u : ℕ) := (Icc l u).filter Nat.Prime
def L (N : ℕ) := 1 + Real.log N
lemma prD {C : ℝ} (hc : 0 < C) (h : TLS.PrimeBlock.Raw C)
    {N q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hN : 16 ≤ N) (hq : q ≤ N) (hχ : χ ≠ 1) (n : ℕ) (hn : n ≤ N) :
    ‖∑ p ∈ Ioc 0 n, TLS.PrimeBlock.f χ 0 p‖ ≤
    (4 + 10*C * TLS.PrimeBlock.G N 0 ^ 3) * Real.sqrt n := by
  have hg := TLS.PrimeBlock.one_G hN 0
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h4 : n ≤ 3
    · refine (norm_sum_le _ _).trans (le_trans (b := ∑ _p ∈ Ioc 0 n, (1:ℝ)) ?_ ?_)
      · refine sum_le_sum fun p hp => ?_
        simp only [TLS.PrimeBlock.f,TLS.PrimeBlock.E,neg_zero,zero_mul,Complex.ofReal_zero,
          Complex.exp_zero,mul_one]
        split
        · exact χ.norm_le_one _
        · simp
      rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,mul_one]
      by_cases hn0 : n = 0
      · simp [hn0]
      have hs : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))
      have ht : (n:ℝ) ≤ 3 := by exact_mod_cast h4
      refine ht.trans (le_trans (b := (4+10*C*TLS.PrimeBlock.G N 0^3)) ?_ (le_mul_of_one_le_right (by positivity) hs))
      linarith [show 0 ≤ 10*C*TLS.PrimeBlock.G N 0^3 by positivity]
    let a := (n+1)/2
    have ha : 2 ≤ a := by unfold a; omega
    have an : a < n := by unfold a; omega
    have hu : Ioc 0 n = Ioc 0 a ∪ Ioc a n := by ext; simp only [mem_Ioc,mem_union]; omega
    rw [hu,sum_union (disjoint_left.mpr (by intro x hx hx';simp only [mem_Ioc] at hx hx';omega))]
    refine (norm_add_le _ _).trans ((add_le_add (ih a an (by omega))
      (h N q χ hN hq hχ 0 a n ha an.le (by unfold a;omega) hn)).trans ?_)
    have hs : Real.sqrt a ≤ 9/10 * Real.sqrt n := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      have ht : (4:ℝ)*a ≤ 3*n := by exact_mod_cast (by unfold a;omega : 4*a ≤ 3*n)
      linarith
    rw [← add_mul]
    refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith [show 0 ≤ C * TLS.PrimeBlock.G N 0^3 by positivity]

theorem interval : ∃ C : ℝ, 1 ≤ C ∧ ∀ (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    16 ≤ N → q ≤ N → χ ≠ 1 → ∀ l u : ℕ, 1 ≤ l → l ≤ u → u ≤ N →
    ‖∑ p ∈ P l u, χ (p:ZMod q)‖ ≤ C * L N ^ 3 * Real.sqrt N := by
  obtain ⟨C,hc,h⟩ := TLS.PrimeBlock.raw
  refine ⟨2*(4+270*C),by linarith,?_⟩
  intro N q _ χ hN hq hχ l u hl hlu hu
  have hg := TLS.PrimeBlock.one_G hN 0
  have hg' : TLS.PrimeBlock.G N 0 ≤ 3 * L N := by
    unfold TLS.PrimeBlock.G L
    rw [Real.log_mul (by positivity) (by positivity),abs_zero,add_zero]
    linarith [Real.log_natCast_nonneg N, Real.log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)]
  have h1 : 1 ≤ L N := le_add_of_nonneg_right (Real.log_natCast_nonneg N)
  have bound (n : ℕ) (hn : n ≤ N) : ‖∑ p ∈ Ioc 0 n, TLS.PrimeBlock.f χ 0 p‖ ≤
      (4+270*C)* L N ^ 3 * Real.sqrt N := by
    refine (prD hc h χ hN hq hχ n hn).trans (mul_le_mul ?_ (Real.sqrt_le_sqrt (by exact_mod_cast hn)) (by positivity) (by positivity))
    linarith [one_le_pow₀ h1 (n := 3), mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) hg' 3) hc.le]
  have he : (∑ p ∈ P l u, χ (p:ZMod q)) = (∑ p ∈ Ioc 0 u, TLS.PrimeBlock.f χ 0 p) -
      ∑ p ∈ Ioc 0 (l-1), TLS.PrimeBlock.f χ 0 p := by
    have ht : Ioc 0 u = Icc l u ∪ Ioc 0 (l-1) := by ext; simp only [mem_Icc,mem_Ioc,mem_union]; omega
    rw [ht,sum_union (disjoint_left.mpr (by intro x hx hx';simp only [mem_Icc,mem_Ioc] at hx hx';omega)), add_sub_cancel_right]
    simp only [P,sum_filter,TLS.PrimeBlock.f,TLS.PrimeBlock.E,neg_zero,zero_mul,Complex.ofReal_zero,Complex.exp_zero,mul_one]
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add (bound u hu) (bound (l-1) (by omega))).trans_eq (by ring))
end MD
end
end

section
noncomputable section
namespace MD
open Finset
open scoped Classical
theorem ap : ∃ C : ℝ, 1 ≤ C ∧ ∀ N q l u : ℕ, 16 ≤ N → 1 ≤ q →
    (q:ℝ) ≤ Real.sqrt N → q.Coprime N → 1 ≤ l → l ≤ u → u ≤ N →
    ‖card N q (P l u) - ((P l u).card : ℂ) / (q.totient:ℂ)‖ ≤ C * L N ^ 3 * Real.sqrt N := by
  obtain ⟨C,hC,h⟩ := interval
  refine ⟨C,hC,?_⟩
  intro N q l u hN hq hs hc hl hlu hu
  have : NeZero q := ⟨by omega⟩
  have hφ := Nat.totient_pos.mpr (show 0 < q by omega)
  have hp : (q.totient:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hφ.ne'
  have hn : q ≤ N := by
    have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have ht : (q:ℝ) ≤ N := hs.trans (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
    exact_mod_cast ht
  have ha := (ZMod.isUnit_iff_coprime N q).mpr hc.symm
  have haInv : IsUnit ((N:ZMod q)⁻¹) := isUnit_of_dvd_one ⟨(N : ZMod q), (ZMod.inv_mul_of_unit _ ha).symm⟩
  let V := fun χ : DirichletCharacter ℂ q =>
    (χ (N:ZMod q)⁻¹ * ∑ p ∈ P l u, χ (p:ZMod q)) - if χ = 1 then ((P l u).card:ℂ) else 0
  have he : (card N q (P l u) - ((P l u).card:ℂ) / (q.totient:ℂ)) * (q.totient:ℂ) =
      ∑ χ, V χ := by
    rw [sub_mul,div_mul_cancel₀ _ hp]
    simp only [V,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
    congr 1
    simp only [card,← nsmul_eq_mul,← sum_const,sum_filter,mul_sum]
    rw [sum_comm (s := (univ : Finset (DirichletCharacter ℂ q)))]
    refine sum_congr rfl fun p hP => ?_
    have hpN := (mem_Icc.mp (mem_filter.mp hP).1).2.trans hu
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
    simp only [ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm (a := N) (b := p),
      Nat.modEq_iff_dvd' hpN]
  have hV (χ : DirichletCharacter ℂ q) : ‖V χ‖ ≤ C * L N ^ 3 * Real.sqrt N := by
    by_cases ht : χ = 1
    · subst χ
      simp only [V,ite_true,MulChar.one_apply haInv,one_mul]
      rw [show ((P l u).card:ℂ) = ∑ _p ∈ P l u, (1:ℂ) by simp,← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (le_trans (b := ∑ p ∈ P l u, if p ≤ q then (1:ℝ) else 0)
        (sum_le_sum ?_) ?_)
      · intro p hP
        by_cases hc : p.Coprime q
        · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hc),sub_self,norm_zero]
          split <;> norm_num
        · have hpq := Nat.le_of_dvd hq (not_not.mp (((mem_filter.mp hP).2.coprime_iff_not_dvd).not.mp hc))
          rw [MulChar.map_nonunit _ ((ZMod.isUnit_iff_coprime _ _).not.mpr hc),ite_eq_left hpq]
          simp
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      have hsub : (P l u).filter (fun p => p ≤ q) ⊆ Icc 1 q := by
        intro p hp
        obtain ⟨hp,hq⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨hl.trans (mem_Icc.mp (mem_filter.mp hp).1).1,hq⟩
      have hb := card_le_card hsub
      rw [Nat.card_Icc,Nat.add_sub_cancel] at hb
      have h1 : 1 ≤ L N := le_add_of_nonneg_right (Real.log_natCast_nonneg N)
      exact (show (((P l u).filter (fun p => p ≤ q)).card:ℝ) ≤ q by exact_mod_cast hb).trans
        (hs.trans (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ h1))))
    · simp only [V,ht,ite_false,sub_zero,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (h N q χ hN hn ht l u hl hlu hu)
  have hc' : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < q.totient by positivity)
  rw [mul_comm (q.totient:ℝ),← Complex.norm_natCast (n := q.totient),← norm_mul,he,Complex.norm_natCast]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun χ _ => hV χ)).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,hc']
end MD
end
end

section
namespace MD

lemma numeric {N m R T A h : ℕ} {C : ℝ} (hC : 1 ≤ C) (hl : 2 ≤ Real.log N)
    (hc : C ≤ Real.log N) (hm : 1 ≤ m)
    (hs : (m:ℝ)*R*T*(Real.log N)^(A + 4*(2^h) + 10) ≤ Real.sqrt N) :
    ((R:ℝ) * (L N) ^ (2 ^ h)) * ((T:ℝ) * (L N) ^ (2 ^ h)) *
      (C * L N ^ 3 * Real.sqrt N) ≤ (1/(m:ℝ)) * ((N:ℝ)/(Real.log N)^A / L N) := by
  have hm' : 0 < (m:ℝ) := by positivity
  have hl' : 0 < Real.log N := by linarith
  have hL : 0 < L N := by unfold L; positivity
  have hL' : L N ≤ (Real.log N)^2 := by unfold L; nlinarith
  have hc' : C ≤ (Real.log N)^2 := by nlinarith
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hm', le_div_iff₀ hL, le_div_iff₀ (pow_pos hl' A)]
  calc
    _ ≤ ((R:ℝ) * ((Real.log N)^2) ^ (2 ^ h)) * ((T:ℝ) * ((Real.log N)^2) ^ (2 ^ h)) *
        ((Real.log N)^2 * ((Real.log N)^2)^3 * Real.sqrt N) *
        m * (Real.log N)^2 * (Real.log N)^A := by gcongr
    _ = ((m:ℝ)*R*T*(Real.log N)^(A + 4*(2^h) + 10)) * Real.sqrt N := by
      rw [pow_add, pow_add, pow_mul]
      ring
    _ ≤ Real.sqrt N * Real.sqrt N := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := Real.mul_self_sqrt (by positivity)

end MD
end

section
noncomputable section
namespace MD
open Finset M3Harmonic

lemma both {N h m R T : ℕ} (S : Finset ℕ) (c b : ℕ → ℂ) (E : ℝ)
    (hc : ∀ d ∈ D N R, ‖c d‖ ≤ tau d ^ h)
    (hb : ∀ e ∈ D N T, ‖b e‖ ≤ tau e ^ h)
    (he : ∀ d ∈ D N R, ∀ e ∈ D N T,
      ‖card N (m * Nat.lcm d e) S - (S.card:ℂ) / ((m * Nat.lcm d e).totient:ℂ)‖ ≤ E) :
    ‖(∑ p ∈ S.filter (fun p => m ∣ N-p), W N m R c p * W N m T b p) -
      (S.card:ℂ) * (∑ d ∈ D N R, ∑ e ∈ D N T,
        c d * b e / ((m * Nat.lcm d e).totient:ℂ))‖ ≤ cost N h R * cost N h T * E := by
  rw [split_sum, cost, cost, sum_mul, sum_mul]
  simp only [mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun e he' => ?_)
  have ha : 0 ≤ tau d ^ h := (norm_nonneg _).trans (hc d hd)
  have hb' : 0 ≤ tau e ^ h := (norm_nonneg _).trans (hb e he')
  rw [show (S.card:ℂ) * (c d * b e / ((m * Nat.lcm d e).totient:ℂ)) =
        c d * b e * ((S.card:ℂ) / ((m * Nat.lcm d e).totient:ℂ)) by ring,
      ← mul_sub, norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul (hc d hd) (hb e he') (norm_nonneg _) ha)
    (he d hd e he') (norm_nonneg _) (mul_nonneg ha hb')

end MD
end
end

section
open MD Finset Filter M3Harmonic


theorem Conjectures.Goldbach.RoughPrimeIntervalsWithMarkDependentDivisorProducts : (by
  classical
  exact
    let D := fun N R : ℕ => (Finset.Icc 1 R).filter (fun d => d.Coprime N)
    let τ := fun d : ℕ => (d.divisors.card:ℝ)
    ∀ A h : ℕ, ∃ B M : ℕ, ∀ N : ℕ, M ≤ N →
    ∀ (F : Finset ℕ) (R T l u : ℕ → ℕ) (c b : ℕ → ℕ → ℂ),
    (∀ m ∈ F, 1 ≤ m ∧ m.Coprime N ∧ 1 ≤ R m ∧ 1 ≤ T m ∧
      (m:ℝ) * R m * T m * (Real.log N)^B ≤ Real.sqrt N ∧
      1 ≤ l m ∧ l m ≤ u m ∧ u m ≤ N ∧
      (∀ d ∈ D N (R m), ‖c m d‖ ≤ τ d ^ h) ∧
      (∀ d ∈ D N (T m), ‖b m d‖ ≤ τ d ^ h)) →
    let P := fun m => (Finset.Icc (l m) (u m)).filter Nat.Prime
    let W := fun (v : ℕ → ℕ → ℂ) (r : ℕ → ℕ) (m y : ℕ) =>
      ∑ d ∈ (D N (r m)).filter (fun d => d ∣ y), v m d
    let H := fun m =>
      ∑ p ∈ (P m).filter (fun p => m ∣ N-p),
        W c R m ((N-p)/m) * W b T m ((N-p)/m)
    let U := fun m => ∑ d ∈ D N (R m), ∑ e ∈ D N (T m),
      c m d * b m e / ((m * Nat.lcm d e).totient : ℂ)
    (∑ m ∈ F, ‖H m - ((P m).card:ℂ) * U m‖) ≤ (N:ℝ) / (Real.log N)^A) := by
  classical
  intro D' τ A h
  obtain ⟨C,hC,hap⟩ := MD.ap
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((eventually_ge_atTop 16).and
    (ht.eventually_ge_atTop (max 2 C)))
  refine ⟨A + 4*(2^h) + 10,M,?_⟩
  intro N hN F R T l u c b H P' W' H' U'
  obtain ⟨hn,hl⟩ := hM N hN
  obtain ⟨hl,hc⟩ := max_le_iff.mp hl
  have hn1 : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hl1 : 1 ≤ L N := le_add_of_nonneg_right (Real.log_natCast_nonneg N)
  have hl2 : 1 ≤ Real.log N := by linarith
  have hb (m : ℕ) (hm : m ∈ F) :
      (m:ℝ)*R m*T m ≤ Real.sqrt N ∧ m ≤ N ∧ R m ≤ N ∧ T m ≤ N := by
    obtain ⟨hm,hcop,hr,ht,hs,_⟩ := H m hm
    have hs' := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl2)).trans hs
    have hu : (m:ℝ)*R m*T m ≤ N := hs'.trans (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
    have hu' : m*R m*T m ≤ N := by exact_mod_cast hu
    have hp := Nat.le_mul_of_pos_right m hr
    have hp' := Nat.le_mul_of_pos_left (R m) hm
    have hp'' := Nat.le_mul_of_pos_right (m*R m) ht
    have hq := Nat.le_mul_of_pos_left (T m) (Nat.mul_pos hm hr)
    exact ⟨hs',by omega,by omega,by omega⟩
  refine le_trans (b := ∑ m ∈ F, (1/(m:ℝ)) * ((N:ℝ)/(Real.log N)^A / L N)) (sum_le_sum ?_) ?_
  · intro m hm
    obtain ⟨hlm,hmN,hrN,htN⟩ := hb m hm
    obtain ⟨hm,hcop,hr,ht,hs,h1,h2,h3,h4,h5⟩ := H m hm
    refine (MD.both (h:=h) (N:=N) (m:=m) (R:=R m) (T:=T m) (P (l m) (u m))
      (c m) (b m) (C * L N ^ 3 * Real.sqrt N) h4 h5 ?_).trans ?_
    · intro d hd e he
      obtain ⟨hd,hcd⟩ := mem_filter.mp hd
      obtain ⟨he,hce⟩ := mem_filter.mp he
      obtain ⟨hd,hd'⟩ := mem_Icc.mp hd
      obtain ⟨he,he'⟩ := mem_Icc.mp he
      have hq : m*Nat.lcm d e ≤ m*R m*T m := by
        rw [mul_assoc m (R m)]
        exact Nat.mul_le_mul_left _ ((Nat.lcm_le_mul hd he).trans (Nat.mul_le_mul hd' he'))
      exact hap N _ _ _ hn (Nat.mul_pos hm (Nat.lcm_pos hd he))
        ((show ((m*Nat.lcm d e:ℕ):ℝ) ≤ (m:ℝ)*R m*T m by exact_mod_cast hq).trans hlm)
        (hcop.mul_left (Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul d e) (hcd.mul_left hce))) h1 h2 h3
    · refine le_trans ?_ (MD.numeric (A:=A) (h:=h) hC hl hc hm hs)
      have hn0 : 1 ≤ N := by omega
      exact mul_le_mul_of_nonneg_right (mul_le_mul (cost_le hrN hn0) (cost_le htN hn0)
        (sum_nonneg (fun d _ => pow_nonneg (tau_nonneg d) _))
        (show 0 ≤ (R m:ℝ) * (L N) ^ (2^h) by positivity)) (by positivity)
  rw [← sum_mul]
  have hsub : F ⊆ Icc 1 N := fun m hm => mem_Icc.mpr ⟨(H m hm).1,(hb m hm).2.1⟩
  have hf := M3Harmonic.harmonic_le_one_add_log N
  rw [max_eq_right hn1] at hf
  have hg : ∑ m ∈ F, 1/(m:ℝ) ≤ L N :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans hf
  exact (mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ (N:ℝ)/(Real.log N)^A / L N)).trans_eq
    (mul_div_cancel₀ _ (show L N ≠ 0 by positivity))
end
