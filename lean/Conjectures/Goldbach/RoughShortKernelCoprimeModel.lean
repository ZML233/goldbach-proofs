import Mathlib
import Main
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaRiemannHypothesis
import Conjectures.Goldbach.HadamardDeLaValleePoussin1896PrimeNumberTheorem

/- SPDX-License-Identifier: Apache-2.0
Short coprime kernel model for j ≥ 2.
Divide the linear Möbius hinge by the singular series before integrating
on (0,1/j]. At each fixed t > 0 use a quarter power of decay and t/8
in the correction mass. For domination use exponent zero and keep the
Euler factors at primes dividing N. This handles the entire lower endpoint.

Proof by allezgavin with Codex (gpt-6.3-astra coordinator and mass estimate,
gpt-6.2-sol integral identity). KMSource isolates the finite inversion
and hinge estimates from the verified sources below. Source excerpts
are adapted to avoid building the full large-sieve development.
AquilaHinge by @yskeli, Goldbach Proofs commit 469ec7613f8222791700921cc4254d4c26a5e283.
FixedModulusZeroClassSquare by @zerofancy, Goldbach Proofs PR #4216,
with arithmetic foundations from @muxkin and earlier source credits below.
The Mertens estimate uses the desk's Main theorem and the verified
MertensGuinandWeilAndLittlewoodS development. -/


/- SPDX-License-Identifier: Apache-2.0
Extracted from the verified Conjectures.Goldbach.FixedModulusZeroClassSquare
by the Goldbach Proofs contributors, finite cancellation and logarithmic sum sections.
The text below retains the original source credits. -/
namespace KMSource
namespace GoldbachMoebiusLog

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

/-- Regroup the divisor sum of the Möbius function along the product of a pair. -/
private theorem sum_moebius_pairs (N : ℕ) (hN : 1 ≤ N) (f : ℕ → ℝ) :
    (∑ d ∈ Icc 1 N, ∑ m ∈ Icc 1 (N/d), (moebius d : ℝ)*f (d*m)) = f 1 := by
  classical
  let A := (Icc 1 N).sigma (fun d => Icc 1 (N/d))
  let B := (Icc 1 N).sigma Nat.divisorsAntidiagonal
  have hPair : (∑ a ∈ A, (moebius a.1 : ℝ)*f (a.1*a.2)) =
      ∑ b ∈ B, (moebius b.2.1 : ℝ)*f b.1 := by
    refine sum_bij (fun a _ => ⟨a.1*a.2, (a.1,a.2)⟩) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨hd,hm⟩ := mem_sigma.mp ha
      obtain ⟨hd₀,_⟩ := mem_Icc.mp hd
      obtain ⟨hm₀,hm₁⟩ := mem_Icc.mp hm
      have hdm : a.1*a.2 ≤ N := by
        simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le (Nat.zero_lt_one.trans_le hd₀)).mp hm₁
      have hp : 0 < a.1*a.2 := Nat.mul_pos (Nat.zero_lt_one.trans_le hd₀) (Nat.zero_lt_one.trans_le hm₀)
      exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp,hdm⟩,Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hp.ne'⟩⟩
    · rintro ⟨d,m⟩ _ ⟨d',m'⟩ _ h
      have hp := congrArg (fun b : Σ _ : ℕ, ℕ × ℕ => b.2) h
      change (d,m) = (d',m') at hp
      cases hp
      rfl
    · rintro ⟨n,⟨d,m⟩⟩ hb
      obtain ⟨hn,hdm⟩ := mem_sigma.mp hb
      obtain ⟨he,_⟩ := Nat.mem_divisorsAntidiagonal.mp hdm
      have hd := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hdm)
      have hm := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hdm)
      have hn₁ := (mem_Icc.mp hn).2
      have hdN : d ≤ N := (Nat.le_mul_of_pos_right _ hm).trans (he.trans_le hn₁)
      have hmN : m ≤ N/d := (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm,he])
      refine ⟨⟨d,m⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd,hdN⟩,mem_Icc.mpr ⟨hm,hmN⟩⟩,?_⟩
      change (⟨d*m,(d,m)⟩ : Σ _ : ℕ, ℕ × ℕ) = ⟨n,(d,m)⟩
      rw [he]
    · intro a _
      rfl
  have hInner (n : ℕ) : (∑ a ∈ n.divisorsAntidiagonal, (moebius a.1 : ℝ)) =
      (1 : ArithmeticFunction ℝ) n := by
    rw [← coe_moebius_mul_coe_zeta,ArithmeticFunction.mul_apply]
    apply sum_congr rfl
    intro a ha
    rw [natCoe_apply,zeta_apply_ne (Nat.right_ne_zero_of_mem_divisorsAntidiagonal ha),Nat.cast_one,mul_one]
    rfl
  have hB : (∑ b ∈ B, (moebius b.2.1 : ℝ)*f b.1) = f 1 := by
    dsimp only [B]
    rw [sum_sigma]
    simp_rw [← sum_mul,hInner,ArithmeticFunction.one_apply,ite_mul,one_mul,zero_mul]
    simp [mem_Icc,hN]
  exact (sum_sigma' _ _ _).trans (hPair.trans hB)

private theorem sum_moebius_floor (x : ℝ) (hx : 1 ≤ x) :
    (∑ d ∈ Icc 1 ⌊x⌋₊, (moebius d : ℝ)*(⌊x/(d:ℝ)⌋₊:ℝ)) = 1 := by
  have hN : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  have h := sum_moebius_pairs ⌊x⌋₊ hN (fun _ => 1)
  simpa [Nat.floor_div_natCast,mul_comm] using h

private theorem sum_moebius_harmonic (x : ℝ) (hx : 1 ≤ x) :
    (∑ d ∈ Icc 1 ⌊x⌋₊,
      ((moebius d : ℝ)/(d:ℝ))*(harmonic ⌊x/(d:ℝ)⌋₊ : ℝ)) = 1 := by
  have hN : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  calc
    _ = ∑ d ∈ Icc 1 ⌊x⌋₊, ∑ m ∈ Icc 1 (⌊x⌋₊/d),
        (moebius d : ℝ) * ((d*m:ℕ):ℝ)⁻¹ := by
      apply sum_congr rfl
      intro d _
      rw [Nat.floor_div_natCast,harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum]
      apply sum_congr rfl
      intro m _
      push_cast
      rw [mul_inv_rev,div_eq_mul_inv]
      ring
    _ = _ := by simpa using sum_moebius_pairs ⌊x⌋₊ hN (fun k => (k:ℝ)⁻¹)

private theorem abs_moebius_real_le_one (n : ℕ) : |(moebius n : ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n:=n))

private theorem floor_card_le (x : ℝ) (hx : 0 ≤ x) : ((Icc 1 ⌊x⌋₊).card : ℝ) ≤ x := by
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using Nat.floor_le hx

/-- The unweighted harmonic Möbius sum is uniformly bounded. -/
theorem abs_sum_moebius_div_le {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Icc 1 ⌊x⌋₊, (moebius d : ℝ)/(d:ℝ)| ≤ 2 := by
  let S := Icc 1 ⌊x⌋₊
  let M := ∑ d ∈ S, (moebius d : ℝ)/(d:ℝ)
  let e (d : ℕ) := x/(d:ℝ)-(⌊x/(d:ℝ)⌋₊:ℝ)
  have hx₀ := zero_lt_one.trans_le hx
  have he (d : ℕ) : 0 ≤ e d ∧ e d ≤ 1 := by
    constructor
    · exact sub_nonneg.mpr (Nat.floor_le (div_nonneg hx₀.le (Nat.cast_nonneg _)))
    · have h := Nat.lt_floor_add_one (x/(d:ℝ))
      dsimp only [e]
      linarith only [h]
  have hE : |∑ d ∈ S, (moebius d : ℝ)*e d| ≤ x := calc
    _ ≤ ∑ d ∈ S, |(moebius d : ℝ)*e d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ S, (1:ℝ) := by
      apply sum_le_sum
      intro d _
      rw [abs_mul,abs_of_nonneg (he d).1]
      simpa only [one_mul] using mul_le_mul (abs_moebius_real_le_one d) (he d).2 (he d).1 zero_le_one
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,mul_one]
      exact floor_card_le x hx₀.le
  have hf : x*M-1 = ∑ d ∈ S, (moebius d : ℝ)*e d := by
    rw [← sum_moebius_floor x hx]
    change x*(∑ d ∈ S,(moebius d : ℝ)/(d:ℝ)) -
      (∑ d ∈ S, (moebius d : ℝ)*(⌊x/(d:ℝ)⌋₊:ℝ)) = _
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro d _
    dsimp only [e]
    ring
  have hb : |x*M| ≤ x+1 := calc
    _ = |(x*M-1)+1| := by rw [sub_add_cancel]
    _ ≤ |x*M-1|+|1| := abs_add_le _ _
    _ ≤ _ := by rw [hf,abs_one]; exact add_le_add hE le_rfl
  rw [abs_mul,abs_of_pos hx₀] at hb
  have hmul : x*|M| ≤ x*2 := by linarith only [hb,hx]
  exact (mul_le_mul_iff_left₀ hx₀).mp (by simpa only [mul_comm] using hmul)

private theorem harmonic_floor_log_error {y : ℝ} (hy : 1 ≤ y) :
    |(harmonic ⌊y⌋₊ : ℝ)-Real.log y-Real.eulerMascheroniConstant| ≤ 2/y := by
  let N := ⌊y⌋₊
  have hN : 1 ≤ N := (Nat.one_le_floor_iff y).mpr hy
  have hN₀ : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega : N ≠ 0)
  have hy₀ := zero_lt_one.trans_le hy
  have hlo : (N:ℝ) ≤ y := Nat.floor_le hy₀.le
  have hhi : y < (N:ℝ)+1 := Nat.lt_floor_add_one y
  have h1 : Real.log (N:ℝ) ≤ Real.log y := Real.log_le_log hN₀ hlo
  have h2 : Real.log y ≤ Real.log ((N:ℝ)+1) := Real.log_le_log hy₀ hhi.le
  have h3 : Real.log (N:ℝ) < (harmonic N : ℝ)-Real.eulerMascheroniConstant := by
    have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' N
    simp only [Real.eulerMascheroniSeq',show N ≠ 0 by omega,ite_false] at h
    linarith only [h]
  have h4 : (harmonic N : ℝ)-Real.eulerMascheroniConstant < Real.log ((N:ℝ)+1) := by
    have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant N
    dsimp only [Real.eulerMascheroniSeq] at h
    linarith only [h]
  have hb : Real.log ((N:ℝ)+1)-Real.log (N:ℝ) ≤ (N:ℝ)⁻¹ := by
    have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (N:ℝ)+1) hN₀)
    rw [Real.log_div (by positivity : (N:ℝ)+1 ≠ 0) hN₀.ne',add_div,div_self hN₀.ne',add_sub_cancel_left] at h
    exact h.trans_eq (one_div _)
  have hNy : (N:ℝ)⁻¹ ≤ 2/y := by
    rw [← one_div (N:ℝ)]
    apply (div_le_div_iff₀ hN₀ hy₀).mpr
    have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
    linarith only [hhi,hN']
  apply le_trans _ (hb.trans hNy)
  apply abs_le.mpr
  change _ ≤ (harmonic N : ℝ)-Real.log y-Real.eulerMascheroniConstant ∧ _
  constructor <;> linarith only [h1,h2,h3,h4]

end
end GoldbachMoebiusLog
section
/-!
Finite Möbius cancellation and the Wiener–Ikehara argument for coefficients
1 + μ, from goldbach-proofs, `historical Goldbach source L_twin_primes_unconditional_short.lean`,
Git blob f04bea6b8c5c06b9fe28dc698cdaf5a55e2a6f85, Apache-2.0.
That source credits `L_twin_primes_hard_cutoff.lean`, Git blob
efec7cd55880f73ecf34c278b4ab18c646a9fb0c.
-/

namespace GoldbachGrahamMoebius

open Finset Filter

theorem hc_moebius_aux_mu_littleO_aux_lim :
    Tendsto (fun s : ℂ => (riemannZeta s - 1 / (s - 1)) + (riemannZeta s)⁻¹)
      (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds (Real.eulerMascheroniConstant : ℂ)) := by
  have h1 := tendsto_riemannZeta_sub_one_div
  have h2 : Tendsto (fun s : ℂ => (riemannZeta s)⁻¹)
      (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds 0) := by
    have ha : Tendsto (fun s : ℂ => ((s - 1) * riemannZeta s)⁻¹)
        (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds 1) := by
      simpa using riemannZeta_residue_one.inv₀ one_ne_zero
    have hb : Tendsto (fun s : ℂ => s - 1)
        (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds 0) := by
      have h0 : Tendsto (fun s : ℂ => s - 1) (nhds (1 : ℂ)) (nhds ((1 : ℂ) - 1)) :=
        (continuousAt_id.sub continuousAt_const).tendsto
      simpa using h0.mono_left nhdsWithin_le_nhds
    have hab : Tendsto (fun s : ℂ => (s - 1) * ((s - 1) * riemannZeta s)⁻¹)
        (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) (nhds 0) := by
      simpa using hb.mul ha
    refine hab.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 1 := hs
    have hs1 : (s - 1 : ℂ) ≠ 0 := sub_ne_zero.mpr hs'
    by_cases h0 : riemannZeta s = 0
    · simp [h0]
    · field_simp
  simpa using h1.add h2

theorem hc_moebius_aux_mu_littleO_aux_cont :
    ContinuousOn (Function.update
      (fun s : ℂ => (riemannZeta s - 1 / (s - 1)) + (riemannZeta s)⁻¹) 1
      (Real.eulerMascheroniConstant : ℂ)) {s : ℂ | 1 ≤ s.re} := by
  intro s hs
  have hsre : 1 ≤ s.re := hs
  by_cases hs1 : s = 1
  · subst hs1
    have h : ContinuousAt (Function.update
        (fun t : ℂ => (riemannZeta t - 1 / (t - 1)) + (riemannZeta t)⁻¹) 1
        (Real.eulerMascheroniConstant : ℂ)) 1 := by
      rw [continuousAt_update_same]
      exact hc_moebius_aux_mu_littleO_aux_lim
    exact h.continuousWithinAt
  · have hζ : ContinuousAt riemannZeta s := (differentiableAt_riemannZeta hs1).continuousAt
    have hne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hsre
    have hsub : ContinuousAt (fun t : ℂ => t - 1) s := by fun_prop
    have hdiv : ContinuousAt (fun t : ℂ => (1 : ℂ) / (t - 1)) s := by
      have h : ContinuousAt (fun t : ℂ => (t - 1)⁻¹) s := hsub.inv₀ (sub_ne_zero.mpr hs1)
      simpa [div_eq_mul_inv] using h
    have hcont : ContinuousAt
        (fun t : ℂ => (riemannZeta t - 1 / (t - 1)) + (riemannZeta t)⁻¹) s :=
      (hζ.sub hdiv).add (hζ.inv₀ hne)
    have hG : ContinuousAt (Function.update
        (fun t : ℂ => (riemannZeta t - 1 / (t - 1)) + (riemannZeta t)⁻¹) 1
        (Real.eulerMascheroniConstant : ℂ)) s := by
      refine hcont.congr ?_
      filter_upwards [eventually_ne_nhds hs1] with t ht
      exact (Function.update_of_ne ht (Real.eulerMascheroniConstant : ℂ)
        (fun t : ℂ => (riemannZeta t - 1 / (t - 1)) + (riemannZeta t)⁻¹)).symm
    exact hG.continuousWithinAt

theorem hc_moebius_aux_mu_littleO_aux_LSeries {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => ((1 + (ArithmeticFunction.moebius n : ℝ) : ℝ) : ℂ)) s
      = riemannZeta s + (riemannZeta s)⁻¹ := by
  have hf' : (fun n : ℕ => ((1 + (ArithmeticFunction.moebius n : ℝ) : ℝ) : ℂ))
      = (1 : ℕ → ℂ) + (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) := by
    funext n
    simp only [Pi.add_apply, Pi.one_apply]
    push_cast
    ring
  rw [hf', LSeries_add (LSeriesSummable_one_iff.mpr hs)
    (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs), LSeries_one_eq_riemannZeta hs]
  congr 1
  have hmul := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at hmul
  exact (inv_eq_of_mul_eq_one_right hmul).symm

theorem hc_moebius_aux_mu_littleO_aux_eqOn :
    Set.EqOn (Function.update
      (fun s : ℂ => (riemannZeta s - 1 / (s - 1)) + (riemannZeta s)⁻¹) 1
      (Real.eulerMascheroniConstant : ℂ))
      (fun s : ℂ => LSeries (fun n : ℕ => ((1 + (ArithmeticFunction.moebius n : ℝ) : ℝ) : ℂ)) s
        - (1 : ℝ) / (s - 1))
      {s : ℂ | 1 < s.re} := by
  intro s hs
  have hsre : 1 < s.re := hs
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at hsre
    simp at hsre
  dsimp only
  rw [Function.update_of_ne hs1, hc_moebius_aux_mu_littleO_aux_LSeries hsre]
  push_cast
  ring

theorem hc_moebius_aux_mu_littleO_aux_nonneg (n : ℕ) : (0 : ℝ) ≤ 1 + (ArithmeticFunction.moebius n : ℝ) := by
  have h := ArithmeticFunction.abs_moebius_le_one (n := n)
  have h' : ((|ArithmeticFunction.moebius n| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h
  have h'' : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by simpa [Int.cast_abs] using h'
  linarith [(abs_le.mp h'').1]

theorem hc_moebius_aux_mu_littleO_aux_bound (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 + (ArithmeticFunction.moebius i : ℝ)) ≤ 2 * (n : ℝ) := by
  have hle : ∀ i ∈ Finset.range n, (1 + (ArithmeticFunction.moebius i : ℝ)) ≤ 2 := by
    intro i _
    have h := ArithmeticFunction.abs_moebius_le_one (n := i)
    have h' : ((|ArithmeticFunction.moebius i| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h
    have h'' : |(ArithmeticFunction.moebius i : ℝ)| ≤ 1 := by simpa [Int.cast_abs] using h'
    linarith [(abs_le.mp h'').2]
  calc ∑ i ∈ Finset.range n, (1 + (ArithmeticFunction.moebius i : ℝ))
      ≤ ∑ i ∈ Finset.range n, (2 : ℝ) := Finset.sum_le_sum hle
    _ = 2 * (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

theorem hc_moebius_aux_mu_littleO_aux_sum (N : ℕ) :
    (∑ i ∈ Finset.range (N + 1), (1 + (ArithmeticFunction.moebius i : ℝ)))
      = ((N : ℝ) + 1) + ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) := by
  rw [Finset.sum_add_distrib]
  have h2 : (∑ i ∈ Finset.range (N + 1), (1 : ℝ)) = ((N : ℝ) + 1) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have h3 : (∑ i ∈ Finset.range (N + 1), (ArithmeticFunction.moebius i : ℝ))
      = ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) := by
    rw [Nat.range_succ_eq_Icc_zero]
    have hins : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hins, Finset.sum_insert (by simp)]
    simp
  rw [h2, h3]

theorem hc_moebius_aux_mu_littleO :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ)) / N)
      atTop (nhds 0) := by
  have hWI : Tendsto (fun N : ℕ =>
      (∑ i ∈ Finset.range N, (1 + (ArithmeticFunction.moebius i : ℝ))) / (N : ℝ))
      atTop (nhds 1) :=
    WienerIkehara.tendsto_sum_range_div (f := fun n : ℕ => 1 + (ArithmeticFunction.moebius n : ℝ))
      (C := 2) (A := 1)
      (G := Function.update
        (fun s : ℂ => (riemannZeta s - 1 / (s - 1)) + (riemannZeta s)⁻¹) 1
        (Real.eulerMascheroniConstant : ℂ))
      hc_moebius_aux_mu_littleO_aux_bound hc_moebius_aux_mu_littleO_aux_cont hc_moebius_aux_mu_littleO_aux_eqOn (fun n => hc_moebius_aux_mu_littleO_aux_nonneg n)
  have hcomp : Tendsto (fun N : ℕ =>
      (∑ i ∈ Finset.range (N + 1), (1 + (ArithmeticFunction.moebius i : ℝ))) / ((N : ℝ) + 1))
      atTop (nhds 1) := by
    have h := hWI.comp (tendsto_add_atTop_nat 1)
    refine h.congr' ?_
    filter_upwards with N
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  have hz : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ)) / ((N : ℝ) + 1))
      atTop (nhds 0) := by
    have h3 : Tendsto (fun N : ℕ =>
        (∑ i ∈ Finset.range (N + 1), (1 + (ArithmeticFunction.moebius i : ℝ))) / ((N : ℝ) + 1) - 1)
        atTop (nhds 0) := by
      simpa using hcomp.sub (tendsto_const_nhds (x := (1 : ℝ)))
    refine h3.congr' ?_
    filter_upwards with N
    rw [hc_moebius_aux_mu_littleO_aux_sum]
    have hne : ((N : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  have hratio : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / (N : ℝ)) atTop (nhds 1) := by
    have h : Tendsto (fun N : ℕ => (1 : ℝ) + 1 / (N : ℝ)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
  have hfin : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ)) / ((N : ℝ) + 1)
        * (((N : ℝ) + 1) / (N : ℝ))) atTop (nhds 0) := by
    simpa using hz.mul hratio
  refine hfin.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

lemma hc_moebius_aux_axer_aux_block_fiber_eq (N j : ℕ) (hj : 1 ≤ j) :
    (Finset.Icc 1 N).filter (fun n => N / n = j) =
      Finset.Ioc (N / (j + 1)) (N / j) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hn1, hnN⟩, hdiv⟩
    have hnpos : 0 < n := by omega
    have hspec := (Nat.div_eq_iff hnpos).mp hdiv
    constructor
    · apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos j)).2
      have heq : n * (j + 1) = j * n + n := by ring
      rw [heq]
      omega
    · apply (Nat.le_div_iff_mul_le hj).2
      simpa [Nat.mul_comm] using hspec.1
  · rintro ⟨hlo, hhi⟩
    have hnpos : 0 < n := (Nat.zero_le (N / (j + 1))).trans_lt hlo
    have hnN : n ≤ N := hhi.trans (Nat.div_le_self N j)
    have hmulhi : n * j ≤ N := (Nat.le_div_iff_mul_le hj).mp hhi
    have hmullo : N < n * (j + 1) :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos j)).mp hlo
    refine ⟨⟨by omega, hnN⟩, (Nat.div_eq_iff hnpos).2 ?_⟩
    constructor
    · simpa [Nat.mul_comm] using hmulhi
    · have heq : n * (j + 1) = j * n + n := by ring
      omega

lemma hc_moebius_aux_axer_aux_high_sum_eq_fibers (N K : ℕ) (hK : 2 ≤ K) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 N with N / K < n, f n) =
      ∑ j ∈ Finset.Icc 1 (K - 1),
        ∑ n ∈ Finset.Icc 1 N with N / n = j, f n := by
  symm
  rw [Finset.sum_fiberwise_eq_sum_filter]
  congr 1
  apply Finset.filter_congr
  intro n hn
  have hnIcc := Finset.mem_Icc.mp hn
  have hnpos : 0 < n := by omega
  have hqlo : 1 ≤ N / n := by
    apply (Nat.le_div_iff_mul_le hnpos).2
    simpa using hnIcc.2
  constructor
  · intro hq
    have hq' := Finset.mem_Icc.mp hq
    have hqlt : N / n < K := by omega
    have hmul : N < K * n := (Nat.div_lt_iff_lt_mul hnpos).mp hqlt
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < K)).2
      (by simpa [Nat.mul_comm] using hmul)
  · intro hnhigh
    have hmul : N < n * K :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < K)).mp hnhigh
    have hqlt : N / n < K := (Nat.div_lt_iff_lt_mul hnpos).2
      (by simpa [Nat.mul_comm] using hmul)
    exact Finset.mem_Icc.mpr ⟨hqlo, by omega⟩

lemma hc_moebius_aux_axer_aux_block_prefix (L k : ℕ) :
    (∑ i ∈ Finset.range k, (ArithmeticFunction.moebius (L + 1 + i) : ℝ)) =
      (∑ n ∈ Finset.Icc 1 (L + k), (ArithmeticFunction.moebius n : ℝ)) -
        ∑ n ∈ Finset.Icc 1 L, (ArithmeticFunction.moebius n : ℝ) := by
  have hr := Finset.sum_Ico_eq_sum_range
    (fun n => (ArithmeticFunction.moebius n : ℝ)) (L + 1) (L + 1 + k)
  rw [show L + 1 + k - (L + 1) = k by omega] at hr
  rw [← hr]
  rw [show L + 1 + k = L + k + 1 by omega]
  rw [Finset.Ico_add_one_add_one_eq_Ioc]
  have hIcc : ∀ x : ℕ, Finset.Icc 1 x = Finset.Ioc 0 x := by
    intro x
    simpa using (Finset.Icc_succ_left_eq_Ioc (0 : ℕ) x)
  rw [hIcc (L + k), hIcc L]
  have h := Finset.sum_Ioc_consecutive
    (fun n => (ArithmeticFunction.moebius n : ℝ)) (m := 0) (n := L) (k := L + k)
    (Nat.zero_le L) (Nat.le_add_right L k)
  linarith

lemma hc_moebius_aux_axer_aux_abel_block
    (L U : ℕ) (w : ℕ → ℝ) (A : ℝ)
    (hLU : L < U)
    (hM : ∀ x, L ≤ x → x ≤ U →
      |∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius n : ℝ)| ≤ A)
    (hw0 : 0 ≤ w (L + 1))
    (hw_nonneg : ∀ x, L < x → x ≤ U → 0 ≤ w x)
    (hw1 : w (L + 1) ≤ 1)
    (hwanti : ∀ x y, L < x → x ≤ y → y ≤ U → w y ≤ w x) :
    |∑ n ∈ Finset.Ioc L U,
      (ArithmeticFunction.moebius n : ℝ) * w n| ≤ 2 * A := by
  let g : ℕ → ℝ := fun i => if L + 1 + i ≤ U then w (L + 1 + i) else 0
  have hsum :
      (∑ n ∈ Finset.Ioc L U,
        (ArithmeticFunction.moebius n : ℝ) * w n) =
      ∑ i ∈ Finset.range (U - L),
        (ArithmeticFunction.moebius (L + 1 + i) : ℝ) * g i := by
    rw [← Finset.Ico_add_one_add_one_eq_Ioc]
    rw [Finset.sum_Ico_eq_sum_range]
    rw [show U + 1 - (L + 1) = U - L by omega]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < U - L := Finset.mem_range.mp hi
    have hiu : L + 1 + i ≤ U := by omega
    simp [g, hiu]
  have hA : 0 ≤ A := (abs_nonneg _).trans (hM L le_rfl hLU.le)
  have hprefix : ∀ k ≤ U - L,
      |∑ i ∈ Finset.range k,
        (ArithmeticFunction.moebius (L + 1 + i) : ℝ)| ≤ 2 * A := by
    intro k hk
    rw [hc_moebius_aux_axer_aux_block_prefix]
    have hkU : L + k ≤ U := by omega
    calc
      |(∑ n ∈ Finset.Icc 1 (L + k), (ArithmeticFunction.moebius n : ℝ)) -
          ∑ n ∈ Finset.Icc 1 L, (ArithmeticFunction.moebius n : ℝ)| ≤
          |∑ n ∈ Finset.Icc 1 (L + k), (ArithmeticFunction.moebius n : ℝ)| +
            |∑ n ∈ Finset.Icc 1 L, (ArithmeticFunction.moebius n : ℝ)| :=
        abs_sub _ _
      _ ≤ A + A := add_le_add (hM (L + k) (by omega) hkU) (hM L le_rfl hLU.le)
      _ = 2 * A := by ring
  have hg0 : 0 ≤ g := by
    intro i
    change 0 ≤ g i
    by_cases hiu : L + 1 + i ≤ U
    · simpa [g, hiu] using hw_nonneg (L + 1 + i) (by omega) hiu
    · simp [g, hiu]
  have hg1 : g 0 ≤ 1 := by
    have hzero : L + 1 + 0 ≤ U := by omega
    simpa [g, hzero] using hw1
  have hg : AntitoneOn g (Set.Iio (U - L)) := by
    intro x hx y hy hxy
    have hx' : x < U - L := hx
    have hy' : y < U - L := hy
    have hxu : L + 1 + x ≤ U := by omega
    have hyu : L + 1 + y ≤ U := by omega
    simp only [g, ite_eq_left hxu, ite_eq_left hyu]
    exact hwanti (L + 1 + x) (L + 1 + y) (by omega) (by omega) hyu
  have habel := Finset.abs_sum_mul_le_mul_of_abs_sum_range_le
    (f := fun i => (ArithmeticFunction.moebius (L + 1 + i) : ℝ))
    (g := g) (M := 2 * A) (n := U - L)
    hprefix hg0 hg
  rw [hsum]
  calc
    |∑ i ∈ Finset.range (U - L),
        (ArithmeticFunction.moebius (L + 1 + i) : ℝ) * g i| ≤
        (2 * A) * g 0 := habel
    _ ≤ (2 * A) * 1 := mul_le_mul_of_nonneg_left hg1 (by positivity)
    _ = 2 * A := by ring

lemma hc_moebius_aux_axer_aux_weight_bounds (N j n : ℕ) (hj : 1 ≤ j)
    (hlo : N / (j + 1) < n) (hhi : n ≤ N / j) :
    0 ≤ (N : ℝ) / n - j ∧ (N : ℝ) / n - j ≤ 1 := by
  have hnpos : 0 < n := (Nat.zero_le (N / (j + 1))).trans_lt hlo
  have hnRpos : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hmulhiNat : n * j ≤ N := (Nat.le_div_iff_mul_le hj).mp hhi
  have hmulloNat : N < n * (j + 1) :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos j)).mp hlo
  have hmulhi : (n : ℝ) * j ≤ N := by exact_mod_cast hmulhiNat
  have hmullo : (N : ℝ) < (n : ℝ) * ((j + 1 : ℕ) : ℝ) := by
    exact_mod_cast hmulloNat
  constructor
  · apply sub_nonneg.mpr
    apply (le_div_iff₀ hnRpos).2
    simpa [mul_comm] using hmulhi
  · have hdivlt : (N : ℝ) / n < (j : ℝ) + 1 := by
      apply (div_lt_iff₀ hnRpos).2
      simpa [mul_comm] using hmullo
    linarith

lemma hc_moebius_aux_axer_aux_weight_anti (N j : ℕ) {m n : ℕ}
    (hlo : N / (j + 1) < m) (hmn : m ≤ n) (hhi : n ≤ N / j) :
    (N : ℝ) / n - j ≤ (N : ℝ) / m - j := by
  have hmpos : 0 < m := (Nat.zero_le (N / (j + 1))).trans_lt hlo
  have hmRpos : 0 < (m : ℝ) := by exact_mod_cast hmpos
  have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hdiv : (N : ℝ) / n ≤ (N : ℝ) / m :=
    div_le_div_of_nonneg_left (by positivity) hmRpos hmnR
  linarith

lemma hc_moebius_aux_axer_aux_divisor_identity (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N,
        (ArithmeticFunction.moebius n : ℝ) * ((N / n : ℕ) : ℝ) = 1 := by
  have h := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum
    (ArithmeticFunction.moebius : ArithmeticFunction ℝ) N
  rw [ArithmeticFunction.coe_moebius_mul_coe_zeta] at h
  rw [← Finset.Icc_succ_left_eq_Ioc] at h
  norm_num at h
  simpa [ArithmeticFunction.one_apply, hN] using h.symm

lemma hc_moebius_aux_axer_aux_block_div_eq (N j n : ℕ) (hj : 1 ≤ j)
    (hlo : N / (j + 1) < n) (hhi : n ≤ N / j) :
    N / n = j := by
  have hnpos : 0 < n := (Nat.zero_le (N / (j + 1))).trans_lt hlo
  have hmulhi : n * j ≤ N := (Nat.le_div_iff_mul_le hj).mp hhi
  have hmullo : N < n * (j + 1) :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos j)).mp hlo
  apply (Nat.div_eq_iff hnpos).2
  constructor
  · simpa [Nat.mul_comm] using hmulhi
  · have heq : n * (j + 1) = j * n + n := by ring
    omega

lemma hc_moebius_aux_axer_aux_frac_bounds (N n : ℕ) (hn : 1 ≤ n) :
    0 ≤ (N : ℝ) / n - ((N / n : ℕ) : ℝ) ∧
      (N : ℝ) / n - ((N / n : ℕ) : ℝ) < 1 := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hx : 0 ≤ (N : ℝ) / n := div_nonneg (by positivity) hnpos.le
  have hfloor : ((N / n : ℕ) : ℝ) = ⌊(N : ℝ) / n⌋₊ := by
    rw [Nat.floor_div_eq_div]
  constructor
  · apply sub_nonneg.mpr
    rw [hfloor]
    exact Nat.floor_le hx
  · rw [hfloor]
    have := Nat.lt_floor_add_one ((N : ℝ) / n)
    linarith

lemma hc_moebius_aux_axer_aux_term_abs_le_one (N n : ℕ) (hn : 1 ≤ n) :
    |(ArithmeticFunction.moebius n : ℝ) *
      ((N : ℝ) / n - ((N / n : ℕ) : ℝ))| ≤ 1 := by
  have hmu : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    have hi := ArithmeticFunction.abs_moebius_le_one (n := n)
    have hiR : ((|ArithmeticFunction.moebius n| : ℤ) : ℝ) ≤ 1 := by
      exact_mod_cast hi
    simpa only [Int.cast_abs] using hiR
  have hfrac := hc_moebius_aux_axer_aux_frac_bounds N n hn
  rw [abs_mul, abs_of_nonneg hfrac.1]
  calc
    |(ArithmeticFunction.moebius n : ℝ)| *
        ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) ≤
        1 * ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hmu hfrac.1
    _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hfrac.2.le (by norm_num)
    _ = 1 := by ring

lemma hc_moebius_aux_axer_aux_finite_estimate
    (N K N₀ : ℕ) (η : ℝ)
    (hK : 2 ≤ K) (hη : 0 ≤ η) (hN : 1 ≤ N) (hKN : K * N₀ ≤ N)
    (hM : ∀ x, N₀ ≤ x →
      |∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius n : ℝ)| ≤ η * x) :
    |(Finset.Icc 1 N).sum
        (fun n => (ArithmeticFunction.moebius n : ℝ) / n)| ≤
      1 / (N : ℝ) + 1 / (K : ℝ) + 2 * (K : ℝ) * η := by
  let R : ℝ := ∑ n ∈ Finset.Icc 1 N,
    (ArithmeticFunction.moebius n : ℝ) *
      ((N : ℝ) / n - ((N / n : ℕ) : ℝ))
  let low : ℝ := ∑ n ∈ Finset.Icc 1 N with n ≤ N / K,
    (ArithmeticFunction.moebius n : ℝ) *
      ((N : ℝ) / n - ((N / n : ℕ) : ℝ))
  let high : ℝ := ∑ n ∈ Finset.Icc 1 N with N / K < n,
    (ArithmeticFunction.moebius n : ℝ) *
      ((N : ℝ) / n - ((N / n : ℕ) : ℝ))
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hKpos : 0 < K := by omega
  have hKrealpos : 0 < (K : ℝ) := by exact_mod_cast hKpos
  have hNS :
      (N : ℝ) * (Finset.Icc 1 N).sum
        (fun n => (ArithmeticFunction.moebius n : ℝ) / n) = 1 + R := by
    dsimp only [R]
    calc
      (N : ℝ) * (Finset.Icc 1 N).sum
          (fun n => (ArithmeticFunction.moebius n : ℝ) / n) =
          ∑ n ∈ Finset.Icc 1 N,
            (N : ℝ) * ((ArithmeticFunction.moebius n : ℝ) / n) := by
        rw [Finset.mul_sum]
      _ = ∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.moebius n : ℝ) * ((N : ℝ) / n) := by
        apply Finset.sum_congr rfl
        intro n hn
        simp only [div_eq_mul_inv]
        ring
      _ = (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.moebius n : ℝ) * ((N / n : ℕ) : ℝ)) +
          ∑ n ∈ Finset.Icc 1 N,
            (ArithmeticFunction.moebius n : ℝ) *
              ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro n hn
        ring
      _ = 1 + ∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.moebius n : ℝ) *
            ((N : ℝ) / n - ((N / n : ℕ) : ℝ)) := by
        rw [hc_moebius_aux_axer_aux_divisor_identity N hN]
  have hS :
      (Finset.Icc 1 N).sum (fun n => (ArithmeticFunction.moebius n : ℝ) / n) =
        1 / (N : ℝ) + R / (N : ℝ) := by
    calc
      (Finset.Icc 1 N).sum (fun n => (ArithmeticFunction.moebius n : ℝ) / n) =
          (1 + R) / (N : ℝ) := (eq_div_iff hNpos.ne').2
            (by simpa [mul_comm] using hNS)
      _ = 1 / (N : ℝ) + R / (N : ℝ) := by ring
  have hsplit : R = low + high := by
    dsimp only [R, low, high]
    have hs := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N)
      (fun n => n ≤ N / K)
      (fun n => (ArithmeticFunction.moebius n : ℝ) *
        ((N : ℝ) / n - ((N / n : ℕ) : ℝ)))
    simpa only [not_le] using hs.symm
  have hlowcard :
      Finset.card ((Finset.Icc 1 N).filter (fun n => n ≤ N / K)) ≤ N / K := by
    calc
      Finset.card ((Finset.Icc 1 N).filter (fun n => n ≤ N / K)) ≤
          Finset.card (Finset.Icc 1 (N / K)) := by
        apply Finset.card_le_card
        intro n hn
        have hn' := Finset.mem_filter.mp hn
        have hbase := Finset.mem_Icc.mp hn'.1
        exact Finset.mem_Icc.mpr ⟨hbase.1, hn'.2⟩
      _ = N / K := by simp
  have hlow : |low| ≤ ((N / K : ℕ) : ℝ) := by
    dsimp only [low]
    calc
      |∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≤ N / K),
          (ArithmeticFunction.moebius n : ℝ) *
            ((N : ℝ) / n - ((N / n : ℕ) : ℝ))| ≤
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≤ N / K),
            |(ArithmeticFunction.moebius n : ℝ) *
              ((N : ℝ) / n - ((N / n : ℕ) : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≤ N / K), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        exact hc_moebius_aux_axer_aux_term_abs_le_one N n (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      _ = (Finset.card ((Finset.Icc 1 N).filter (fun n => n ≤ N / K)) : ℝ) := by simp
      _ ≤ ((N / K : ℕ) : ℝ) := by exact_mod_cast hlowcard
  have hinner : ∀ j ∈ Finset.Icc 1 (K - 1),
      |∑ n ∈ Finset.Icc 1 N with N / n = j,
        (ArithmeticFunction.moebius n : ℝ) *
          ((N : ℝ) / n - ((N / n : ℕ) : ℝ))| ≤ 2 * η * (N : ℝ) := by
    intro j hjmem
    have hj : 1 ≤ j := (Finset.mem_Icc.mp hjmem).1
    rw [hc_moebius_aux_axer_aux_block_fiber_eq N j hj]
    let L := N / (j + 1)
    let U := N / j
    have heq :
        (∑ n ∈ Finset.Ioc L U,
          (ArithmeticFunction.moebius n : ℝ) *
            ((N : ℝ) / n - ((N / n : ℕ) : ℝ))) =
        ∑ n ∈ Finset.Ioc L U,
          (ArithmeticFunction.moebius n : ℝ) * ((N : ℝ) / n - j) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn' := Finset.mem_Ioc.mp hn
      rw [hc_moebius_aux_axer_aux_block_div_eq N j n hj hn'.1 hn'.2]
    rw [heq]
    by_cases hLU : L < U
    · have hjhi : j ≤ K - 1 := (Finset.mem_Icc.mp hjmem).2
      have hden : j + 1 ≤ K := by omega
      have hdivK : N / K ≤ N / (j + 1) := by
        apply (Nat.le_div_iff_mul_le (Nat.succ_pos j)).2
        have hmul := Nat.mul_le_mul_right (N / K) hden
        have hbase := Nat.mul_div_le N K
        have hmul' : (N / K) * (j + 1) ≤ (N / K) * K := by
          simpa [Nat.mul_comm] using hmul
        exact hmul'.trans (by simpa [Nat.mul_comm] using hbase)
      have hN₀div : N₀ ≤ N / K := by
        apply (Nat.le_div_iff_mul_le hKpos).2
        simpa [Nat.mul_comm] using hKN
      have hblockM : ∀ x, L ≤ x → x ≤ U →
          |∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius n : ℝ)| ≤
            η * (N : ℝ) := by
        intro x hxL hxU
        have hxN₀ : N₀ ≤ x := hN₀div.trans (hdivK.trans (by simpa [L] using hxL))
        have hxN : x ≤ N := by
          exact hxU.trans (by simpa [U] using Nat.div_le_self N j)
        calc
          |∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius n : ℝ)| ≤
              η * (x : ℝ) := hM x hxN₀
          _ ≤ η * (N : ℝ) := by
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hxN) hη
      have hw := hc_moebius_aux_axer_aux_weight_bounds N j (L + 1) hj (by omega) (by omega)
      have hbound := hc_moebius_aux_axer_aux_abel_block L U (fun n => (N : ℝ) / n - j) (η * (N : ℝ))
        hLU hblockM hw.1
        (fun x hx hxU => (hc_moebius_aux_axer_aux_weight_bounds N j x hj (by simpa [L] using hx)
          (by simpa [U] using hxU)).1)
        hw.2
        (fun x y hx hxy hy => hc_moebius_aux_axer_aux_weight_anti N j (by simpa [L] using hx) hxy
          (by simpa [U] using hy))
      simpa [mul_assoc] using hbound
    · have hUL : U ≤ L := Nat.le_of_not_gt hLU
      rw [Finset.Ioc_eq_empty_of_le hUL, Finset.sum_empty, abs_zero]
      positivity
  have hhigh : |high| ≤ 2 * (K : ℝ) * η * (N : ℝ) := by
    dsimp only [high]
    rw [hc_moebius_aux_axer_aux_high_sum_eq_fibers N K hK]
    calc
      |∑ j ∈ Finset.Icc 1 (K - 1),
          ∑ n ∈ Finset.Icc 1 N with N / n = j,
            (ArithmeticFunction.moebius n : ℝ) *
              ((N : ℝ) / n - ((N / n : ℕ) : ℝ))| ≤
          ∑ j ∈ Finset.Icc 1 (K - 1),
            |∑ n ∈ Finset.Icc 1 N with N / n = j,
              (ArithmeticFunction.moebius n : ℝ) *
                ((N : ℝ) / n - ((N / n : ℕ) : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 (K - 1), 2 * η * (N : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hinner j hj
      _ = ((K - 1 : ℕ) : ℝ) * (2 * η * (N : ℝ)) := by simp
      _ ≤ (K : ℝ) * (2 * η * (N : ℝ)) := by
        gcongr
        exact_mod_cast (by omega : K - 1 ≤ K)
      _ = 2 * (K : ℝ) * η * (N : ℝ) := by ring
  have hR : |R| ≤ ((N / K : ℕ) : ℝ) + 2 * (K : ℝ) * η * (N : ℝ) := by
    rw [hsplit]
    calc
      |low + high| ≤ |low| + |high| := abs_add_le _ _
      _ ≤ ((N / K : ℕ) : ℝ) + 2 * (K : ℝ) * η * (N : ℝ) := add_le_add hlow hhigh
  have hfloorNat : (N / K) * K ≤ N := by
    simpa [Nat.mul_comm] using Nat.mul_div_le N K
  have hfloorReal : ((N / K : ℕ) : ℝ) * (K : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hfloorNat
  have hlowNorm :
      ((N / K : ℕ) : ℝ) / (N : ℝ) ≤ 1 / (K : ℝ) := by
    apply (div_le_div_iff₀ hNpos hKrealpos).2
    simpa using hfloorReal
  rw [hS]
  calc
    |1 / (N : ℝ) + R / (N : ℝ)| ≤
        |1 / (N : ℝ)| + |R / (N : ℝ)| := abs_add_le _ _
    _ = 1 / (N : ℝ) + |R| / (N : ℝ) := by
      rw [abs_of_nonneg (by positivity), abs_div, abs_of_nonneg hNpos.le]
    _ ≤ 1 / (N : ℝ) +
        (((N / K : ℕ) : ℝ) + 2 * (K : ℝ) * η * (N : ℝ)) / (N : ℝ) := by
      gcongr
    _ = 1 / (N : ℝ) + ((N / K : ℕ) : ℝ) / (N : ℝ) +
        2 * (K : ℝ) * η := by
      field_simp [hNpos.ne']
      <;> ring
    _ ≤ 1 / (N : ℝ) + 1 / (K : ℝ) + 2 * (K : ℝ) * η := by
      gcongr

lemma hc_moebius_aux_axer_aux_mertens_eventual_bound
    (h : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ)) / N)
      atTop (nhds 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ x, N₀ ≤ x →
      |∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius n : ℝ)| ≤ η * x := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h η hη)
  refine ⟨max N 1, le_max_right _ _, ?_⟩
  intro x hx
  have hxN : N ≤ x := (le_max_left N 1).trans hx
  have hx1 : 1 ≤ x := (le_max_right N 1).trans hx
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hdist := hN x hxN
  have hdiv : |∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.moebius n : ℝ)| /
      (x : ℝ) < η := by
    simpa [Real.dist_eq] using hdist
  exact ((div_lt_iff₀ hxpos).mp hdiv).le

theorem hc_moebius_aux_axer
    (h : Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ)) / N)
      atTop (nhds 0)) :
    Tendsto (fun N : ℕ => (Finset.Icc 1 N).sum (fun n => (ArithmeticFunction.moebius n : ℝ)/n))
      atTop (nhds 0) := by
  refine Metric.tendsto_atTop.2 ?_
  intro δ hδ
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (3 / δ)
  let K := K₀ + 2
  have hK : 2 ≤ K := by dsimp [K]; omega
  have hKpos : 0 < K := by omega
  have hKrealpos : 0 < (K : ℝ) := by exact_mod_cast hKpos
  have hKgt : 3 / δ < (K : ℝ) := by
    exact hK₀.trans (by dsimp [K]; norm_num)
  have hthree : 3 < δ * (K : ℝ) := by
    simpa [mul_comm] using (div_lt_iff₀ hδ).mp hKgt
  have hKrecip : 1 / (K : ℝ) < δ / 3 := by
    apply (div_lt_iff₀ hKrealpos).2
    nlinarith
  let η : ℝ := δ / (12 * (K : ℝ))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N₀, hN₀, hM⟩ := hc_moebius_aux_axer_aux_mertens_eventual_bound h hη
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (6 / δ)
  let B := max (K * N₀) N₁
  refine ⟨B, ?_⟩
  intro N hN
  have hKN : K * N₀ ≤ N := (le_max_left (K * N₀) N₁).trans hN
  have hNN₁ : N₁ ≤ N := (le_max_right (K * N₀) N₁).trans hN
  have hN1 : 1 ≤ N := by
    have : 1 ≤ K * N₀ := Nat.le_trans hN₀ (Nat.le_mul_of_pos_left N₀ hKpos)
    exact this.trans hKN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN₁N : (N₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNN₁
  have hNgt : 6 / δ < (N : ℝ) := hN₁.trans_le hN₁N
  have hsix : 6 < δ * (N : ℝ) := by
    simpa [mul_comm] using (div_lt_iff₀ hδ).mp hNgt
  have hNrecip : 1 / (N : ℝ) < δ / 6 := by
    apply (div_lt_iff₀ hNpos).2
    nlinarith
  have hconst : 2 * (K : ℝ) * η = δ / 6 := by
    dsimp [η]
    field_simp [hKrealpos.ne']
    <;> ring
  have hest := hc_moebius_aux_axer_aux_finite_estimate N K N₀ η hK hη.le hN1 hKN hM
  rw [Real.dist_eq, sub_zero]
  exact hest.trans_lt (by rw [hconst]; nlinarith)

end GoldbachGrahamMoebius
end

section


namespace GoldbachMoebiusLog

open Finset Filter ArithmeticFunction GoldbachGrahamMoebius
open scoped ArithmeticFunction.Moebius

noncomputable section

def logMoebiusSum (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, ((moebius n:ℝ)/(n:ℝ))*Real.log (x/(n:ℝ))

private def harmonicError (N n : ℕ) : ℝ :=
  (harmonic (N/n):ℝ)-Real.log ((N:ℝ)/(n:ℝ))-Real.eulerMascheroniConstant

private def harmonicErrorSum (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, ((moebius n:ℝ)/(n:ℝ))*harmonicError N n

private theorem harmonicError_abs_mul_le {N n : ℕ} (hn : 1 ≤ n) (hN : n ≤ N) :
    |((moebius n:ℝ)/(n:ℝ))*harmonicError N n| ≤ 2/(N:ℝ) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_one.trans_le hn
  have hN0 : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_one.trans_le (hn.trans hN)
  have hnR : (n:ℝ) ≤ N := by exact_mod_cast hN
  have hy : 1 ≤ (N:ℝ)/(n:ℝ) := (le_div_iff₀ hn0).mpr (by simpa using hnR)
  have he := harmonic_floor_log_error hy
  rw [Nat.floor_div_eq_div] at he
  rw [abs_mul,abs_div,abs_of_pos hn0]
  calc
    _ ≤ (1/(n:ℝ))*(2/((N:ℝ)/(n:ℝ))) :=
      mul_le_mul (div_le_div_of_nonneg_right (abs_moebius_real_le_one n) hn0.le) he
        (abs_nonneg _) (by positivity)
    _ = _ := by field_simp [hn0.ne',hN0.ne']

private theorem normalized_moebius_block_le {N a b : ℕ} (hN : 0 < N) {η C : ℝ} (hη : 0 ≤ η)
    (hC : 0 < C) (w : ℕ→ℝ)
    (hM : ∀ n, a ≤ n → n ≤ b → |∑ i∈Icc 1 n,(moebius i:ℝ)| ≤ η*(N:ℝ))
    (hw : ∀ n, a < n → n ≤ b → 0 ≤ w n ∧ w n ≤ C)
    (hA : ∀ i j, a < i → i ≤ j → j ≤ b → w j ≤ w i) :
    |(∑ n ∈ Ioc a b, (moebius n:ℝ)*w n)/(N:ℝ)| ≤ 2*η*C := by
  by_cases hab : a < b
  · have hNext : a+1 ≤ b := hab
    have hA' := hc_moebius_aux_axer_aux_abel_block a b (fun n => w n/C) (η*(N:ℝ)) hab hM
      (div_nonneg ((hw _ (Nat.lt_succ_self a) hNext).1) hC.le)
      (fun n ha hb => div_nonneg (hw n ha hb).1 hC.le)
      ((div_le_one hC).mpr ((hw _ (Nat.lt_succ_self a) hNext).2))
      (fun i j hai hij hjb => div_le_div_of_nonneg_right (hA i j hai hij hjb) hC.le)
    have he : (∑ n∈Ioc a b,(moebius n:ℝ)*(w n/C))=(∑ n∈Ioc a b,(moebius n:ℝ)*w n)/C := by
      rw [sum_div]
      apply sum_congr rfl
      intro n _
      rw [mul_div_assoc]
    have hNR : (0:ℝ) < N := by exact_mod_cast hN
    rw [he,abs_div,abs_of_pos hC] at hA'
    rw [abs_div,abs_of_pos hNR]
    have hsum := (div_le_iff₀ hC).mp hA'
    apply (div_le_iff₀ hNR).mpr
    convert hsum using 1 <;> ring
  · simp [Ioc_eq_empty hab, mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hη) hC.le]

private theorem harmonicError_fiber_le {N K j : ℕ} (hN : 0 < N) (hK : 2 ≤ K) (hj : j∈Icc 1 (K-1))
    {η : ℝ} (hη : 0 ≤ η)
    (hM : ∀ n, N/K ≤ n → n ≤ N → |∑ i∈Icc 1 n,(moebius i:ℝ)| ≤ η*(N:ℝ)) :
    |∑ n ∈ (Icc 1 N).filter (fun n => N/n=j), ((moebius n:ℝ)/(n:ℝ))*harmonicError N n| ≤
      2*η*((K:ℝ) * |(harmonic j:ℝ)-Real.eulerMascheroniConstant|+(K:ℝ)^2) := by
  have hj₁ := (mem_Icc.mp hj).1
  have hjK : j+1 ≤ K := by have := (mem_Icc.mp hj).2; omega
  let A := N/(j+1)
  let B := N/j
  let u (n : ℕ) := (N:ℝ)/(n:ℝ)
  let v (n : ℕ) := u n*Real.log (u n)
  let γ := Real.eulerMascheroniConstant
  have hK0 : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have hM' (n : ℕ) (hnA : A ≤ n) (hnB : n ≤ B) :
      |∑ i∈Icc 1 n,(moebius i:ℝ)| ≤ η*(N:ℝ) := by
    apply hM n ((Nat.div_le_div_left hjK (Nat.succ_pos j)).trans hnA)
    exact hnB.trans (Nat.div_le_self _ _)
  have hu (n : ℕ) (ha : A < n) (hb : n ≤ B) : 1 ≤ u n ∧ u n ≤ K := by
    obtain ⟨hlo,hhi⟩ := hc_moebius_aux_axer_aux_weight_bounds N j n hj₁ ha hb
    have hjR₁ : (1:ℝ) ≤ j := by exact_mod_cast hj₁
    have hjRK : (j:ℝ)+1 ≤ K := by exact_mod_cast hjK
    constructor <;> dsimp only [u] <;> linarith only [hlo,hhi,hjR₁,hjRK]
  have hU (n m : ℕ) (hn : A < n) (hnm : n ≤ m) (_ : m ≤ B) : u m ≤ u n := by
    have hnR : (0:ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn)
    exact div_le_div_of_nonneg_left hNR.le hnR (by exact_mod_cast hnm)
  have hUbound := normalized_moebius_block_le hN hη hK0 u hM'
    (fun n ha hb => ⟨zero_le_one.trans (hu n ha hb).1,(hu n ha hb).2⟩) hU
  have hVbound : |(∑ n∈Ioc A B,(moebius n:ℝ)*v n)/(N:ℝ)| ≤ 2*η*(K:ℝ)^2 := by
    refine normalized_moebius_block_le hN hη (sq_pos_of_pos hK0) v hM' ?_ ?_
    · intro n ha hb
      obtain ⟨h₁,h₂⟩ := hu n ha hb
      have h₃ : Real.log (u n) ≤ K :=
        (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h₁)).trans ((sub_le_self _ zero_le_one).trans h₂)
      have h₄ := Real.log_nonneg h₁
      exact ⟨mul_nonneg (zero_le_one.trans h₁) h₄, by
        simpa only [v,pow_two] using mul_le_mul h₂ h₃ h₄ hK0.le⟩
    · intro n m ha hnm hb
      have h := hU n m ha hnm hb
      have h₁ := (hu m (ha.trans_le hnm) hb).1
      exact mul_le_mul h (Real.log_le_log (zero_lt_one.trans_le h₁) h)
        (Real.log_nonneg h₁) (zero_le_one.trans (h₁.trans h))
  rw [hc_moebius_aux_axer_aux_block_fiber_eq N j hj₁]
  change |∑ n∈Ioc A B,((moebius n:ℝ)/(n:ℝ))*harmonicError N n| ≤ _
  have hEq : (∑ n∈Ioc A B,((moebius n:ℝ)/(n:ℝ))*harmonicError N n) =
      ((harmonic j:ℝ)-γ)*((∑ n∈Ioc A B,(moebius n:ℝ)*u n)/(N:ℝ))-
        (∑ n∈Ioc A B,(moebius n:ℝ)*v n)/(N:ℝ) := by
    simp_rw [sum_div,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro n hn
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hn
    have hdiv := hc_moebius_aux_axer_aux_block_div_eq N j n hj₁ ha hb
    dsimp only [harmonicError,u,v,γ]
    rw [hdiv]
    field_simp [hNR.ne',show (n:ℝ)≠0 by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt ha))]
    ring
  rw [hEq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  calc
    _ ≤ |(harmonic j:ℝ)-γ| * (2*η*(K:ℝ))+2*η*(K:ℝ)^2 :=
      (add_le_add) (mul_le_mul_of_nonneg_left hUbound (abs_nonneg _)) hVbound
    _ = _ := by ring

private theorem harmonicErrorSum_tendsto_zero : Tendsto harmonicErrorSum atTop (nhds 0) := by
  refine Metric.tendsto_atTop.2 ?_
  intro δ hδ
  obtain ⟨K₀,hK₀⟩ := exists_nat_gt (4/δ)
  let K := K₀+2
  have hK : 2 ≤ K := by dsimp [K]; omega
  have hK0 : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hKlarge : 4/δ < (K:ℝ) := hK₀.trans (by dsimp [K]; norm_num)
  have hSmall : 2/(K:ℝ)<δ/2 := by
    apply (div_lt_iff₀ hK0).2
    nlinarith only [(div_lt_iff₀ hδ).mp hKlarge]
  let D : ℝ := ∑ j∈ Icc 1 (K-1), ((K:ℝ) * |(harmonic j:ℝ)-Real.eulerMascheroniConstant|+(K:ℝ)^2)
  have hD : 0 ≤ D := by
    dsimp only [D]
    apply Finset.sum_nonneg
    intro j _
    positivity
  let η := δ/(4*(D+1))
  have hη : 0<η := by dsimp [η]; positivity
  obtain ⟨N₀,hN₀,hM⟩ := hc_moebius_aux_axer_aux_mertens_eventual_bound hc_moebius_aux_mu_littleO hη
  refine ⟨K*N₀,fun N hN => ?_⟩
  have hKM : N₀ ≤ N/K := (Nat.le_div_iff_mul_le (by omega : 0 < K)).2 (by simpa [Nat.mul_comm] using hN)
  have hNpos : 0 < N := (Nat.mul_pos (by omega) (Nat.zero_lt_one.trans_le hN₀)).trans_le hN
  have hNR : (0:ℝ) < N := by exact_mod_cast hNpos
  let F (n : ℕ) := ((moebius n:ℝ)/(n:ℝ))*harmonicError N n
  let S := Icc 1 N
  have hM' (m : ℕ) (h₁ : N/K ≤ m) (h₂ : m ≤ N) : |∑ n∈Icc 1 m,(moebius n:ℝ)| ≤ η*(N:ℝ) :=
    (hM m (hKM.trans h₁)).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h₂) hη.le)
  have hLow : |∑ n∈S.filter (fun n => n ≤ N/K),F n| ≤ 2/(K:ℝ) := by
    have hSet : S.filter (fun n => n ≤ N/K)=Icc 1 (N/K) := by
      ext n
      simp only [S,mem_filter,mem_Icc]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans (Nat.div_le_self _ _)⟩,h.2⟩⟩
    rw [hSet]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _∈Icc 1 (N/K), (2:ℝ)/(N:ℝ) :=
        sum_le_sum fun n hn => harmonicError_abs_mul_le (mem_Icc.mp hn).1
          ((mem_Icc.mp hn).2.trans (Nat.div_le_self _ _))
      _ = ((N/K:ℕ):ℝ)*(2/(N:ℝ)) := by
        simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
      _ ≤ _ := by
        have hh : ((N/K:ℕ):ℝ)*(K:ℝ) ≤ N := by exact_mod_cast Nat.div_mul_le_self N K
        apply (le_div_iff₀ hK0).mpr
        rw [show ((N/K:ℕ):ℝ)*(2/(N:ℝ))*(K:ℝ)=(((N/K:ℕ):ℝ)*(K:ℝ))*(2/(N:ℝ)) by ring]
        exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (mul_div_cancel₀ _ hNR.ne')
  have hHigh : |∑ n∈S.filter (fun n => N/K < n),F n| ≤ 2*η*D := by
    rw [hc_moebius_aux_axer_aux_high_sum_eq_fibers N K hK F]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ Icc 1 (K-1), (2*η)*((K:ℝ) * |(harmonic j:ℝ)-Real.eulerMascheroniConstant|+(K:ℝ)^2) :=
        sum_le_sum fun j hj => harmonicError_fiber_le hNpos hK hj hη.le hM'
      _ = _ := by simp only [D,Finset.mul_sum]
  have hEq : harmonicErrorSum N = (∑ n∈S.filter (fun n => n ≤ N/K),F n)+
      (∑ n∈S.filter (fun n => N/K < n),F n) := by
    simpa only [harmonicErrorSum,S,F,not_le] using
      (sum_filter_add_sum_filter_not S (fun n => n ≤ N/K) F).symm
  have hTiny : 2*η*D ≤ δ/2 := by
    dsimp only [η]
    have hDen : 0 < D+1 := by positivity
    calc
      _ = (δ/2*D)/(D+1) := by field_simp [hDen.ne']; ring
      _ ≤ _ := (div_le_iff₀ hDen).mpr (by nlinarith only [hδ])
  rw [Real.dist_eq,sub_zero,hEq]
  exact ((abs_add_le _ _).trans (add_le_add hLow hHigh)).trans_lt (by linarith only [hSmall,hTiny])

/-- Qualitative PNT suffices for the nonshifted logarithmic Möbius sum. -/
theorem tendsto_logMoebiusSum_one_nat : Tendsto (fun N : ℕ => logMoebiusSum N) atTop (nhds 1) := by
  let M (N : ℕ) := ∑ n∈Icc 1 N,(moebius n:ℝ)/(n:ℝ)
  have hM : Tendsto M atTop (nhds 0) := hc_moebius_aux_axer hc_moebius_aux_mu_littleO
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub
    ((tendsto_const_nhds (x:=Real.eulerMascheroniConstant)).mul hM |>.add harmonicErrorSum_tendsto_zero)
  simp only [mul_zero,add_zero,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  have hId := sum_moebius_harmonic (N:ℝ) (by exact_mod_cast hN)
  simp only [Nat.floor_natCast,Nat.floor_div_eq_div] at hId
  have hsum : logMoebiusSum N+Real.eulerMascheroniConstant*M N+harmonicErrorSum N=1 := by
    rw [logMoebiusSum,Nat.floor_natCast,harmonicErrorSum]
    dsimp only [M]
    rw [mul_sum,←sum_add_distrib,←sum_add_distrib,←hId]
    apply sum_congr rfl
    intro n _
    dsimp only [harmonicError]
    ring
  linarith only [hsum]

/-- The real-cutoff form used by the scaled sieve Laplace argument. -/
theorem tendsto_logMoebiusSum_one : Tendsto logMoebiusSum atTop (nhds 1) := by
  have hN : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hF := tendsto_logMoebiusSum_one_nat.comp hN
  have he : Tendsto (fun x : ℝ => logMoebiusSum x-logMoebiusSum (⌊x⌋₊:ℕ)) atTop (nhds 0) := by
    have hInv := (tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) 2).comp hN
    apply squeeze_zero_norm' ?_ hInv
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    let N := ⌊x⌋₊
    have hN₁ : 1 ≤ N := Nat.le_floor hx
    have hNpos : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_one.trans_le hN₁
    have hNx : (N:ℝ) ≤ x := Nat.floor_le (zero_le_one.trans hx)
    have heq : logMoebiusSum x-logMoebiusSum (N:ℕ) =
        Real.log (x/(N:ℝ))*(∑ n∈Icc 1 N,(moebius n:ℝ)/(n:ℝ)) := by
      rw [logMoebiusSum,logMoebiusSum,Nat.floor_natCast]
      change (∑ n∈Icc 1 N,((moebius n:ℝ)/(n:ℝ))*Real.log (x/(n:ℝ))) - _ = _
      rw [←sum_sub_distrib,mul_sum]
      apply sum_congr rfl
      intro n hn
      have hn0 : (0:ℝ) < n := by exact_mod_cast (Nat.zero_lt_one.trans_le (mem_Icc.mp hn).1)
      rw [Real.log_div (by positivity : x≠0) hn0.ne',Real.log_div hNpos.ne' hn0.ne',
        Real.log_div (by positivity : x≠0) hNpos.ne']
      ring
    rw [Function.comp_apply,Real.norm_eq_abs,heq,abs_mul,abs_of_nonneg (Real.log_nonneg (by
      exact (one_le_div hNpos).2 hNx))]
    have hlog : Real.log (x/(N:ℝ)) ≤ 1/(N:ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos (zero_lt_one.trans_le hx) hNpos)
      apply h.trans
      have hxx : x ≤ (N:ℝ)+1 := (Nat.lt_floor_add_one x).le
      have hb := div_le_div_of_nonneg_right hxx hNpos.le
      rw [add_div,div_self hNpos.ne'] at hb
      linarith only [hb]
    have hM := abs_sum_moebius_div_le (x:=(N:ℝ)) (by exact_mod_cast hN₁)
    simp only [Nat.floor_natCast] at hM
    exact (mul_le_mul hlog hM (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h := he.add hF
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using h

end
end GoldbachMoebiusLog
end
end KMSource

/- SPDX-License-Identifier: Apache-2.0
Extracted from Conjectures.Goldbach.AlpogeAquilaHingeMobiusTotientPowerSaving.
We retain the convolution estimates and their general hypotheses, omit the final
restricted range and use the local factors in the companion argument. -/
namespace KMSource

namespace AquilaHinge

/-- The correction Euler coefficient at a positive prime power. The
factor is geometric after its first term. -/
noncomputable def correction (excluded : Bool) (p : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => (if excluded then (p : ℝ)⁻¹ else (p : ℝ)⁻¹ - ((p : ℝ) - 1)⁻¹) *
      ((p : ℝ)⁻¹)^j

noncomputable def kernel (p : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => -((p : ℝ)⁻¹)
  | _ + 2 => 0

/-- Convolution with the two nonzero coefficients of the local Möbius
factor recovers the coprime Möbius–totient factor at exponent one,
and cancels identically at higher exponents. -/
theorem primePower (excluded : Bool) (p : ℕ) (j : ℕ) :
    correction excluded p (j+1) + kernel p 1 * correction excluded p j =
      if j = 0 ∧ excluded = false then -((p : ℝ)-1)⁻¹ else 0 := by
  cases j with
  | zero => cases excluded <;> simp [correction,kernel]; ring
  | succ j => simp only [correction,kernel,Nat.succ_ne_zero,false_and,ite_false,pow_succ]; ring

/-- For a general geometric correction attached to an ordinary prime,
its local mass is the factor in the twin-prime Euler product. -/
theorem unexcluded_mass {p : ℕ} (hp : 1 < p) :
    1 + ((p : ℝ)⁻¹ - ((p : ℝ)-1)⁻¹) / (1-(p : ℝ)⁻¹) =
      1 - 1 / ((p : ℝ)-1)^2 := by
  have h : (1:ℝ) < p := by exact_mod_cast hp
  have hp0 : (p:ℝ) ≠ 0 := by linarith
  have hm0 : (p:ℝ)-1 ≠ 0 := by linarith
  have hd : 1-(p:ℝ)⁻¹ ≠ 0 := by
    intro he
    have he' : (p:ℝ) * (1-(p:ℝ)⁻¹) = 0 := by rw [he,mul_zero]
    rw [mul_sub,mul_one,mul_inv_cancel₀ hp0] at he'
    exact hm0 he'
  field_simp
  ring

theorem excluded_mass {p : ℕ} (hp : 1 < p) :
    1 + (p : ℝ)⁻¹ / (1-(p : ℝ)⁻¹) = (p:ℝ) / ((p:ℝ)-1) := by
  have h : (1:ℝ) < p := by exact_mod_cast hp
  have hp0 : (p:ℝ) ≠ 0 := by linarith
  have hm0 : (p:ℝ)-1 ≠ 0 := by linarith
  have hd : 1-(p:ℝ)⁻¹ ≠ 0 := by
    intro he
    have he' : (p:ℝ) * (1-(p:ℝ)⁻¹) = 0 := by rw [he,mul_zero]
    rw [mul_sub,mul_one,mul_inv_cancel₀ hp0] at he'
    exact hm0 he'
  field_simp
  ring

theorem oddPrime_ratio {p : ℕ} (hp : 2 < p) :
    (((p : ℝ) / ((p : ℝ)-1))) / (1 - 1/((p : ℝ)-1)^2) =
      ((p : ℝ)-1)/((p : ℝ)-2) := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  have hp0 : (p:ℝ) ≠ 0 := by linarith
  have h1 : (p:ℝ)-1 ≠ 0 := by linarith
  have h2 : (p:ℝ)-2 ≠ 0 := by linarith
  have h3 : 1 - 1 / ((p:ℝ)-1)^2 ≠ 0 := by
    intro he
    have hh : ((p:ℝ)-1)^2 = 1 := by
      have hh' : 1 / ((p:ℝ)-1)^2 = 1 := by linarith only [he]
      exact by simpa using ((div_eq_iff (pow_ne_zero 2 h1)).mp hh').symm
    nlinarith [sq_nonneg ((p:ℝ)-2)]
  apply (div_eq_iff h3).2
  field_simp [h1,h2]
  ring

end AquilaHinge

open scoped BigOperators

namespace AquilaHinge
open ArithmeticFunction

noncomputable def mobiusKernel : ArithmeticFunction ℝ where
  toFun n := (moebius n : ℝ) / (n : ℝ)
  map_zero' := by simp

noncomputable def sievedCoefficient (N : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n.Coprime N then (moebius n : ℝ)/(n.totient : ℝ) else 0
  map_zero' := by simp

noncomputable def correctionSequence (N : ℕ) : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else n.factorization.prod
    (fun p k => correction (decide (p ∣ N)) p k)
  map_zero' := by simp

theorem correctionSequence_apply_prime_pow (N p k : ℕ) (hp : p.Prime) :
    correctionSequence N (p^k) = correction (decide (p ∣ N)) p k := by
  change (if p^k = 0 then 0 else (p^k).factorization.prod _) = _
  rw [ite_eq_right (pow_ne_zero _ hp.ne_zero), hp.factorization_pow, Finsupp.prod_single_index]
  rfl

theorem correctionSequence_mult (N : ℕ) : (correctionSequence N).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [correctionSequence], ?_⟩
  intro m n hm hn hcop
  change (if m*n = 0 then 0 else (m*n).factorization.prod _) =
    (if m = 0 then 0 else m.factorization.prod _) * (if n = 0 then 0 else n.factorization.prod _)
  rw [ite_eq_right (mul_ne_zero hm hn), ite_eq_right hm, ite_eq_right hn, Nat.factorization_mul_of_coprime hcop,
    Finsupp.prod_add_index_of_disjoint hcop.disjoint_primeFactors]

theorem mobiusKernel_mult : mobiusKernel.IsMultiplicative := by
  refine ⟨by simp [mobiusKernel], ?_⟩
  intro m n hcop
  change (moebius (m*n) : ℝ) / ((m*n : ℕ) : ℝ) = _
  rw [isMultiplicative_moebius.map_mul_of_coprime hcop, Int.cast_mul, Nat.cast_mul, mul_div_mul_comm]
  rfl

theorem sievedCoefficient_mult (N : ℕ) : (sievedCoefficient N).IsMultiplicative := by
  refine ⟨by simp [sievedCoefficient], ?_⟩
  intro m n hcop
  change (if (m*n).Coprime N then (moebius (m*n) : ℝ)/((m*n).totient : ℝ) else 0) =
    (if m.Coprime N then (moebius m : ℝ)/(m.totient : ℝ) else 0) *
    (if n.Coprime N then (moebius n : ℝ)/(n.totient : ℝ) else 0)
  by_cases hm : m.Coprime N
  · by_cases hn : n.Coprime N
    · have hmn : (m*n).Coprime N := Nat.coprime_mul_iff_left.mpr ⟨hm, hn⟩
      simp only [ite_eq_left hmn, ite_eq_left hm, ite_eq_left hn]
      rw [isMultiplicative_moebius.map_mul_of_coprime hcop, Int.cast_mul, Nat.totient_mul hcop,
        Nat.cast_mul, mul_div_mul_comm]
    · have hmn : ¬ (m*n).Coprime N := fun h => hn (Nat.coprime_mul_iff_left.mp h).2
      simp only [ite_eq_right hmn, ite_eq_right hn, mul_zero]
  · have hmn : ¬ (m*n).Coprime N := fun h => hm (Nat.coprime_mul_iff_left.mp h).1
    simp only [ite_eq_right hmn, ite_eq_right hm, zero_mul]

private theorem mobiusKernel_apply_prime_pow {p k : ℕ} (hp : p.Prime) :
    mobiusKernel (p^k) = kernel p k := by
  rcases k with _ | _ | k
  · simp [mobiusKernel, kernel]
  · simp [mobiusKernel, kernel, moebius_apply_prime hp, neg_div, one_div]
  · simp [mobiusKernel, kernel, moebius_apply_prime_pow hp (by omega : k+2 ≠ 0),
      show k+2 ≠ 1 by omega]

theorem correctionConvolution (N : ℕ) : mobiusKernel * correctionSequence N = sievedCoefficient N := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (mobiusKernel_mult.mul (correctionSequence_mult N)) _ (sievedCoefficient_mult N)).mpr
  intro p k hp
  cases k with
  | zero =>
    simp only [pow_zero]
    exact (mobiusKernel_mult.mul (correctionSequence_mult N)).map_one.trans
      (sievedCoefficient_mult N).map_one.symm
  | succ j =>
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (fun d e => mobiusKernel d * correctionSequence N e), Nat.sum_divisors_prime_pow hp]
    rw [Finset.sum_range_succ']
    have hsingle : (∑ r ∈ Finset.range (j+1),
        mobiusKernel (p^(r+1)) * correctionSequence N (p^(j+1)/p^(r+1))) =
        mobiusKernel p * correctionSequence N (p^j) := by
      rw [Finset.sum_eq_single 0]
      · simp only [zero_add, pow_one]
        rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
      · intro r _ hr
        rw [mobiusKernel_apply_prime_pow hp, show r+1 = (r-1)+2 by omega]
        simp [kernel]
      · simp
    have hb : mobiusKernel p = kernel p 1 := by
      simpa only [pow_one] using (mobiusKernel_apply_prime_pow (k := 1) hp)
    rw [hsingle, pow_zero, Nat.div_one, mobiusKernel_mult.map_one, one_mul, hb,
      correctionSequence_apply_prime_pow _ _ _ hp, correctionSequence_apply_prime_pow _ _ _ hp]
    rw [add_comm, primePower]
    have hcop : (p^(j+1)).Coprime N ↔ ¬ p ∣ N :=
      (Nat.coprime_pow_left_iff (Nat.succ_pos _) _ _).trans hp.coprime_iff_not_dvd
    by_cases hd : p ∣ N
    · simp [sievedCoefficient, hcop, hd]
    · cases j with
      | zero =>
        have hR : ((p-1:ℕ):ℝ) = (p:ℝ)-1 := Nat.cast_sub hp.one_le
        simp [sievedCoefficient, hd, hp.coprime_iff_not_dvd, Nat.totient_prime hp, hR,
          moebius_apply_prime hp, neg_div, one_div]
      | succ j =>
        simp [sievedCoefficient, hd, hcop, moebius_apply_prime_pow hp (by omega : j+1+1 ≠ 0)]

end AquilaHinge

open scoped BigOperators

namespace AquilaHinge

private noncomputable def firstCorrection (b : Bool) (p : ℕ) : ℝ :=
  if b then (p:ℝ)⁻¹ else (p:ℝ)⁻¹ - ((p:ℝ)-1)⁻¹

theorem correctionHasSum (b : Bool) {p : ℕ} (hp : 1 < p) :
    HasSum (correction b p) (1 + firstCorrection b p / (1-(p:ℝ)⁻¹)) := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := zero_lt_one.trans hp'
  have hq : ‖(p:ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp0.le), inv_lt_one_iff₀]
    exact Or.inr hp'
  have h := (hasSum_geometric_of_norm_lt_one hq).mul_left (firstCorrection b p)
  have h' : HasSum (fun k : ℕ => correction b p (k+1))
      (firstCorrection b p * (1-(p:ℝ)⁻¹)⁻¹) := h
  have hh := (hasSum_nat_add_iff (f := correction b p) 1).1 h'
  simpa [Finset.sum_range_one, correction, div_eq_mul_inv, add_comm] using hh

theorem correctionAbsHasSum (b : Bool) {p : ℕ} (hp : 1 < p) (β : ℝ) (hβ : β < 1) :
    HasSum (fun k : ℕ => |correction b p k| * ((p:ℝ)^k)^β)
      (1 + |firstCorrection b p| * (p:ℝ)^β / (1-(p:ℝ)^(β-1))) := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := zero_lt_one.trans hp'
  have hq : ‖(p:ℝ)^(β-1)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hp0.le _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp' (sub_neg.mpr hβ)
  let w (k : ℕ) := |correction b p k| * ((p:ℝ)^k)^β
  have heq (k : ℕ) :
      w (k+1) = (|firstCorrection b p| * (p:ℝ)^β)*((p:ℝ)^(β-1))^k := by
    change |firstCorrection b p * ((p:ℝ)⁻¹)^k| * ((p:ℝ)^(k+1))^β = _
    rw [abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hp0.le) _), pow_succ,
      Real.mul_rpow (pow_nonneg hp0.le _) hp0.le, ← Real.rpow_natCast_mul hp0.le,
      ← Real.rpow_natCast ((p:ℝ)⁻¹) k, ← Real.rpow_natCast ((p:ℝ)^(β-1)) k,
      ← Real.rpow_neg_one (p:ℝ), ← Real.rpow_mul hp0.le, ← Real.rpow_mul hp0.le]
    rw [show (β-1)*(k:ℝ) = (k:ℝ)*β+((-1:ℝ)*(k:ℝ)) by ring, Real.rpow_add hp0]
    ring
  have h := (hasSum_geometric_of_norm_lt_one hq).mul_left
    (|firstCorrection b p| * (p:ℝ)^β)
  have h' : HasSum (fun k : ℕ => w (k+1))
      ((|firstCorrection b p| * (p:ℝ)^β) * (1-(p:ℝ)^(β-1))⁻¹) := by
    simpa only [heq] using h
  have hh := (hasSum_nat_add_iff (f := w) 1).1 h'
  simpa [w, Finset.sum_range_one, correction, div_eq_mul_inv, add_comm] using hh

end AquilaHinge

open scoped BigOperators

namespace AquilaHinge

private theorem summableOfPrimeProduct (w : ℕ → ℝ) (B : ℝ)
    (h0 : w 0 = 0) (hnonneg : ∀ n, 0 ≤ w n) (h1 : w 1 = 1)
    (hmul : ∀ {m n}, m.Coprime n → w (m*n) = w m*w n)
    (hlocal : ∀ {p}, p.Prime → Summable (fun k : ℕ => w (p^k)))
    (hprod : ∀ s : Finset ℕ, (∏ p ∈ s.filter Nat.Prime, ∑' k : ℕ, w (p^k)) ≤ B) :
    Summable w ∧ (∑' n : ℕ, w n) ≤ B := by
  have hs (t : Finset ℕ) : ∑ n ∈ t, w n ≤ B := by
    classical
    let t₀ := t.erase 0
    let s := t₀.biUnion Nat.primeFactors
    have hfac (n : t₀) : (n:ℕ) ∈ Nat.factoredNumbers s := by
      have hmem := Finset.mem_erase.mp n.property
      refine Nat.mem_factoredNumbers.mpr ⟨hmem.1, ?_⟩
      intro p hp
      apply Finset.mem_biUnion.mpr
      exact ⟨n, n.property, by simpa using hp⟩
    let e : t₀ ↪ Nat.factoredNumbers s :=
      ⟨fun n => ⟨n, hfac n⟩, fun _ _ h => Subtype.ext (congrArg (fun n : Nat.factoredNumbers s => (n:ℕ)) h)⟩
    have hh := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
      h1 hmul (fun hp => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)] using hlocal hp)
      s
    have he : (∑ n ∈ t, w n) = (∑ n ∈ t₀, w n) := by
      apply (Finset.sum_subset (Finset.erase_subset 0 t) _).symm
      intro n hn ht
      have h : n = 0 := by
        by_contra hn0
        exact ht (Finset.mem_erase.mpr ⟨hn0, hn⟩)
      simpa only [h] using h0
    calc
      _ = ∑ n ∈ t₀.attach.map e, w (n:ℕ) := by
        rw [he, Finset.sum_map]
        exact (Finset.sum_attach t₀ w).symm
      _ ≤ ∑' n : Nat.factoredNumbers s, w n :=
        Summable.sum_le_tsum (t₀.attach.map e) (fun n _ => hnonneg n) hh.2.summable
      _ ≤ _ := hh.2.tsum_eq.trans_le (hprod s)
  exact ⟨summable_of_sum_le hnonneg hs, (summable_of_sum_le hnonneg hs).tsum_le_of_sum_le hs⟩

end AquilaHinge

namespace AquilaHinge

open scoped BigOperators

noncomputable def excludedWeight (δ : ℝ) (p : ℕ) : ℝ :=
  (1 - (p:ℝ)^(-δ))⁻¹

theorem excludedWeight_ge_one {δ : ℝ} (hδ : 0 < δ) {p : ℕ} (hp : 1 < p) :
    1 ≤ excludedWeight δ p := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hlt : (p:ℝ)^(-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp' (neg_lt_zero.mpr hδ)
  unfold excludedWeight
  rw [one_le_inv₀ (sub_pos.mpr hlt)]
  linarith [Real.rpow_nonneg (Nat.cast_nonneg p) (-δ)]

/-- The product over excluded primes grows more slowly than any fixed
positive power of the modulus. The small-prime contribution is fixed. -/
theorem excludedProduct (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∏ p ∈ N.primeFactors, excludedWeight δ p ≤ C*(N:ℝ)^η := by
  classical
  obtain ⟨P,hP⟩ := exists_nat_gt (max ((2:ℝ)^(1/δ)) ((2:ℝ)^(1/η)))
  let C : ℝ := ∏ p ∈ (Finset.range P).filter Nat.Prime, excludedWeight δ p
  have hC : 0 < C := by
    unfold C
    refine Finset.prod_pos fun p hp => lt_of_lt_of_le zero_lt_one ?_
    exact excludedWeight_ge_one hδ (Finset.mem_filter.mp hp).2.one_lt
  refine ⟨C,hC,?_⟩
  intro N hN
  have hlarge (p : ℕ) (hp : P ≤ p) : excludedWeight δ p ≤ (p:ℝ)^η := by
    have hp' : (P:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
    have h₂δ : (2:ℝ)^(1/δ) ≤ p := (le_max_left _ _).trans (hP.le.trans hp')
    have h₂η : (2:ℝ)^(1/η) ≤ p := (le_max_right _ _).trans (hP.le.trans hp')
    have hl (v : ℝ) (hv : 0 < v) (hv' : (2:ℝ)^(1/v) ≤ p) : (2:ℝ) ≤ (p:ℝ)^v := by
      have hx := Real.rpow_le_rpow (by positivity : 0 ≤ (2:ℝ)^(1/v)) hv' hv.le
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), one_div, inv_mul_cancel₀ hv.ne',
        Real.rpow_one] at hx
      exact hx
    have hh := hl δ hδ h₂δ
    have hpow : (p:ℝ)^(-δ) ≤ 1/2 := by
      rw [Real.rpow_neg (Nat.cast_nonneg p), ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hh
    have hD : 0 < 1 - (p:ℝ)^(-δ) := by linarith
    have hinv : excludedWeight δ p ≤ 2 := by
      unfold excludedWeight
      rw [← one_div]
      exact (div_le_iff₀ hD).2 (by linarith)
    exact hinv.trans (hl η hη h₂η)
  let S := N.primeFactors.filter (fun p => p < P)
  let T := N.primeFactors.filter (fun p => ¬ p < P)
  have hsmall : (∏ p ∈ S, excludedWeight δ p) ≤ C := by
    apply Finset.prod_le_prod_of_subset_of_one_le₀
    · intro p hp
      obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl,Nat.prime_of_mem_primeFactors hm⟩
    · intro p hp
      exact zero_le_one.trans (excludedWeight_ge_one hδ
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt)
    · intro p hp _
      exact excludedWeight_ge_one hδ (Finset.mem_filter.mp hp).2.one_lt
  have hratio : (∏ p ∈ T, excludedWeight δ p) ≤ ∏ p ∈ T, (p:ℝ)^η := by
    apply Finset.prod_le_prod₀
    · intro p hp
      exact zero_le_one.trans (excludedWeight_ge_one hδ
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt)
    · intro p hp
      exact hlarge p (Nat.le_of_not_gt (Finset.mem_filter.mp hp).2)
  have hprod : (∏ p ∈ T, p) ≤ N := by
    apply Nat.le_of_dvd (by omega)
    exact (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd N)
  have hpower : (∏ p ∈ T, (p:ℝ)^η) ≤ (N:ℝ)^η := by
    rw [Real.finsetProd_rpow T (fun n => (n:ℝ)) (fun n _ => Nat.cast_nonneg n) η, ← Nat.cast_prod]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hprod) hη.le
  calc
    _ = (∏ p ∈ S, excludedWeight δ p)*(∏ p ∈ T, excludedWeight δ p) :=
      (Finset.prod_filter_mul_prod_filter_not N.primeFactors
        (fun p => p < P) (excludedWeight δ)).symm
    _ ≤ C*(N:ℝ)^η := by
      apply mul_le_mul hsmall (hratio.trans hpower) _ hC.le
      refine Finset.prod_nonneg fun p hp => ?_
      exact zero_le_one.trans (excludedWeight_ge_one hδ
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt)

end AquilaHinge

namespace AquilaHinge

open scoped BigOperators

noncomputable def ordinaryExtra (β : ℝ) (p : ℕ) : ℝ :=
  (p:ℝ)^β / ((p:ℝ)*((p:ℝ)-1)*(1-(p:ℝ)^(β-1)))

theorem ordinaryWeight (β : ℝ) (hβ : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset ℕ, (∀ p ∈ S, 2 ≤ p) →
      ∏ p ∈ S, (1 + ordinaryExtra β p) ≤ C := by
  let a : ℝ := 1 - (2:ℝ)^(β-1)
  have ha : 0 < a := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hterm (p : ℕ) (hp : 2 ≤ p) :
      0 ≤ ordinaryExtra β p ∧ ordinaryExtra β p ≤ (2/a)*(p:ℝ)^(β-2) := by
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
    have hp0 : (0:ℝ) < p := by linarith
    have hr : (p:ℝ)^(β-1) ≤ (2:ℝ)^(β-1) := by
      rw [show β-1 = -(1-β) by ring, Real.rpow_neg hp0.le, Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
      exact (inv_le_inv₀ (Real.rpow_pos_of_pos hp0 _) (Real.rpow_pos_of_pos (by norm_num) _)).2
        (Real.rpow_le_rpow (by norm_num) hp' (by linarith))
    have hgap : a ≤ 1-(p:ℝ)^(β-1) := by unfold a; linarith
    have hmid : (p:ℝ)/2 ≤ (p:ℝ)-1 := by linarith
    have hpos : 0 < 1-(p:ℝ)^(β-1) := ha.trans_le hgap
    have hpp : 0 < (p:ℝ)-1 := by linarith
    have hden : (p:ℝ)^2 * a/2 ≤ (p:ℝ)*((p:ℝ)-1)*(1-(p:ℝ)^(β-1)) := by
      calc
        _ = ((p:ℝ)*((p:ℝ)/2))*a := by ring
        _ ≤ (p:ℝ)*((p:ℝ)-1)*(1-(p:ℝ)^(β-1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmid hp0.le) hgap ha.le (mul_nonneg hp0.le hpp.le)
    constructor
    · unfold ordinaryExtra
      positivity
    · unfold ordinaryExtra
      have hh := div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg p) β)
        (show 0 < (p:ℝ)^2*a/2 by positivity) hden
      apply hh.trans_eq
      rw [Real.rpow_sub hp0]
      norm_num
      field_simp
  have hs : Summable (fun p : ℕ => (2/a)*(p:ℝ)^(β-2)) := by
    have h := Real.summable_nat_rpow_inv.mpr (show 1 < 2-β by linarith)
    refine (h.mul_left (2/a)).congr ?_
    intro n
    rw [show β-2 = -(2-β) by ring, Real.rpow_neg (Nat.cast_nonneg n)]
  let K := ∑' p : ℕ, (2/a)*(p:ℝ)^(β-2)
  refine ⟨Real.exp K, Real.exp_pos _,?_⟩
  intro S hS
  let u := fun n : ℕ => (2/a)*(n:ℝ)^(β-2)
  have hnon (n : ℕ) : 0 ≤ u n := by unfold u; positivity
  calc
    _ ≤ ∏ n ∈ S, (1 + u n) := by
      refine Finset.prod_le_prod₀ (fun n hn => ?_) (fun n hn => ?_)
      · linarith [(hterm n (hS n hn)).1]
      · exact add_le_add_right (hterm n (hS n hn)).2 1
    _ ≤ Real.exp (∑ n ∈ S, u n) := Real.prod_one_add_le_exp_sum S hnon
    _ ≤ _ := Real.exp_le_exp.mpr (hs.sum_le_tsum S (fun n _ => hnon n))

end AquilaHinge

namespace AquilaHinge
open scoped BigOperators

noncomputable def weightedCorrection (N : ℕ) (β : ℝ) (n : ℕ) : ℝ :=
  |correctionSequence N n| * (n:ℝ)^β

private theorem weightedPrimeHasSum (N p : ℕ) (hp : p.Prime) (β : ℝ) (hβ : β < 1) :
    HasSum (fun k : ℕ => weightedCorrection N β (p^k))
      (if p ∣ N then excludedWeight (1-β) p else 1 + ordinaryExtra β p) := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ) < p := zero_lt_one.trans hp'
  have hp1 : 0 < (p:ℝ)-1 := sub_pos.mpr hp'
  have hq : 0 < 1-(p:ℝ)^(β-1) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg hp' (sub_neg.mpr hβ))
  simp only [weightedCorrection, correctionSequence_apply_prime_pow N p _ hp, Nat.cast_pow]
  convert correctionAbsHasSum (decide (p ∣ N)) hp.one_lt β hβ using 1
  by_cases hd : p ∣ N
  · rw [ite_eq_left hd, excludedWeight, show -(1-β) = β-1 by ring]
    simp only [firstCorrection, decide_eq_true_eq, hd, ite_true,
      abs_of_nonneg (inv_nonneg.mpr hp0.le)]
    have he : (p:ℝ)⁻¹ * (p:ℝ)^β = (p:ℝ)^(β-1) := by
      rw [← Real.rpow_neg_one (p:ℝ), ← Real.rpow_add hp0, show (-1:ℝ)+β=β-1 by ring]
    rw [he]
    field_simp
    ring
  · rw [ite_eq_right hd, ordinaryExtra]
    simp only [firstCorrection, decide_eq_true_eq, hd, ite_false]
    have he : (p:ℝ)⁻¹ - ((p:ℝ)-1)⁻¹ = -(1/((p:ℝ)*((p:ℝ)-1))) := by
      field_simp
      ring
    rw [he, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (1:ℝ)/((p:ℝ)*((p:ℝ)-1)))]
    field_simp

theorem weightedCorrectionBound (β η : ℝ) (hβ : β < 1) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      Summable (weightedCorrection N β) ∧ (∑' n : ℕ, weightedCorrection N β n) ≤ C*(N:ℝ)^η := by
  classical
  have hδ : 0 < 1-β := sub_pos.mpr hβ
  obtain ⟨C₁, hC₁, hn⟩ := excludedProduct (1-β) η hδ hη
  obtain ⟨C₂, hC₂, hp⟩ := ordinaryWeight β hβ
  refine ⟨C₁*C₂, mul_pos hC₁ hC₂, fun N hN => ?_⟩
  have hw0 : weightedCorrection N β 0 = 0 := by simp [weightedCorrection]
  have hw : ∀ n, 0 ≤ weightedCorrection N β n := fun n =>
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hw1 : weightedCorrection N β 1 = 1 := by
    simp [weightedCorrection, (correctionSequence_mult N).map_one]
  apply summableOfPrimeProduct _ _ hw0 hw hw1
  · intro m n h
    simp only [weightedCorrection, (correctionSequence_mult N).map_mul_of_coprime h, abs_mul,
      Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring
  · exact fun hp => (weightedPrimeHasSum N _ hp β hβ).summable
  · intro S
    let T := S.filter Nat.Prime
    let E := T.filter (fun p => p ∣ N)
    let O := T.filter (fun p => ¬p ∣ N)
    let v (p : ℕ) := ∑' k : ℕ, weightedCorrection N β (p^k)
    have he : E ⊆ N.primeFactors := by
      intro p h
      obtain ⟨hp, hd⟩ := Finset.mem_filter.mp h
      exact Nat.mem_primeFactors.mpr
        ⟨(Finset.mem_filter.mp hp).2, hd, Nat.ne_zero_of_lt hN⟩
    have hE : ∏ p ∈ E, v p ≤ C₁*(N:ℝ)^η := by
      have hE' : (∏ p ∈ E, v p) = ∏ p ∈ E, excludedWeight (1-β) p := by
        apply Finset.prod_congr rfl
        intro p hp
        dsimp only [v]
        rw [(weightedPrimeHasSum N p (Nat.prime_of_mem_primeFactors (he hp)) β hβ).tsum_eq,
          ite_eq_left (Finset.mem_filter.mp hp).2]
      rw [hE']
      refine (Finset.prod_le_prod_of_subset_of_one_le₀ he ?_ ?_).trans (hn _ hN)
      · exact fun p hp => zero_le_one.trans
          (excludedWeight_ge_one hδ (Nat.prime_of_mem_primeFactors (he hp)).one_lt)
      · exact fun p hp _ => excludedWeight_ge_one hδ (Nat.prime_of_mem_primeFactors hp).one_lt
    have hO : ∏ p ∈ O, v p ≤ C₂ := by
      have ho (p : ℕ) (h : p ∈ O) : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
      have hO' : (∏ p ∈ O, v p) = ∏ p ∈ O, (1 + ordinaryExtra β p) := by
        apply Finset.prod_congr rfl
        intro p h
        dsimp only [v]
        rw [(weightedPrimeHasSum N p (ho p h) β hβ).tsum_eq,
          ite_eq_right (Finset.mem_filter.mp h).2]
      rw [hO']
      exact hp _ (fun p h => (ho p h).two_le)
    change ∏ p ∈ T, v p ≤ _
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun p => p ∣ N) v]
    change (∏ p ∈ E, v p) * (∏ p ∈ O, v p) ≤ _
    have hnon : 0 ≤ ∏ p ∈ O, v p := Finset.prod_nonneg (fun _ _ => tsum_nonneg fun _ => hw _)
    calc
      _ ≤ (C₁*(N:ℝ)^η)*C₂ := mul_le_mul hE hO hnon (by positivity)
      _ = _ := by ring

end AquilaHinge


namespace AquilaHinge
open scoped BigOperators

noncomputable def ordinaryMass (p : Nat.Primes) : ℝ :=
  if 2 < p.1 then 1 - 1/((p.1:ℝ)-1)^2 else 1

noncomputable def singular (N : ℕ) : ℝ :=
  2 * (∏' p : Nat.Primes, ordinaryMass p) *
    ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)

private theorem ordinaryMassMultipliable : Multipliable ordinaryMass := by
  let e (p : Nat.Primes) : ℝ := if 2 < p.1 then -(1/((p.1:ℝ)-1)^2) else 0
  have hmajor : Summable (fun p : Nat.Primes => 4*(p.1:ℝ)^(-2:ℝ)) := by
    have h : Summable (fun n : ℕ => (n:ℝ)^(-2:ℝ)) := Real.summable_nat_rpow.mpr (by norm_num)
    exact (h.comp_injective Subtype.val_injective).mul_left _
  have hs : Summable (fun p => |e p|) := by
    refine hmajor.of_nonneg_of_le (fun _ => abs_nonneg _) ?_
    intro p
    have hp : (2:ℝ) ≤ p.1 := by exact_mod_cast p.2.two_le
    have hp0 : 0 < (p.1:ℝ) := by linarith
    unfold e
    split_ifs
    · rw [abs_neg, abs_of_nonneg (by positivity), Real.rpow_neg hp0.le, Real.rpow_two]
      have hy : (0:ℝ) < ((p.1:ℝ)-1)^2 := by positivity [show (1:ℝ) < p.1 by linarith]
      rw [← div_eq_mul_inv]
      apply (div_le_div_iff₀ hy (sq_pos_of_pos hp0)).2
      have h := mul_le_mul_of_nonneg_left (show (p.1:ℝ) ≤ 2*((p.1:ℝ)-1) by linarith [hp])
        (show (0:ℝ) ≤ (p.1:ℝ) + 2*((p.1:ℝ)-1) by linarith [hp])
      nlinarith only [h]
    · simp
  have hsm : Summable e := (show Summable (fun p => ‖e p‖) by
    simpa only [Real.norm_eq_abs] using hs).of_norm
  convert Real.multipliable_one_add_of_summable hsm using 1
  ext p
  by_cases hp : 2 < p.1 <;> simp [ordinaryMass, e, hp, sub_eq_add_neg]

theorem correctionMass (N : ℕ) (hN : 1 ≤ N) (hEven : Even N)
    (habs : Summable (fun n : ℕ => |correctionSequence N n|)) :
    (∑' n : ℕ, correctionSequence N n) = singular N := by
  classical
  let P := N.primeFactors.filter (fun p => 2 < p)
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  let e : P ↪ Nat.Primes := ⟨fun p => ⟨p, Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp p.2).1⟩,
    fun _ _ h => Subtype.ext (congrArg (fun p : Nat.Primes => p.1) h)⟩
  let T := P.attach.map e
  let A (p : Nat.Primes) := ordinaryMass p
  let B (p : Nat.Primes) : ℝ := if p = p₂ then 2 else 1
  let C (p : Nat.Primes) : ℝ := if 2 < p.1 ∧ p.1 ∣ N then ((p.1:ℝ)-1)/((p.1:ℝ)-2) else 1
  have hCfin (p : Nat.Primes) (hp : p ∉ T) : C p = 1 := by
    apply ite_eq_right
    intro h
    have hm : p.1 ∈ P := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨p.2, h.2, Nat.ne_zero_of_lt hN⟩, h.1⟩
    exact hp (Finset.mem_map.mpr ⟨⟨p.1,hm⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
  have hC : Multipliable C := multipliable_of_ne_finset_one hCfin
  have hB : Multipliable B := multipliable_of_ne_finset_one (s := {p₂})
    (fun p hp => by simpa [B] using (show p ≠ p₂ by simpa using hp))
  have hA : Multipliable A := ordinaryMassMultipliable
  have hvalue (p : Nat.Primes) : (∑' k : ℕ, correctionSequence N (p.1^k)) = B p * A p * C p := by
    simp only [correctionSequence_apply_prime_pow N p.1 _ p.2]
    rw [(correctionHasSum (decide (p.1 ∣ N)) p.2.one_lt).tsum_eq]
    by_cases hp : p = p₂
    · subst p
      have hd : 2 ∣ N := even_iff_two_dvd.mp hEven
      simp only [p₂, hd, decide_true, firstCorrection, ite_true, B, A, C, ordinaryMass,
        lt_self_iff_false, false_and, ite_false]
      norm_num; rfl
    · have hp' : 2 < p.1 := by
        have h : p.1 ≠ 2 := fun he => hp (Subtype.ext he)
        exact lt_of_le_of_ne p.2.two_le h.symm
      by_cases hd : p.1 ∣ N
      · simp only [B, A, C, hp, hp', hd, true_and, ite_false, ite_true, one_mul,
          ordinaryMass, firstCorrection, decide_true]
        rw [excluded_mass p.2.one_lt]
        have h := oddPrime_ratio hp'
        have hR : (2:ℝ) < p.1 := by exact_mod_cast hp'
        have hA0 : (1:ℝ) - 1/((p.1:ℝ)-1)^2 ≠ 0 := by
          intro he
          have hDen : 0 < ((p.1:ℝ)-1)^2 := by positivity [show (1:ℝ) < p.1 by linarith]
          have he' : (1:ℝ)/((p.1:ℝ)-1)^2 = 1 := by linarith only [he]
          have hEq := (div_eq_iff hDen.ne').mp he'
          nlinarith [sq_nonneg ((p.1:ℝ)-2)]
        rw [div_eq_iff hA0] at h
        simpa only [mul_comm] using h
      · simp only [B, A, C, hp, hp', hd, and_false, ite_false, ite_true, one_mul, mul_one,
          ordinaryMass, firstCorrection, decide_false]
        exact unexcluded_mass p.2.one_lt
  have hn : Summable (fun n : ℕ => ‖correctionSequence N n‖) := by
    simpa only [Real.norm_eq_abs] using habs
  have hEuler := (EulerProduct.eulerProduct_hasProd (correctionSequence_mult N).map_one
    (correctionSequence_mult N).map_mul_of_coprime hn (ArithmeticFunction.map_zero (f := correctionSequence N))).tprod_eq
  rw [← hEuler, tprod_congr hvalue, (hB.mul hA).tprod_mul hC, hB.tprod_mul hA]
  have hBt : ∏' p, B p = 2 := by simp [B, tprod_ite_eq]
  have hCt : ∏' p, C p = ∏ p ∈ P, ((p:ℝ)-1)/((p:ℝ)-2) := by
    rw [tprod_eq_prod hCfin]
    change (∏ p ∈ P.attach.map e, C p) = _
    rw [Finset.prod_map, ← Finset.prod_attach P]
    apply Finset.prod_congr rfl
    intro p _
    obtain ⟨hp, hgt⟩ := Finset.mem_filter.mp p.property
    have hd := (Nat.mem_primeFactors.mp hp).2.1
    change (if 2 < (p:ℕ) ∧ (p:ℕ) ∣ N then _ else 1) = _
    rw [ite_eq_left ⟨hgt,hd⟩]
    rfl
  rw [hBt, hCt]
  rfl

end AquilaHinge

namespace AquilaHinge

open scoped BigOperators

/-- A uniform bound for the power-weighted absolute mass of a correction
sequence transfers a hinge estimate through the truncated convolution.
The difference includes the full contribution from omitted coefficients. -/
theorem transfer (X β C : ℝ) (hX : 1 ≤ X) (hβ : 0 ≤ β) (hC : 1 ≤ C)
    (g : ℕ → ℝ) (H : ℝ → ℝ) (g0 : g 0 = 0)
    (hg : Summable g) (hm : Summable (fun n : ℕ => |g n| * (n:ℝ)^β))
    (hH : ∀ y : ℝ, 1 ≤ y → |H y - 1| ≤ C*y^(-β)) :
    |(∑ j ∈ Finset.Icc 1 ⌊X⌋₊, g j * H (X/(j:ℝ))) - ∑' j : ℕ, g j| ≤
      C*X^(-β)*(∑' j : ℕ, |g j| *(j:ℝ)^β) := by
  classical
  let S := Finset.Icc 1 ⌊X⌋₊
  let f (j : ℕ) : ℝ := if j ∈ S then g j * H (X/(j:ℝ)) else 0
  let w (j : ℕ) : ℝ := C*X^(-β)*(|g j| *(j:ℝ)^β)
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hw : Summable w := hm.mul_left _
  have hsumf : HasSum f (∑ j ∈ S, g j * H (X/(j:ℝ))) := by
    have hh : HasSum f (∑ j ∈ S, f j) :=
      hasSum_sum_of_ne_finset_zero (fun j hj => by simp [f,hj])
    have he : (∑ j ∈ S, f j) = ∑ j ∈ S, g j * H (X/(j:ℝ)) :=
      Finset.sum_congr rfl (fun j hj => by simp [f,hj])
    rwa [he] at hh
  have hdom (j : ℕ) : |f j - g j| ≤ w j := by
    by_cases h0 : j = 0
    · subst j
      simp [f,g0,w,S]
    have hj0 : (0:ℝ) < j := by exact_mod_cast (Nat.pos_of_ne_zero h0)
    by_cases hj : j ∈ S
    · have hjX : (j:ℝ) ≤ X :=
        (Nat.le_floor_iff hX0.le).mp (Finset.mem_Icc.mp hj).2
      have harg : 1 ≤ X/(j:ℝ) := (le_div_iff₀ hj0).2 (by simpa using hjX)
      have heq : (X/(j:ℝ))^(-β) = X^(-β)*(j:ℝ)^β := by
        rw [Real.div_rpow hX0.le hj0.le, Real.rpow_neg hj0.le, div_inv_eq_mul]
      simp only [f,ite_eq_left hj]
      rw [← mul_sub_one, abs_mul]
      have h := mul_le_mul_of_nonneg_left (hH _ harg) (abs_nonneg (g j))
      rw [heq] at h
      exact h.trans_eq (by unfold w; ring)
    · have hjX : X ≤ (j:ℝ) := by
        have hgt : ⌊X⌋₊ < j := by
          apply lt_of_not_ge
          intro h
          exact hj (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0,h⟩)
        exact (Nat.lt_floor_add_one X).le.trans (by exact_mod_cast hgt)
      have hp : X^β ≤ (j:ℝ)^β := Real.rpow_le_rpow hX0.le hjX hβ
      have hr : 1 ≤ X^(-β)*(j:ℝ)^β := by
        rw [Real.rpow_neg hX0.le, inv_mul_eq_div]
        exact (le_div_iff₀ (Real.rpow_pos_of_pos hX0 _)).2 (by simpa using hp)
      have hW : 1 ≤ C*X^(-β)*(j:ℝ)^β := by
        rw [mul_assoc]
        exact one_le_mul_of_one_le_of_one_le hC hr
      rw [show f j = 0 by simp [f,hj], zero_sub, abs_neg]
      have h := mul_le_mul_of_nonneg_right hW (abs_nonneg (g j))
      exact (by simpa only [one_mul] using h : |g j| ≤ (C*X^(-β)*(j:ℝ)^β)*|g j|)
        |>.trans_eq (by unfold w; ring)
  have hsub : ∑' j : ℕ, (f j - g j) = (∑ j ∈ S, g j*H (X/(j:ℝ))) - ∑' j : ℕ, g j :=
    (hsumf.sub hg.hasSum).tsum_eq
  rw [← hsub]
  have hnorm : Summable (fun j : ℕ => ‖f j - g j‖) := hw.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun j => by simpa only [Real.norm_eq_abs] using hdom j)
  calc
    _ ≤ ∑' j : ℕ, ‖f j - g j‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' j : ℕ, w j := hnorm.tsum_le_tsum
      (fun j => by simpa only [Real.norm_eq_abs] using hdom j) hw
    _ = _ := tsum_mul_left

end AquilaHinge

open scoped BigOperators

namespace AquilaHinge

theorem hingeConvolution (g b : ℕ → ℝ) (X : ℝ) (hX : 1 ≤ X) :
    (∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
      (∑ p ∈ n.divisorsAntidiagonal, g p.1 * b p.2) * (Real.log X - Real.log n)) =
    ∑ j ∈ Finset.Icc 1 ⌊X⌋₊,
      g j * (∑ k ∈ Finset.Icc 1 ⌊X / (j : ℝ)⌋₊,
        b k * (Real.log (X / (j : ℝ)) - Real.log k)) := by
  classical
  let A := Finset.Icc 1 ⌊X⌋₊
  let F (j k : ℕ) := g j * (b k * (Real.log (X / (j : ℝ)) - Real.log k))
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hmul (j k : ℕ) (hj : 0 < j) (hk : 0 < k) (hjk : j * k ∈ A) :
      j ∈ A ∧ k ∈ Finset.Icc 1 ⌊X / (j : ℝ)⌋₊ := by
    have hjk' := (Finset.mem_Icc.mp hjk).2
    have hX' : (j : ℝ) * (k : ℝ) ≤ X := by
      exact_mod_cast (Nat.le_floor_iff hX0.le).mp hjk'
    have hjr : (0 : ℝ) < j := by exact_mod_cast hj
    refine ⟨Finset.mem_Icc.mpr ⟨hj, (Nat.le_mul_of_pos_right j hk).trans hjk'⟩,
      Finset.mem_Icc.mpr ⟨hk, (Nat.le_floor_iff (div_nonneg hX0.le hjr.le)).mpr
        ((le_div_iff₀ hjr).mpr ?_)⟩⟩
    simpa only [mul_comm] using hX'
  have hback (j k : ℕ) (hj : j ∈ A) (hk : k ∈ Finset.Icc 1 ⌊X / (j : ℝ)⌋₊) :
      j * k ∈ A := by
    have hj0 : 0 < j := (Finset.mem_Icc.mp hj).1
    have hk0 : 0 < k := (Finset.mem_Icc.mp hk).1
    have hjr : (0 : ℝ) < j := by exact_mod_cast hj0
    have hkr : (k : ℝ) ≤ X / (j : ℝ) :=
      (Nat.le_floor_iff (div_nonneg hX0.le hjr.le)).mp (Finset.mem_Icc.mp hk).2
    refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hj0 hk0, (Nat.le_floor_iff hX0.le).mpr ?_⟩
    rw [Nat.cast_mul, mul_comm]
    exact (le_div_iff₀ hjr).mp hkr
  calc
    _ = ∑ a ∈ A.sigma Nat.divisorsAntidiagonal,
        g a.2.1 * b a.2.2 * (Real.log X - Real.log a.1) := by
      rw [Finset.sum_sigma]
      simp only [A, Finset.sum_mul]
    _ = ∑ a ∈ A.sigma (fun j => Finset.Icc 1 ⌊X / (j : ℝ)⌋₊), F a.1 a.2 := by
      refine Finset.sum_bij (fun a _ => ⟨a.2.1, a.2.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨n, j, k⟩ ha
        obtain ⟨hn, hp⟩ := Finset.mem_sigma.mp ha
        obtain ⟨he : j * k = n, h0 : n ≠ 0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
        subst n
        exact Finset.mem_sigma.mpr (hmul j k
          (Nat.pos_of_ne_zero (fun hj => h0 (by simp [hj])))
          (Nat.pos_of_ne_zero (fun hk => h0 (by simp [hk]))) hn)
      · rintro ⟨n, j, k⟩ ha ⟨m, u, v⟩ hb he
        have h₁ : j * k = n := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp ha).2).1
        have h₂ : u * v = m := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hb).2).1
        have h : (j,k) = (u,v) := congrArg (fun x : Sigma (fun _ : ℕ => ℕ) => (x.1,x.2)) he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        subst n
        subst m
        rfl
      · rintro ⟨j, k⟩ ha
        obtain ⟨hj, hk⟩ := Finset.mem_sigma.mp ha
        have hh := hback j k hj hk
        refine ⟨⟨j*k, j, k⟩, Finset.mem_sigma.mpr ⟨hh, Nat.mem_divisorsAntidiagonal.mpr
          ⟨rfl, Nat.ne_zero_of_lt (Finset.mem_Icc.mp hh).1⟩⟩, rfl⟩
      · rintro ⟨n, j, k⟩ ha
        obtain ⟨he : j * k = n, h0 : n ≠ 0⟩ := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp ha).2
        subst n
        have hj : (j : ℝ) ≠ 0 := by
          exact_mod_cast (show j ≠ 0 from fun hj => h0 (by simp [hj]))
        have hk : (k : ℝ) ≠ 0 := by
          exact_mod_cast (show k ≠ 0 from fun hk => h0 (by simp [hk]))
        dsimp [F]
        rw [Nat.cast_mul, Real.log_mul hj hk, Real.log_div hX0.ne' hj]
        ring
    _ = _ := by
      rw [Finset.sum_sigma]
      simp only [A, F, Finset.mul_sum]

end AquilaHinge

open scoped BigOperators
open Filter MeasureTheory

namespace AquilaHinge

noncomputable def partialSum (c : ℕ → ℝ) (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, c n

private theorem integralPowerBound (x y β C : ℝ) (hx : 0 < x) (hβ : 0 < β)
    (hC : 0 ≤ C) (f : ℝ → ℝ)
    (hf : ∀ t ∈ Set.Ioc x y, |f t| ≤ C*t^(-β-1)) :
    |∫ t in Set.Ioc x y, f t| ≤ (C/β)*x^(-β) := by
  have hpow : IntegrableOn (fun t : ℝ => t^(-β-1)) (Set.Ioi x) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hx
  have hmaj : IntegrableOn (fun t : ℝ => C*t^(-β-1)) (Set.Ioi x) :=
    hpow.const_mul C
  have hsub : Set.Ioc x y ⊆ Set.Ioi x := fun _ ht => ht.1
  have hlocal := hmaj.mono_set hsub
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ t in Set.Ioc x y, C*t^(-β-1) :=
      norm_integral_le_of_norm_le hlocal
        (by
          filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioc x y) measurableSet_Ioc]
            with t ht using (Real.norm_eq_abs _).symm ▸ hf t ht)
    _ ≤ ∫ t in Set.Ioi x, C*t^(-β-1) :=
      setIntegral_mono_set hmaj
        (by
          filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioi x) measurableSet_Ioi]
            with t ht using mul_nonneg hC (Real.rpow_nonneg (hx.le.trans ht.le) _))
        (Filter.Eventually.of_forall hsub)
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -β-1 < -1) hx,
        show -β-1+1 = -β by ring]
      field_simp

private theorem cutSum (c : ℕ → ℝ) (x y : ℝ) (hxy : x ≤ y) :
    (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, c n) = partialSum c y - partialSum c x := by
  classical
  have he : Finset.Icc 0 ⌊y⌋₊ \ Finset.Icc 0 ⌊x⌋₊ = Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc, Nat.zero_le, true_and, not_le]
    tauto
  have hsub : Finset.Icc 0 ⌊x⌋₊ ⊆ Finset.Icc 0 ⌊y⌋₊ := fun n hn =>
    Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hn).2.trans (Nat.floor_mono hxy)⟩
  unfold partialSum
  rw [← he, Finset.sum_sdiff_eq_sub hsub]

theorem inversePrefixBound (c : ℕ → ℝ) (β C : ℝ) (hβ : 0 < β) (hC : 0 ≤ C)
    (hM : ∀ t : ℝ, 1 ≤ t → |partialSum c t| ≤ C*t^(1-β))
    (hlim : Tendsto (partialSum (fun n => c n/(n:ℝ))) atTop (nhds 0)) :
    ∀ x : ℝ, 1 ≤ x → |partialSum (fun n => c n/(n:ℝ)) x| ≤ (C+C/β)*x^(-β) := by
  intro x hx
  let A := partialSum (fun n => c n/(n:ℝ))
  let f (t : ℝ) := t⁻¹
  let K (t : ℝ) := f t * partialSum c t
  have hder (t : ℝ) (ht : 1 ≤ t) : HasDerivAt f (-(t^2)⁻¹) t := by
    simpa only [f, neg_div, one_div, id_eq] using (hasDerivAt_id t).fun_inv (zero_lt_one.trans_le ht).ne'
  have hbound (t : ℝ) (ht : 1 ≤ t) : |K t| ≤ C*t^(-β) := by
    have ht0 := zero_lt_one.trans_le ht
    have h := mul_le_mul_of_nonneg_left (hM t ht) (inv_nonneg.mpr ht0.le)
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr ht0.le)]
    calc
      _ ≤ t⁻¹ * (C*t^(1-β)) := h
      _ = _ := by
        rw [show t⁻¹ = t^(-1:ℝ) by rw [Real.rpow_neg_one]]
        rw [show t^(-1:ℝ)*(C*t^(1-β)) = C*(t^(-1:ℝ)*t^(1-β)) by ring,
          ← Real.rpow_add ht0, show (-1:ℝ)+(1-β) = -β by ring]
  have hKlim : Tendsto K atTop (nhds 0) := by
    apply squeeze_zero_norm' ?_ (by simpa using (tendsto_rpow_neg_atTop hβ).const_mul C)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht using
      (Real.norm_eq_abs _).symm ▸ hbound t ht
  have hlimit : Tendsto (fun y => |K y - A y + (A x - K x)|) atTop (nhds |A x-K x|) := by
    simpa using ((hKlim.sub hlim).add_const (A x-K x)).abs
  have hdiff : |A x - K x| ≤ (C/β)*x^(-β) := by
    apply le_of_tendsto hlimit
    filter_upwards [eventually_ge_atTop x] with y hy
    have hint : IntegrableOn (deriv f) (Set.Icc x y) := by
      apply IntegrableOn.congr_fun (f := fun t : ℝ => -(t^2)⁻¹) _ _ measurableSet_Icc
      · apply ContinuousOn.integrableOn_compact isCompact_Icc
        exact ((continuous_id.pow 2).continuousOn (s := Set.Icc x y) |>.inv₀
          (fun t ht => pow_ne_zero _ (zero_lt_one.trans_le (hx.trans ht.1)).ne')).neg
      · intro t ht
        exact (hder t (hx.trans ht.1)).deriv.symm
    have hab := sum_mul_eq_sub_sub_integral_mul c (zero_le_one.trans hx) hy
      (fun t ht => (hder t (hx.trans ht.1)).differentiableAt) hint
    have hsum : (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, f n * c n) = A y - A x := by
      simp_rw [show ∀ n : ℕ, f n * c n = c n / (n:ℝ) from
        fun n => by simp only [f, div_eq_mul_inv, mul_comm]]
      exact cutSum _ _ _ hy
    rw [hsum] at hab
    change A y - A x = K y - K x - (∫ t in Set.Ioc x y, deriv f t * partialSum c t) at hab
    rw [show K y - A y + (A x - K x) =
      ∫ t in Set.Ioc x y, deriv f t * partialSum c t by linarith only [hab]]
    apply integralPowerBound x y β C (zero_lt_one.trans_le hx) hβ hC
    intro t ht
    have ht1 := hx.trans ht.1.le
    have ht0 := zero_lt_one.trans_le ht1
    rw [(hder t ht1).deriv, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (t^2)⁻¹)]
    calc
      _ ≤ (t^2)⁻¹ * (C*t^(1-β)) := mul_le_mul_of_nonneg_left (hM t ht1) (by positivity)
      _ = _ := by
        rw [show (t^2)⁻¹ = t^(-2:ℝ) by
          rw [Real.rpow_neg ht0.le, Real.rpow_two]]
        rw [show t^(-2:ℝ)*(C*t^(1-β)) = C*(t^(-2:ℝ)*t^(1-β)) by ring,
          ← Real.rpow_add ht0, show (-2:ℝ)+(1-β) = -β-1 by ring]
  calc
    |A x| = |(A x-K x)+K x| := by ring_nf
    _ ≤ |A x-K x|+|K x| := abs_add_le _ _
    _ ≤ (C+C/β)*x^(-β) := by linarith only [hdiff,hbound x hx]

theorem logHingeBound (c : ℕ → ℝ) (β C L : ℝ) (hβ : 0 < β) (hC : 0 ≤ C)
    (hA : ∀ t : ℝ, 1 ≤ t → |partialSum c t| ≤ C*t^(-β))
    (hlim : Tendsto (fun x : ℝ => partialSum (fun n => c n * (Real.log x - Real.log n)) x)
      atTop (nhds L)) :
    ∀ x : ℝ, 1 ≤ x →
      |partialSum (fun n => c n * (Real.log x - Real.log n)) x - L| ≤ (C/β)*x^(-β) := by
  intro x hx
  let H (t : ℝ) := partialSum (fun n => c n * (Real.log t - Real.log n)) t
  have heq (t : ℝ) : H t = Real.log t * partialSum c t -
      partialSum (fun n => Real.log n * c n) t := by
    simp only [H, partialSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hlim' : Tendsto (fun y => |H x - H y|) atTop (nhds |H x - L|) :=
    (tendsto_const_nhds.sub hlim).abs
  apply le_of_tendsto hlim'
  filter_upwards [eventually_ge_atTop x] with y hy
  have hder (t : ℝ) (ht : 1 ≤ t) : HasDerivAt Real.log t⁻¹ t :=
    Real.hasDerivAt_log (zero_lt_one.trans_le ht).ne'
  have hint : IntegrableOn (deriv Real.log) (Set.Icc x y) := by
    apply IntegrableOn.congr_fun (f := fun t : ℝ => t⁻¹) _ _ measurableSet_Icc
    · exact ContinuousOn.integrableOn_compact isCompact_Icc
        (continuous_id.continuousOn.inv₀
          (fun t ht => (zero_lt_one.trans_le (hx.trans ht.1)).ne'))
    · intro t ht
      exact (hder t (hx.trans ht.1)).deriv.symm
  have hab := sum_mul_eq_sub_sub_integral_mul c (zero_le_one.trans hx) hy
    (fun t ht => (hder t (hx.trans ht.1)).differentiableAt) hint
  rw [cutSum _ _ _ hy] at hab
  change partialSum (fun n => Real.log n * c n) y -
      partialSum (fun n => Real.log n * c n) x =
    Real.log y * partialSum c y - Real.log x * partialSum c x -
      ∫ t in Set.Ioc x y, deriv Real.log t * partialSum c t at hab
  rw [abs_sub_comm, show H y - H x = ∫ t in Set.Ioc x y, deriv Real.log t * partialSum c t by
    rw [heq, heq]; linarith only [hab]]
  apply integralPowerBound x y β C (zero_lt_one.trans_le hx) hβ hC
  intro t ht
  have ht1 := hx.trans ht.1.le
  have ht0 := zero_lt_one.trans_le ht1
  rw [(hder t ht1).deriv, abs_mul, abs_of_nonneg (inv_nonneg.mpr ht0.le)]
  calc
    _ ≤ t⁻¹ * (C*t^(-β)) := mul_le_mul_of_nonneg_left (hA t ht1) (inv_nonneg.mpr ht0.le)
    _ = _ := by
      rw [show t⁻¹ = t^(-1:ℝ) by rw [Real.rpow_neg_one]]
      rw [show t^(-1:ℝ)*(C*t^(-β)) = C*(t^(-1:ℝ)*t^(-β)) by ring,
        ← Real.rpow_add ht0, show (-1:ℝ)+(-β) = -β-1 by ring]

end AquilaHinge


namespace AquilaHinge
open scoped BigOperators

noncomputable def baseHinge (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, mobiusKernel n * (Real.log x - Real.log n)

end AquilaHinge

namespace AquilaHinge
open scoped BigOperators
open Filter

private theorem dropZero (c : ℕ → ℝ) (hc : c 0 = 0) (x : ℝ) :
    partialSum c x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n := by
  rw [partialSum, Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons, hc, zero_add]
  simpa only [Nat.zero_add] using (congrArg (fun s : Finset ℕ => s.sum c)
    (Finset.Icc_add_one_left_eq_Ioc (a := 0) (b := ⌊x⌋₊))).symm

theorem baseFromMertens
    (hM : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ)| ≤ C*x^(1/2+ε))
    (hA : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
      (ArithmeticFunction.moebius n : ℝ)/(n:ℝ)) atTop (nhds 0))
    (hH : Tendsto (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (ArithmeticFunction.moebius n : ℝ)/(n:ℝ) * Real.log (x/(n:ℝ))) atTop (nhds 1)) :
    ∀ β : ℝ, 0 < β → β < 1/2 →
      ∃ K : ℝ, 1 ≤ K ∧ ∀ y : ℝ, 1 ≤ y → |baseHinge y - 1| ≤ K*y^(-β) := by
  let c (n : ℕ) : ℝ := ArithmeticFunction.moebius n
  let b (n : ℕ) : ℝ := c n/(n:ℝ)
  have hc : c 0 = 0 := by simp [c]
  have hb : b 0 = 0 := by simp [b]
  have hA' : Tendsto (partialSum b) atTop (nhds 0) := by
    have h := hA.comp (tendsto_nat_floor_atTop (α := ℝ))
    refine h.congr (fun x => ?_)
    simp only [dropZero b hb, b, c, Function.comp_apply]
  have hHeq (x : ℝ) (hx : 1 ≤ x) :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n * Real.log (x/(n:ℝ))) = baseHinge x := by
    unfold baseHinge
    apply Finset.sum_congr rfl
    intro n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    rw [Real.log_div (zero_lt_one.trans_le hx).ne' hn'.ne']
    rfl
  have hHl : Tendsto (fun x : ℝ =>
      partialSum (fun n => b n * (Real.log x - Real.log n)) x) atTop (nhds 1) := by
    refine hH.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    rw [dropZero _ (by simp [hb])]
    exact hHeq x hx
  intro β hβ hβ'
  obtain ⟨C,hC,hC'⟩ := hM (1/2-β) (by linarith)
  have hMp : ∀ x : ℝ, 1 ≤ x → |partialSum c x| ≤ C*x^(1-β) := by
    intro x hx
    rw [dropZero c hc, show (1:ℝ)-β = 1/2+(1/2-β) by ring]
    exact hC' x hx
  have hBp := inversePrefixBound c β C hβ hC.le hMp hA'
  have hCl : 0 ≤ C+C/β := add_nonneg hC.le (div_nonneg hC.le hβ.le)
  have hHp := logHingeBound b β (C+C/β) 1 hβ hCl hBp hHl
  refine ⟨max 1 ((C+C/β)/β), le_max_left _ _, ?_⟩
  intro y hy
  have hey : partialSum (fun n => b n * (Real.log y - Real.log n)) y = baseHinge y := by
    rw [dropZero _ (by simp [hb])]
    rfl
  rw [← hey]
  exact (hHp y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg (zero_le_one.trans hy) _))

end AquilaHinge

end KMSource

open KMSource

/-
SPDX-License-Identifier: Apache-2.0
Adapted from the Goldbach Proofs contributors' AquilaHinge.weightedPrimeHasSum
and AquilaHinge.weightedCorrectionBound in AlpogeAquilaHingeMobiusTotientPowerSaving.
Here the exponent is zero and excluded primes retain their explicit factors.
-/
open Finset AquilaHinge
noncomputable section
namespace KM
def factor (N : ℕ) : ℝ := ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)

private theorem massAtPrime (N p : ℕ) (hp : p.Prime) :
    (∑' k : ℕ, |correctionSequence N (p ^ k)|) =
      if p ∣ N then excludedWeight 1 p else 1 + ordinaryExtra 0 p := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp'
  have hp1 : 0 < (p : ℝ) - 1 := sub_pos.mpr hp'
  have hq : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp')
  have h : HasSum (fun k : ℕ => |correction (decide (p ∣ N)) p k| * ((p:ℝ)^k)^(0:ℝ))
      (1 + |if decide (p ∣ N) then (p:ℝ)⁻¹ else (p:ℝ)⁻¹ - ((p:ℝ)-1)⁻¹| *
        (p:ℝ)^(0:ℝ) / (1-(p:ℝ)^((0:ℝ)-1))) := by
    exact (correctionAbsHasSum (decide (p ∣ N)) hp.one_lt 0 (by norm_num))
  simp only [decide_eq_true_eq, Real.rpow_zero, mul_one, zero_sub, Real.rpow_neg_one] at h
  simp only [correctionSequence_apply_prime_pow N p _ hp, h.tsum_eq]
  by_cases hd : p ∣ N
  · rw [ite_eq_left hd, ite_eq_left hd, excludedWeight, Real.rpow_neg_one,
      abs_of_nonneg (inv_nonneg.mpr hp0.le)]
    field_simp
    ring
  · rw [ite_eq_right hd, ite_eq_right hd, ordinaryExtra, Real.rpow_zero, zero_sub, Real.rpow_neg_one]
    have he : (p:ℝ)⁻¹ - ((p:ℝ)-1)⁻¹ = -(1/((p:ℝ)*((p:ℝ)-1))) := by
      field_simp
      ring
    rw [he, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (1:ℝ)/((p:ℝ)*((p:ℝ)-1)))]
    field_simp

private theorem massExcluded (N : ℕ) (hN : 4 ≤ N) (he : Even N) :
    (∏ p ∈ N.primeFactors, excludedWeight 1 p) ≤ 2 * factor N := by
  have ht : 2 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp he, by omega⟩
  have hs : N.primeFactors = insert 2 (N.primeFactors.filter (fun p => 2 < p)) := by
    ext p
    simp only [mem_insert, mem_filter]
    constructor
    · intro h
      have := (Nat.prime_of_mem_primeFactors h).two_le
      exact or_iff_not_imp_left.mpr fun hne => ⟨h, by omega⟩
    · rintro (rfl | ⟨h, _⟩)
      · exact ht
      · exact h
  rw [hs, prod_insert (by simp), show excludedWeight 1 2 = 2 by
    norm_num [excludedWeight, Real.rpow_neg_one]]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold factor
  apply prod_le_prod₀
  · intro p hp
    exact zero_le_one.trans (excludedWeight_ge_one zero_lt_one
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_lt)
  · intro p hp
    have hp2 : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (1 : ℝ) < p := by linarith
    have hq : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)
    rw [excludedWeight, Real.rpow_neg_one, inv_le_iff_one_le_mul₀ hq]
    have hp' : 0 < (p : ℝ) - 2 := by linarith
    field_simp
    nlinarith

theorem absMass : ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 4 ≤ N → Even N →
    (∑' d : ℕ, |correctionSequence N d|) ≤ K * factor N := by
  classical
  obtain ⟨C,hC,hO⟩ := ordinaryWeight 0 (by norm_num)
  obtain ⟨_,_,habs⟩ := weightedCorrectionBound 0 1 (by norm_num) (by norm_num)
  refine ⟨2 * C, by positivity, ?_⟩
  intro N hN hev
  let w : ℕ → ℝ := fun d => |correctionSequence N d|
  have hw : Summable (fun d => ‖w d‖) := by
    refine (habs N (by omega)).1.congr ?_
    intro d
    simp [w, weightedCorrection, Real.norm_eq_abs]
  have h1 : w 1 = 1 := by simp [w, (correctionSequence_mult N).map_one]
  have hmul : ∀ {m n : ℕ}, m.Coprime n → w (m*n) = w m * w n := by
    intro m n h
    simp only [w, (correctionSequence_mult N).map_mul_of_coprime h, abs_mul]
  apply le_of_tendsto (EulerProduct.eulerProduct h1 hmul hw (by simp [w]))
  apply Filter.Eventually.of_forall
  intro n
  let T := Nat.primesBelow n
  let E := T.filter (fun p => p ∣ N)
  let O := T.filter (fun p => ¬p ∣ N)
  let v (p : ℕ) := ∑' k : ℕ, w (p^k)
  have he : E ⊆ N.primeFactors := by
    intro p h
    obtain ⟨hp, hd⟩ := mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesBelow.mp hp).2, hd, by omega⟩
  have hE : ∏ p ∈ E, v p ≤ 2 * factor N := by
    have hEq : (∏ p ∈ E, v p) = ∏ p ∈ E, excludedWeight 1 p := by
      apply prod_congr rfl
      intro p hp
      exact (massAtPrime N p (Nat.prime_of_mem_primeFactors (he hp))).trans
        (ite_eq_left (mem_filter.mp hp).2)
    rw [hEq]
    refine (prod_le_prod_of_subset_of_one_le₀ he ?_ ?_).trans (massExcluded N hN hev)
    · exact fun p hp => zero_le_one.trans
        (excludedWeight_ge_one zero_lt_one (Nat.prime_of_mem_primeFactors (he hp)).one_lt)
    · exact fun p hp _ => excludedWeight_ge_one zero_lt_one (Nat.prime_of_mem_primeFactors hp).one_lt
  have ho : ∏ p ∈ O, v p ≤ C := by
    have hp (p : ℕ) (h : p ∈ O) : p.Prime := (Nat.mem_primesBelow.mp (mem_filter.mp h).1).2
    have hEq : (∏ p ∈ O, v p) = ∏ p ∈ O, (1 + ordinaryExtra 0 p) := by
      apply prod_congr rfl
      intro p h
      exact (massAtPrime N p (hp p h)).trans (ite_eq_right (mem_filter.mp h).2)
    rw [hEq]
    exact hO _ fun p h => (hp p h).two_le
  have hv (p : ℕ) : 0 ≤ v p := tsum_nonneg fun _ => abs_nonneg _
  change ∏ p ∈ T, v p ≤ _
  rw [← prod_filter_mul_prod_filter_not T (fun p => p ∣ N) v]
  exact (mul_le_mul hE ho (prod_nonneg fun p _ => hv p)
    ((prod_nonneg fun p _ => hv p).trans hE)).trans_eq (by ring)

end KM
end

open Finset MeasureTheory
noncomputable section
namespace KM

def hinge (N : ℕ) (t : ℝ) : ℝ := ∑ d ∈ (Ico 1 N).filter (fun d => d.Coprime N),
  (ArithmeticFunction.moebius d : ℝ)/(d.totient:ℝ) * max (t * Real.log N - Real.log d) 0

def smooth (N : ℕ) (j : ℝ) : ℝ := ∑ d ∈ (Ico 1 N).filter (fun d => d.Coprime N),
  (ArithmeticFunction.moebius d : ℝ) * (max (1-j*(Real.log d/Real.log N)) 0)^2 / (d.totient:ℝ)

private theorem affine_area {L a j : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (hj : 0 < j) :
    (∫ t in Set.Icc (0:ℝ) (1/j), max (t*L-a) 0) =
      L/(2*j^2)*(max (1-j*(a/L)) 0)^2 := by
  have htop : 0 ≤ 1/j := by positivity
  have hleft : 0 ≤ a/L := by positivity
  have hc : Continuous (fun t : ℝ => max (t*L-a) 0) := by fun_prop
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le htop]
  by_cases h : a/L ≤ 1/j
  · have hmax : 0 ≤ 1-j*(a/L) := by
      have h' := (le_div_iff₀ hj).mp h
      linarith [mul_comm j (a/L)]
    rw [max_eq_left hmax,←intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (a/L)) (hc.intervalIntegrable (a/L) (1/j))]
    have hz : (∫ t in (0:ℝ)..a/L, max (t*L-a) 0) = 0 := by
      calc
        _ = ∫ t in (0:ℝ)..a/L, (0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le hleft] at ht
          exact max_eq_right (sub_nonpos.mpr ((le_div_iff₀ hL).mp ht.2))
        _ = _ := by simp
    have hlinear : (∫ t in a/L..1/j, max (t*L-a) 0) =
        ∫ t in a/L..1/j, t*L-a := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le h] at ht
      exact max_eq_left (sub_nonneg.mpr ((div_le_iff₀ hL).mp ht.1))
    rw [hz,zero_add,hlinear,intervalIntegral.integral_sub
      (f := fun t : ℝ => t*L) (g := fun _ : ℝ => a)
      ((continuous_id.mul continuous_const).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const,integral_id,intervalIntegral.integral_const,
      smul_eq_mul]
    field_simp
    ring
  · have h' : 1/j < a/L := lt_of_not_ge h
    have hmax : 1-j*(a/L) ≤ 0 := by
      have h'' := (div_lt_iff₀ hj).mp h'
      linarith [mul_comm j (a/L)]
    rw [max_eq_right hmax]
    calc
      _ = ∫ t in (0:ℝ)..1/j, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le htop] at ht
        exact max_eq_right (sub_nonpos.mpr ((le_div_iff₀ hL).mp (ht.2.trans h'.le)))
      _ = _ := by simp

theorem area {j : ℝ} (hj : 2 ≤ j) {N : ℕ} (hN : 4 ≤ N) :
    (∫ t in Set.Icc (0:ℝ) (1/j), hinge N t) = Real.log N / (2*j^2) * smooth N j := by
  have hj0 : 0 < j := by linarith
  have hL : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  unfold hinge smooth
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hd1 : 1 ≤ d := (mem_Ico.mp (mem_filter.mp hd).1).1
    rw [integral_const_mul,affine_area hL (Real.log_nonneg (by exact_mod_cast hd1)) hj0]
    ring
  · intro d hd
    apply Continuous.integrableOn_Icc
    fun_prop

end KM
end

open Finset MeasureTheory Filter
open scoped Topology
noncomputable section

open AquilaHinge
namespace KM
def c₂ : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1

theorem c₂_pos : 0 < c₂ := by
  let f (p : ℕ) := if p.Prime ∧ 2 < p then -(1/((p:ℝ)-1)^2) else 0
  have he : c₂ = ∏' p, (1+f p) := by
    unfold c₂
    apply tprod_congr
    intro p
    by_cases h : p.Prime ∧ 2 < p <;> simp [f,h,sub_eq_add_neg]
  have hp (p : ℕ) : 0 < 1+f p := by
    unfold f; split
    · rename_i h
      have h' : (2:ℝ) < p := by exact_mod_cast h.2
      have hs : 1 < ((p:ℝ)-1)^2 := by nlinarith
      linarith [(div_lt_one (by linarith : 0 < ((p:ℝ)-1)^2)).mpr hs]
    · norm_num
  have hs : Summable (fun p => ‖f p‖) := by
    apply Summable.of_nonneg_of_le (fun p => norm_nonneg _) _
      ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ))).mul_left 4)
    intro p
    unfold f; split
    · rename_i h
      have h' : (2:ℝ) < p := by exact_mod_cast h.2
      rw [norm_neg,Real.norm_eq_abs,abs_of_nonneg (by positivity),←mul_div_assoc,
        div_le_div_iff₀ (by apply sq_pos_of_ne_zero;linarith) (by positivity)]
      nlinarith
    · rw [norm_zero]; positivity
  rw [he]
  exact lt_of_le_of_ne (tprod_nonneg fun p => (hp p).le)
    (tprod_one_add_ne_zero_of_summable (fun p => (hp p).ne') hs).symm


theorem singular_eq (N : ℕ) : singular N = 2*c₂*factor N := by
  have hm : (∏' p : Nat.Primes, ordinaryMass p) = c₂ := by
    let f (p : ℕ) : ℝ := if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    have hs : Function.mulSupport f ⊆ {p | Nat.Prime p} := by
      intro p h
      exact of_not_not fun hp => h (by simp [f,show ¬ p.Prime from hp])
    apply Eq.trans _ (tprod_subtype_eq_of_mulSupport_subset hs)
    apply tprod_congr
    intro p
    simp [ordinaryMass,f,p.property]
  rw [singular,hm]
  rfl

theorem singular_ge (N : ℕ) : 2*c₂ ≤ singular N := by
  have hf : 1 ≤ factor N := by
    apply one_le_prod₀
    intro p h
    have hp : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp h).2
    exact (one_le_div (by linarith)).mpr (by linarith)
  rw [singular_eq]
  exact le_mul_of_one_le_right (mul_nonneg (by norm_num) c₂_pos.le) hf

theorem spos (N : ℕ) : 0 < singular N := lt_of_lt_of_le (mul_pos (by norm_num) c₂_pos) (singular_ge N)

theorem hinge_cut {N : ℕ} (hn : 4 ≤ N) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    hinge N t =
      ∑ d ∈ (Finset.Icc 1 ⌊(N:ℝ)^t⌋₊).filter (fun d => d.Coprime N),
        (ArithmeticFunction.moebius d : ℝ)/(d.totient:ℝ) * (t * Real.log N - Real.log d) := by
  have hn' : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hp : 0 < (N:ℝ) := by linarith
  have hx : (N:ℝ)^t < (N:ℝ) := by simpa using Real.rpow_lt_rpow_of_exponent_lt hn' ht'
  let X := (N:ℝ)^t
  have hx' : 0 < X := by unfold X; positivity
  have hx1 : 1 ≤ X := Real.one_le_rpow hn'.le ht
  have he : Real.log X = t * Real.log N := Real.log_rpow hp t
  let J := (Icc 1 ⌊X⌋₊).filter fun d => d.Coprime N
  let I := (Ico 1 N).filter fun d => d.Coprime N
  have hi : J ⊆ I := by
    intro d hd
    obtain ⟨a,b⟩ := mem_filter.mp hd
    obtain ⟨h1,h2⟩ := mem_Icc.mp a
    have hc : (d:ℝ) ≤ X := (Nat.le_floor_iff hx'.le).mp h2
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h1,by exact_mod_cast hc.trans_lt hx⟩,b⟩
  unfold hinge
  rw [← sum_subset hi (by
    intro d hd h
    obtain ⟨a,b⟩ := mem_filter.mp hd
    have h1 := (mem_Ico.mp a).1
    have hdX : X < (d:ℝ) := lt_of_not_ge fun hle =>
      h (mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,Nat.le_floor hle⟩,b⟩)
    have hl := Real.log_le_log hx' hdX.le
    rw [he] at hl
    rw [max_eq_right (sub_nonpos.mpr hl), mul_zero])]
  apply sum_congr rfl
  intro d hd
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hd).1
  have h0 : 0 < (d:ℝ) := by exact_mod_cast h1
  have hl := Real.log_le_log h0 ((Nat.le_floor_iff hx'.le).mp h2)
  rw [he] at hl
  rw [max_eq_left (sub_nonneg.mpr hl)]

def ratio (N : ℕ) (t : ℝ) := if 4 ≤ N ∧ Even N then hinge N t / singular N else 1

theorem ratio_cont (N : ℕ) : Continuous (ratio N) := by
  unfold ratio
  split_ifs
  · unfold hinge;fun_prop
  · fun_prop

end KM
end

open MeasureTheory Filter Finset AquilaHinge
open scoped Topology
noncomputable section
namespace KM

def Dom : Prop :=
  ∃ M : ℝ, 1 ≤ M ∧ ∀ N : ℕ, ∀ t : ℝ, 0 < t → t < 1 → ‖ratio N t‖ ≤ M

def Pt : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 → Tendsto (fun N : ℕ => ratio N t) atTop (𝓝 1)

theorem alimit (hD : Dom) (hP : Pt) {j : ℝ} (hj : 2 ≤ j) :
    Tendsto (fun N : ℕ => ∫ t in Set.Icc (0:ℝ) (1/j), ratio N t) atTop (𝓝 (1/j)) := by
  have hj0 : 0 < j := by linarith
  have h1 : 1/j < 1 := (div_lt_one hj0).mpr (by linarith)
  obtain ⟨M,_,hM⟩ := hD
  have h := tendsto_integral_of_dominated_convergence
    (μ:=volume.restrict (Set.Ioc (0:ℝ) (1/j))) (F:=ratio) (f:=fun _ => (1:ℝ))
    (fun _ => M) (fun n => (ratio_cont n).aestronglyMeasurable)
    (integrableOn_const (measure_Ioc_lt_top.ne))
  have hbound (n : ℕ) : ∀ᵐ t ∂volume.restrict (Set.Ioc (0:ℝ) (1/j)), ‖ratio n t‖ ≤ M := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=1/j))]
      with t ht using hM n t ht.1 (ht.2.trans_lt h1)
  have hc : ∀ᵐ t ∂volume.restrict (Set.Ioc (0:ℝ) (1/j)),
      Tendsto (fun N => ratio N t) atTop (𝓝 1) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=0) (b:=1/j))]
      with t ht using hP t ht.1 (ht.2.trans_lt h1)
  have ha := h hbound hc
  simp only [setIntegral_const,Real.volume_real_Ioc,sub_zero,
    max_eq_left (by positivity : 0 ≤ 1/j),smul_eq_mul,mul_one] at ha
  simp_rw [integral_Icc_eq_integral_Ioc]
  exact ha

def Y (N : ℕ) := singular N*N/(Real.log N)^2

def PNT : Prop :=
  Tendsto (fun N : ℕ => (N.primeCounting:ℝ)/((N:ℝ)/Real.log N)) atTop (𝓝 1)

def Area : Prop :=
  ∀ {j : ℝ}, 2 ≤ j → ∀ {N : ℕ}, 4 ≤ N →
    (∫ t in Set.Icc (0:ℝ) (1/j), hinge N t) = Real.log N / (2*j^2) * smooth N j

theorem result (hp : PNT) (hD : Dom) (hP : Pt) (harea : Area)
    {j : ℝ} (hj : 2 ≤ j) {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      |(N.primeCounting:ℝ)*smooth N j - 2*j*Y N| ≤ ε*Y N := by
  have hj0 : 0 < j := by linarith
  have hc : Tendsto (fun N : ℕ =>
       ((N.primeCounting:ℝ)/((N:ℝ)/Real.log N)) *
       (∫ t in Set.Icc (0:ℝ) (1/j), ratio N t) * (2*j^2)) atTop (𝓝 (2*j)) := by
    have h := Tendsto.mul_const (2*j^2) (Tendsto.mul hp (alimit hD hP hj))
    rwa [show 1*(1/j)*(2*j^2) = 2*j by field_simp] at h
  apply eventually_atTop.1
  filter_upwards [Metric.tendsto_nhds.mp hc ε he, eventually_ge_atTop (4:ℕ)] with N h hn
  intro ev
  have h₁ : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have h₀ : 0 < (N:ℝ) := by linarith
  have hs := spos N
  have hL := Real.log_pos h₁
  have hy : 0 < Y N := by unfold Y;positivity
  have hi : (∫ t in Set.Icc (0:ℝ) (1/j), ratio N t) =
      Real.log N / (2*j^2) * smooth N j / singular N := by
    simp only [ratio,ite_eq_left (show 4 ≤ N ∧ Even N from ⟨hn,ev⟩)]
    rw [integral_div,harea hj hn]
  rw [Real.dist_eq,hi] at h
  have het : (N.primeCounting:ℝ)*smooth N j - 2*j*Y N =
      ((N.primeCounting:ℝ)/((N:ℝ)/Real.log N) *
      (Real.log N/(2*j^2)*smooth N j / singular N)*(2*j^2) - 2*j) * Y N := by
    unfold Y
    field_simp
  rw [het,abs_mul,abs_of_pos hy]
  exact mul_le_mul_of_nonneg_right h.le hy.le

end KM
end

open MeasureTheory Filter Finset AquilaHinge
open scoped Topology
noncomputable section
namespace KM

def Base : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ y : ℝ, 1 ≤ y → |baseHinge y - 1| ≤ K*y^(-(1/4:ℝ))

-- The convolution step follows AquilaHinge.estimateFromBase.
-- We retain the weighted mass rather than estimating it immediately.
theorem est {β K : ℝ} (hb : 0 ≤ β) (hb' : β < 1) (hK : 1 ≤ K)
    (hbase : ∀ y : ℝ, 1 ≤ y → |baseHinge y - 1| ≤ K*y^(-β))
    {N : ℕ} (hn : 4 ≤ N) (hEven : Even N) {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    |hinge N z - singular N| ≤
      K*((N:ℝ)^z)^(-β) * (∑' n : ℕ, weightedCorrection N β n) := by
  classical
  have hN' : 1 ≤ N := by omega
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast hN'
  have hN0 : 0 < (N:ℝ) := by linarith
  let X := (N:ℝ)^z
  have hX : 1 ≤ X := Real.one_le_rpow hN1 hz.le
  have hlog : Real.log X = z * Real.log N := Real.log_rpow hN0 _
  obtain ⟨_,_,hW⟩ := weightedCorrectionBound β 1 hb' (by norm_num)
  obtain ⟨_,_,hAbs⟩ := weightedCorrectionBound 0 1 (by norm_num) (by norm_num)
  have hgAbs : Summable (fun n : ℕ => |correctionSequence N n|) := by
    have hh : Summable (fun n : ℕ => weightedCorrection N 0 n) := (hAbs N hN').1
    simpa only [weightedCorrection, Real.rpow_zero, mul_one] using hh
  have hg := (show Summable (fun n : ℕ => ‖correctionSequence N n‖) by
    simpa only [Real.norm_eq_abs] using hgAbs).of_norm
  have hConv : ∀ d : ℕ, sievedCoefficient N d =
      ∑ p ∈ d.divisorsAntidiagonal, correctionSequence N p.1 * mobiusKernel p.2 := by
    intro d
    rw [← correctionConvolution, mul_comm, ArithmeticFunction.mul_apply]
  have hsum :
      (∑ d ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun d => d.Coprime N),
        (ArithmeticFunction.moebius d : ℝ)/(d.totient : ℝ) * (z * Real.log N - Real.log d)) =
      ∑ j ∈ Finset.Icc 1 ⌊X⌋₊, correctionSequence N j * baseHinge (X/(j:ℝ)) := by
    rw [← hlog, Finset.sum_filter]
    have he :
        (∑ d ∈ Finset.Icc 1 ⌊X⌋₊, if d.Coprime N then
          (ArithmeticFunction.moebius d : ℝ)/(d.totient : ℝ) *
          (Real.log X - Real.log d) else 0) =
        ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, sievedCoefficient N d * (Real.log X - Real.log d) := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : d.Coprime N <;> simp [sievedCoefficient, hd]
    rw [he]
    simp_rw [hConv]
    exact hingeConvolution (correctionSequence N) mobiusKernel X hX
  rw [hinge_cut hn hz.le hz', hsum, ← correctionMass N hN' hEven hgAbs]
  exact transfer X β K hX hb hK (correctionSequence N) baseHinge
    ArithmeticFunction.map_zero hg (hW N hN').1 hbase

theorem domOf (hbase : Base) : Dom := by
  obtain ⟨K,hK,h⟩ := hbase
  obtain ⟨D,hD,hm⟩ := absMass
  have hC := c₂_pos
  have hK0 : 0 < K := by linarith
  have h0 (y : ℝ) (hy : 1 ≤ y) : |baseHinge y - 1| ≤ K*y^(-(0:ℝ)) := by
    exact (h y hy).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hy (by norm_num)) hK0.le)
  have hM : 1 ≤ K*D/(2*c₂)+1 := by
    have : 0 ≤ K*D/(2*c₂) := by positivity
    linarith
  refine ⟨_,hM,?_⟩
  intro N t ht ht'
  by_cases he : 4 ≤ N ∧ Even N
  · have he' := est (β:=0) (by norm_num) (by norm_num) hK h0 he.1 he.2 ht ht'
    simp only [weightedCorrection,neg_zero, Real.rpow_zero, mul_one] at he'
    have hs := spos N
    have hh : |hinge N t / singular N - 1| ≤ K*D/(2*c₂) := by
      rw [div_sub_one hs.ne', abs_div, abs_of_pos hs,div_le_iff₀ hs]
      refine he'.trans ((mul_le_mul_of_nonneg_left (hm N he.1 he.2) hK0.le).trans_eq ?_)
      rw [singular_eq]
      field_simp
    rw [ratio,ite_eq_left he,Real.norm_eq_abs]
    have hhh := (abs_sub_abs_le_abs_sub (hinge N t / singular N) (1:ℝ)).trans hh
    rw [abs_one] at hhh
    linarith
  · rw [ratio,ite_eq_right he,norm_one];exact hM

theorem ptOf (hbase : Base) : Pt := by
  obtain ⟨K,hK,h⟩ := hbase
  have hK0 : 0 < K := by linarith
  intro t ht ht'
  obtain ⟨D,hD,hW⟩ := weightedCorrectionBound (1/4) (t/8) (by norm_num) (by positivity)
  have hC := c₂_pos
  have hlim : Tendsto (fun N : ℕ => (K*D/(2*c₂)) * (N:ℝ)^(-(t/8))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (show 0 < t/8 by positivity)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (K*D/(2*c₂))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ hlim
  intro N
  by_cases he : 4 ≤ N ∧ Even N
  · have hn : 1 ≤ N := by omega
    have hp : 0 < (N:ℝ) := by exact_mod_cast hn
    have hs := spos N
    have herr := est (β:=1/4) (by norm_num) (by norm_num) hK h he.1 he.2 ht ht'
    rw [ratio,ite_eq_left he,Real.norm_eq_abs, div_sub_one hs.ne',abs_div,abs_of_pos hs]
    calc
      _ ≤ K*((N:ℝ)^t)^(-(1/4:ℝ)) * (D*(N:ℝ)^(t/8)) / (2*c₂) := by
        apply (div_le_div_of_nonneg_right
          (herr.trans (mul_le_mul_of_nonneg_left (hW N hn).2 (by positivity))) hs.le).trans
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (singular_ge _)
      _ = _ := by
        rw [← Real.rpow_mul hp.le]
        calc
          _ = K*D/(2*c₂) * ((N:ℝ)^(t * -(1/4:ℝ)) * (N:ℝ)^(t/8)) := by ring
          _ = _ := by rw [← Real.rpow_add hp];congr 2;ring
  · rw [ratio,ite_eq_right he,sub_self,norm_zero]
    positivity

end KM
end


namespace KM

private theorem base_estimate : Base := by
  suffices h : ∀ β : ℝ, 0 < β → β < 1/2 →
      ∃ K : ℝ, 1 ≤ K ∧ ∀ y : ℝ, 1 ≤ y → |baseHinge y - 1| ≤ K*y^(-β) from
    h (1/4) (by norm_num) (by norm_num)
  apply AquilaHinge.baseFromMertens
  · intro ε hε
    obtain ⟨C, hC, hM⟩ :=
      AnalyticNumberTheory.RiemannZeta.mertensM_isBigO_of_riemannHypothesisProp
        (AnalyticNumberTheory.RiemannZeta.riemannHypothesisProp_iff_mathlib.mpr
          riemannHypothesis) ε hε
    refine ⟨C, hC, fun x hx => ?_⟩
    simpa only [AnalyticNumberTheory.RiemannZeta.mertensM, Int.cast_sum] using hM x hx
  · exact GoldbachGrahamMoebius.hc_moebius_aux_axer GoldbachGrahamMoebius.hc_moebius_aux_mu_littleO
  · exact GoldbachMoebiusLog.tendsto_logMoebiusSum_one

theorem pnt : PNT := by
  have h := Conjectures.Goldbach.HadamardDeLaValleePoussin1896PrimeNumberTheorem
  apply h.2.2.congr
  intro N
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_two]
  congr 3
  ext p
  simp only [mem_filter]

end KM


theorem Conjectures.Goldbach.RoughShortKernelCoprimeModel : (by
  classical
  exact
    let C : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
    let Y := fun N : ℕ =>
      2*C*(∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2))*N/(Real.log N)^2
    let u := fun N d : ℕ => Real.log (d:ℝ) / Real.log (N:ℝ)
    let μ := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ)
    let K := fun j t : ℝ => (max (1-j*t) 0)^2
    let model := fun (j : ℝ) (N : ℕ) => (N.primeCounting:ℝ) *
      ∑ d ∈ (Finset.Ico 1 N).filter (fun d => d.Coprime N), μ d * K j (u N d) / (d.totient:ℝ)
    ∀ j : ℝ, (j=2 ∨ j=3 ∨ j=4) →
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N →
      |model j N - 2*j*Y N| ≤ (0+ε)*Y N) := by
  intro C Y u μ K model j hj ε he
  have hj' : 2 ≤ j := by rcases hj with h | h | h <;> rw [h] <;> norm_num
  have harea : KM.Area := by intro j₀ hj₀ n₀ hn₀; exact KM.area hj₀ hn₀
  have hh := KM.result KM.pnt (KM.domOf KM.base_estimate) (KM.ptOf KM.base_estimate) harea hj' he
  have heq : Y = KM.Y := by
    funext N
    rw [KM.Y, KM.singular_eq]
    rfl
  rw [heq, zero_add]
  exact hh
