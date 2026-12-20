import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoarseErrorLimit
import Mathlib.RingTheory.Coprime.Lemmas
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphResidueMajorant
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimePairCorrelations
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.UnsmoothingPowerBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.ShortIntervalConsequences

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/DivisorEdgeEndpoints.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology


theorem natural_divisor_edge_endpoints {a b c m : ℕ} {j : ℤ}
    (hc : 0 < c) (ha : c ∣ a*m+1) (hb : c ∣ b*m+1)
    (he : (a : ℤ)-b = j*c) :
    ((b*((a*m+1)/c) : ℕ) : ℤ)+j = ((a*((b*m+1)/c) : ℕ) : ℤ) := by
  have hqa : (c : ℤ)*((a*m+1)/c : ℕ) = (a : ℤ)*m+1 := by
    exact_mod_cast Nat.mul_div_cancel' ha
  have hqb : (c : ℤ)*((b*m+1)/c : ℕ) = (b : ℤ)*m+1 := by
    exact_mod_cast Nat.mul_div_cancel' hb
  change (b : ℤ)*(((a*m+1)/c : ℕ) : ℤ)+j =
    (a : ℤ)*(((b*m+1)/c : ℕ) : ℤ)
  apply mul_left_cancel₀ (show (c : ℤ) ≠ 0 by exact_mod_cast (ne_of_gt hc))
  linear_combination (b : ℤ)*hqa - (a : ℤ)*hqb - he


theorem natural_divisor_edge_inverse {a b c n : ℕ} {j : ℤ}
    (ha : 0 < a) (hc : 0 < c) (hn : 0 < n) (hb : b ∣ n)
    (he : (a : ℤ)-b = j*c) (hcop : a.Coprime j.natAbs)
    (hdiv : (a : ℤ) ∣ (n : ℤ)+j) :
    ∃! m : ℕ, c*(n/b) = a*m+1 := by
  have hb0 : 0 < b := Nat.pos_of_dvd_of_pos hb hn
  have hnb : b*(n/b) = n := Nat.mul_div_cancel' hb
  have hcop' : IsCoprime (a : ℤ) j := by
    have h := hcop.isCoprime
    exact h.of_isCoprime_of_dvd_right Int.dvd_natAbs_self
  have hd' : (a : ℤ) ∣ (b : ℤ)*((n/b : ℕ) : ℤ)+j := by
    have hid : (b : ℤ)*((n/b : ℕ) : ℤ) = n := by exact_mod_cast hnb
    rwa [hid]
  obtain ⟨m,hm⟩ := (divisor_edge_iff he hcop').mpr hd'
  have hnq : 0 < n/b := Nat.div_pos (Nat.le_of_dvd hn hb) hb0
  have hmul : 0 ≤ (a : ℤ)*m := by
    have hcz : (1 : ℤ) ≤ (c : ℤ)*((n/b : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_pos hc hnq
    linarith
  have hm0 : 0 ≤ m := nonneg_of_mul_nonneg_right hmul (by exact_mod_cast ha)
  refine ⟨m.toNat,?_,?_⟩
  · have heq : (c : ℤ)*((n/b : ℕ) : ℤ) = (a : ℤ)*(m.toNat : ℤ)+1 := by
      simpa only [Int.toNat_of_nonneg hm0] using hm
    exact_mod_cast heq
  · intro m' hm'
    apply Nat.eq_of_mul_eq_mul_left ha
    have hmnat : c*(n/b) = a*m.toNat+1 := by
      have heq : (c : ℤ)*((n/b : ℕ) : ℤ) = (a : ℤ)*(m.toNat : ℤ)+1 := by
        simpa only [Int.toNat_of_nonneg hm0] using hm
      exact_mod_cast heq
    omega


theorem centered_binLabel_graph_endpoints {ι : Type*} [Fintype ι]
    (J : ℕ) (hJ : 0 < J) (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (z : ι → ℂ) (μ : ℂ) (B : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ D ∈ (auxiliaryPrimes B).powerset,
      ∀ E ∈ (auxiliaryPrimes B).powerset, ∀ a m : ℕ,
      (∏ p ∈ D, p) ∣ a*m+1 →
      movingBinLabel J k z N (a*m+1)-μ =
        movingBinLabel J k z N ((∏ p ∈ E, p)*((a*m+1)/(∏ p ∈ D, p)))-μ := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (binLabel_auxiliary_multipliers J hJ k hk z B)] with N hN
  intro D hD E hE a m hdiv
  have hquot : (∏ p ∈ D, p)*((a*m+1)/(∏ p ∈ D, p)) = a*m+1 :=
    Nat.mul_div_cancel' hdiv
  have hc := hN D hD ((a*m+1)/(∏ p ∈ D, p))
  have hb := hN E hE ((a*m+1)/(∏ p ∈ D, p))
  change binLabel _ z (a*m+1)-μ = binLabel _ z _-μ
  rw [hquot] at hc
  rw [hc,hb]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/DivisorEdgeReindex.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def divisorEdgeInverse (a b c n : ℕ) : ℕ := (c*(n/b)-1)/a

noncomputable def divisorEdgeOld (a b c N : ℕ) : Finset ℕ :=
  (range N).filter (fun m => a*m < N ∧ b*m < N ∧ c ∣ a*m+1 ∧ c ∣ b*m+1)

noncomputable def divisorEdgeNew (a b c N : ℕ) (j : ℤ) : Finset ℕ :=
  (Icc 1 (b*N)).filter (fun n => b ∣ n ∧ (a : ℤ) ∣ (n : ℤ)+j ∧
    a*divisorEdgeInverse a b c n < N ∧ b*divisorEdgeInverse a b c n < N)

theorem divisorEdgeInverse_eq {a b c n m : ℕ} (ha : 0 < a)
    (h : c*(n/b) = a*m+1) : divisorEdgeInverse a b c n = m := by
  unfold divisorEdgeInverse
  rw [h,Nat.add_sub_cancel,Nat.mul_div_cancel_left m ha]


theorem divisorEdge_forward_mem {a b c N : ℕ} {j : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : (a : ℤ)-b = j*c) {m : ℕ} (hm : m ∈ divisorEdgeOld a b c N) :
    b*((a*m+1)/c) ∈ divisorEdgeNew a b c N j ∧
      divisorEdgeInverse a b c (b*((a*m+1)/c)) = m := by
  classical
  obtain ⟨_,ham,hbm,hca,hcb⟩ := mem_filter.mp hm
  let z := (a*m+1)/c
  have hcz : c*z = a*m+1 := Nat.mul_div_cancel' hca
  have hz : 0 < z := by nlinarith
  have hdiv : b ∣ b*z := dvd_mul_right b z
  have hnb : (b*z)/b = z := Nat.mul_div_cancel_left z hb
  have hinv : divisorEdgeInverse a b c (b*z) = m :=
    divisorEdgeInverse_eq ha (by rw [hnb]; exact hcz)
  refine ⟨?_,hinv⟩
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨Nat.mul_pos hb hz,?_⟩,hdiv,?_,?_,?_⟩
  · have hzN : z ≤ N := (Nat.div_le_self _ _).trans (by omega)
    exact Nat.mul_le_mul_left b hzN
  · have hends := natural_divisor_edge_endpoints hc hca hcb he
    rw [hends]
    exact_mod_cast (dvd_mul_right a ((b*m+1)/c))
  · change a*divisorEdgeInverse a b c (b*z) < N
    rwa [hinv]
  · change b*divisorEdgeInverse a b c (b*z) < N
    rwa [hinv]

theorem divisorEdge_inverse_mem {a b c N : ℕ} {j : ℤ}
    (ha : 0 < a) (hc : 0 < c) (he : (a : ℤ)-b = j*c)
    (hcop : a.Coprime j.natAbs) {n : ℕ} (hn : n ∈ divisorEdgeNew a b c N j) :
    divisorEdgeInverse a b c n ∈ divisorEdgeOld a b c N ∧
      b*((a*divisorEdgeInverse a b c n+1)/c) = n := by
  classical
  obtain ⟨hnrange,hbn,hd,ham,hbm⟩ := mem_filter.mp hn
  have hn0 : 0 < n := (mem_Icc.mp hnrange).1
  obtain ⟨m,hm,_⟩ := natural_divisor_edge_inverse ha hc hn0 hbn he hcop hd
  have hinv : divisorEdgeInverse a b c n = m := divisorEdgeInverse_eq ha hm
  have hca : c ∣ a*m+1 := by rw [← hm]; exact dvd_mul_right c (n/b)
  have hcb : c ∣ b*m+1 := by
    have hdiff : (c : ℤ) ∣ (a : ℤ)-b := ⟨j,by simpa only [mul_comm] using he⟩
    have hx : (c : ℤ) ∣ (a : ℤ)*m+1 := by exact_mod_cast hca
    have hy := dvd_sub hx (dvd_mul_of_dvd_left hdiff (m : ℤ))
    have hz : (a : ℤ)*m+1-((a : ℤ)-b)*m = (b : ℤ)*m+1 := by ring
    rw [hz] at hy
    exact_mod_cast hy
  have hmN : m < N := by
    rw [hinv] at ham
    exact (Nat.le_mul_of_pos_left m ha).trans_lt ham
  rw [hinv]
  refine ⟨mem_filter.mpr ⟨mem_range.mpr hmN,?_,?_,?_,?_⟩,?_⟩
  · simpa only [hinv] using ham
  · simpa only [hinv] using hbm
  · simpa only [hinv] using hca
  · simpa only [hinv] using hcb
  · rw [← hm,Nat.mul_div_cancel_left _ hc]
    exact Nat.mul_div_cancel' hbn

theorem sum_divisorEdge_reindex {M : Type*} [AddCommMonoid M]
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {j : ℤ} (he : (a : ℤ)-b = j*c) (hcop : a.Coprime j.natAbs)
    (N : ℕ) (F : ℕ → M) :
    (∑ m ∈ divisorEdgeOld a b c N, F m) =
      ∑ n ∈ divisorEdgeNew a b c N j, F (divisorEdgeInverse a b c n) := by
  classical
  apply sum_bij (fun m _ => b*((a*m+1)/c))
  · intro m hm
    exact (divisorEdge_forward_mem ha hb hc he hm).1
  · intro m hm k hk heq
    have hm' := (divisorEdge_forward_mem ha hb hc he hm).2
    have hk' := (divisorEdge_forward_mem ha hb hc he hk).2
    rw [← hm',← hk',heq]
  · intro n hn
    have h := divisorEdge_inverse_mem ha hc he hcop hn
    exact ⟨_,h.1,h.2⟩
  · intro m hm
    rw [(divisorEdge_forward_mem ha hb hc he hm).2]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/WeightedDivisorEdge.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology


theorem weighted_divisor_edge_reindex {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {j : ℤ}
    (he : (a : ℤ)-b = j*c) (hcop : a.Coprime j.natAbs)
    (N : ℕ) (w : ℕ → ℝ) (F : ℕ → ℂ)
    (hFa : ∀ n, F (a*n) = F n) (hFb : ∀ n, F (b*n) = F n)
    (hFc : ∀ n, F (c*n) = F n) :
    (∑ m ∈ divisorEdgeOld a b c N,
      w m * (star (F (a*m+1)) * F (b*m+1)).re) =
    ∑ n ∈ divisorEdgeNew a b c N j,
      w (divisorEdgeInverse a b c n) * (star (F n) * F ((n : ℤ)+j).toNat).re := by
  rw [sum_divisorEdge_reindex ha hb hc he hcop]
  apply sum_congr rfl
  intro n hn
  let m := divisorEdgeInverse a b c n
  obtain ⟨hm,hback⟩ := divisorEdge_inverse_mem ha hc he hcop hn
  obtain ⟨_,_,_,hca,hcb⟩ := mem_filter.mp hm
  have hfirst : F (a*m+1) = F n := by
    have hq : c*((a*m+1)/c) = a*m+1 := Nat.mul_div_cancel' hca
    calc
      _ = F ((a*m+1)/c) := by
        have ht := hFc ((a*m+1)/c)
        rwa [hq] at ht
      _ = F (b*((a*m+1)/c)) := (hFb _).symm
      _ = F n := by rw [hback]
  have hend : (n : ℤ)+j = ((a*((b*m+1)/c) : ℕ) : ℤ) := by
    rw [← hback]
    exact natural_divisor_edge_endpoints hc hca hcb he
  have hsecond : F (b*m+1) = F ((n : ℤ)+j).toNat := by
    have hq : c*((b*m+1)/c) = b*m+1 := Nat.mul_div_cancel' hcb
    rw [hend, Int.toNat_natCast, hFa]
    have ht := hFc ((b*m+1)/c)
    rwa [hq] at ht
  change w m * (star (F (a*m+1)) * F (b*m+1)).re = _
  rw [hfirst,hsecond]


theorem centered_movingBinLabel_invariant {ι : Type*} [Fintype ι]
    (J : ℕ) (hJ : 0 < J) (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (z : ι → ℂ) (μ : ℂ) (B : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ A ∈ (auxiliaryPrimes B).powerset, ∀ n,
      movingBinLabel J k z N ((∏ p ∈ A, p)*n)-μ = movingBinLabel J k z N n-μ := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (binLabel_auxiliary_multipliers J hJ k hk z B)] with N hN A hA n
  exact congrArg (fun v : ℂ => v-μ) (hN A hA n)


theorem weighted_binLabel_edge_reindex {ι : Type*} [Fintype ι]
    (J : ℕ) (hJ : 0 < J) (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (z : ι → ℂ) (μ : ℂ) (B : ℕ) (w : ℕ → ℕ → ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ A ∈ (auxiliaryPrimes B).powerset,
      ∀ E ∈ (auxiliaryPrimes B).powerset, ∀ D ∈ (auxiliaryPrimes B).powerset,
      ∀ j : ℤ, ((∏ p ∈ A, p : ℕ) : ℤ)-(∏ p ∈ E, p : ℕ) = j*(∏ p ∈ D, p : ℕ) →
      (∏ p ∈ A, p).Coprime j.natAbs →
      (∑ m ∈ divisorEdgeOld (∏ p ∈ A, p) (∏ p ∈ E, p) (∏ p ∈ D, p) N,
        w N m * (star (movingBinLabel J k z N ((∏ p ∈ A, p)*m+1)-μ) *
          (movingBinLabel J k z N ((∏ p ∈ E, p)*m+1)-μ)).re) =
      ∑ n ∈ divisorEdgeNew (∏ p ∈ A, p) (∏ p ∈ E, p) (∏ p ∈ D, p) N j,
        w N (divisorEdgeInverse (∏ p ∈ A, p) (∏ p ∈ E, p) (∏ p ∈ D, p) n) *
          (star (movingBinLabel J k z N n-μ) *
            (movingBinLabel J k z N ((n : ℤ)+j).toNat-μ)).re := by
  filter_upwards [centered_movingBinLabel_invariant J hJ k hk z μ B] with N hN
  intro A hA E hE D hD j he hcop
  have hp (S : Finset ℕ) (hS : S ∈ (auxiliaryPrimes B).powerset) : 0 < ∏ p ∈ S, p :=
    prod_pos (fun p hp => (auxiliaryPrimes_prime B p (mem_powerset.mp hS hp)).pos)
  exact weighted_divisor_edge_reindex (hp A hA) (hp E hE) (hp D hD) he hcop N (w N)
    (fun n => movingBinLabel J k z N n-μ) (hN A hA) (hN E hE) (hN D hD)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeBilinearReduction.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset


theorem prime_bilinear_kernel_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (Q X Y : ℕ) (P : Finset ℕ) (b : ℕ → ℂ) (c : ℤ → ℂ) (θ : ℝ) (a : ℤ),
    2 ≤ Q → (∀ p ∈ P, p.Prime ∧ p ≤ Q) →
    (∀ p ∈ P, ∀ r ∈ P, r-p ≤ X) →
    (∀ p ∈ P, ‖b p‖ ≤ Real.log Q) →
    (∀ n ∈ Ico a (a+Y), ‖c n‖ ≤ 1) →
    ‖∑ n ∈ Ico a (a+Y), c n * ∑ p ∈ P, b p * additivePhase (θ*p*n)‖^2 ≤
      C*((Q:ℝ)*Real.log Q*(Y:ℝ)^2 + (Q:ℝ)*
        ∑ h ∈ Icc 1 X, ((h:ℝ)/h.totient)*geometricSquareKernel (2*Y) (θ*h)) := by
  obtain ⟨C₁,hC₁,hpair⟩ := prime_even_kernel_bound
  obtain ⟨C₂,hC₂,hcount⟩ := chebyshevPrimeCountingInput
  refine ⟨4*C₂+2*C₁,by positivity,?_⟩
  intro Q X Y P b c θ a hQ hP hspan hb hc
  have hQ' : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  have hlog : 0 < Real.log Q := Real.log_pos (by linarith)
  have hcountP : (P.card:ℝ) ≤ C₂*(Q:ℝ)/Real.log Q := by
    have hsub : P ⊆ Nat.primesLE Q := fun p hp => Nat.mem_primesLE.mpr ⟨(hP p hp).2,(hP p hp).1⟩
    have hcard : (P.card:ℝ) ≤ Nat.primeCounting Q := by
      exact_mod_cast (card_le_card hsub).trans_eq (Nat.primesLE_card_eq_primeCounting Q)
    exact hcard.trans (by simpa using hcount Q hQ')
  let K := fun h : ℤ => geometricSquareKernel (2*Y) (θ*h)
  have hK : ∀ h, 0 ≤ K h := fun h => geometricSquareKernel_nonneg _ _
  have heven : ∀ h, K (-h) = K h := by
    intro h
    simp only [K,Int.cast_neg,mul_neg,geometricSquareKernel_neg]
  have hpairs := hpair Q X P hQ hP hspan K hK heven
  have hgeom (p r : ℕ) :
      ‖∑ u ∈ Ico (0:ℤ) (2*Y), additivePhase (θ*((p:ℝ)-r)*u)‖^2 = K ((r:ℤ)-p) := by
    have hg := geometricSquareKernel_int_Ico (2*Y) (θ*((p:ℝ)-r))
    simp only [Nat.cast_mul,Nat.cast_ofNat] at hg
    rw [hg]
    change geometricSquareKernel (2*Y) (θ*((p:ℝ)-r)) =
      geometricSquareKernel (2*Y) (θ*(((r:ℤ)-p:ℤ):ℝ))
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
      show θ*((p:ℝ)-r) = -(θ*((r:ℝ)-p)) by ring,geometricSquareKernel_neg]
  have hcoeff : (∑ p ∈ P, ∑ r ∈ P, ‖b p‖*‖b r‖*
      ‖∑ u ∈ Ico (0:ℤ) (2*Y), additivePhase (θ*((p:ℝ)-r)*u)‖^2) ≤
      (Real.log Q)^2 * ∑ p ∈ P, ∑ r ∈ P, K ((r:ℤ)-p) := by
    simp only [mul_sum]
    apply sum_le_sum
    intro p hp
    apply sum_le_sum
    intro r hr
    rw [hgeom]
    apply mul_le_mul_of_nonneg_right _ (hK _)
    simpa only [pow_two] using mul_le_mul (hb p hp) (hb r hr) (norm_nonneg _) hlog.le
  have hmain := (smoothed_bilinear_bound P b c θ a Y hc).trans
    (hcoeff.trans (mul_le_mul_of_nonneg_left hpairs (sq_nonneg (Real.log Q))))
  have hdiag : (Real.log Q)^2*(P.card:ℝ)*(2*(Y:ℝ))^2 ≤
      4*C₂*((Q:ℝ)*Real.log Q*(Y:ℝ)^2) := by
    have hh := mul_le_mul_of_nonneg_left hcountP
      (show 0 ≤ (Real.log Q)^2*(2*(Y:ℝ))^2 by positivity)
    convert hh using 1 <;> field_simp
    ring
  have heq : (Real.log Q)^2*((P.card:ℝ)*K 0 +
      2*C₁*(Q:ℝ)/(Real.log Q)^2 * ∑ h ∈ Icc 1 X, ((h:ℝ)/h.totient)*K h) =
      (Real.log Q)^2*(P.card:ℝ)*(2*(Y:ℝ))^2 +
      2*C₁*((Q:ℝ)*∑ h ∈ Icc 1 X, ((h:ℝ)/h.totient)*K h) := by
    simp only [K,Int.cast_zero,mul_zero,geometricSquareKernel_zero,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  rw [heq] at hmain
  have hA : 0 ≤ (Q:ℝ)*Real.log Q*(Y:ℝ)^2 := by positivity
  have hB : 0 ≤ (Q:ℝ)*∑ h ∈ Icc 1 X, ((h:ℝ)/h.totient)*K h := by
    apply mul_nonneg (Nat.cast_nonneg _)
    exact sum_nonneg (fun h _ => mul_nonneg (by positivity) (hK h))
  change _ ≤ (4*C₂+2*C₁)*((Q:ℝ)*Real.log Q*(Y:ℝ)^2 +
    (Q:ℝ)*∑ h ∈ Icc 1 X, ((h:ℝ)/h.totient)*K h)
  nlinarith [mul_nonneg hC₂ hB,mul_nonneg hC₁.le hA]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/SmoothCoefficientMinorArc.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter Finset
open scoped Topology

noncomputable def smoothCoefficientAdditiveSum (B : ℕ) (X θ : ℝ) (w : ℝ → ℝ) : ℂ :=
  ∑' n : ℕ, (coefficientWeight B n : ℂ)*(w (n/X) : ℂ)*additivePhase ((n : ℝ)*θ)

theorem coefficient_partial_sum_from_zero (B Y : ℕ) (θ : ℝ) :
    (∑ n ∈ Icc 0 Y, (coefficientWeight B n : ℂ)*additivePhase ((n : ℝ)*θ)) =
      coefficientAdditivePartialSum B Y θ := by
  unfold coefficientAdditivePartialSum
  symm
  apply sum_subset (by intro n hn; simp only [mem_Icc] at *; omega)
  intro n hn hnot
  have hn0 : n = 0 := by simp only [mem_Icc] at *; omega
  subst n
  simp [coefficientWeight]

open Classical in
theorem smooth_coefficient_minorArc_bound
    (hMV : PublishedInputs.MultiplicativeExponentialInput)
    {a b ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop, ∀ X θ : ℝ, 0 < X →
      (9/10 : ℝ)*B ≤ Real.log X →
      ¬ InRationalArc θ ((B : ℝ)^12) ((B : ℝ)^13/X) →
      ∀ (w w' : ℝ → ℝ) (M N : ℝ), 0 ≤ M → 0 ≤ N →
      (∀ t, HasDerivAt w (w' t) t) → Continuous w' →
      (∀ t, |w t| ≤ M) → (∀ t, |w' t| ≤ N) →
      (∀ t, t ≤ a ∨ b < t → w t = 0) →
      ‖smoothCoefficientAdditiveSum B X θ w‖ ≤
        C*b*(2*M+N*(b-a))*X*(B : ℝ)^(-1/2+ε) := by
  obtain ⟨C,hC,hbound⟩ := coefficient_minorArc_power_bound hMV hε
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,minorArc_support_window (b := b) ha,eventually_ge_atTop 1]
    with B hboundB hwindow hB
  intro X θ hX hlogX hminor w w' M N hM hN hw hw' hwbound hw'bound hsupport
  obtain ⟨hXlarge,hwindowX⟩ := hwindow X hX hlogX
  have hb : 0 < b := ha.trans_le hab
  let D := C*b*X*(B : ℝ)^(-1/2+ε)
  have hpartial : ∀ t ∈ Set.Icc (a*X) (b*X),
      ‖∑ n ∈ Icc 0 ⌊t⌋₊, (coefficientWeight B n : ℂ)*additivePhase ((n : ℝ)*θ)‖ ≤ D := by
    intro t ht
    obtain ⟨hY,hlogY,hXY,hYb⟩ := hwindowX t ht
    rw [coefficient_partial_sum_from_zero]
    exact (hboundB ⌊t⌋₊ X θ hY hlogY hXlarge hXY hminor).trans
      (by
        dsimp [D]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg B) _)
        nlinarith)
  have htest := complex_partial_summation_bound
    (fun n => (coefficientWeight B n : ℂ)*additivePhase ((n : ℝ)*θ))
    (scaledOscillatoryTest w 0 X) (scaledOscillatoryTestDeriv w w' 0 X)
    (a := a*X) (b := b*X) (D := D) (M := M) (N := N/X)
    (mul_nonneg ha.le hX.le) (mul_le_mul_of_nonneg_right hab hX.le)
    (by dsimp [D]; positivity) hM (div_nonneg hN hX.le)
    (fun t _ => hasDerivAt_scaledOscillatoryTest (hw (t/X)))
    (scaledOscillatoryTestDeriv_continuous (continuous_iff_continuousAt.mpr (fun t => (hw t).continuousAt)) hw' 0 X).continuousOn
    (fun t _ => scaledOscillatoryTest_norm_le (hwbound (t/X)))
    (fun t _ => by
      simpa using scaledOscillatoryTestDeriv_norm_le (ξ := 0) hX
        (hwbound (t/X)) (hw'bound (t/X))) hpartial
  have hsum := tsum_eq_Ioc_of_scaled_support ha.le hab hX hsupport
    (fun n => (coefficientWeight B n : ℂ)*(w (n/X) : ℂ)*additivePhase ((n : ℝ)*θ))
    (fun n hn => by simp [hn])
  have hsum' : smoothCoefficientAdditiveSum B X θ w =
      ∑ n ∈ Ioc ⌊a*X⌋₊ ⌊b*X⌋₊,
        scaledOscillatoryTest w 0 X n *
          ((coefficientWeight B n : ℂ)*additivePhase ((n : ℝ)*θ)) := by
    rw [smoothCoefficientAdditiveSum,hsum]
    apply sum_congr rfl
    intro n _
    simp only [scaledOscillatoryTest,oscillatoryTest,zero_mul]
    have hzero : additivePhase 0 = 1 := by simp [additivePhase]
    rw [hzero,mul_one]
    ring
  rw [hsum']
  refine htest.trans_eq ?_
  dsimp [D]
  field_simp

end JointDickman

end OAI

end
