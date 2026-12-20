import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcBudget
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcError
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcPrime
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcUnit
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcSieve
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Sufficient

/-! A single uniform character estimate suffices for every progression
used in the construction, including the zero frequency at the end. -/
namespace GN06.Arc
open GN06.Segments GN06.ColumnGraph GN06.ColumnGraph.Concrete

noncomputable section

variable {j k J N M d s : ℕ} {β C : ℝ} {S : Segment}

set_option maxRecDepth 16384 in
private theorem triangle {x y z w : ℂ} {a b c : ℝ}
    (h₁ : ‖x-y‖ ≤ a) (h₂ : ‖y-z‖ ≤ b) (h₃ : ‖w-z‖ ≤ c) :
    ‖x-w‖ ≤ a+b+c := by
  rw [norm_sub_rev] at h₃
  exact (norm_sub_le_norm_sub_add_norm_sub x z w).trans
    (add_le_add ((norm_sub_le_norm_sub_add_norm_sub x y z).trans (add_le_add h₁ h₂)) h₃)

set_option maxRecDepth 16384 in
private theorem leaf_cost (hj : 32 ≤ j) (hm : 0 < M)
    (hw : (d:ℝ)*(1+(J:ℝ)*|β|) ≤ 4*(2:ℝ)^(2*advance j)) :
    (2:ℝ)^(4096*j*j)*d*(1+(J:ℝ)*|β|) ≤ 4*((M:ℝ)*2^(3*advance j)) := by
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (tail_exp hj)
  have h₁ : (1:ℝ) ≤ M := by exact_mod_cast hm
  rw [mul_assoc]
  calc
    _ ≤ (2:ℝ)^(advance j) * (4*2^(2*advance j)) :=
      mul_le_mul hp hw (by positivity) (by positivity)
    _ = 4*(2:ℝ)^(3*advance j) := by
      rw [show 3*advance j = advance j + 2*advance j by omega,pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h₁) (by norm_num)

set_option maxRecDepth 16384 in
theorem comparison_cost (st : Stage S s j) (hj : 500 ≤ j)
    (hu : J ≤ 40001*SizeBudget.length S s j)
    (hc : 0 ≤ C) (hC : C ≤ (advance j:ℝ))
    (hw : (d:ℝ)*(1+(J:ℝ)*|β|) ≤ 4*(2:ℝ)^(2*advance j)) :
    (advance j:ℝ)^6 * (baseModulus S (2^s) j:ℝ) * (2:ℝ)^(3*advance j) +
      2^170*((J:ℝ)/(advance j:ℝ)^499+(advance j:ℝ)) +
      2^160*(2^160*((J:ℝ)*(C/2^(500*j)) + 2^(4096*j*j)*d*(1+(J:ℝ)*|β|))) ≤
      Rates.budget (advance j) (SizeBudget.length S s j) := by
  have h₀ : 32 ≤ j := by omega
  have hm := st.control.mpos
  have hb : 1 ≤ baseModulus S (2^s) j * 2^(3*advance j) :=
    Nat.mul_pos hm (Nat.pow_pos (by decide))
  rw [mul_assoc ((advance j:ℝ)^6)]
  refine aggregate ?_ ?_ ?_ ?_ hc hC ?_ (leaf_cost h₀ hm hw)
  · exact_mod_cast large_scale hj
  · exact_mod_cast hb
  · exact_mod_cast stage_reserve st h₀
  · exact_mod_cast hu
  · exact_mod_cast denominator j

set_option maxRecDepth 16384 in
/-- The two constants are chosen before the index and the old segment.
Thus the estimate is uniform under all later amplification steps. -/
theorem primeComparison (h : Character) (s : ℕ) : ∃ i, PrimeComparison s i := by
  obtain ⟨C,hc,hp⟩ := primeArc_of_periodic (periodicPrime_of_character h)
  obtain ⟨L,hl,hs⟩ := sieve_bound
  obtain ⟨i,hi⟩ := exists_nat_gt (max C L)
  refine ⟨i+500,?_⟩
  intro j hj S st
  have hj' : 500 ≤ j := by omega
  have hj₀ : 5 ≤ j := by omega
  let K := advance j
  let M := baseModulus S (2^s) j
  have hk : 1000000*j ≤ K := SizeBudget.advance_lower (by omega)
  have ih : max C L ≤ (K:ℝ) := hi.le.trans (by exact_mod_cast (by omega : i ≤ K))
  have hm : 0 < M := st.control.mpos
  have hM : M ≤ 2^(K/16) := st.control.mod_le.trans st.control.limit
  have ht : ∀ p ∈ primes M K, 2^j ≤ p ∧ p < 2^(1024*j) := by
    intro p h
    obtain ⟨hr,hu,hn⟩ := mem_primes.mp h
    exact ⟨st.sizes.prime p hu hn,hr.trans_lt st.sizes.window⟩
  have hN : 0 < SizeBudget.length S s j :=
    (Nat.pow_pos (by decide : 0 < 2)).trans_le st.sizes.powerN
  apply fourier_of_series (by unfold Rates.budget; positivity)
  intro J r hJ hr hlo hhi ξ
  obtain ⟨h₁,h₂⟩ := interval_length hm st.sizes.upper hlo hhi hN
  obtain ⟨d,a,β,hd,hu,rfl,hb⟩ := approximate ξ (Nat.pow_pos (n := 2*K) (by decide : 0 < 2))
  rw [Nat.cast_pow,Nat.cast_ofNat] at hb
  obtain ⟨ha,hq,hβ,hw,he⟩ := error_main (by omega : 1000 ≤ K) hm hM hd hu hb hlo hhi h₁ hc
    ((le_max_left _ _).trans ih)
  have hu' := unitWeight_le hm hd hj₀ st.large.model hu ht
  have h₃ := hp hm hd hJ hr ha hq hhi hu' a β hβ
  have h₄ := series_extra_common hd hj₀ st.large.model hu ht J r (a/(d:ℝ)+β)
  have h₅ := hs hj₀ ht hd J r a β
  exact (triangle (h₃.trans he) h₄ h₅).trans
    (comparison_cost st hj' h₂ hl.le ((le_max_right _ _).trans ih) hw)

end
end GN06.Arc
