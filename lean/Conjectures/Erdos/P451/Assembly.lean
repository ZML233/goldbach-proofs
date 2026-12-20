import Conjectures.Erdos.P451.Endpoint
import Conjectures.Erdos.P451.Estimate
import Conjectures.Erdos.P451.Support
import Conjectures.Erdos.P451.Tail
import Conjectures.Erdos.P451.Primes
import Conjectures.Erdos.P451.LocalFourier
import Conjectures.Erdos.P451.Counting

/-!
Construct a translate for the primes in the upper band. Dividing off the
lower band lets the smoothing width be a fixed fraction of the modulus.

The count uses the height estimate for a finite box of residue directions.
The exceptional set in that estimate is independent of the prime set.
-/
noncomputable section
namespace Erdos451
open Filter Finset Real

def HeightEstimate : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∀ B : ℕ,
    ∃ C : ℝ, ∃ r : ℕ, ∀ T : Finset ℤ, r < T.card →
      ∃ z : Fin m → ℤ, (∀ i, z i ∈ T) ∧
        ∀ (S : Finset ℕ) (H : ℝ), 1 ≤ H → (∀ i, ‖z i‖ ≤ H) →
          (∀ p ∈ S, Nat.Prime p) →
          (∀ p ∈ S, ∃ c : ℤ, ∀ i, ∃ y : ℤ, ‖y‖ ≤ (B : ℝ) ∧ (p : ℤ) ∣ z i - c * y) →
          ((m : ℝ) - 2) * log (∏ p ∈ S, (p : ℝ)) ≤
            ((m : ℝ) + 1) * log H + C

set_option maxHeartbeats 1000000 in
lemma exists_shift (hheight : HeightEstimate) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∃ δ : ℝ, ∃ t : ℕ,
      t ∈ Ico (2*k+1) ((2*k+1) + ⌈exp (2*η*k)⌉₊) ∧
      log (pp (smallBand k δ) : ℝ) ≤ η*k ∧
      ∀ p : ↥(largeBand k δ), (pp (smallBand k δ)*t) % p.val < p.val-k := by
  classical
  obtain ⟨δ, hδ, hδ1, hbands⟩ := prime_bands η hη
  obtain ⟨C, ρ, hC, hρ, hρ1, hlocal⟩ := local_fourier δ hδ hδ1
  obtain ⟨p₀, hf⟩ := eventually_atTop.1 hlocal
  let D := 16 * log C + 1
  have hD : 0 < D := by unfold D; linarith [log_nonneg hC]
  obtain ⟨B, hcount⟩ := count_small hheight frequency_labels (D+1) η (by positivity) hη
  have herr := tail_bound D η ρ hD hη hρ hρ1 B
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop p₀, hbands,
    local_support δ hδ hδ1, hcount, herr] with k hk hkp hband hs hc he
  obtain ⟨hlogR, hlogP, hcard⟩ := hband
  let R := pp (smallBand k δ)
  let P := largeBand k δ
  let M := 2*k+1
  let N := ⌈exp (2*η*k)⌉₊
  have hp : ∀ p ∈ P, Nat.Prime p := fun _ h => (large_props h).1
  have hu : ∀ p ∈ P, p < 2*k := fun _ h => (large_props h).2.2
  have hcop : ∀ p ∈ P, Nat.Coprime p R := fun _ h => large_coprime h
  have ne : ∀ p : ↥P, NeZero p.val := fun p => ⟨(hp p.val p.property).ne_zero⟩
  let c : (p : ↥P) → ZMod p.val → ℂ := fun p => coeff (width δ p.val)
  have hp₀ (p : ↥P) : p₀ ≤ p.val := hkp.trans (large_props p.property).2.1.le
  have hz : ∀ p, c p 0 = 1 := fun p => (hs p.val p.property).1
  have hb : ∀ p, ∀ j : ZMod p.val, j ≠ 0 → ‖c p j‖ ≤ ρ :=
    fun p => (hf p.val (hp₀ p)).1
  have hw : ∀ p, (∑ j : ZMod p.val, weight j * ‖c p j‖) ≤ C :=
    fun p => (hf p.val (hp₀ p)).2
  have htotal : (∑ h : Freq P, heightW h * ‖prodCoeff c h‖) ≤ exp (D * scale k) :=
    (bound_total c hw).trans (total_scale hk hcard hC)
  have ht := he N (Nat.le_ceil _) (Freq P) heightW
    (fun h => gap (theta R h)) (prodCoeff c) (fun h => waveSum M N (theta R h))
    one_le_heightW htotal (hc P R hp hu hcop hlogP)
    (near_coeff hk hp hu hcop hρ hρ1 c hz hb)
    (fun h => waveSum_bound M N (theta R h)) (fun h => far_wave M N k η (theta R h))
  obtain ⟨t, ht', hne⟩ := term_of_tail (R := R) (M := M) (N := N) c hz ht
  exact ⟨δ, t, ht', hlogR, fun p => (hs p.val p.property).2 (R*t) (hne p)⟩

lemma prime_avoidance (hheight : HeightEstimate) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, 2*k < n ∧
      (∀ p : ℕ, Nat.Prime p → k < p → p < 2*k →
        ¬ (p ∣ ∏ i ∈ Icc 1 k, (n-i))) ∧ (n : ℝ) ≤ exp (ε*k) := by
  let η := ε / 6
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [exists_shift hheight η hη, scale_room η hη] with k hx hr
  obtain ⟨δ, t, ht, hlog, hg⟩ := hx
  obtain ⟨hl, hu⟩ := mem_Ico.mp ht
  have hp := small_prod_pos k δ
  refine ⟨k+1+pp (smallBand k δ)*t, endpoint_lower hl hp, ?_, ?_⟩
  · intro p hpr hkp hpk
    exact endpoint_avoids hpr hkp (all_residues hg p hpr hkp hpk)
  · have he := endpoint_upper hη hr hp hlog hu
    rwa [show 6*η = ε by unfold η; ring] at he

end Erdos451
