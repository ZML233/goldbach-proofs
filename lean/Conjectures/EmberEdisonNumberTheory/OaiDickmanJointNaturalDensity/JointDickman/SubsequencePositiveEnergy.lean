import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphResidueMajorant
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HistogramOverlapEnergy
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TwoFormLocalBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PositiveArithmeticGraph
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoefficientTripleBound
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FirstFormMass

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/HistogramBoxEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem geometric_histogram_window_length {m B : ℕ} (hm : 0 < m) (hB : 1 ≤ B)
    {t L U : ℝ} (hLU : L ≤ U) (k : ℤ) :
    ((histogramWindowCells (channelFineCount m B) (((k : ℝ)*t+L)/B)
      (((k : ℝ)*t+U)/B)).card : ℝ)*channelMesh (channelFineCount m B) ≤ (U-L+2)/B := by
  have hBpos : 0 < B := by omega
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hBpos
  have horder : ((k : ℝ)*t+L)/B ≤ ((k : ℝ)*t+U)/B :=
    div_le_div_of_nonneg_right (by linarith) hB0.le
  have hh := histogramWindowCells_length (channelFineCount_pos hm hBpos) horder
  have hmesh : (B : ℝ)*channelMesh (channelFineCount m B) ≤ 1 := by
    refine (channelMesh_scale_bound hm hBpos).trans ?_
    simpa using Real.rpow_le_rpow_of_exponent_le
      (show (1 : ℝ) ≤ B by exact_mod_cast hB) (by norm_num : (-(1/10 : ℝ)) ≤ 0)
  refine hh.trans ?_
  apply (le_div_iff₀ hB0).mpr
  have he : (((k : ℝ)*t+U)/B-((k : ℝ)*t+L)/B)*(B : ℝ) = U-L := by field_simp; ring
  nlinarith

theorem manuscript_geometric_box_energy
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → ∀ᶠ B : ℕ in atTop,
      ∀ q : ℕ, [NeZero q] → q ≤ B →
      ∀ t L U : ℝ, 0 < t → L ≤ U → ∀ S : Finset ℤ,
      (∑ k ∈ S, manuscriptAmplitudeEnergy m B q
        (histogramWindowCells (channelFineCount m B) (((k : ℝ)*t+L)/B) (((k : ℝ)*t+U)/B))) ≤
        ((q : ℝ)/(q.totient : ℝ))*((U-L+2)/B)*C*((1+U-L)/t+1) := by
  obtain ⟨C,hC,hbound⟩ := manuscript_histogram_overlap_energy hSD hSW hM hMP
  refine ⟨C,hC,?_⟩
  intro m hm
  filter_upwards [hbound m hm,eventually_ge_atTop 1] with B hboundB hB
  intro q _ hq t L U ht hLU S
  have hBpos : 0 < B := by omega
  let J := fun k : ℤ => histogramWindowCells (channelFineCount m B)
    (((k : ℝ)*t+L)/B) (((k : ℝ)*t+U)/B)
  let E := fun k => ∑ i ∈ J k, ∑ r : (ZMod q)ˣ,
    (channelMesh (channelFineCount m B)/(q.totient : ℝ))*manuscriptChannel m B q (fun _ => 1) (i,r)^2
  have hδ := (channelMesh_pos (channelFineCount_pos hm hBpos)).le
  have hE : ∀ k, 0 ≤ E k := fun k => by dsimp [E]; positivity
  have hlocal (k : ℤ) : manuscriptAmplitudeEnergy m B q (J k) ≤
      ((q : ℝ)/(q.totient : ℝ))*((U-L+2)/B)*E k := by
    unfold manuscriptAmplitudeEnergy
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (geometric_histogram_window_length hm hB hLU k) (by positivity)) (hE k)
  have hsum := hboundB q hq t L U ht hLU S (fun _ => 1)
  have hprob : (∑ x, fullPrimeMass (auxiliaryPrimes B) x*(1 : ℝ)^2) = 1 := by
    simpa only [one_pow,mul_one,fullPrimeMass] using
      bernoulliSiteMass_sum (fun p : auxiliaryPrimes B => 1/(p.val : ℝ))
  rw [hprob,mul_one] at hsum
  calc
    _ ≤ ∑ k ∈ S, ((q : ℝ)/(q.totient : ℝ))*((U-L+2)/B)*E k := sum_le_sum (fun k _ => hlocal k)
    _ = ((q : ℝ)/(q.totient : ℝ))*((U-L+2)/B)*(∑ k ∈ S, E k) := (mul_sum _ _ _).symm
    _ ≤ _ := by
      have hc0 : 0 ≤ ((q : ℝ)/(q.totient : ℝ))*((U-L+2)/B) := by
        have : 0 ≤ U-L+2 := by linarith
        positivity
      exact (mul_le_mul_of_nonneg_left hsum hc0).trans_eq (by ring)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/ResidueBoxEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem sum_selected_cells_le_overlap {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset κ) (J : κ → Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (K : ℝ) (hK : ∀ i, ((S.filter (fun k => i ∈ J k)).card : ℝ) ≤ K) :
    (∑ k ∈ S, ∑ i ∈ J k, w i) ≤ K*∑ i, w i := by
  classical
  have he (k : κ) : (∑ i ∈ J k, w i) = ∑ i, if i ∈ J k then w i else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [he]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  have hc : (∑ k ∈ S, if i ∈ J k then w i else 0) =
      ((S.filter (fun k => i ∈ J k)).card : ℝ)*w i := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  rw [hc]
  exact mul_le_mul_of_nonneg_right (hK i) (hw i)

theorem manuscript_geometric_residue_energy
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → ∀ᶠ B : ℕ in atTop,
      ∀ q : ℕ, [NeZero q] → q ≤ B →
      ∀ t L U : ℝ, 0 < t → L ≤ U → ∀ S : Finset ℤ,
      ∀ g : (auxiliaryPrimes B → Bool) → ℝ,
      (∑ k ∈ S, manuscriptResidueEnergy m B q
        (histogramWindowCells (channelFineCount m B) (((k : ℝ)*t+L)/B) (((k : ℝ)*t+U)/B)) g) ≤
        ((q : ℝ)/(q.totient : ℝ))*((U-L+2)/B)*C*((1+U-L)/t+1)*
          (B : ℝ)^(-(1/40 : ℝ))*(∑ x, fullPrimeMass (auxiliaryPrimes B) x*g x^2) := by
  obtain ⟨C,hC,hbound⟩ := manuscriptChannel_residue_rate hSD hSW hM hMP
  refine ⟨C,hC,?_⟩
  intro m hm
  filter_upwards [hbound m hm,eventually_ge_atTop 1] with B hboundB hB
  intro q _ hq t L U ht hLU S g
  have hBpos : 0 < B := by omega
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hBpos
  let J := fun k : ℤ => histogramWindowCells (channelFineCount m B)
    (((k : ℝ)*t+L)/B) (((k : ℝ)*t+U)/B)
  let w := fun i : Fin (channelFineCount m B) => ∑ r : (ZMod q)ˣ,
    (channelMesh (channelFineCount m B)/(q.totient : ℝ))*
      (manuscriptChannel m B q g (i,r)-finiteResidueAverage (fun s => manuscriptChannel m B q g (i,s)))^2
  have hδ := (channelMesh_pos (channelFineCount_pos hm hBpos)).le
  have hw : ∀ i, 0 ≤ w i := fun i => by dsimp [w]; positivity
  have hmesh : (B : ℝ)*channelMesh (channelFineCount m B) ≤ 1 := by
    refine (channelMesh_scale_bound hm hBpos).trans ?_
    simpa using Real.rpow_le_rpow_of_exponent_le
      (show (1 : ℝ) ≤ B by exact_mod_cast hB) (by norm_num : (-(1/10 : ℝ)) ≤ 0)
  have hK : ∀ i, ((S.filter (fun k => i ∈ J k)).card : ℝ) ≤ (1+U-L)/t+1 := by
    intro i
    refine (histogramWindow_overlap hB0 ht hLU (channelFineCount_pos hm hBpos) S i).trans ?_
    exact add_le_add (div_le_div_of_nonneg_right (by linarith) ht.le) le_rfl
  have hsum := sum_selected_cells_le_overlap S J w hw _ hK
  have hglobal : (∑ i, w i) ≤ C*(B : ℝ)^(-(1/40 : ℝ))*
      (∑ x, fullPrimeMass (auxiliaryPrimes B) x*g x^2) := by
    simpa only [w,Fintype.sum_prod_type] using hboundB q hq g
  have hκ : 0 ≤ (1+U-L)/t+1 := by
    have : 0 ≤ 1+U-L := by linarith
    positivity
  have hlocal (k : ℤ) : manuscriptResidueEnergy m B q (J k) g ≤
      ((q : ℝ)/(q.totient : ℝ))*((U-L+2)/B)*(∑ i ∈ J k, w i) := by
    unfold manuscriptResidueEnergy
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (geometric_histogram_window_length hm hB hLU k) (by positivity))
      (sum_nonneg (fun i _ => hw i))
  calc
    _ ≤ ∑ k ∈ S, ((q : ℝ)/(q.totient : ℝ))*((U-L+2)/B)*(∑ i ∈ J k, w i) :=
      sum_le_sum (fun k _ => hlocal k)
    _ = ((q : ℝ)/(q.totient : ℝ))*((U-L+2)/B)*(∑ k ∈ S, ∑ i ∈ J k, w i) :=
      (mul_sum _ _ _).symm
    _ ≤ ((q : ℝ)/(q.totient : ℝ))*((U-L+2)/B)*(((1+U-L)/t+1)*
        (C*(B : ℝ)^(-(1/40 : ℝ))*(∑ x, fullPrimeMass (auxiliaryPrimes B) x*g x^2))) := by
      have hpref : 0 ≤ ((q : ℝ)/(q.totient : ℝ))*((U-L+2)/B) := by
        have : 0 ≤ U-L+2 := by linarith
        positivity
      exact mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hglobal hκ)) hpref
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/BlockCandidates.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

open Classical in
noncomputable def endpointSplits (B L : ℕ) (τ C : ℝ) (S : Finset ℕ) : Finset (Finset ℕ) :=
  S.powerset.filter (fun A => RegularPrimeSet B L τ C A ∧ RegularPrimeSet B L τ C (S \ A))

theorem mem_endpointSplits {B L : ℕ} {τ C : ℝ} {S A : Finset ℕ} :
    A ∈ endpointSplits B L τ C S ↔
      A ⊆ S ∧ RegularPrimeSet B L τ C A ∧ RegularPrimeSet B L τ C (S \ A) := by
  classical
  simp [endpointSplits]

theorem endpointSplits_card {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ C : ℝ, ∀ S : Finset ℕ,
      (endpointSplits B L τ C S).card ≤ B := by
  classical
  filter_upwards [regular_endpoint_subset_count hL hτ hτsmall] with B hB
  intro C S
  by_cases hn : (endpointSplits B L τ C S).Nonempty
  · obtain ⟨A,hA⟩ := hn
    obtain ⟨hAS,hreg,hrem⟩ := mem_endpointSplits.mp hA
    have hcount := hB C A (S \ A) hreg hrem
    have he : A ∪ (S \ A) = S := union_sdiff_of_subset hAS
    rw [he] at hcount
    exact (card_le_card (filter_subset _ _)).trans (by simpa only [card_powerset] using hcount)
  · simp only [not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact Nat.zero_le B

abbrev BlockCandidateIndex (M : ℕ) := (Fin M × Fin M) × (Finset ℕ × Finset ℕ)


noncomputable def candidateLow {M : ℕ} (e : BlockCandidateIndex M) : ℕ := ∏ p ∈ e.2.1, p
noncomputable def candidateHigh {M : ℕ} (e : BlockCandidateIndex M) : ℕ := ∏ p ∈ e.2.2, p
def candidateLag {M : ℕ} (e : BlockCandidateIndex M) : ℕ := e.1.2.val-e.1.1.val
noncomputable def candidateQuotient {M : ℕ} (e : BlockCandidateIndex M) : ℕ :=
  (candidateHigh e-candidateLow e)/candidateLag e

open Classical in
noncomputable def blockCandidatePool (B L M : ℕ) (τ C : ℝ) (S : Fin M → Finset ℕ) :
    Finset (BlockCandidateIndex M) :=
  (univ : Finset (Fin M × Fin M)).biUnion (fun ik =>
    ((endpointSplits B L τ C (S ik.1)).product (endpointSplits B L τ C (S ik.2))).image
      (fun ab => (ik,ab)))

def BlockCandidateAdmissible {M : ℕ} (B L T H : ℕ) (τ C : ℝ)
    (e : BlockCandidateIndex M) : Prop :=
  e.1.1 < e.1.2 ∧ H < candidateLag e ∧ candidateLag e < T ∧
  0 < candidateQuotient e ∧
  candidateHigh e = candidateLow e+candidateLag e*candidateQuotient e ∧
  (candidateLow e).Coprime (candidateHigh e) ∧
  (candidateLow e).Coprime (candidateQuotient e) ∧
  (candidateHigh e).Coprime (candidateQuotient e) ∧
  candidateQuotient e = ∏ p ∈ coefficientPrimeSet B (candidateQuotient e), p ∧
  RegularPrimeSet B L τ C (coefficientPrimeSet B (candidateQuotient e)) ∧
  (B : ℝ) ≤ Real.log (candidateQuotient e) ∧
  Real.log (candidateQuotient e) ≤ 2*B ∧
  T*candidateQuotient e ≤ candidateLow e ∧ candidateLow e ≤ 2*T*candidateQuotient e ∧
  T*candidateQuotient e ≤ candidateHigh e ∧ candidateHigh e ≤ 2*T*candidateQuotient e

open Classical in
noncomputable def blockCandidates (B L T H M : ℕ) (τ C : ℝ) (S : Fin M → Finset ℕ) :
    Finset (BlockCandidateIndex M) :=
  (blockCandidatePool B L M τ C S).filter (BlockCandidateAdmissible B L T H τ C)

theorem blockCandidatePool_card {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (M : ℕ) (S : Fin M → Finset ℕ),
      (blockCandidatePool B L M τ C S).card ≤ M^2*B^2 := by
  classical
  filter_upwards [endpointSplits_card hL hτ hτsmall] with B hB
  intro C M S
  unfold blockCandidatePool
  calc
    _ ≤ ∑ ik : Fin M × Fin M,
        (((endpointSplits B L τ C (S ik.1)).product
          (endpointSplits B L τ C (S ik.2))).image (fun ab => (ik,ab))).card := card_biUnion_le
    _ ≤ ∑ _ik : Fin M × Fin M, B*B := by
      apply sum_le_sum
      intro ik _
      exact card_image_le.trans (by
        rw [Finset.product_eq_sprod,Finset.card_product]
        exact Nat.mul_le_mul (hB C (S ik.1)) (hB C (S ik.2)))
    _ = _ := by simp [pow_two,mul_assoc]

theorem blockCandidates_card {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ) (S : Fin M → Finset ℕ),
      (blockCandidates B L T H M τ C S).card ≤ M^2*B^2 := by
  classical
  filter_upwards [blockCandidatePool_card hL hτ hτsmall] with B hB
  intro C T H M S
  exact (card_le_card (filter_subset _ _)).trans (hB C M S)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/CoefficientArcErrorScale.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

theorem coefficient_arc_error_scale {B T X η A C D F G E : ℝ}
    (hB : 1 ≤ B) (hT : 0 < T) (hX : 0 < X) (hη : 0 < η) (hscale : η*T ≤ B)
    (hA : 0 ≤ A) (_hC : 0 ≤ C) (hD : 0 ≤ D) (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hE : E ≤ X*(A*B^(-50 : ℝ)+C/B)*(D*B^(-(3/2 : ℝ))/(T*X))+
      B^12*(B^12+1)*((F/B)^2*((B^13)^10)⁻¹*G)) :
    T*B*E ≤ (D*(A+C)+2*F^2*G/η)*B^(-(3/2 : ℝ)) := by
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hBne := hBpos.ne'
  have hTB : T ≤ B/η := (le_div_iff₀ hη).mpr (by nlinarith [hscale])
  have hp50 : B*B^(-50 : ℝ) ≤ 1 := by
    have he : B*B^(-50 : ℝ) = B^(-49 : ℝ) := by
      calc
        _ = B^(1 : ℝ)*B^(-50 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hBpos]; norm_num
    rw [he]
    exact Real.rpow_le_one_of_one_le_of_nonpos hB (by norm_num)
  have hmain : T*B*(X*(A*B^(-50 : ℝ)+C/B)*(D*B^(-(3/2 : ℝ))/(T*X))) ≤
      D*(A+C)*B^(-(3/2 : ℝ)) := by
    calc
      _ = D*(A*(B*B^(-50 : ℝ))+C)*B^(-(3/2 : ℝ)) := by field_simp
      _ ≤ _ := by
        gcongr
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hp50 hA
  have hnum : B^12*(B^12+1) ≤ 2*B^24 := by
    have hone : 1 ≤ B^12 := one_le_pow₀ hB
    have hp : B^12*B^12 = B^24 := by ring
    nlinarith
  have hden : ((B^13)^10)⁻¹ ≤ (B^28)⁻¹ := by
    apply inv_anti₀ (by positivity)
    rw [← pow_mul]
    exact pow_le_pow_right₀ hB (by norm_num : 28 ≤ 13*10)
  have hfrac : (F/B)^2 ≤ F^2 := pow_le_pow_left₀ (by positivity) (div_le_self hF hB) 2
  have htail : B^12*(B^12+1)*((F/B)^2*((B^13)^10)⁻¹*G) ≤ 2*F^2*G/B^4 := by
    calc
      _ ≤ (2*B^24)*(F^2*(B^28)⁻¹*G) := by gcongr
      _ = _ := by field_simp
  have hp2 : B^(-2 : ℝ) ≤ B^(-(3/2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hB (by norm_num)
  have htail' : T*B*(B^12*(B^12+1)*((F/B)^2*((B^13)^10)⁻¹*G)) ≤
      (2*F^2*G/η)*B^(-(3/2 : ℝ)) := by
    calc
      _ ≤ (B/η)*B*(2*F^2*G/B^4) := by gcongr
      _ = (2*F^2*G/η)*B^(-2 : ℝ) := by
        rw [Real.rpow_neg hBpos.le,Real.rpow_ofNat]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hp2 (by positivity)
  calc
    _ ≤ T*B*(X*(A*B^(-50 : ℝ)+C/B)*(D*B^(-(3/2 : ℝ))/(T*X))+
        B^12*(B^12+1)*((F/B)^2*((B^13)^10)⁻¹*G)) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = T*B*(X*(A*B^(-50 : ℝ)+C/B)*(D*B^(-(3/2 : ℝ))/(T*X)))+
        T*B*(B^12*(B^12+1)*((F/B)^2*((B^13)^10)⁻¹*G)) := mul_add _ _ _
    _ ≤ D*(A+C)*B^(-(3/2 : ℝ))+(2*F^2*G/η)*B^(-(3/2 : ℝ)) := add_le_add hmain htail'
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/GraphCoefficientMass.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

noncomputable def graphCoefficientHarmonicTerm (B j : ℕ) (bc : ℕ × ℕ) : ℝ :=
  (coefficientWeight B bc.1 * coefficientWeight B bc.2 *
    coefficientWeight B (bc.1+j*bc.2)) / ((bc.1 : ℝ)*(bc.1+j*bc.2))

theorem graphCoefficientHarmonicTerm_nonneg (B j : ℕ) (bc : ℕ × ℕ) :
    0 ≤ graphCoefficientHarmonicTerm B j bc :=
  div_nonneg (mul_nonneg (mul_nonneg (coefficientWeight_nonneg B bc.1)
    (coefficientWeight_nonneg B bc.2)) (coefficientWeight_nonneg B (bc.1+j*bc.2)))
    (by positivity)

theorem graphCoefficientHarmonic_box
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop,
      ∀ T k j : ℕ, 0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) →
      k ∈ Ico B (4*B) → j ≠ 0 →
      (∑ bc ∈ coefficientDyadicBox T k, graphCoefficientHarmonicTerm B j bc) ≤
        (3*C/(T : ℝ))*singularFactor 24 j := by
  obtain ⟨C,hC,hbound⟩ := coefficient_three_form_bound hFord hM (δ := 1/2) (by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound, coefficientDyadicBox_scales] with B hB hscale
  intro T k j hT hTsize hk hj
  let q : ℕ := 2^k
  have hq : 0 < q := by dsimp [q]; positivity
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hlow : Real.exp ((1/2 : ℝ)*B) ≤ (q : ℝ) := (hscale T k hTsize hk).1
  have huv : T*q ≤ 4*T*q := by nlinarith
  have hwx : q ≤ 2*q := by omega
  have hlong₁ : Real.exp ((1/2 : ℝ)*B) ≤ (4*T*q : ℕ) - (T*q : ℝ) := by
    push_cast
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    nlinarith
  have hlong₂ : Real.exp ((1/2 : ℝ)*B) ≤ (2*q : ℕ) - (q : ℝ) := by
    push_cast
    linarith
  have hb := hB j (T*q) (4*T*q) q (2*q) hj huv hwx (by simpa only [Nat.cast_mul] using hlong₁) hlong₂
  have hD : (0 : ℝ) < (T*q : ℝ)^2 := sq_pos_of_pos (mul_pos hTr hqr)
  calc
    _ ≤ (∑ bc ∈ coefficientDyadicBox T k,
        coefficientWeight B bc.1 * coefficientWeight B bc.2 *
          coefficientWeight B (bc.1+j*bc.2)) / (T*q : ℝ)^2 := by
      rw [sum_div]
      apply sum_le_sum
      intro bc hbc
      have hbc' := mem_Ico.mp (mem_product.mp hbc).1
      have hlo : (T*q : ℝ) ≤ bc.1 := by exact_mod_cast hbc'.1
      have hhi : (T*q : ℝ) ≤ (bc.1+j*bc.2 : ℕ) := by
        exact_mod_cast (hbc'.1.trans (Nat.le_add_right _ _))
      have hden : (T*q : ℝ)^2 ≤ (bc.1 : ℝ)*(bc.1+j*bc.2 : ℕ) := by
        simpa only [pow_two] using mul_le_mul hlo hhi (mul_pos hTr hqr).le
          (by positivity : (0 : ℝ) ≤ bc.1)
      simp only [Nat.cast_add, Nat.cast_mul] at hden
      exact div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg (coefficientWeight_nonneg B bc.1)
          (coefficientWeight_nonneg B bc.2)) (coefficientWeight_nonneg B (bc.1+j*bc.2))) hD hden
    _ ≤ (C*((4*T*q : ℕ)-(T*q : ℝ))*((2*q : ℕ)-(q : ℝ))*singularFactor 24 j) /
        (T*q : ℝ)^2 := by
      apply div_le_div_of_nonneg_right _ hD.le
      simpa only [coefficientDyadicBox, q, sum_product, Nat.cast_mul, Nat.cast_ofNat] using hb
    _ = (3*C/(T : ℝ))*singularFactor 24 j := by
      push_cast
      field_simp
      ring


theorem graphCoefficientHarmonic_mass
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop,
      ∀ T j : ℕ, 0 < T → (T : ℝ) ≤ Real.exp ((1/10 : ℝ)*B) → j ≠ 0 →
      (∑ bc ∈ amplificationCoefficientPairs B T, graphCoefficientHarmonicTerm B j bc) ≤
        C*(B : ℝ)/(T : ℝ)*singularFactor 24 j := by
  obtain ⟨C,hC,hbox⟩ := graphCoefficientHarmonic_box hFord hM
  refine ⟨9*C, by positivity, ?_⟩
  filter_upwards [hbox] with B hB
  intro T j hT hTsize hj
  calc
    _ ≤ ∑ bc ∈ coefficientDyadicCover B T, graphCoefficientHarmonicTerm B j bc :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun bc _ _ => graphCoefficientHarmonicTerm_nonneg B j bc)
    _ = ∑ k ∈ Ico B (4*B),
        ∑ bc ∈ coefficientDyadicBox T k, graphCoefficientHarmonicTerm B j bc := by
      apply sum_biUnion
      intro k hk l hl hkl
      exact coefficientDyadicBox_disjoint T hkl
    _ ≤ ∑ _k ∈ Ico B (4*B), (3*C/(T : ℝ))*singularFactor 24 j :=
      sum_le_sum (fun k hk => hB T k j hT hTsize hk hj)
    _ = (9*C)*(B : ℝ)/(T : ℝ)*singularFactor 24 j := by
      have hcard : (Ico B (4*B)).card = 3*B := by simp; omega
      rw [sum_const, hcard, nsmul_eq_mul]
      push_cast
      ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Counting/SubsequencePositiveEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem nonzero_binLabel_correlation_along_forces_energy
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {ι : Type*} [Fintype ι]
    (J : ℕ) (hJ : 0 < J) (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (H : ℕ → ℕ → ℂ) (hH : ∀ N n, ‖H N n‖ ≤ 2)
    (r : ℕ → ℕ) (hr : StrictMono r) {β : ℂ} (hβ : β ≠ 0)
    (hmean : Tendsto (fun N => (∑ n ∈ range (r N),
      star (movingBinLabel J k z (r N) n) * H (r N) n)/(r N : ℂ)) atTop (nhds β)) :
    ∃ (s : ℕ → ℕ), StrictMono s ∧ ∃ e : ℝ, 0 < e ∧
      ∀ (L : ℕ) (τ : ℝ), 0 < L → 0 < τ → ∃ C₀ : ℝ, 0 ≤ C₀ ∧
        ∀ C : ℝ, C₀ ≤ C → ∀ᶠ B : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
          e ≤ firstFormEnergy B L τ C (amplificationOuterWeight B)
            (amplificationInnerWeight (amplificationMultiplier B)) (H (r (s N))) (r (s N)) /
              ((B : ℝ)*amplificationMultiplier B) := by
  let A : ℕ → ℕ → ℂ := fun N n => star (movingBinLabel J k z N n) * H N n
  have hA : ∀ N n, ‖A N n‖ ≤ 2 := by
    intro N n
    dsimp only [A]
    rw [norm_mul,norm_star]
    have hg := norm_binLabel_le_one (fun i => primeBin (N : ℝ) J (k i)) z hz n
    exact (mul_le_mul_of_nonneg_right hg (norm_nonneg _)).trans (by simpa using hH N n)
  obtain ⟨s,hs,W,hW,hl⟩ := exists_arithmetic_amplification_profile_along A (by norm_num) hA r hr hmean
  obtain ⟨d,hd,hdB⟩ := smooth_amplified_profile_lower hFord hSD hM hMP W (by rwa [hW])
  let δ : ℝ := d*‖β‖/2
  have hδ : 0 < δ := div_pos (mul_pos hd (norm_pos_iff.mpr hβ)) (by norm_num)
  refine ⟨s,hs,δ^2/2,div_pos (sq_pos_of_pos hδ) (by norm_num),?_⟩
  intro L τ hL hτ
  obtain ⟨C₀,hC₀,hCb⟩ := hdB L τ hL hτ
  refine ⟨C₀,hC₀,?_⟩
  intro C hC
  filter_upwards [hCb C hC amplificationMultiplier amplificationMultiplier_valid,
    amplificationMultiplier_valid,eventually_gt_atTop 1] with B hBW hTB hB
  apply binLabel_energy_of_amplified_limit J hJ k hk z hz H (r ∘ s) (hr.comp hs) hB hTB.1 L τ C hδ
    (w := W.correlation (amplificationPeriod B)
      (smoothResidueAmplification B L τ C (amplificationMultiplier B)))
  · rw [hW] at hBW
    dsimp only [δ]
    linarith
  · exact hl B L τ C (amplificationMultiplier B)

end JointDickman

end OAI

end
