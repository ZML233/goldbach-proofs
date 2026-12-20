import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.DivisorGraphSupport
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HistogramProductError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TensorCutoff
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.MonotoneSumComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogScaleComparison
import Mathlib.Order.Interval.Set.Union
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SignedRemainderError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphResidueMean
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.KernelDifferenceMoments
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LargeLowNumericAddition
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogIntervalSquareError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.NumericSieveError
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.HistogramCellCoefficients

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/GeometricSquareKernel.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset
open scoped ComplexConjugate

noncomputable def geometricSquareKernel (N : ℕ) (t : ℝ) : ℝ :=
  ‖∑ n ∈ range N, additivePhase (t*n)‖^2

lemma additivePhase_nat_mul (t : ℝ) (n : ℕ) :
    additivePhase (t*n) = additivePhase t ^ n := by
  induction n with
  | zero => simp [additivePhase]
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,additivePhase_add,ih,pow_succ]

lemma geometricSquareKernel_nonneg (N : ℕ) (t : ℝ) :
    0 ≤ geometricSquareKernel N t := sq_nonneg _

lemma geometricSquareKernel_neg (N : ℕ) (t : ℝ) :
    geometricSquareKernel N (-t) = geometricSquareKernel N t := by
  unfold geometricSquareKernel
  have he : (∑ n ∈ range N, additivePhase (-t*n)) =
      conj (∑ n ∈ range N, additivePhase (t*n)) := by
    rw [map_sum]
    apply sum_congr rfl
    intro n hn
    rw [additivePhase_conj,neg_mul]
  rw [he,Complex.norm_conj]

lemma geometricSquareKernel_zero (N : ℕ) :
    geometricSquareKernel N 0 = (N:ℝ)^2 := by
  simp [geometricSquareKernel,additivePhase]

lemma geometricSquareKernel_le (N : ℕ) (t : ℝ) :
    geometricSquareKernel N t ≤ (N:ℝ)^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  calc
    _ ≤ ∑ n ∈ range N, ‖additivePhase (t*n)‖ := norm_sum_le _ _
    _ = _ := by simp [norm_additivePhase]

lemma geometricSquareKernel_decay (N : ℕ) (t : ℝ) :
    geometricSquareKernel N t * ‖1-additivePhase t‖^2 ≤ 4 := by
  have hb : ‖∑ n ∈ range N, additivePhase (t*n)‖ * ‖1-additivePhase t‖ ≤ 2 := by
    simp_rw [additivePhase_nat_mul]
    rw [←norm_mul,geom_sum_mul_neg]
    calc
      _ ≤ ‖(1:ℂ)‖ + ‖additivePhase t^N‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_additivePhase]
  have hh := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hb 2
  simpa only [mul_pow,geometricSquareKernel,show (2:ℝ)^2=4 by norm_num] using hh

lemma geometricSquareKernel_le_div (N : ℕ) (t : ℝ) (ht : additivePhase t ≠ 1) :
    geometricSquareKernel N t ≤ 4/‖1-additivePhase t‖^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ht.symm)))).mpr
  exact geometricSquareKernel_decay N t

lemma geometricSquareKernel_int_Ico (N : ℕ) (t : ℝ) :
    ‖∑ u ∈ Ico (0:ℤ) N, additivePhase (t*u)‖^2 = geometricSquareKernel N t := by
  rw [Int.Ico_eq_finset_map,sum_map]
  simp [geometricSquareKernel]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/RationalGeometricKernel.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

set_option maxHeartbeats 1200000 in
lemma cyclic_kernel_as_real_phase {q : ℕ} [NeZero q] (N h : ℕ) (u : (ZMod q)ˣ) :
    cyclicGeometricKernel N ((h:ZMod q)*(u:ZMod q)) =
      geometricSquareKernel N (((u:ZMod q).val:ℝ)/q*h) := by
  unfold cyclicGeometricKernel geometricSquareKernel
  congr 1
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [show ((h:ZMod q)*(u:ZMod q))*(j:ZMod q) =
      (u:ZMod q)*((h*j:ℕ):ZMod q) by push_cast; ring,unit_nat_phase]
  congr 1
  push_cast
  ring


theorem rational_geometric_kernel_sum {q : ℕ} [NeZero q]
    (N L : ℕ) (u : (ZMod q)ˣ) :
    (∑ h ∈ Icc 1 L, geometricSquareKernel N (((u:ZMod q).val:ℝ)/q*h)) ≤
      (N:ℝ)^2*(L:ℝ)/q + (N:ℝ)*((L:ℝ)+2*q) := by
  simp_rw [←cyclic_kernel_as_real_phase]
  exact cyclic_kernel_sum_bound N L u

set_option maxHeartbeats 1200000 in
lemma cyclic_kernel_coprime_numerator {q : ℕ} [NeZero q]
    (N h a : ℕ) (ha : a.Coprime q) :
    cyclicGeometricKernel N ((h:ZMod q)*(ZMod.unitOfCoprime a ha:ZMod q)) =
      geometricSquareKernel N ((a:ℝ)/q*h) := by
  unfold cyclicGeometricKernel geometricSquareKernel
  congr 1
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [ZMod.coe_unitOfCoprime]
  have he : ((h:ZMod q)*(a:ZMod q))*(j:ZMod q) = ((a*h*j:ℕ):ZMod q) := by
    push_cast
    ring
  rw [he,stdAddChar_as_additivePhase]
  congr 1
  push_cast
  ring

theorem rational_geometric_kernel_sum_coprime {q : ℕ} [NeZero q]
    (N L a : ℕ) (ha : a.Coprime q) :
    (∑ h ∈ Icc 1 L, geometricSquareKernel N ((a:ℝ)/q*h)) ≤
      (N:ℝ)^2*(L:ℝ)/q + (N:ℝ)*((L:ℝ)+2*q) := by
  simp_rw [←cyclic_kernel_coprime_numerator N _ a ha]
  exact cyclic_kernel_sum_bound N L (ZMod.unitOfCoprime a ha)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/RationalKernelProgressions.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

theorem rational_geometric_progression_bound (q : ℕ) (hq : 0 < q)
    (a : ℕ) (ha : a.Coprime q) (d N L : ℕ) :
    (∑ k ∈ Icc 1 L, geometricSquareKernel N ((a:ℝ)/q*d*k)) ≤
      (N:ℝ)^2*(L:ℝ)*(Nat.gcd d q:ℝ)/q +
      (N:ℝ)*((L:ℝ)+2*((q/Nat.gcd d q:ℕ):ℝ)) := by
  let g := Nat.gcd d q
  let q' := q/g
  let d' := d/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right d hq
  have hgd : g ∣ d := Nat.gcd_dvd_left d q
  have hgq : g ∣ q := Nat.gcd_dvd_right d q
  have hq' : 0 < q' := Nat.div_pos (Nat.le_of_dvd hq hgq) hg
  let : NeZero q' := ⟨hq'.ne'⟩
  have hd' : d'.Coprime q' := Nat.coprime_div_gcd_div_gcd hg
  have ha' : a.Coprime q' := ha.of_dvd_right (Nat.div_dvd_of_dvd hgq)
  have hc : (a*d').Coprime q' := ha'.mul_left hd'
  have hqr : (q:ℝ) = (g:ℝ)*(q':ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hgq).symm
  have hdr : (d:ℝ) = (g:ℝ)*(d':ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hgd).symm
  have hgR : (g:ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hqR : (q':ℝ) ≠ 0 := by exact_mod_cast hq'.ne'
  have hphase : (a:ℝ)/(q:ℝ)*d = ((a*d':ℕ):ℝ)/(q':ℝ) := by
    rw [hqr,hdr,Nat.cast_mul]
    field_simp
  have hbound := rational_geometric_kernel_sum_coprime N L (a*d') hc
  simp_rw [hphase]
  apply hbound.trans_eq
  change (N:ℝ)^2*(L:ℝ)/(q':ℝ) + (N:ℝ)*((L:ℝ)+2*(q':ℝ)) =
    (N:ℝ)^2*(L:ℝ)*(g:ℝ)/(q:ℝ) + (N:ℝ)*((L:ℝ)+2*(q':ℝ))
  congr 1
  rw [hqr]
  field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/EndpointResiduePartition.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem residue_nat_phase {q : ℕ} [NeZero q] (h : ZMod q) (n : ℕ) :
    ZMod.stdAddChar (h*(n : ZMod q)) = additivePhase ((n : ℝ)*h.val/q) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val h,← Nat.cast_mul,stdAddChar_as_additivePhase]
  push_cast
  congr 1
  ring


theorem endpoint_residue_partition {D : Type*} [Fintype D] [DecidableEq D]
    {B q : ℕ} [NeZero q] (lower upper : D → ℝ)
    (hdisjoint : ∀ d e s, s ∈ Set.Ioc (lower d) (upper d) →
      s ∈ Set.Ioc (lower e) (upper e) → d = e)
    (s : Finset ℕ) (J : Finset D) (c : ℕ → ℂ) (h : ZMod q) (ν : ℝ)
    (hsupp : ∀ n ∈ s, c n ≠ 0 → ∃ i ∈ J, ∃ r : (ZMod q)ˣ,
      logResidueCell B q lower upper n = some (i,r)) :
    (∑ n ∈ s, c n*additivePhase ((n : ℝ)*(h.val/(q : ℝ)+ν))) =
      unitResidueFourier (fun r => ∑ i ∈ J, ∑ n ∈ s,
        if logResidueCell B q lower upper n = some (i,r)
        then c n*additivePhase ((n : ℝ)*ν) else 0) h := by
  classical
  unfold unitResidueFourier
  simp only [mul_sum]
  simp_rw [sum_comm (s := J) (t := s)]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  by_cases hc : c n = 0
  · simp [hc]
  obtain ⟨i,hi,r,hr⟩ := hsupp n hn hc
  have hmod := ((logResidueCell_eq_some B q lower upper hdisjoint n i r).mp hr).2
  have hone : (∑ t : (ZMod q)ˣ, ∑ j ∈ J,
      ZMod.stdAddChar (h*(t : ZMod q))*
        (if logResidueCell B q lower upper n = some (j,t)
        then c n*additivePhase ((n : ℝ)*ν) else 0)) =
        ZMod.stdAddChar (h*(r : ZMod q))*(c n*additivePhase ((n : ℝ)*ν)) := by
    simp only [hr,Option.some.injEq,Prod.mk.injEq]
    rw [sum_eq_single r]
    · rw [sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Ne.symm hji]
      · exact fun hni => False.elim (hni hi)
    · intro t _ htr
      simp [Ne.symm htr]
    · simp
  rw [hone,← hmod,residue_nat_phase]
  rw [show (n : ℝ)*(h.val/(q : ℝ)+ν) = (n : ℝ)*h.val/q+(n : ℝ)*ν by ring,
    additivePhase_add]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/EndpointHistogramIdentity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem channelCells_cover {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : x ∈ Set.Ioc (1/2 : ℝ) 3) :
    ∃ i : Fin n, x ∈ Set.Ioc (channelLower n i) (channelUpper n i) := by
  let f := fun i : ℕ => (1/2 : ℝ)+(i : ℝ)*channelMesh n
  have hend : f n = 3 := by
    dsimp [f,channelMesh]
    field_simp
    ring
  have hstart : f 0 = 1/2 := by simp [f]
  have hx' : x ∈ Set.Ioc (f 0) (f n) := by rwa [hstart,hend]
  obtain ⟨i,hi,hcell⟩ := Set.mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc n f hx')
  refine ⟨⟨i,mem_range.mp hi⟩,?_⟩
  simpa only [f,channelLower,channelUpper,Nat.cast_add,Nat.cast_one] using hcell

theorem primeSplitProductSupport_pos {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {k : ℕ} (hk : k ∈ primeSplitProductSupport P) : 0 < k := by
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hk
  exact prod_pos (fun p hp => (hP p (mem_powerset.mp hA hp)).pos)

theorem primeSplitProductSupport_coprime {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {q k : ℕ} (hq : q ≠ 0) (hcut : ∀ p ∈ P, q < p)
    (hk : k ∈ primeSplitProductSupport P) : k.Coprime q := by
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hk
  rw [Nat.coprime_prod_left_iff]
  intro p hp
  have hpP := mem_powerset.mp hA hp
  apply (hP p hpP).coprime_iff_not_dvd.mpr
  intro hdiv
  exact (not_le_of_gt (hcut p hpP)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hdiv)


set_option maxHeartbeats 1200000 in
theorem endpoint_histogram_identity {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (hcut : q ≤ auxiliaryCutoff B)
    {N : ℝ} (hN : 0 < N)
    (g : (auxiliaryPrimes B → Bool) → ℝ) (w : ℝ → ℝ) (h : ZMod q) (ν : ℝ)
    (hsupp : ∀ k ∈ primeSplitProductSupport (auxiliaryPrimes B), w (k/N) ≠ 0 →
      Real.log k/B ∈ Set.Ioc (1/2 : ℝ) 3) :
    (∑ k ∈ primeSplitProductSupport (auxiliaryPrimes B),
      (signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) g) k*w (k/N) : ℝ)*
        additivePhase ((k : ℝ)*(h.val/(q : ℝ)+ν))) =
      unitResidueFourier (fun r => ∑ i : Fin (channelFineCount m B),
        manuscriptCellSum m B q g (logOscillatoryTest w B N (ν*N)) i r) h := by
  classical
  let n := channelFineCount m B
  let P := auxiliaryPrimes B
  let γ := signedSplitProductMass P (subsetSiteTest P g)
  have hn := channelFineCount_pos hm hB
  have hsupport (k : ℕ) (hk : k ∈ primeSplitProductSupport P)
      (hc : (γ k*w (k/N) : ℝ) ≠ (0 : ℂ)) :
      ∃ i ∈ (univ : Finset (Fin n)), ∃ r : (ZMod q)ˣ,
        logResidueCell B q (channelLower n) (channelUpper n) k = some (i,r) := by
    have hw : w (k/N) ≠ 0 := by intro hw; simp [hw] at hc
    obtain ⟨i,hi⟩ := channelCells_cover hn (hsupp k hk hw)
    have hcop := primeSplitProductSupport_coprime (auxiliaryPrimes_prime B) (NeZero.ne q)
      (fun p hp => hcut.trans_lt (by exact_mod_cast (mem_filter.mp hp).2)) hk
    refine ⟨i,mem_univ _,ZMod.unitOfCoprime k hcop,?_⟩
    exact (logResidueCell_eq_some B q (channelLower n) (channelUpper n)
      (channelCells_disjoint hn) k i _).mpr ⟨hi,rfl⟩
  have he := endpoint_residue_partition (B := B) (channelLower n) (channelUpper n)
    (channelCells_disjoint hn) (primeSplitProductSupport P) univ
    (fun k => ((γ k*w (k/N) : ℝ) : ℂ)) h ν hsupport
  rw [he]
  congr 1
  funext r
  apply sum_congr rfl
  intro i _
  unfold manuscriptCellSum
  apply sum_congr rfl
  intro k hk
  dsimp only [n,P,γ]
  by_cases hc : logResidueCell B q (channelLower (channelFineCount m B))
    (channelUpper (channelFineCount m B)) k = some (i,r)
  · simp only [hc,ite_true]
    have hk0 : (0 : ℝ) < k := by exact_mod_cast primeSplitProductSupport_pos (auxiliaryPrimes_prime B) hk
    have hlog := logOscillatoryTest_majorArc w (B := (B : ℝ)) (N := N)
      (j := 1) (X := 1) (k := (k : ℝ)) (ξ := ν) (by exact_mod_cast hB.ne') hN.ne' hk0
    simp only [mul_one,div_one] at hlog
    rw [hlog,Complex.ofReal_mul]
    ring_nf
  · simp only [hc,ite_false]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/HistogramScaleDecay.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Filter Finset
open scoped Topology

theorem channelMesh_scale_bound {m B : ℕ} (hm : 0 < m) (hB : 0 < B) :
    (B : ℝ)*channelMesh (channelFineCount m B) ≤ (B : ℝ)^(-(1/10 : ℝ)) := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hn := channelFineCount_pos hm hB
  have hn0 : (0 : ℝ) < channelFineCount m B := by exact_mod_cast hn
  have hp := Real.rpow_pos_of_pos hB0 (11/10 : ℝ)
  have hmesh : channelMesh (channelFineCount m B) ≤ 1/(B : ℝ)^(11/10 : ℝ) := by
    unfold channelMesh
    apply (div_le_div_iff₀ hn0 hp).mpr
    simpa only [one_mul] using channelFineCount_lower (B := B) hm
  calc
    _ ≤ (B : ℝ)*(1/(B : ℝ)^(11/10 : ℝ)) := mul_le_mul_of_nonneg_left hmesh hB0.le
    _ = _ := by
      rw [mul_one_div]
      calc
        (B : ℝ)/(B : ℝ)^(11/10 : ℝ) = (B : ℝ)^(1 : ℝ)/(B : ℝ)^(11/10 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hB0]; norm_num


theorem histogram_residue_denominator_decay
    (hMP : PublishedInputs.PrimeProductMertensInput) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ m : ℕ, 0 < m → ∀ᶠ B : ℕ in atTop,
      ∀ (j Q : ℕ) (T : ℝ), 0 < j → 0 < Q → 0 ≤ T → η*T ≤ j → j*Q ≤ B^15 →
      (T/j)*kernelDenominatorSum j Q*
        ((B : ℝ)*channelMesh (channelFineCount m B)+(B : ℝ)^(-(1/200 : ℝ))) ≤ ε B := by
  let ε := fun B : ℕ => (1/η)*((B : ℝ)^(-(1/20 : ℝ))+(B : ℝ)^(-(1/400 : ℝ)))
  refine ⟨ε, ?_, ?_⟩
  · have h₁ := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/20)).comp tendsto_natCast_atTop_atTop
    have h₂ := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/400)).comp tendsto_natCast_atTop_atTop
    simpa only [ε,Function.comp_def,add_zero,mul_zero] using (h₁.add h₂).const_mul (1/η)
  · intro m hm
    filter_upwards [kernelDenominatorSum_subpower hMP (by norm_num : (0 : ℝ) < 1/400),
      eventually_ge_atTop 1] with B hden hB
    intro j Q T hj hQ hT hlag hscale
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
    have hB0 : (0 : ℝ) < B := lt_of_lt_of_le zero_lt_one hB1
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have hratio : T/(j : ℝ) ≤ 1/η := by
      apply (div_le_div_iff₀ hj0 hη).mpr
      nlinarith
    have hloss : (B : ℝ)^(1/400 : ℝ)*
        ((B : ℝ)*channelMesh (channelFineCount m B)+(B : ℝ)^(-(1/200 : ℝ))) ≤
        (B : ℝ)^(-(1/20 : ℝ))+(B : ℝ)^(-(1/400 : ℝ)) := by
      calc
        _ ≤ (B : ℝ)^(1/400 : ℝ)*
            ((B : ℝ)^(-(1/10 : ℝ))+(B : ℝ)^(-(1/200 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hB0.le _)
          exact add_le_add (channelMesh_scale_bound (B := B) hm (by omega)) (le_refl _)
        _ = (B : ℝ)^(-(39/400 : ℝ))+(B : ℝ)^(-(1/400 : ℝ)) := by
          rw [mul_add,← Real.rpow_add hB0,← Real.rpow_add hB0]
          norm_num
        _ ≤ _ := add_le_add (Real.rpow_le_rpow_of_exponent_le hB1
          (by norm_num : (-(39/400 : ℝ)) ≤ -(1/20))) (le_refl _)
    have hden0 : 0 ≤ kernelDenominatorSum j Q := by
      unfold kernelDenominatorSum
      positivity
    have hmesh0 : 0 ≤ (B : ℝ)*channelMesh (channelFineCount m B)+(B : ℝ)^(-(1/200 : ℝ)) := by
      unfold channelMesh
      positivity
    calc
      _ ≤ (1/η)*(B : ℝ)^(1/400 : ℝ)*
          ((B : ℝ)*channelMesh (channelFineCount m B)+(B : ℝ)^(-(1/200 : ℝ))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hratio (hden j Q hj hQ hscale) hden0 (by positivity)) hmesh0
      _ ≤ ε B := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hloss (by positivity)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ProjectedHistogram.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory

noncomputable def manuscriptProjectedValue (m B q : ℕ) [NeZero q]
    (J : Finset (Fin (channelFineCount m B)))
    (g : (auxiliaryPrimes B → Bool) → ℝ) (F : ℝ → ℂ) : ℂ :=
  ∑ i ∈ J, (channelMesh (channelFineCount m B) : ℂ)*
    (finiteResidueAverage (fun r => manuscriptChannel m B q g (i,r)) : ℂ)*
      complexCellAverage (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i) F

noncomputable def manuscriptProjectedFourier (m B q : ℕ) [NeZero q]
    (J : Finset (Fin (channelFineCount m B)))
    (g : (auxiliaryPrimes B → Bool) → ℝ) (F : ℝ → ℂ) (h : ZMod q) : ℂ :=
  unitResidueFourier (fun _ => complexResidueMean
    (fun r => ∑ i ∈ J, manuscriptCellApprox m B q g F i r)) h

theorem manuscriptProjectedValue_eq_sum (m B q : ℕ) [NeZero q]
    (J : Finset (Fin (channelFineCount m B)))
    (g : (auxiliaryPrimes B → Bool) → ℝ) (F : ℝ → ℂ) :
    manuscriptProjectedValue m B q J g F =
      ∑ r : (ZMod q)ˣ, ∑ i ∈ J, manuscriptCellApprox m B q g F i r := by
  unfold manuscriptProjectedValue manuscriptCellApprox finiteResidueAverage
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [ZMod.card_units_eq_totient,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast,Complex.ofReal_mul]
  rw [← sum_mul,← mul_sum]
  ring

theorem manuscriptProjectedFourier_eq (m B q : ℕ) [NeZero q]
    (J : Finset (Fin (channelFineCount m B)))
    (g : (auxiliaryPrimes B → Bool) → ℝ) (F : ℝ → ℂ) (h : ZMod q) :
    manuscriptProjectedFourier m B q J g F h =
      (ramanujanSum q h/(q.totient : ℂ))*manuscriptProjectedValue m B q J g F := by
  rw [manuscriptProjectedFourier,unitResidueFourier_projected,manuscriptProjectedValue_eq_sum]

theorem manuscriptProjectedFourier_square_le (m B q : ℕ) [NeZero q]
    (J : Finset (Fin (channelFineCount m B)))
    (g : (auxiliaryPrimes B → Bool) → ℝ) (F : ℝ → ℂ) :
    (∑ h : ZMod q, ‖manuscriptProjectedFourier m B q J g F h‖^2) ≤
      ∑ h : ZMod q, ‖manuscriptApproxFourier m B q J g F h‖^2 :=
  unitResidueFourier_projection_contract _

theorem manuscriptHistogram_centered_identity (m B q : ℕ) [NeZero q]
    (J : Finset (Fin (channelFineCount m B)))
    (g : (auxiliaryPrimes B → Bool) → ℝ) (F : ℝ → ℂ) (h : ZMod q) :
    manuscriptApproxFourier m B q J g F h-manuscriptProjectedFourier m B q J g F h =
      unitResidueFourier (fun r => ∑ i ∈ J,
        (channelMesh (channelFineCount m B) : ℂ)*
          ((manuscriptChannel m B q g (i,r)-
            finiteResidueAverage (fun s => manuscriptChannel m B q g (i,s))) : ℝ)*
          complexCellAverage (channelLower (channelFineCount m B) i)
            (channelUpper (channelFineCount m B) i) F) h/(q.totient : ℂ) := by
  rw [manuscriptApproxFourier,manuscriptProjectedFourier,unitResidueFourier_centered]
  have hmean : complexResidueMean (fun r => ∑ i ∈ J, manuscriptCellApprox m B q g F i r) =
      manuscriptProjectedValue m B q J g F/(q.totient : ℂ) := by
    rw [complexResidueMean,manuscriptProjectedValue_eq_sum]
  simp only [unitResidueFourier]
  rw [sum_div]
  apply sum_congr rfl
  intro r _
  rw [hmean]
  unfold manuscriptProjectedValue manuscriptCellApprox
  simp only [sum_div,← sum_sub_distrib,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_sub]
  simp only [mul_sum,sum_div]
  apply sum_congr rfl
  intro i _
  push_cast
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ProjectedHistogramError.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory

noncomputable def manuscriptResidueEnergy (m B q : ℕ) [NeZero q]
    (J : Finset (Fin (channelFineCount m B))) (g : (auxiliaryPrimes B → Bool) → ℝ) : ℝ :=
  ((q : ℝ)/(q.totient : ℝ))*((J.card : ℝ)*channelMesh (channelFineCount m B))*
    (∑ i ∈ J, ∑ r : (ZMod q)ˣ, (channelMesh (channelFineCount m B)/(q.totient : ℝ))*
      (manuscriptChannel m B q g (i,r)-finiteResidueAverage (fun s => manuscriptChannel m B q g (i,s)))^2)

theorem manuscriptResidueEnergy_nonneg {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (J : Finset (Fin (channelFineCount m B)))
    (g : (auxiliaryPrimes B → Bool) → ℝ) : 0 ≤ manuscriptResidueEnergy m B q J g := by
  have hδ := (channelMesh_pos (channelFineCount_pos hm hB)).le
  unfold manuscriptResidueEnergy
  positivity

theorem manuscriptHistogram_projection_square {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (J : Finset (Fin (channelFineCount m B)))
    (g : (auxiliaryPrimes B → Bool) → ℝ) (F : ℝ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ i ∈ J, ∀ x ∈ Set.Icc (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i), ‖F x‖ ≤ M) :
    (∑ h : ZMod q, ‖manuscriptApproxFourier m B q J g F h-manuscriptProjectedFourier m B q J g F h‖^2) ≤
      manuscriptResidueEnergy m B q J g*M^2 := by
  have hFavg : ∀ i ∈ J, ‖complexCellAverage (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i) F‖ ≤ M := by
    intro i hi
    have hw := channel_width (channelFineCount m B) i
    apply complexCellAverage_norm_le _ (hF i hi)
    linarith [channelMesh_pos (channelFineCount_pos hm hB)]
  have hh := manuscript_histogram_residue_projection (q := q) hm hB J g
    (fun i => complexCellAverage (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i) F) hM hFavg
  simp_rw [← manuscriptHistogram_centered_identity] at hh
  exact hh.trans_eq (by unfold manuscriptResidueEnergy; ring)

theorem manuscriptHistogram_projection_product_error {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (J₁ J₂ : Finset (Fin (channelFineCount m B)))
    (g₁ g₂ : (auxiliaryPrimes B → Bool) → ℝ)
    (hg₁ : ∀ x, |g₁ x| ≤ 1) (hg₂ : ∀ x, |g₂ x| ≤ 1)
    (F₁ F₂ : ℝ → ℂ) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hF₁ : ∀ i ∈ J₁, ∀ x ∈ Set.Icc (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i), ‖F₁ x‖ ≤ M₁)
    (hF₂ : ∀ i ∈ J₂, ∀ x ∈ Set.Icc (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i), ‖F₂ x‖ ≤ M₂)
    (P : ZMod q → Prop) [DecidablePred P] :
    ‖∑ h : ZMod q, if P h then
      manuscriptApproxFourier m B q J₁ g₁ F₁ h*manuscriptApproxFourier m B q J₂ g₂ F₂ h-
      manuscriptProjectedFourier m B q J₁ g₁ F₁ h*manuscriptProjectedFourier m B q J₂ g₂ F₂ h else 0‖ ≤
      M₁*M₂*(Real.sqrt (manuscriptResidueEnergy m B q J₁ g₁)*Real.sqrt (manuscriptAmplitudeEnergy m B q J₂)+
        Real.sqrt (manuscriptAmplitudeEnergy m B q J₁)*Real.sqrt (manuscriptResidueEnergy m B q J₂ g₂)) := by
  have he₁ := manuscriptHistogram_projection_square (q := q) hm hB J₁ g₁ F₁ hM₁ hF₁
  have he₂ := manuscriptHistogram_projection_square (q := q) hm hB J₂ g₂ F₂ hM₂ hF₂
  have ha₁ := (manuscript_amplitude_fourier_bounds (q := q) hm hB J₁ g₁ hg₁ F₁ hM₁ hF₁).2
  have ha₂ := (manuscript_amplitude_fourier_bounds (q := q) hm hB J₂ g₂ hg₂ F₂ hM₂ hF₂).2
  have hp₁ := (manuscriptProjectedFourier_square_le m B q J₁ g₁ F₁).trans ha₁
  have hr₁ : (∑ h : ZMod q, ‖manuscriptProjectedFourier m B q J₁ g₁ F₁ h‖^2) ≤
      manuscriptAmplitudeEnergy m B q J₁*M₁^2 := hp₁.trans_eq (by unfold manuscriptAmplitudeEnergy; ring)
  have hr₂ : (∑ h : ZMod q, ‖manuscriptApproxFourier m B q J₂ g₂ F₂ h‖^2) ≤
      manuscriptAmplitudeEnergy m B q J₂*M₂^2 := ha₂.trans_eq (by unfold manuscriptAmplitudeEnergy; ring)
  have hh := restricted_residue_product_error_bound P _ _ _ _ he₁ he₂ hr₁ hr₂
  rw [Real.sqrt_mul (manuscriptResidueEnergy_nonneg hm hB J₁ g₁),
    Real.sqrt_mul (manuscriptResidueEnergy_nonneg hm hB J₂ g₂),
    Real.sqrt_mul (manuscriptAmplitudeEnergy_nonneg hm hB J₁),
    Real.sqrt_mul (manuscriptAmplitudeEnergy_nonneg hm hB J₂),
    Real.sqrt_sq hM₁,Real.sqrt_sq hM₂] at hh
  exact hh.trans_eq (by ring)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/PublishedCoarseChannel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology NNReal

noncomputable def coarseChannelError (A C T M L θ : ℝ) (B : ℕ) (δ mesh mass : ℝ) : ℝ :=
  let E := C * (B : ℝ) ^ (-(80 : ℝ))
  let κ := 9 / (8 * (auxiliaryCutoff B : ℝ))
  let η := E / δ + L * δ
  8 * (T * (2 * θ + 1 / auxiliaryRatio B) ^ (1 / 4 : ℝ)) * (A + (E + κ) / δ) +
    4 * (2 * M * η + η ^ 2 + κ / (δ * δ) + 2 * M * L * mesh) * mass

open Classical in
theorem primeLogCoarse_from_published
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ A C T : ℝ, 0 ≤ A ∧ 0 < C ∧ 0 < T ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 8 → ∃ M L : ℝ≥0, ∀ᶠ B : ℕ in atTop,
      ∀ (D R : Type*) [Fintype D] [Fintype R] [Nonempty R] [DecidableEq D] [DecidableEq R],
      ∀ lower upper : D × R → ℝ,
      (∀ a b s, s ∈ Set.Ioc (lower a) (upper a) → s ∈ Set.Ioc (lower b) (upper b) → a = b) →
      (∀ a, 1 / 2 ≤ lower a) → (∀ a, upper a ≤ 16 / 5) →
      ∀ δ mesh : ℝ, 0 < δ → 0 ≤ mesh → (∀ a, upper a - lower a = δ) →
      (∀ d r s, |lower (d, r) - lower (d, s)| ≤ mesh) →
      ∀ f : (auxiliaryPrimes B → Bool) → ℝ,
      let U := finiteChannel (fullPrimeMass (auxiliaryPrimes B)) (fun _ => δ)
        (partialFairPrimeTransition (auxiliaryPrimes B) (logarithmicCell B lower upper)) f
      (∑ a : D × R, δ * (U a - finiteResidueAverage (fun r => U (a.1, r))) ^ 2) ≤
        coarseChannelError A C T M L θ B δ mesh (∑ _a : D × R, δ) *
          ∑ x, fullPrimeMass (auxiliaryPrimes B) x * f x ^ 2 := by
  obtain ⟨v, _, H, C₀, hC₀, hprofile⟩ := primeRampProfile_from_published hSD hSW hM hMP
  obtain ⟨A₁, C₁, hA₁, hC₁, hcommon⟩ := primeCommonLogCell_upper hSD hSW hM hMP
  obtain ⟨A₂, C₂, hA₂, hC₂, hmarginal⟩ := primeChannelMarginal_upper hSD hSW hM hMP
  obtain ⟨T, hT, htail⟩ := quarterPrimeMass_small_log_tail hM
  let A := A₁ + A₂
  let C := C₀ + C₁ + C₂
  have hA : 0 ≤ A := add_nonneg hA₁ hA₂
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨A, C, T, hA, hC, hT, ?_⟩
  intro θ hθ hθmax
  obtain ⟨M, L, hprof⟩ := hprofile θ (2 * θ) hθ (by linarith)
  refine ⟨M, L, ?_⟩
  filter_upwards [hprof, hcommon, hmarginal, htail, eventually_ge_atTop 2]
    with B hprofB hcommonB hmarginalB htailB hB
  intro D R _ _ _ _ _ lower upper hdisjoint hlower hupper δ mesh hδ hmesh hwidth hdiam f
  let E := C * (B : ℝ) ^ (-(80 : ℝ))
  let κ := 9 / (8 * (auxiliaryCutoff B : ℝ))
  let A₀ := A + (E + κ) / δ
  let η := E / δ + (L : ℝ) * δ
  let low := lowPrimeLog (auxiliaryPrimes B) B (2 * θ)
  let weight (e : auxiliaryPrimes B → Bool) :=
    averagingRamp θ (2 * θ) (Real.log (retainedPrimeProduct (auxiliaryPrimes B) e) / B)
  let profile (c : auxiliaryPrimes B → Bool) (x : ℝ) :=
    rampDensity (scaledRoughDensity v (1 / 4) H B) θ (2 * θ)
      (x - Real.log (retainedPrimeProduct (auxiliaryPrimes B) c) / B)
  have horder (a : D × R) : lower a < upper a := by linarith [hwidth a]
  have hq : ((1 : ℕ) : ℝ) ≤ (B : ℝ) ^ (100 : ℝ) := by
    simpa only [Nat.cast_one] using
      (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ B by omega)) (by norm_num : (0 : ℝ) ≤ 100))
  have hE : 0 ≤ E := mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg B) _)
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hA₀ : 0 ≤ A₀ := add_nonneg hA (div_nonneg (add_nonneg hE hκ) hδ.le)
  have hη : 0 ≤ η := add_nonneg (div_nonneg hE hδ.le) (mul_nonneg L.coe_nonneg hδ.le)
  have hAmul : A₀ * δ = A * δ + E + κ := by dsimp [A₀]; field_simp; ring
  have hN : auxiliaryCutoff B ≠ 0 := pow_ne_zero _ (by omega)
  have hcut : ∀ p ∈ auxiliaryPrimes B, auxiliaryCutoff B < p := by
    intro p hp
    exact_mod_cast (mem_filter.mp hp).2
  have hweight (e) : 0 ≤ weight e ∧ weight e ≤ 1 := averagingRamp_bounds (by linarith) _
  have hhigh (e) (he : ¬low e) : weight e = 1 := by
    apply averagingRamp_one (by linarith)
    exact le_of_lt (lt_of_not_ge he)
  have hmar : ∀ a : D × R,
      independentCellMarginal (quarterPrimeMass (auxiliaryPrimes B)) (quarterPrimeMass (auxiliaryPrimes B))
        (primeProductCell (auxiliaryPrimes B) (logarithmicCell B lower upper)) a ≤ A₀ * δ := by
    intro a
    rw [logarithmicCell_marginal]
    have hb := hmarginalB (D × R) 1 hq lower upper hdisjoint
      (fun a => by linarith [hlower a]) (fun a => (horder a).le) hupper a 1
    simp only [Nat.totient_one, Nat.cast_one, div_one, hwidth] at hb
    have hAC : A₂ * δ ≤ A * δ := mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) hδ.le
    have hEC : C₂ * (B : ℝ) ^ (-(80 : ℝ)) ≤ E :=
      mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.rpow_nonneg (Nat.cast_nonneg B) _)
    rw [hAmul]
    linarith
  have hcom : ∀ e, low e → ∀ a : D × R,
      optionCellMass (quarterPrimeMass (auxiliaryPrimes B))
        (fun c => primeProductCell (auxiliaryPrimes B) (logarithmicCell B lower upper) c e) a ≤ A₀ * δ := by
    intro e he a
    have he' : lowPrimeLog (auxiliaryPrimes B) B (1 / 4) e := by
      exact le_trans he (by linarith)
    have hcomm : (fun c => primeProductCell (auxiliaryPrimes B) (logarithmicCell B lower upper) c e) =
        primeProductCell (auxiliaryPrimes B) (logarithmicCell B lower upper) e := by
      funext c
      simp only [primeProductCell, Nat.mul_comm]
    rw [hcomm, logarithmicCell_primeProduct_mass]
    have hb := hcommonB (D × R) 1 hq lower upper hdisjoint hlower
      (fun a => (horder a).le) hupper e he' a 1
    have hcomm' : (fun c => primeProductCell (auxiliaryPrimes B) (logResidueCell B 1 lower upper) c e) =
        primeProductCell (auxiliaryPrimes B) (logResidueCell B 1 lower upper) e := by
      funext c
      simp only [primeProductCell, Nat.mul_comm]
    rw [hcomm'] at hb
    simp only [Nat.totient_one, Nat.cast_one, div_one, hwidth] at hb
    have hAC : A₁ * δ ≤ A * δ := mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) hδ.le
    have hEC : C₁ * (B : ℝ) ^ (-(80 : ℝ)) ≤ E :=
      mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.rpow_nonneg (Nat.cast_nonneg B) _)
    rw [hAmul]
    linarith
  have hloc : ∀ c a,
      |optionCellMass (fun e => quarterPrimeMass (auxiliaryPrimes B) e * weight e)
          (primeProductCell (auxiliaryPrimes B) (logarithmicCell B lower upper) c) a / δ -
        profile c (lower a)| ≤ η := by
    intro c a
    rw [logarithmicCell_primeProduct_mass]
    have hb := hprofB.2.2 (D × R) 1 hq lower upper hdisjoint horder hupper c a 1
    have hEC : C₀ * (B : ℝ) ^ (-(80 : ℝ)) ≤ E :=
      mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.rpow_nonneg (Nat.cast_nonneg B) _)
    have hh := primeRampCell_normalized_error (by norm_num : (0 : ℝ) < Nat.totient 1)
      hprofB.2.1 c a 1 (horder a) (hb.trans hEC)
    simpa only [primeRampCell, weight, profile, Nat.totient_one, Nat.cast_one, div_one, hwidth] using hh
  have hplip (c) : LipschitzWith L (profile c) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hprofB.2.1.dist_le_mul
      (x - Real.log (retainedPrimeProduct (auxiliaryPrimes B) c) / B)
      (y - Real.log (retainedPrimeProduct (auxiliaryPrimes B) c) / B)
    simpa only [Real.dist_eq, sub_sub_sub_cancel_right, profile] using h
  have hout := partialFairPrimeWeightedCoarse_square_bound (auxiliaryPrimes B)
    (auxiliaryPrimes_prime B) hN hcut (logarithmicCell B lower upper) weight low hweight hhigh
    profile lower hδ hA₀ M.coe_nonneg hη hmesh (fun c x => hprofB.1 _) hplip hdiam hmar hcom hloc f
  have hσ : lowExclusiveProbability (quarterPrimeMass (auxiliaryPrimes B)) low ≤
      T * (2 * θ + 1 / auxiliaryRatio B) ^ (1 / 4 : ℝ) :=
    htailB (2 * θ) (by positivity) (by linarith)
  have hin : 0 ≤ ∑ x, fullPrimeMass (auxiliaryPrimes B) x * f x ^ 2 :=
    sum_nonneg (fun x _ => mul_nonneg (fullPrimeMass_nonneg _ (auxiliaryPrimes_prime B) x) (sq_nonneg _))
  refine hout.trans (mul_le_mul_of_nonneg_right ?_ hin)
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hσ (by norm_num : (0 : ℝ) ≤ 8)) hA₀) le_rfl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/OppositeResidueProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem sum_neg_residue_square {q : ℕ} [NeZero q] (F : ZMod q → ℂ) :
    (∑ h : ZMod q, ‖F (-h)‖^2) = ∑ h : ZMod q, ‖F h‖^2 := by
  simpa only [Equiv.neg_apply] using Equiv.sum_comp (Equiv.neg (ZMod q)) (fun h => ‖F h‖^2)

theorem restricted_opposite_residue_product_error_bound {q : ℕ} [NeZero q]
    (P : ZMod q → Prop) [DecidablePred P] (A B C D : ZMod q → ℂ)
    {e₁ e₂ u v : ℝ}
    (h₁ : (∑ r, ‖A r-C r‖^2) ≤ e₁) (h₂ : (∑ r, ‖B r-D r‖^2) ≤ e₂)
    (hC : (∑ r, ‖C r‖^2) ≤ u) (hB : (∑ r, ‖B r‖^2) ≤ v) :
    ‖∑ r, if P r then A r*B (-r)-C r*D (-r) else 0‖ ≤
      Real.sqrt e₁*Real.sqrt v+Real.sqrt u*Real.sqrt e₂ := by
  apply restricted_residue_product_error_bound P A (fun r => B (-r)) C (fun r => D (-r)) h₁
  · change (∑ r, ‖(fun x => B x-D x) (-r)‖^2) ≤ e₂
    rw [sum_neg_residue_square (fun x => B x-D x)]
    exact h₂
  · exact hC
  · simpa only [sum_neg_residue_square] using hB

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SampledHistogram.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory

theorem unitResidueFourier_projected_sub_contract {q : ℕ} [NeZero q]
    (v w : (ZMod q)ˣ → ℂ) :
    (∑ h : ZMod q, ‖unitResidueFourier (fun _ => complexResidueMean v) h-
      unitResidueFourier (fun _ => complexResidueMean w) h‖^2) ≤
      ∑ h : ZMod q, ‖unitResidueFourier v h-unitResidueFourier w h‖^2 := by
  have hh := unitResidueFourier_projection_contract (fun r => v r-w r)
  simpa only [complexResidueMean,sum_sub_distrib,sub_div,unitResidueFourier,
    sub_mul,mul_sub] using hh

noncomputable def sampledProjectedValue (m B q : ℕ) [NeZero q]
    (J : Finset (Fin (channelFineCount m B)))
    (g : (auxiliaryPrimes B → Bool) → ℝ)
    (F : Fin (channelFineCount m B) → ℂ) : ℂ :=
  ∑ i ∈ J, (channelMesh (channelFineCount m B) : ℂ)*
    (finiteResidueAverage (fun r => manuscriptChannel m B q g (i,r)) : ℂ)*F i

noncomputable def sampledProjectedFourier (m B q : ℕ) [NeZero q]
    (J : Finset (Fin (channelFineCount m B)))
    (g : (auxiliaryPrimes B → Bool) → ℝ)
    (F : Fin (channelFineCount m B) → ℂ) (h : ZMod q) : ℂ :=
  unitResidueFourier (fun _ => complexResidueMean (fun r => ∑ i ∈ J,
    (((channelMesh (channelFineCount m B)/(q.totient : ℝ))*
      manuscriptChannel m B q g (i,r) : ℝ) : ℂ)*F i)) h

theorem sampledProjectedValue_eq_sum (m B q : ℕ) [NeZero q]
    (J : Finset (Fin (channelFineCount m B)))
    (g : (auxiliaryPrimes B → Bool) → ℝ)
    (F : Fin (channelFineCount m B) → ℂ) :
    sampledProjectedValue m B q J g F =
      ∑ r : (ZMod q)ˣ, ∑ i ∈ J,
        (((channelMesh (channelFineCount m B)/(q.totient : ℝ))*
          manuscriptChannel m B q g (i,r) : ℝ) : ℂ)*F i := by
  unfold sampledProjectedValue finiteResidueAverage
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [ZMod.card_units_eq_totient,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast,Complex.ofReal_mul]
  rw [← sum_mul,← mul_sum]
  ring

theorem sampledProjectedFourier_eq (m B q : ℕ) [NeZero q]
    (J : Finset (Fin (channelFineCount m B)))
    (g : (auxiliaryPrimes B → Bool) → ℝ)
    (F : Fin (channelFineCount m B) → ℂ) (h : ZMod q) :
    sampledProjectedFourier m B q J g F h =
      (ramanujanSum q h/(q.totient : ℂ))*sampledProjectedValue m B q J g F := by
  rw [sampledProjectedFourier,unitResidueFourier_projected,sampledProjectedValue_eq_sum]

theorem sampledProjectedFourier_square_le {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (J : Finset (Fin (channelFineCount m B)))
    (g : (auxiliaryPrimes B → Bool) → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (F : Fin (channelFineCount m B) → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ i ∈ J, ‖F i‖ ≤ M) :
    (∑ h : ZMod q, ‖sampledProjectedFourier m B q J g F h‖^2) ≤
      manuscriptAmplitudeEnergy m B q J*M^2 :=
  (unitResidueFourier_projection_contract _).trans
    (cellCoefficientFourier_square_le hm hB J g hg F hM hF)

theorem projected_averaged_to_sampled_square_error {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (J : Finset (Fin (channelFineCount m B)))
    (g : (auxiliaryPrimes B → Bool) → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (F : ℝ → ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hI : ∀ i ∈ J, IntervalIntegrable F volume
      (channelLower (channelFineCount m B) i) (channelUpper (channelFineCount m B) i))
    (hLip : ∀ i ∈ J, ∀ u ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i),
      ∀ v ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i), ‖F u-F v‖ ≤ L*|u-v|) :
    (∑ h : ZMod q, ‖manuscriptProjectedFourier m B q J g F h-
      sampledProjectedFourier m B q J g (fun i => F (channelLower (channelFineCount m B) i)) h‖^2) ≤
      manuscriptAmplitudeEnergy m B q J*(L*channelMesh (channelFineCount m B))^2 :=
  (unitResidueFourier_projected_sub_contract _ _).trans
    (averaged_to_sampled_square_error hm hB J g hg F hL hI hLip)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/HistogramOppositeErrors.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory

theorem manuscript_histogram_opposite_product_error {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (J₁ J₂ : Finset (Fin (channelFineCount m B)))
    (g₁ g₂ : (auxiliaryPrimes B → Bool) → ℝ)
    (hg₁ : ∀ x, |g₁ x| ≤ 1) (hg₂ : ∀ x, |g₂ x| ≤ 1)
    (F₁ F₂ : ℝ → ℂ) {M₁ M₂ L₁ L₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hF₁ : ∀ i ∈ J₁, ∀ x ∈ Set.Icc (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i), ‖F₁ x‖ ≤ M₁)
    (hF₂ : ∀ i ∈ J₂, ∀ x ∈ Set.Icc (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i), ‖F₂ x‖ ≤ M₂)
    (hI₁ : ∀ i ∈ J₁, IntervalIntegrable F₁ volume
      (channelLower (channelFineCount m B) i) (channelUpper (channelFineCount m B) i))
    (hI₂ : ∀ i ∈ J₂, IntervalIntegrable F₂ volume
      (channelLower (channelFineCount m B) i) (channelUpper (channelFineCount m B) i))
    (hLip₁ : ∀ i ∈ J₁, ∀ u ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i),
      ∀ v ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i), ‖F₁ u-F₁ v‖ ≤ L₁*|u-v|)
    (hLip₂ : ∀ i ∈ J₂, ∀ u ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i),
      ∀ v ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i), ‖F₂ u-F₂ v‖ ≤ L₂*|u-v|)
    (P : ZMod q → Prop) [DecidablePred P] :
    ‖∑ h : ZMod q, if P h then
      manuscriptFourier m B q J₁ g₁ F₁ h*manuscriptFourier m B q J₂ g₂ F₂ (-h)-
      manuscriptApproxFourier m B q J₁ g₁ F₁ h*manuscriptApproxFourier m B q J₂ g₂ F₂ (-h) else 0‖ ≤
      Real.sqrt (manuscriptAmplitudeEnergy m B q J₁)*Real.sqrt (manuscriptAmplitudeEnergy m B q J₂)*
        channelMesh (channelFineCount m B)*(L₁*M₂+M₁*L₂) := by
  obtain ⟨_,hc₁,he₁⟩ := manuscriptFourier_square_bounds (q := q) hm hB J₁ g₁ hg₁ F₁ hM₁ hL₁ hF₁ hI₁ hLip₁
  obtain ⟨ha₂,_,he₂⟩ := manuscriptFourier_square_bounds (q := q) hm hB J₂ g₂ hg₂ F₂ hM₂ hL₂ hF₂ hI₂ hLip₂
  have hh := restricted_opposite_residue_product_error_bound P _ _ _ _ he₁ he₂ hc₁ ha₂
  have hδ := (channelMesh_pos (channelFineCount_pos hm hB)).le
  rw [Real.sqrt_mul (manuscriptAmplitudeEnergy_nonneg hm hB J₁),
    Real.sqrt_mul (manuscriptAmplitudeEnergy_nonneg hm hB J₂),
    Real.sqrt_mul (manuscriptAmplitudeEnergy_nonneg hm hB J₁),
    Real.sqrt_mul (manuscriptAmplitudeEnergy_nonneg hm hB J₂),
    Real.sqrt_sq (mul_nonneg hL₁ hδ),Real.sqrt_sq (mul_nonneg hL₂ hδ),
    Real.sqrt_sq hM₁,Real.sqrt_sq hM₂] at hh
  exact hh.trans_eq (by ring)

theorem manuscriptHistogram_projection_opposite_error {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (J₁ J₂ : Finset (Fin (channelFineCount m B)))
    (g₁ g₂ : (auxiliaryPrimes B → Bool) → ℝ)
    (hg₁ : ∀ x, |g₁ x| ≤ 1) (hg₂ : ∀ x, |g₂ x| ≤ 1)
    (F₁ F₂ : ℝ → ℂ) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hF₁ : ∀ i ∈ J₁, ∀ x ∈ Set.Icc (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i), ‖F₁ x‖ ≤ M₁)
    (hF₂ : ∀ i ∈ J₂, ∀ x ∈ Set.Icc (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i), ‖F₂ x‖ ≤ M₂)
    (P : ZMod q → Prop) [DecidablePred P] :
    ‖∑ h : ZMod q, if P h then
      manuscriptApproxFourier m B q J₁ g₁ F₁ h*manuscriptApproxFourier m B q J₂ g₂ F₂ (-h)-
      manuscriptProjectedFourier m B q J₁ g₁ F₁ h*manuscriptProjectedFourier m B q J₂ g₂ F₂ (-h) else 0‖ ≤
      M₁*M₂*(Real.sqrt (manuscriptResidueEnergy m B q J₁ g₁)*Real.sqrt (manuscriptAmplitudeEnergy m B q J₂)+
        Real.sqrt (manuscriptAmplitudeEnergy m B q J₁)*Real.sqrt (manuscriptResidueEnergy m B q J₂ g₂)) := by
  have he₁ := manuscriptHistogram_projection_square (q := q) hm hB J₁ g₁ F₁ hM₁ hF₁
  have he₂ := manuscriptHistogram_projection_square (q := q) hm hB J₂ g₂ F₂ hM₂ hF₂
  have ha₁ := (manuscript_amplitude_fourier_bounds (q := q) hm hB J₁ g₁ hg₁ F₁ hM₁ hF₁).2
  have ha₂ := (manuscript_amplitude_fourier_bounds (q := q) hm hB J₂ g₂ hg₂ F₂ hM₂ hF₂).2
  have hp₁ := (manuscriptProjectedFourier_square_le m B q J₁ g₁ F₁).trans ha₁
  have hr₁ : (∑ h : ZMod q, ‖manuscriptProjectedFourier m B q J₁ g₁ F₁ h‖^2) ≤
      manuscriptAmplitudeEnergy m B q J₁*M₁^2 := hp₁.trans_eq (by unfold manuscriptAmplitudeEnergy; ring)
  have hr₂ : (∑ h : ZMod q, ‖manuscriptApproxFourier m B q J₂ g₂ F₂ h‖^2) ≤
      manuscriptAmplitudeEnergy m B q J₂*M₂^2 := ha₂.trans_eq (by unfold manuscriptAmplitudeEnergy; ring)
  have hh := restricted_opposite_residue_product_error_bound P _ _ _ _ he₁ he₂ hr₁ hr₂
  rw [Real.sqrt_mul (manuscriptResidueEnergy_nonneg hm hB J₁ g₁),
    Real.sqrt_mul (manuscriptResidueEnergy_nonneg hm hB J₂ g₂),
    Real.sqrt_mul (manuscriptAmplitudeEnergy_nonneg hm hB J₁),
    Real.sqrt_mul (manuscriptAmplitudeEnergy_nonneg hm hB J₂),
    Real.sqrt_sq hM₁,Real.sqrt_sq hM₂] at hh
  exact hh.trans_eq (by ring)

theorem projected_histogram_sampled_opposite_error {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (J₁ J₂ : Finset (Fin (channelFineCount m B)))
    (g₁ g₂ : (auxiliaryPrimes B → Bool) → ℝ)
    (hg₁ : ∀ x, |g₁ x| ≤ 1) (hg₂ : ∀ x, |g₂ x| ≤ 1)
    (F₁ F₂ : ℝ → ℂ) {M₁ M₂ L₁ L₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hF₁ : ∀ i ∈ J₁, ∀ x ∈ Set.Icc (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i), ‖F₁ x‖ ≤ M₁)
    (hF₂ : ∀ i ∈ J₂, ∀ x ∈ Set.Icc (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i), ‖F₂ x‖ ≤ M₂)
    (hI₁ : ∀ i ∈ J₁, IntervalIntegrable F₁ volume
      (channelLower (channelFineCount m B) i) (channelUpper (channelFineCount m B) i))
    (hI₂ : ∀ i ∈ J₂, IntervalIntegrable F₂ volume
      (channelLower (channelFineCount m B) i) (channelUpper (channelFineCount m B) i))
    (hLip₁ : ∀ i ∈ J₁, ∀ u ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i),
      ∀ v ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i), ‖F₁ u-F₁ v‖ ≤ L₁*|u-v|)
    (hLip₂ : ∀ i ∈ J₂, ∀ u ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i),
      ∀ v ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i), ‖F₂ u-F₂ v‖ ≤ L₂*|u-v|)
    (P : ZMod q → Prop) [DecidablePred P] :
    ‖∑ h : ZMod q, if P h then
      manuscriptProjectedFourier m B q J₁ g₁ F₁ h*manuscriptProjectedFourier m B q J₂ g₂ F₂ (-h)-
      sampledProjectedFourier m B q J₁ g₁ (fun i => F₁ (channelLower (channelFineCount m B) i)) h*sampledProjectedFourier m B q J₂ g₂ (fun i => F₂ (channelLower (channelFineCount m B) i)) (-h) else 0‖ ≤
      Real.sqrt (manuscriptAmplitudeEnergy m B q J₁)*Real.sqrt (manuscriptAmplitudeEnergy m B q J₂)*
        channelMesh (channelFineCount m B)*(L₁*M₂+M₁*L₂) := by
  have he₁ := projected_averaged_to_sampled_square_error (q := q) hm hB J₁ g₁ hg₁ F₁ hL₁ hI₁ hLip₁
  have he₂ := projected_averaged_to_sampled_square_error (q := q) hm hB J₂ g₂ hg₂ F₂ hL₂ hI₂ hLip₂
  have hlow (i : Fin (channelFineCount m B)) : channelLower (channelFineCount m B) i ∈
      Set.Icc (channelLower (channelFineCount m B) i) (channelUpper (channelFineCount m B) i) := by
    refine ⟨le_rfl,?_⟩
    linarith [channel_width (channelFineCount m B) i,
      channelMesh_pos (channelFineCount_pos hm hB)]
  have hs₁ := sampledProjectedFourier_square_le (q := q) hm hB J₁ g₁ hg₁
    (fun i => F₁ (channelLower (channelFineCount m B) i)) hM₁
    (fun i hi => hF₁ i hi _ (hlow i))
  have ha₂ := (manuscriptFourier_square_bounds (q := q) hm hB J₂ g₂ hg₂ F₂
    hM₂ hL₂ hF₂ hI₂ hLip₂).2.1
  have hp₂ := (manuscriptProjectedFourier_square_le m B q J₂ g₂ F₂).trans ha₂
  have hh := restricted_opposite_residue_product_error_bound P _ _ _ _ he₁ he₂ hs₁ hp₂
  have hδ := (channelMesh_pos (channelFineCount_pos hm hB)).le
  rw [Real.sqrt_mul (manuscriptAmplitudeEnergy_nonneg hm hB J₁),
    Real.sqrt_mul (manuscriptAmplitudeEnergy_nonneg hm hB J₂),
    Real.sqrt_mul (manuscriptAmplitudeEnergy_nonneg hm hB J₁),
    Real.sqrt_mul (manuscriptAmplitudeEnergy_nonneg hm hB J₂),
    Real.sqrt_sq (mul_nonneg hL₁ hδ),Real.sqrt_sq (mul_nonneg hL₂ hδ),
    Real.sqrt_sq hM₁,Real.sqrt_sq hM₂] at hh
  exact hh.trans_eq (by ring)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SampledHistogramError.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory

noncomputable def oppositeProductSum {q : ℕ} [NeZero q] (P : ZMod q → Prop) [DecidablePred P]
    (A B : ZMod q → ℂ) : ℂ := ∑ h : ZMod q, if P h then A h*B (-h) else 0

theorem oppositeProductSum_sub {q : ℕ} [NeZero q] (P : ZMod q → Prop) [DecidablePred P]
    (A B C D : ZMod q → ℂ) :
    oppositeProductSum P A B-oppositeProductSum P C D =
      ∑ h : ZMod q, if P h then A h*B (-h)-C h*D (-h) else 0 := by
  unfold oppositeProductSum
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro h _
  split_ifs <;> simp

theorem manuscript_to_sampled_product_error {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (J₁ J₂ : Finset (Fin (channelFineCount m B)))
    (g₁ g₂ : (auxiliaryPrimes B → Bool) → ℝ)
    (hg₁ : ∀ x, |g₁ x| ≤ 1) (hg₂ : ∀ x, |g₂ x| ≤ 1)
    (F₁ F₂ : ℝ → ℂ) {M₁ M₂ L₁ L₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hF₁ : ∀ i ∈ J₁, ∀ x ∈ Set.Icc (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i), ‖F₁ x‖ ≤ M₁)
    (hF₂ : ∀ i ∈ J₂, ∀ x ∈ Set.Icc (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i), ‖F₂ x‖ ≤ M₂)
    (hI₁ : ∀ i ∈ J₁, IntervalIntegrable F₁ volume
      (channelLower (channelFineCount m B) i) (channelUpper (channelFineCount m B) i))
    (hI₂ : ∀ i ∈ J₂, IntervalIntegrable F₂ volume
      (channelLower (channelFineCount m B) i) (channelUpper (channelFineCount m B) i))
    (hLip₁ : ∀ i ∈ J₁, ∀ u ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i),
      ∀ v ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i), ‖F₁ u-F₁ v‖ ≤ L₁*|u-v|)
    (hLip₂ : ∀ i ∈ J₂, ∀ u ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i),
      ∀ v ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i), ‖F₂ u-F₂ v‖ ≤ L₂*|u-v|)
    (P : ZMod q → Prop) [DecidablePred P] :
    ‖oppositeProductSum P (manuscriptFourier m B q J₁ g₁ F₁)
        (manuscriptFourier m B q J₂ g₂ F₂)-
      oppositeProductSum P
        (sampledProjectedFourier m B q J₁ g₁ (fun i => F₁ (channelLower (channelFineCount m B) i)))
        (sampledProjectedFourier m B q J₂ g₂ (fun i => F₂ (channelLower (channelFineCount m B) i)))‖ ≤
      2*Real.sqrt (manuscriptAmplitudeEnergy m B q J₁)*Real.sqrt (manuscriptAmplitudeEnergy m B q J₂)*
        channelMesh (channelFineCount m B)*(L₁*M₂+M₁*L₂)+
      M₁*M₂*(Real.sqrt (manuscriptResidueEnergy m B q J₁ g₁)*Real.sqrt (manuscriptAmplitudeEnergy m B q J₂)+
        Real.sqrt (manuscriptAmplitudeEnergy m B q J₁)*Real.sqrt (manuscriptResidueEnergy m B q J₂ g₂)) := by
  have he₀ := manuscript_histogram_opposite_product_error hm hB J₁ J₂ g₁ g₂ hg₁ hg₂
    F₁ F₂ hM₁ hM₂ hL₁ hL₂ hF₁ hF₂ hI₁ hI₂ hLip₁ hLip₂ P
  have he₁ := manuscriptHistogram_projection_opposite_error hm hB J₁ J₂ g₁ g₂ hg₁ hg₂
    F₁ F₂ hM₁ hM₂ hF₁ hF₂ P
  have he₂ := projected_histogram_sampled_opposite_error hm hB J₁ J₂ g₁ g₂ hg₁ hg₂
    F₁ F₂ hM₁ hM₂ hL₁ hL₂ hF₁ hF₂ hI₁ hI₂ hLip₁ hLip₂ P
  rw [← oppositeProductSum_sub] at he₀ he₁ he₂
  have htriangle := norm_sub_le_norm_sub_add_norm_sub
    (oppositeProductSum P (manuscriptFourier m B q J₁ g₁ F₁) (manuscriptFourier m B q J₂ g₂ F₂))
    (oppositeProductSum P (manuscriptApproxFourier m B q J₁ g₁ F₁) (manuscriptApproxFourier m B q J₂ g₂ F₂))
    (oppositeProductSum P
      (sampledProjectedFourier m B q J₁ g₁ (fun i => F₁ (channelLower (channelFineCount m B) i)))
      (sampledProjectedFourier m B q J₂ g₂ (fun i => F₂ (channelLower (channelFineCount m B) i))))
  have hinner := norm_sub_le_norm_sub_add_norm_sub
    (oppositeProductSum P (manuscriptApproxFourier m B q J₁ g₁ F₁) (manuscriptApproxFourier m B q J₂ g₂ F₂))
    (oppositeProductSum P (manuscriptProjectedFourier m B q J₁ g₁ F₁) (manuscriptProjectedFourier m B q J₂ g₂ F₂))
    (oppositeProductSum P
      (sampledProjectedFourier m B q J₁ g₁ (fun i => F₁ (channelLower (channelFineCount m B) i)))
      (sampledProjectedFourier m B q J₂ g₂ (fun i => F₂ (channelLower (channelFineCount m B) i))))
  exact (htriangle.trans (add_le_add he₀ (hinner.trans (add_le_add he₁ he₂)))).trans_eq (by ring)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/HistogramProductIntegral.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory

theorem manuscript_histogram_integral_error {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (J₁ J₂ : Finset (Fin (channelFineCount m B)))
    (g₁ g₂ : (auxiliaryPrimes B → Bool) → ℝ)
    (hg₁ : ∀ x, |g₁ x| ≤ 1) (hg₂ : ∀ x, |g₂ x| ≤ 1)
    (F₁ F₂ : ℝ → ℝ → ℂ) {M₁ M₂ L₁ L₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hF₁ : ∀ ξ, ∀ i ∈ J₁, ∀ x ∈ Set.Icc (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i), ‖F₁ ξ x‖ ≤ M₁)
    (hF₂ : ∀ ξ, ∀ i ∈ J₂, ∀ x ∈ Set.Icc (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i), ‖F₂ ξ x‖ ≤ M₂)
    (hI₁ : ∀ ξ, ∀ i ∈ J₁, IntervalIntegrable (F₁ ξ) volume
      (channelLower (channelFineCount m B) i) (channelUpper (channelFineCount m B) i))
    (hI₂ : ∀ ξ, ∀ i ∈ J₂, IntervalIntegrable (F₂ ξ) volume
      (channelLower (channelFineCount m B) i) (channelUpper (channelFineCount m B) i))
    (hLip₁ : ∀ ξ, ∀ i ∈ J₁, ∀ u ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i),
      ∀ v ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i), ‖F₁ ξ u-F₁ ξ v‖ ≤ (L₁*(1+|ξ|))*|u-v|)
    (hLip₂ : ∀ ξ, ∀ i ∈ J₂, ∀ u ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i),
      ∀ v ∈ Set.Icc (channelLower (channelFineCount m B) i)
        (channelUpper (channelFineCount m B) i), ‖F₂ ξ u-F₂ ξ v‖ ≤ (L₂*(1+|ξ|))*|u-v|)
    (P : ZMod q → Prop) [DecidablePred P]
    {l u : ℝ} (hlu : l ≤ u) (W : ℝ → ℂ) (hW : Continuous W) :
    ‖∫ ξ in l..u, W ξ*(∑ h : ZMod q, if P h then
      manuscriptFourier m B q J₁ g₁ (F₁ ξ) h*manuscriptFourier m B q J₂ g₂ (F₂ ξ) h-
      manuscriptApproxFourier m B q J₁ g₁ (F₁ ξ) h*manuscriptApproxFourier m B q J₂ g₂ (F₂ ξ) h else 0)‖ ≤
      Real.sqrt (manuscriptAmplitudeEnergy m B q J₁)*Real.sqrt (manuscriptAmplitudeEnergy m B q J₂)*
        channelMesh (channelFineCount m B)*(L₁*M₂+M₁*L₂)*(∫ ξ in l..u, ‖W ξ‖*(1+|ξ|)) := by
  let C := Real.sqrt (manuscriptAmplitudeEnergy m B q J₁)*
    Real.sqrt (manuscriptAmplitudeEnergy m B q J₂)*channelMesh (channelFineCount m B)*
      (L₁*M₂+M₁*L₂)
  have hV : Continuous (fun ξ : ℝ => C*(‖W ξ‖*(1+|ξ|))) :=
    continuous_const.mul (hW.norm.mul (continuous_const.add continuous_abs))
  have he (ξ : ℝ) :
      ‖∑ h : ZMod q, if P h then
        manuscriptFourier m B q J₁ g₁ (F₁ ξ) h*manuscriptFourier m B q J₂ g₂ (F₂ ξ) h-
        manuscriptApproxFourier m B q J₁ g₁ (F₁ ξ) h*manuscriptApproxFourier m B q J₂ g₂ (F₂ ξ) h
        else 0‖ ≤ C*(1+|ξ|) := by
    have hh := manuscript_histogram_product_error hm hB J₁ J₂ g₁ g₂ hg₁ hg₂ (F₁ ξ) (F₂ ξ)
      hM₁ hM₂ (mul_nonneg hL₁ (by positivity)) (mul_nonneg hL₂ (by positivity))
      (hF₁ ξ) (hF₂ ξ) (hI₁ ξ) (hI₂ ξ) (hLip₁ ξ) (hLip₂ ξ) P
    exact hh.trans_eq (by dsimp [C]; ring)
  calc
    _ ≤ ∫ ξ in l..u, C*(‖W ξ‖*(1+|ξ|)) :=
      intervalIntegral.norm_integral_le_of_norm_le hlu
        (Filter.Eventually.of_forall (fun ξ _ => by
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_left (he ξ) (norm_nonneg _)).trans_eq (by ring)))
        (hV.intervalIntegrable l u)
    _ = _ := intervalIntegral.integral_const_mul _ _

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ResidueAverageMass.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

open Classical in
theorem logResidueCell_sum {D : Type*} [DecidableEq D] {B q : ℕ} [NeZero q]
    (lower upper : D → ℝ)
    (hdisjoint : ∀ d e s, s ∈ Set.Ioc (lower d) (upper d) →
      s ∈ Set.Ioc (lower e) (upper e) → d = e)
    (n : ℕ) (hn : n.Coprime q) (i : D) (c : ℝ) :
    (∑ r : (ZMod q)ˣ, if logResidueCell B q lower upper n = some (i,r) then c else 0) =
      if Real.log n/B ∈ Set.Ioc (lower i) (upper i) then c else 0 := by
  classical
  simp_rw [logResidueCell_eq_some B q lower upper hdisjoint]
  by_cases hi : Real.log n/B ∈ Set.Ioc (lower i) (upper i)
  · simp only [hi,true_and,ite_true]
    rw [sum_eq_single (ZMod.unitOfCoprime n hn)]
    · simp
    · intro r _ hr
      have hne : (n : ZMod q) ≠ (r : ZMod q) := by
        intro he
        apply hr
        exact Units.ext he.symm
      simp [hne]
    · simp
  · simp [hi]

noncomputable def logCellSignedMass (m B : ℕ)
    (g : (auxiliaryPrimes B → Bool) → ℝ) (i : Fin (channelFineCount m B)) : ℝ :=
  ∑ n ∈ primeSplitProductSupport (auxiliaryPrimes B),
    if Real.log n/B ∈ Set.Ioc (channelLower (channelFineCount m B) i)
      (channelUpper (channelFineCount m B) i) then
      signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) g) n else 0

theorem manuscript_residue_average_mass {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (hcut : q ≤ auxiliaryCutoff B)
    (g : (auxiliaryPrimes B → Bool) → ℝ) (i : Fin (channelFineCount m B)) :
    channelMesh (channelFineCount m B)*
      finiteResidueAverage (fun r => manuscriptChannel m B q g (i,r)) =
      logCellSignedMass m B g i := by
  classical
  have havg : channelMesh (channelFineCount m B)*
      finiteResidueAverage (fun r => manuscriptChannel m B q g (i,r)) =
      ∑ r : (ZMod q)ˣ, (channelMesh (channelFineCount m B)/(q.totient : ℝ))*
        manuscriptChannel m B q g (i,r) := by
    unfold finiteResidueAverage
    rw [← mul_sum]
    simp only [ZMod.card_units_eq_totient]
    ring
  rw [havg]
  simp_rw [← manuscriptChannel_cell_mass hm hB g]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  have hcop := primeSplitProductSupport_coprime (auxiliaryPrimes_prime B) (NeZero.ne q)
    (fun p hp => hcut.trans_lt (by exact_mod_cast (mem_filter.mp hp).2)) hn
  exact logResidueCell_sum (B := B) (q := q) _ _
    (channelCells_disjoint (channelFineCount_pos hm hB)) n hcop i
      (signedSplitProductMass (auxiliaryPrimes B) (subsetSiteTest (auxiliaryPrimes B) g) n)

theorem manuscript_residue_average_independent {m B q d : ℕ} [NeZero q] [NeZero d]
    (hm : 0 < m) (hB : 0 < B) (hq : q ≤ auxiliaryCutoff B) (hd : d ≤ auxiliaryCutoff B)
    (g : (auxiliaryPrimes B → Bool) → ℝ) (i : Fin (channelFineCount m B)) :
    finiteResidueAverage (fun r => manuscriptChannel m B q g (i,r)) =
      finiteResidueAverage (fun r => manuscriptChannel m B d g (i,r)) := by
  apply (mul_left_cancel₀ (channelMesh_pos (channelFineCount_pos hm hB)).ne')
  rw [manuscript_residue_average_mass hm hB hq,manuscript_residue_average_mass hm hB hd]

theorem sampledProjectedValue_log_mass {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (hcut : q ≤ auxiliaryCutoff B)
    (J : Finset (Fin (channelFineCount m B))) (g : (auxiliaryPrimes B → Bool) → ℝ)
    (F : Fin (channelFineCount m B) → ℂ) :
    sampledProjectedValue m B q J g F =
      ∑ i ∈ J, (logCellSignedMass m B g i : ℂ)*F i := by
  unfold sampledProjectedValue
  apply sum_congr rfl
  intro i _
  rw [← Complex.ofReal_mul,manuscript_residue_average_mass hm hB hcut]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/GraphResidueMajorant.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem graph_residue_product {K : Type*} [Field K]
    (a b c j m l₁ l₂ n : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hn : n = b*l₁) (hj : n+j = a*l₂) (hm : c*n = a*b*m+b) :
    residueWeight (1/2) 0 m * residueWeight (1/2) 0 l₁ * residueWeight (1/2) 0 l₂ =
      residueWeight (1/2) 0 n * residueWeight (1/2) (-j) n *
        residueWeight (1/2) (b/c) n := by
  classical
  have h₁ : l₁ = 0 ↔ n = 0 := by
    rw [hn, mul_eq_zero]
    simp [hb]
  have h₂ : l₂ = 0 ↔ n = -j := by
    rw [← add_eq_zero_iff_eq_neg, hj, mul_eq_zero]
    simp [ha]
  have h₃ : m = 0 ↔ n = b/c := by
    rw [eq_div_iff hc]
    constructor
    · intro h
      rw [h, mul_zero, zero_add] at hm
      simpa only [mul_comm] using hm
    · intro h
      have hz : a*b*m = 0 := by linear_combination -hm + h
      exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero ha hb)
  simp only [residueWeight, h₁, h₂, h₃]
  ring

open Classical in
theorem base_residue_three_subset_le (B : ℕ) (G : Finset ℕ)
    (hG : G ⊆ auxiliaryPrimes B) (m l₁ l₂ : ℕ) :
    baseArithmeticResidueWeight B m * baseArithmeticResidueWeight B l₁ *
      baseArithmeticResidueWeight B l₂ ≤
    (auxiliaryRatio B ^ (1/2 : ℝ))^3 *
      ∏ p ∈ G, (if p ∣ m then (1/2 : ℝ) else 1) *
        (if p ∣ l₁ then (1/2 : ℝ) else 1) *
        (if p ∣ l₂ then (1/2 : ℝ) else 1) := by
  let f (p : ℕ) := (if p ∣ m then (1/2 : ℝ) else 1) *
    (if p ∣ l₁ then (1/2 : ℝ) else 1) * (if p ∣ l₂ then (1/2 : ℝ) else 1)
  have hf0 (p : ℕ) : 0 ≤ f p := by dsimp [f]; positivity
  have hf1 (p : ℕ) : f p ≤ 1 := by
    dsimp [f]
    split_ifs <;> norm_num
  have he : baseArithmeticResidueWeight B m * baseArithmeticResidueWeight B l₁ *
      baseArithmeticResidueWeight B l₂ =
      (auxiliaryRatio B ^ (1/2 : ℝ))^3 * ∏ p ∈ auxiliaryPrimes B, f p := by
    simp only [baseArithmeticResidueWeight_product, f, prod_mul_distrib]
    ring
  rw [he]
  have hR : 0 ≤ auxiliaryRatio B := by unfold auxiliaryRatio; positivity
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Real.rpow_nonneg hR _) _)
  exact prod_le_prod_of_subset_of_le_one₀ hG (fun p _ => hf0 p) (fun p _ _ => hf1 p)

open Classical in

theorem graph_quotient_residue_majorant (B : ℕ) (G : Finset ℕ)
    (hG : G ⊆ auxiliaryPrimes B) (a b c m l₁ l₂ n : ℕ) (j : ℤ)
    (ha : ∀ p ∈ G, ¬ p ∣ a) (hb : ∀ p ∈ G, ¬ p ∣ b) (hc : ∀ p ∈ G, ¬ p ∣ c)
    (hn : n = b*l₁) (hj : (n : ℤ)+j = a*l₂) (hm : c*n = a*b*m+b) :
    baseArithmeticResidueWeight B m * baseArithmeticResidueWeight B l₁ *
      baseArithmeticResidueWeight B l₂ ≤
      (auxiliaryRatio B ^ (1/2 : ℝ))^3 * ∏ p ∈ G,
        residueWeight (1/2) (0 : ZMod p) (n : ZMod p) *
        residueWeight (1/2) (-(j : ZMod p)) (n : ZMod p) *
        residueWeight (1/2) ((b : ZMod p)*(c : ZMod p)⁻¹) (n : ZMod p) := by
  apply (base_residue_three_subset_le B G hG m l₁ l₂).trans_eq
  congr 1
  apply prod_congr rfl
  intro p hp
  let : Fact p.Prime := ⟨auxiliaryPrimes_prime B p (hG hp)⟩
  have hne (x : ℕ) (hx : ¬ p ∣ x) : (x : ZMod p) ≠ 0 := by
    exact fun h => hx ((ZMod.natCast_eq_zero_iff x p).mp h)
  have hn' : (n : ZMod p) = (b : ZMod p)*(l₁ : ZMod p) := by
    simpa only [Nat.cast_mul] using congrArg (fun x : ℕ => (x : ZMod p)) hn
  have hj' : (n : ZMod p)+(j : ZMod p) = (a : ZMod p)*(l₂ : ZMod p) := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using
      congrArg (fun x : ℤ => (x : ZMod p)) hj
  have hm' : (c : ZMod p)*(n : ZMod p) =
      (a : ZMod p)*(b : ZMod p)*(m : ZMod p)+(b : ZMod p) := by
    simpa only [Nat.cast_mul, Nat.cast_add] using congrArg (fun x : ℕ => (x : ZMod p)) hm
  have h := graph_residue_product (a : ZMod p) b c j m l₁ l₂ n
    (hne a (ha p hp)) (hne b (hb p hp)) (hne c (hc p hp)) hn' hj' hm'
  simpa only [residueWeight, ZMod.natCast_eq_zero_iff, div_eq_mul_inv] using h

end JointDickman

end OAI

end
