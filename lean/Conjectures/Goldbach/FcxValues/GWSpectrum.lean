import Conjectures.Goldbach.FcxValues.XAProfile
import Conjectures.Goldbach.FcxValues.GWMeasure

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.GWSpectrum.
-/

/-
SPDX-License-Identifier: Apache-2.0
Shift the three binary carries two places to cover all frequencies from eight to twenty-two.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
variable (i j : Fin 3)
def freqGW (i : Fin 3) := ((2^((i.val+2)+1) : ℕ):ℝ)⁻¹
lemma freq_posGW : 0 < freqGW i := by unfold freqGW; positivity

def lampGW (M : ℕ) [Fact M.Prime] (i : Fin 3) : Pulse M where
  u := freqGW i
  v := freqGW i
  z := 0
  hu := freq_posGW i
  hv := freq_posGW i
  plus x := by
    have he : freqGW i + freqGW i = ((2^(i.val+2):ℕ):ℝ)⁻¹ := by
      simp only [freqGW,pow_succ,Nat.cast_mul,Nat.cast_ofNat,mul_inv]
      ring
    rw [he,zero_mul,phase_zero]
    exact zero_jump _
  left x := by rw [zero_mul,phase_zero]; exact zero_jump _
  right := zero_jump _

def litBitGW (i : Fin 3) (t : ℝ) := Carry.digit (freqGW i) (freqGW i) 0 t

lemma signal_lampGW (x : UnitsM M) (t : ℝ) : (lampGW M i).signal t x = litBitGW i t := by
  simp [Pulse.signal,Torus.pattern,lampGW,phase_zero,litBitGW]

def brightnessGW (r : ℕ) := ∑ i : Fin 3, (lampGW 2 i).count r 1

lemma brightness_leGW (r : ℕ) : brightnessGW r ≤ 3 :=
  (sum_le_sum fun i _ => (lampGW 2 i).count_le 1 r).trans_eq (by simp)

lemma brightness_part7 (r : ℕ) (hl : 7 ≤ r) (h : r < 12) : 1 ≤ brightnessGW r := by
  rw [brightnessGW,Fin.sum_univ_three]
  interval_cases r <;>
    norm_num [Pulse.count,signal_lampGW,litBitGW,Carry.digit,stair,freqGW,edge]

lemma brightness_part12 (r : ℕ) (hl : 12 ≤ r) (h : r < 17) : 1 ≤ brightnessGW r := by
  rw [brightnessGW,Fin.sum_univ_three]
  interval_cases r <;>
    norm_num [Pulse.count,signal_lampGW,litBitGW,Carry.digit,stair,freqGW,edge]

lemma brightness_part17 (r : ℕ) (hl : 17 ≤ r) (h : r < 22) : 1 ≤ brightnessGW r := by
  rw [brightnessGW,Fin.sum_univ_three]
  interval_cases r <;>
    norm_num [Pulse.count,signal_lampGW,litBitGW,Carry.digit,stair,freqGW,edge]

lemma brightness_posGW (r : ℕ) (hl : 7 ≤ r) (hu : r < 22) : 1 ≤ brightnessGW r := by
  by_cases h : r < 12
  · exact brightness_part7 r hl h
  by_cases h' : r < 17
  · exact brightness_part12 r (by omega) h'
  exact brightness_part17 r (by omega) hu

end OrderTriple.Realization
end
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
variable (i j : Fin 3)
def bitLimitGW (i j : Fin 3) (N : ℕ) :=
  against (litBitGW i) (Carry.density (freqGW j) (freqGW j) (0:ZMod 2) (edge N)) 1 (edge N)

lemma bit_zeroGW : Tendsto (bitLimitGW i j) atTop (𝓝 0) :=
  ((weak_density (freq_posGW j) (freq_posGW j) (0:ZMod 2)).lim
    (test_digit (freq_posGW i) (freq_posGW i) (show (0:ℝ) ∈ Set.Ico 0 1 from
      ⟨le_rfl,one_pos⟩)) one_pos).comp edge_limit

def traceLimitGW (N : ℕ) := ∑ i, ∑ j, bitLimitGW i j N

lemma trace_zeroGW : Tendsto traceLimitGW atTop (𝓝 0) := by
  simpa only [sum_const_zero] using! tendsto_finsetSum univ fun i _ =>
    tendsto_finsetSum univ fun j _ => bit_zeroGW i j

omit [IsGalois ℚ K] in
lemma bit_valueGW :
    pairLimit hζ ((lampGW M i).stream hζ) (lampGW M j).u (lampGW M j).v (lampGW M j).z 1 (edge N) =
      Fintype.card Gal(K/ℚ) * bitLimitGW i j N := by
  simp only [pairLimit,Pulse.stream,signal_lampGW,show (lampGW M j).z = 0 from rfl,
    zero_mul,density_plain,sum_const,card_univ,nsmul_eq_mul]
  rfl

lemma bit_pairGW [IsTotallyComplex K] (hn : 0 < N) (V : ∀ v : FinPlace K, Mosaic v.resPrime (units N)) :
    ∀ᶠ Q in atTop, energy hζ ((lampGW M i).flow hζ) ((lampGW M j).flow hζ) ⟨N,V,Q⟩ =
      Fintype.card Gal(K/ℚ) * bitLimitGW i j N := by
  filter_upwards [read_pair hζ (lampGW M j) ((lampGW M i).reads hζ) hn V] with Q hQ
  exact hQ.trans (bit_valueGW hζ i j)

end OrderTriple.Realization
end
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Edges.Patch OrderTriple.Energy
variable {l Z i : ℕ} (c : Cover)
def beamGW (B r : ℕ) := if r < B then brightnessGW r else 0

lemma beam_leGW (B r : ℕ) : beamGW B r ≤ 3 := by
  unfold beamGW
  split
  · exact brightness_leGW _
  exact Nat.zero_le _

end OrderTriple.Realization
end
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
variable (i j : Fin 3)
def totalStreamGW (K : Type) [Field K] [NumberField K] : Stream K := fun i _ => brightnessGW i

omit [IsGalois ℚ K] in
lemma total_lampsGW : totalStreamGW K = ∑ i, (lampGW M i).flow hζ := by
  funext r σ
  simp only [totalStreamGW,brightnessGW,Nat.cast_sum,Finset.sum_apply,Pulse.flow]
  exact sum_congr rfl fun i _ => by simp only [Pulse.count_val,signal_lampGW]

lemma total_energyGW [IsTotallyComplex K] (hn : 0 < N)
    (V : ∀ v : FinPlace K, Mosaic v.resPrime (units N)) :
    ∀ᶠ Q in atTop, energy hζ (totalStreamGW K) (totalStreamGW K) ⟨N,V,Q⟩ =
      Fintype.card Gal(K/ℚ) * traceLimitGW N := by
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    bit_pairGW hζ i j hn V] with Q hQ
  rw [total_lampsGW hζ,energy_sum,traceLimitGW,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [energy_symm,energy_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [energy_symm]
  exact hQ i j

end OrderTriple.Realization
end
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
def beamStreamGW (K : Type) [Field K] [NumberField K] (B : ℕ) : Stream K :=
  fun i _ => beamGW B i

omit [IsGalois ℚ K] in
lemma beam_supportGW : OnCore B (beamStreamGW K B) := by
  intro i hi
  funext σ
  simp [beamStreamGW,beamGW,hi.not_gt]

omit [IsGalois ℚ K] in
lemma beam_cutGW : cut B (beamStreamGW K B) = cut B (totalStreamGW K) := by
  funext i σ
  simp [cut,beamStreamGW,beamGW,totalStreamGW,i.isLt]

lemma beam_valueGW [IsTotallyComplex K] (hB : 0 < B) (hn : B ≤ N)
    (V : ∀ v : FinPlace K, Mosaic v.resPrime (units N)) :
    ∀ᶠ Q in atTop, energy hζ (beamStreamGW K B) (beamStreamGW K B) ⟨N,V,Q⟩ =
      Fintype.card Gal(K/ℚ) * traceLimitGW B := by
  filter_upwards [total_energyGW hζ hB (fun v => smaller hn (V v))] with Q hQ
  rw [cut_energy hζ hn beam_supportGW]
  change augmented _ _ _ _ (cut B (beamStreamGW K B)) (cut B (beamStreamGW K B)) = _
  rw [beam_cutGW]
  exact hQ

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The target orders fit the three available binary digits.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Edges.Patch OrderTriple.Energy
variable {l Z i : ℕ} (c : Cover)
def shapeGW (_ : Cover) (i : ℕ) : ℕ :=
  if i < 7 then 0 else if i < 8 then 1 else if i < 15 then 2 else if i < 22 then 1 else 0

lemma shape_shortGW (h : 22 ≤ i) : shapeGW c i = 0 := by
  simp only [shapeGW]; split_ifs <;> omega

lemma shape_leGW (i : ℕ) : shapeGW c i ≤ 2 := by
  simp only [shapeGW]; split_ifs <;> omega

lemma depicts_shapeGW (hN : 22 ≤ N) : DepictsGW (units N) (fun i => shapeGW c i.val) c where
  val i y hy := by
    obtain ⟨he,ht⟩ := (units_mem i).mp hy
    have h₁ := edge_iff he ht 7
    have h₂ := edge_iff he ht 8
    have h₃ := edge_iff he ht 15
    have h₄ := edge_iff he ht 22
    norm_num at h₁ h₂ h₃ h₄
    simp [shapeGW,Column.multiplicityGW,h₁,h₂,h₃,h₄]
  cover y hy := by
    have h : 1 ≤ y ∧ y < 23 := by
      simp only [Column.multiplicityGW] at hy
      split_ifs at hy <;> first | contradiction | exact ⟨by linarith,by linarith⟩
    apply units_cover h.1
    exact lt_of_lt_of_le h.2 ((show (23:ℝ) ≤ edge 22 by norm_num [edge]).trans
      (edge_mono.monotone hN))

lemma beam_domGW (hB : 22 ≤ B) (r : ℕ) : shapeGW c r ≤ 2 * beamGW B r := by
  by_cases hl : r < 7
  · simp [shapeGW,hl]
  by_cases hr : r < 22
  · rw [beamGW,ite_eq_left (hr.trans_le hB)]
    exact (shape_leGW c r).trans (by have := brightness_posGW r (le_of_not_gt hl) hr; omega)
  rw [shape_shortGW c (le_of_not_gt hr)]
  exact Nat.zero_le _

def targetRecipeGW (hB : 22 ≤ B) (hZ : 8*l ≤ Z) : Recipe B l Z where
  base := shapeGW c
  shift r := 2*l*beamGW B r - l*shapeGW c r
  away r hr := by simp [shape_shortGW c (hB.trans hr),beamGW,hr.not_gt]
  size r := by
    have he : l * shapeGW c r ≤ 2*l*beamGW B r :=
      (Nat.mul_le_mul_left l (beam_domGW c hB r)).trans_eq (by ring)
    have hv := Nat.mul_le_mul_left (2*l) (beam_leGW B r)
    have hw := Nat.mul_le_mul_left l (shape_leGW c r)
    rw [show shapeGW c r * (2*l) = 2*(l*shapeGW c r) by ring]
    omega

lemma target_midGW (hB : 22 ≤ B) (hZ : 8*l ≤ Z) (r : ℕ) :
    (targetRecipeGW c hB hZ).atLevel l r = 2*l*beamGW B r := by
  change 2*l*beamGW B r - l*shapeGW c r + shapeGW c r*l = _
  rw [mul_comm (shapeGW c r),Nat.sub_add_cancel]
  exact (Nat.mul_le_mul_left l (beam_domGW c hB r)).trans_eq (by ring)


end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
The sums in the spectral comparison telescope to the four endpoints.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Edges.Patch OrderTriple.Energy
variable {l Z i : ℕ} (c : Cover)

lemma sumEdgeGW {m : ℕ} (hm : m ≤ N) (G : ℕ → ℝ) :
    ∑ i : Fin N, (if i.val < m then G i.val - G (i.val+1) else 0) = G 0-G m := by
  rw [sum_first hm (fun t => G t - G (t+1))]
  clear hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last] at *
    rw [ih]
    ring

def kernelGW (k : Bool) (i j : ℕ) :=
  if k then -hook (anchor i - anchor j) else hook (anchor i + anchor j)

lemma kernel_splitGW (k : Bool) (i j : ℕ) :
    rateEnd k i (anchor j) = kernelGW k i j-kernelGW k (i+1) j := by
  cases k <;> simp [rateEnd,endValue,kernelGW]
  ring

def diffGW (G : ℕ → ℝ) := G 7+G 8-G 15-G 22

lemma lineGW (hN : 22 ≤ N) (G : ℕ → ℝ) :
    ∑ i : Fin N, bandVec (shapeGW c) N i * (G i.val - G (i.val+1)) = diffGW G := by
  let H : ℕ → Fin N → ℝ := fun m i => if i.val < m then G i.val - G (i.val+1) else 0
  have hh (m) (hm : m ≤ N) : ∑ i, H m i = G 0-G m := sumEdgeGW hm G
  trans ∑ i : Fin N, (H 22 i+H 15 i-H 8 i-H 7 i)
  · refine sum_congr rfl (fun i _ => ?_)
    simp only [H,bandVec,shapeGW]
    split_ifs <;> first | omega | norm_num
    ring
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,hh 7 (by omega),hh 8 (by omega),hh 15 (by omega),hh 22 hN]
  unfold diffGW
  ring

def directGW := Torus.start (anchor 7)+3*Torus.start (anchor 8)-3*Torus.start (anchor 15)-Torus.start (anchor 22)

lemma straightGW (hN : 22 ≤ N) : straight (bandVec (shapeGW c) N) = directGW := by
  let G : ℕ → ℝ := fun i => Torus.start (anchor i)
  let H : ℕ → Fin N → ℝ := fun m i => if i.val < m then G i.val - G (i.val+1) else 0
  have hh (m) (hm : m ≤ N) : ∑ i, H m i = G 0-G m := sumEdgeGW hm G
  trans ∑ i : Fin N, (H 22 i+3*H 15 i-3*H 8 i-H 7 i)
  · refine sum_congr rfl (fun i _ => ?_)
    simp only [H,G,bandVec,shapeGW]
    split_ifs <;> first | omega | norm_num
    ring
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,hh 7 (by omega),hh 8 (by omega),hh 15 (by omega),hh 22 hN]
  unfold directGW G
  ring

def turnGW (k : Bool) := diffGW (fun i => diffGW (kernelGW k i))

lemma bentGW (hN : 22 ≤ N) (k : Bool) : bend (bandVec (shapeGW c) N) k = turnGW k := by
  rw [bend,turnGW,← lineGW c hN (fun i => diffGW (kernelGW k i))]
  refine sum_congr rfl (fun i _ => ?_)
  have he (j : ℕ) : inc k i.val j = rateEnd k i.val (anchor j) -
      rateEnd k i.val (anchor (j+1)) := rfl
  simp_rw [mul_assoc,he]
  rw [← mul_sum,lineGW c hN (fun t => rateEnd k i.val (anchor t))]
  simp only [diffGW,kernel_splitGW]
  ring

end OrderTriple.Realization
end

/-
SPDX-License-Identifier: Apache-2.0
Computing the spectrum and the contribution of the central orders.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Edges.Patch OrderTriple.Energy
variable {l Z i : ℕ} (c : Cover)
def diagonalGW (_ : Cover) := directGW - turnGW true / 2
def reflectedGW (_ : Cover) := -(turnGW false / 2)

lemma diagonal_subGW : diagonalGW c - reflectedGW c = 2*archGW c := by
  norm_num [diagonalGW,reflectedGW,directGW,turnGW,diffGW,kernelGW,anchor,edge,hook,
    Torus.start,Kummer.offset,Energy.archGW,Energy.same,Energy.cross,Energy.reflection,Energy.F,
    HGW,MGW,LGW,Γ]
  ring

lemma solo_valueGW (hN : 22 ≤ N) : solo (bandVec (shapeGW c) N) = diagonalGW c := by
  rw [solo,straightGW c hN,bentGW c hN,diagonalGW]

lemma duet_valueGW (hN : 22 ≤ N) : duet (bandVec (shapeGW c) N) = reflectedGW c := by
  rw [duet,bentGW c hN,reflectedGW]

end OrderTriple.Realization
end

noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
open OrderTriple.Mass OrderTriple.Sym OrderTriple.Energy OAI.NumberTheory.Beal.Spectral
variable [IsTotallyComplex K] {l Z d₀ j : ℕ} (c : Cover)
    (hB : 22 ≤ B) (hZ : 8*l ≤ Z) (hn : B ≤ N)
omit [IsGalois ℚ K] [IsTotallyComplex K] in
lemma center_targetGW : centerOrder K (targetRecipeGW c hB hZ) N =
    cut N (((2*l : ℕ):ℝ) • beamStreamGW K B) := by
  rw [centerOrder,mid_plate]
  funext i σ
  simp only [plate,mem_univ,ite_true,Recipe.central,target_midGW,Nat.cast_mul,cut,
    Pi.smul_apply,smul_eq_mul,beamStreamGW]

include hn in
lemma center_costGW (V : ∀ v : FinPlace K, Mosaic v.resPrime (units N)) :
    ∀ᶠ Q in atTop,
      blockCost (units N) (augmented V ground hζ Q) (centerOrder K (targetRecipeGW c hB hZ) N) =
        Fintype.card Gal(K/ℚ) * (((2*l:ℕ):ℝ)^2 * traceLimitGW B -
          (solo ((targetRecipeGW c hB hZ).central N) + duet ((targetRecipeGW c hB hZ).central N))) := by
  filter_upwards [beam_valueGW hζ (show 0 < B by omega) hn V] with Q hQ
  rw [blockCost,centerOrder,mid_real]
  rw [← centerOrder]
  rw [center_targetGW]
  change energy hζ _ _ ⟨N,V,Q⟩ - _ = _
  rw [energy_square,hQ]
  ring

end OrderTriple.Realization
end
