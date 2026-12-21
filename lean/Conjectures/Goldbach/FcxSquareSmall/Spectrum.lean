import Conjectures.Goldbach.FcxSquareSmall.Plans
import Conjectures.Erdos.Oai14OrderTriple.SpectralPrice2

/-
SPDX-License-Identifier: Apache-2.0
The isolated interval in the spectral construction.
Adapted for the interval [1,2) from the OpenAI NumberTheory
constructions in Conjectures.Erdos.Oai14OrderTriple under Apache-2.0.
Source modules include SpectralPrice, SpectralPrice2.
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
variable {l Z i : ℕ} (c : CoverIso)
def shapeIso (_ : CoverIso) (i : ℕ) : ℕ := if i < 1 then 2 else 0

lemma shape_shortIso (h : 4 ≤ i) : shapeIso c i = 0 := by
  simp only [shapeIso]; split_ifs <;> omega

lemma shape_leIso (i : ℕ) : shapeIso c i ≤ 2 := by
  simp only [shapeIso]; split_ifs <;> omega

lemma depicts_shapeIso (hN : 4 ≤ N) : DepictsIso (units N) (fun i => shapeIso c i.val) c where
  val i y hy := by
    obtain ⟨he,ht⟩ := (units_mem i).mp hy
    have h₁ : ¬ y < 1 := by unfold edge at he; linarith [(show 0 ≤ (i.val:ℝ) by positivity)]
    have h₂ := edge_iff he ht 1
    norm_num at h₂
    simp [shapeIso,Column.multiplicityIso,h₁,h₂]
  cover y hy := by
    have h : 1 ≤ y ∧ y < 5 := by
      simp only [Column.multiplicityIso] at hy
      split_ifs at hy <;> first | contradiction | exact ⟨by linarith,by linarith⟩
    apply units_cover h.1
    exact lt_of_lt_of_le h.2 ((show (5:ℝ) ≤ edge 4 by norm_num [edge]).trans
      (edge_mono.monotone hN))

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
variable {l Z i : ℕ} (c : CoverIso)
lemma beam_domIso (hB : 4 ≤ B) (r : ℕ) : shapeIso c r ≤ 2 * beam B r := by
  by_cases hr : r < 4
  · rw [beam,ite_eq_left (hr.trans_le hB)]
    exact (shape_leIso c r).trans (by have := brightness_pos r hr; omega)
  rw [shape_shortIso c (le_of_not_gt hr)]
  exact Nat.zero_le _

def targetRecipeIso (hB : 4 ≤ B) (hZ : 8*l ≤ Z) : Recipe B l Z where
  base := shapeIso c
  shift r := 2*l*beam B r - l*shapeIso c r
  away r hr := by simp [shape_shortIso c (hB.trans hr),beam,hr.not_gt]
  size r := by
    have he : l * shapeIso c r ≤ 2*l*beam B r :=
      (Nat.mul_le_mul_left l (beam_domIso c hB r)).trans_eq (by ring)
    have hv := Nat.mul_le_mul_left (2*l) (beam_le B r)
    have hw := Nat.mul_le_mul_left l (shape_leIso c r)
    rw [show shapeIso c r * (2*l) = 2*(l*shapeIso c r) by ring]
    omega

lemma target_midIso (hB : 4 ≤ B) (hZ : 8*l ≤ Z) (r : ℕ) :
    (targetRecipeIso c hB hZ).atLevel l r = 2*l*beam B r := by
  change 2*l*beam B r - l*shapeIso c r + shapeIso c r*l = _
  rw [mul_comm (shapeIso c r),Nat.sub_add_cancel]
  exact (Nat.mul_le_mul_left l (beam_domIso c hB r)).trans_eq (by ring)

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
variable {l Z i : ℕ} (c : CoverIso)
lemma arch_four_XIso :
    solo (bandVec (shapeIso .first) 4) - duet (bandVec (shapeIso .first) 4) = 2 * archIso .first := by
  norm_num [solo,duet,straight,bend,Fin.sum_univ_four,bandVec,shapeIso,inc,rateEnd,endValue,
    anchor,edge,hook,Torus.start,Kummer.offset,Energy.archIso,Energy.same,Energy.reflection,Energy.F,DH,Γ]
  simp (disch := norm_num) only [log_div,log_one]
  ring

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
variable {l Z i : ℕ} (c : CoverIso)
def diagonalIso (c : CoverIso) := solo (bandVec (shapeIso c) 4)
def reflectedIso (c : CoverIso) := duet (bandVec (shapeIso c) 4)

lemma diagonal_subIso : diagonalIso c - reflectedIso c = 2*archIso c := by
  cases c
  exact arch_four_XIso

lemma solo_valueIso (hN : 4 ≤ N) : solo (bandVec (shapeIso c) N) = diagonalIso c := by
  unfold diagonalIso solo
  rw [straight_four hN (fun _ h => shape_shortIso c h),bend_four hN (fun _ h => shape_shortIso c h)]

lemma duet_valueIso (hN : 4 ≤ N) : duet (bandVec (shapeIso c) N) = reflectedIso c := by
  unfold reflectedIso duet
  rw [bend_four hN (fun _ h => shape_shortIso c h)]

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
variable [IsTotallyComplex K] {l Z d₀ j : ℕ} (c : CoverIso)
    (hB : 4 ≤ B) (hZ : 8*l ≤ Z) (hn : B ≤ N)
omit [IsGalois ℚ K] [IsTotallyComplex K] in
lemma center_targetIso : centerOrder K (targetRecipeIso c hB hZ) N =
    cut N (((2*l : ℕ):ℝ) • beamStream K B) := by
  rw [centerOrder,mid_plate]
  funext i σ
  simp only [plate,mem_univ,ite_true,Recipe.central,target_midIso,Nat.cast_mul,cut,
    Pi.smul_apply,smul_eq_mul,beamStream]

include hn in
lemma center_costIso (V : ∀ v : FinPlace K, Mosaic v.resPrime (units N)) :
    ∀ᶠ Q in atTop,
      blockCost (units N) (augmented V ground hζ Q) (centerOrder K (targetRecipeIso c hB hZ) N) =
        Fintype.card Gal(K/ℚ) * (((2*l:ℕ):ℝ)^2 * traceLimit B -
          (solo ((targetRecipeIso c hB hZ).central N) + duet ((targetRecipeIso c hB hZ).central N))) := by
  filter_upwards [beam_value hζ (show 0 < B by omega) hn V] with Q hQ
  rw [blockCost,centerOrder,mid_real]
  rw [← centerOrder]
  rw [center_targetIso]
  change energy hζ _ _ ⟨N,V,Q⟩ - _ = _
  rw [energy_square,hQ]
  ring

end OrderTriple.Realization
end
