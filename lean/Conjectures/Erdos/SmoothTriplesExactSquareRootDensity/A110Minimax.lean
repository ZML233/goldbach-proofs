import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A093Minimax
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A094Witness
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A096Waves
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A097MarkedGraph
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A099Projection

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Minimax.Small
/-! # The long-row regime with a small prime scale

Here the constants may depend on a fixed target accuracy and density cap.
The input length only has to be large relative to the prime scale. The
order of the witness is independent of the requested accuracy.
-/

noncomputable section
noncomputable section
open Finset Filter Real
open scoped Topology

namespace ArrayChowla.Minimax
open Levels Entropy Entropy.Row Raise Reverse Wave Law Ladder

abbrev TestFamily := ℕ → ℝ → (ℤ → ℂ) → Prop

/-- The interval inverse theorem in the convention used by intrinsic niltests. -/
structure InverseFamily (G : TestFamily) : Prop where
  bound : ∀ s q u, G s q u → ∀ i, ‖u i‖ ≤ 1
  inverse : ∀ s : ℕ, 1 ≤ s → ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 2 ≤ p →
    ∀ M : ℕ, 0 < M →
      Sieve.InverseOn (s+1) M (exp (-p)) (exp (-((p+C)^C))) (G s ((p+C)^C))

/-- Geometric comparison at fixed complexity. These hypotheses only
involve complete dyadic prime bands, independently of the strip weights. -/
def SmallLift (W : Waves) (G : TestFamily) : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ q : ℝ, 2 ≤ q → ∀ κ : ℝ, 0 < κ →
    ∃ L : ℕ, ∀ᶠ H : ℕ in atTop, ∀ D : ℕ, log H ^ L ≤ (D:ℝ) →
      (↑(2*D):ℝ) ≤ root H →
      LiftPairing W (primes D) (D*H) (tests (D*H) (G s q))
        (sparseSize (exp (-q))) (exp (-q)/20) (exp (-q)/(40*κ))

variable {A : Source} {s D H : ℕ} {P : Finset ℕ} {δ κ ρ η : ℝ} {G : TestFamily}

theorem strip_sub (hδ : Small δ) (h : Strip D H P δ κ) : P ⊆ primes D := by
  intro p hp
  obtain ⟨hl,hu⟩ := h.range _ hp
  refine mem_primes.mpr ⟨⟨hl.le,?_⟩,h.prime _ hp⟩
  have hh := hu.trans_le (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hδ.width_one)
    (Nat.cast_nonneg D))
  rw [Real.rpow_one, mul_comm] at hh
  exact_mod_cast hh

theorem strip_length (h : Strip D H P δ κ) : D^2 ≤ H := by
  have hD : 1 ≤ (D:ℝ) := by exact_mod_cast h.pos
  have h' : (D:ℝ) ≤ root H :=
    (Nat.cast_le.mpr (show D ≤ 2*D by omega)).trans h.small
  have he := (pow_le_pow_left₀ (Nat.cast_nonneg D) h' 2).trans
    (pow_le_pow_right₀ (hD.trans h') (by decide : 2 ≤ 100))
  rw [root_pow] at he
  exact_mod_cast he

theorem fixed_direct (hA : Direct.SourceBounds s A) (hκ : 0 < κ) (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ ∀ m : ℕ, 0 < m →
      Extract.Direct A.integer (s+1) m (η^2/(16*κ)) t := by
  obtain ⟨C,_,hd⟩ := hA.direct
  let d := η^2/(16*κ)
  let p := max (C:ℝ) (-log d)
  have he : exp (-p) ≤ d :=
    (exp_le_exp.mpr (neg_le.mp (le_max_right (C:ℝ) (-log d)))).trans_eq
      (exp_log (by unfold d; positivity))
  exact ⟨_, exp_pos _, fun m hm F U hF hU hc =>
    hd p (le_max_left _ _) m hm F U hF hU (he.trans hc)⟩

theorem InverseFamily.fixed (h : InverseFamily G) {k : ℕ} (hk : 2 ≤ k) (hρ : 0 < ρ) :
    ∃ q : ℝ, 2 ≤ q ∧ ∀ N : ℕ, 0 < N →
      Sieve.InverseOn k N (ρ/2) (exp (-q)) (G (k-1) q) := by
  obtain ⟨C,hC,hi⟩ := h.inverse (k-1) (by omega)
  let p := max 2 (-log (ρ/2))
  have hp : 2 ≤ p := le_max_left _ _
  have hq : 2 ≤ (p+C)^C :=
    (hp.trans (le_add_of_nonneg_right (Nat.cast_nonneg C))).trans
      (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) C]) (by omega))
  have he : exp (-p) ≤ ρ/2 := by
    refine (exp_le_exp.mpr ?_).trans_eq (exp_log (by positivity))
    have hh : -log (ρ/2) ≤ p := le_max_right _ _
    linarith
  refine ⟨_,hq,?_⟩
  intro N hN f hf hg
  have hu := hi p hp N hN
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hu
  exact hu f hf (he.trans_lt hg)

/-- The uniform threshold for D from high-order extraction is absorbed
by increasing the logarithmic exponent by one. -/
theorem small_approx (hs : 1 ≤ s) (hA : Direct.SourceBounds s A)
    (hinv : InverseFamily G) (hlift : SmallLift A.system G) :
    SmallApprox A.system := by
  intro δ hδ κ hκ
  let η := exp (-z δ)
  have hη : 0 < η := exp_pos _
  obtain ⟨t,ht,hd⟩ := fixed_direct hA hκ hη
  obtain ⟨ρ,C,hρ,hC,hhigh⟩ := ArrayChowla.Witness.eventual_long (Nat.succ_pos s) hκ hη ht
  have hk := ArrayChowla.Witness.joinOrder_ge_two (show 2 ≤ s + 1 by omega)
  obtain ⟨q,hq,hi⟩ := hinv.fixed hk hρ
  obtain ⟨L,hl⟩ := hlift (ArrayChowla.Witness.joinOrder (s+1)-1) (by omega) q hq κ hκ
  refine ⟨L+1,?_⟩
  have htend : Tendsto (fun H : ℕ => log H) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,hl,htend.eventually_ge_atTop C] with H hH hh hlog
  intro D hD P hP
  have hC' : (1:ℝ) ≤ log H := (show 1 ≤ (C:ℝ) by exact_mod_cast hC).trans hlog
  have hp : C ≤ D := Nat.cast_le.mp <|
    hlog.trans ((le_self_pow₀ hC' (Nat.succ_ne_zero L)).trans hD)
  have hsub := strip_sub hδ hP
  have hcap (p : P) : ((primes D).card:ℝ) * reciprocal P p ≤ κ :=
    (mul_comm _ _).trans_le (hP.cap p p.property)
  have hhigh' := hhigh D H hp (strip_length hP) A.integer hd P hsub (reciprocal P)
    (fun _ => Band.weight_nonneg _ _) hcap
  have hN : 0 < D*H := Nat.mul_pos hP.pos (by omega)
  intro K hK
  refine calibrated hP.nonempty hsub hP.prime ?_ A.relative hcap hκ (exp_pos (-q))
    (tests_bound (hinv.bound (ArrayChowla.Witness.joinOrder (s+1)-1) q)) (hhigh'.witness ?_) ?_ hK
  · intro p hp
    exact (mem_primes.mp (hsub hp)).1.2.le.trans
      ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_left _ hH))
  · exact fun f hf hg => hi _ hN f hf ((half_lt_self hρ).trans_le hg)
  · exact hh D ((pow_le_pow_right₀ hC' (Nat.le_succ L)).trans hD) hP.small

end ArrayChowla.Minimax
end
end

-- Chowla.Minimax.Large
/-! # The large-prime approximation at every level of the walk

Only two distinct orders of the inverse theorem occur. Their geometric
bounds can therefore be imposed at the same base length. The admissible
triple-logarithm exponent is chosen before the prime band and the level.
-/

noncomputable section
noncomputable section
open Finset Filter Real

namespace ArrayChowla.Minimax
open Levels Wave Law Raise
open Ladder (triple)
open ArrayChowla.Witness (stageOrder stageOrder_ge_two)

/-- The two numerical tolerances required of the geometric comparison. -/
def StageLift (W : Waves) (G : TestFamily) (s H B j : ℕ) (q : ℝ) : Prop :=
  let N := B*(H*B^j)
  LiftPairing W (primes B) N (tests N (G s q))
    (sparseSize (exp (-q))) (exp (-q)/20) (exp (-q)/(40*exp (2*q)))

/-- Geometry is independent of the center, narrow prime subband and weights. -/
def LargeLift (W : Waves) (G : TestFamily) : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∃ a : ℝ, 0 < a ∧
    ∀ᶠ H : ℕ in atTop, ∀ B : ℕ, 0 < B →
      (H:ℝ)^(1/20:ℝ) ≤ log B → log B ≤ (H:ℝ)^(1/10:ℝ) →
      ∀ j : ℕ, (j:ℝ)+4 ≤ Raise.scale H →
      ∀ q : ℝ, 2 ≤ q → q ≤ triple H ^ a → StageLift W G s H B j q

variable {A : Source} {s C H B j : ℕ} {P : Finset ℕ}
  {Z ξ z q : ℝ} {G : TestFamily}

/-- Combining a witness at a fixed precision with the comparison at that precision. -/
theorem large_stage (h : Large H B P Z ξ z) (hH : 2 ≤ H)
    (hq : z ≤ q) (hb : ∀ u, G s q u → ∀ i, ‖u i‖ ≤ 1)
    (hw : Witness A.system P (B*(H*B^j)) (reciprocal P)
      (tests (B*(H*B^j)) (G s q)) (exp (-z)) (exp (-q)))
    (hl : StageLift A.system G s H B j q) :
    Approximation A.system P (H*B^(j+1)) (exp (-z)) := by
  have hh (p : P) : ((primes B).card:ℝ) * reciprocal P p ≤ exp (2*q) :=
    (h.cap p).trans (exp_le_exp.mpr (by linarith only [hq]))
  have hn (p : ℕ) (hp : p ∈ P) : p ≤ B*(H*B^j) :=
    (mem_primes.mp (h.sub hp)).1.2.le.trans
      ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_left _ (hH.trans (h.length_large j))))
  rw [show H * B^(j+1) = B*(H*B^j) by ring]
  intro K hK
  exact calibrated h.nonempty h.sub h.prime hn A.relative hh (exp_pos _)
    (exp_pos _) (tests_bound hb) hw hl hK

/-- A uniform power bound on the complexity of the detected nilsequence. -/
def StageWitness (A : Source) (G : TestFamily) (s C : ℕ) : Prop :=
  ∀ {B H j : ℕ} {P : Finset ℕ} {z : ℝ}, 100 ≤ z →
    exp ((z+C)^C) ≤ H → H^2 ≤ B → P ⊆ primes B →
    (∀ p, ((primes B).card:ℝ) * reciprocal P p ≤ exp (2*z)) →
    Witness A.system P (B*(H*B^j)) (reciprocal P)
      (tests (B*(H*B^j)) (G (stageOrder s j - 1) ((z+C)^C)))
      (exp (-z)) (exp (-((z+C)^C)))

theorem large_approx_of_witness (hs : 2 ≤ s) (hC : 2 ≤ C)
    (hb : ∀ k q u, G k q u → ∀ i, ‖u i‖ ≤ 1)
    (hw : StageWitness A G s C) (hl : LargeLift A.system G) :
    ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t → LargeApprox A.system c := by
  have hk (i : ℕ) : 1 ≤ stageOrder s i - 1 :=
    Nat.sub_le_sub_right (stageOrder_ge_two hs i) 1
  obtain ⟨a₀,ha₀,h₀⟩ := hl _ (hk 0)
  obtain ⟨a₁,ha₁,h₁⟩ := hl _ (hk 1)
  obtain ⟨t,ht,ht'⟩ := inverse_room hC ha₀ ha₁
  refine ⟨t,ht,?_⟩
  intro c hc hc'
  filter_upwards [eventually_ge_atTop 2,base_square,h₀,h₁,ht' c hc hc']
    with H hH hB h₀' h₁' hh
  intro B P Z ξ h j hj
  let z := triple H ^ c
  let q := (z + C)^C
  have hz : 100 ≤ z := h.height
  have hzq : z ≤ q :=
    (le_add_of_nonneg_right (Nat.cast_nonneg C)).trans
      (le_self_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) C]) (by omega))
  have hq : 2 ≤ q := (by norm_num : (2:ℝ) ≤ 100).trans (hz.trans hzq)
  have hstage : StageLift A.system G (stageOrder s j - 1) H B j q := by
    cases j with
    | zero => exact h₀' _ h.base h.lower h.upper _ hj q hq hh.1
    | succ j =>
      have he : stageOrder s (j+1) = stageOrder s 1 := by simp [stageOrder]
      rw [he]
      exact h₁' _ h.base h.lower h.upper _ hj q hq hh.2.1
  have hw' := hw (j := j) hz hh.2.2 (hB B h.base h.lower) h.sub h.cap
  intro K hK
  exact large_stage h hH hzq (hb _ _) hw' hstage hK

end ArrayChowla.Minimax
end
end

-- Chowla.Witness.Source
/-! # Full-interval witnesses with a fixed source of local tests

Both detection orders are selected before the stage. The resulting
complexity bound is uniform in the number of completed stages.
-/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 ArrayChowla.Extract ArrayChowla.Reverse ArrayChowla.Law

namespace ArrayChowla.Witness

open ArrayChowla.Raise ArrayChowla.Minimax

open Real

variable {s : ℕ} {A : Wave.Source} {G : TestFamily}

private theorem inverse_order (h : InverseFamily G) {k : ℕ} (hk : 2 ≤ k) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ t : ℝ, 2 ≤ t → ∀ N : ℕ, 0 < N →
      Sieve.InverseOn k N (exp (-t)) (exp (-((t+b)^b))) (G (k-1) ((t+b)^b)) := by
  obtain ⟨b,hb,hi⟩ := h.inverse (k-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hi
  exact ⟨b,hb,hi⟩

private theorem inverse_stages (hs : 1 ≤ s) (h : InverseFamily G) :
    ∃ b : ℕ, ∀ j : ℕ, ∃ d : ℕ, 2 ≤ d ∧ d ≤ b ∧
      ∀ t : ℝ, 2 ≤ t → ∀ N : ℕ, 0 < N →
        Sieve.InverseOn (stageOrder (s+1) j) N (exp (-t)) (exp (-((t+d)^d)))
          (G (stageOrder (s+1) j-1) ((t+d)^d)) := by
  obtain ⟨b₀,h₀,i₀⟩ := inverse_order h (stageOrder_ge_two (by omega : 2 ≤ s+1) 0)
  obtain ⟨b₁,h₁,i₁⟩ := inverse_order h (stageOrder_ge_two (by omega : 2 ≤ s+1) 1)
  refine ⟨b₀+b₁,?_⟩
  intro j
  by_cases hj : j = 0
  · subst j
    exact ⟨b₀,h₀,by omega,i₀⟩
  · refine ⟨b₁,h₁,by omega,?_⟩
    have he : stageOrder (s+1) j = stageOrder (s+1) 1 := by simp [stageOrder,hj]
    rw [he]
    exact i₁

/-- A full-interval witness of bounded complexity, with an arbitrary positive
    stage count or the first stage, for the reciprocal weights. -/
theorem source (hA : ArrayChowla.Direct.SourceBounds s A) (hs : 1 ≤ s) (hi : InverseFamily G) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {B H H₀ j : ℕ} {P : Finset ℕ} {z : ℝ},
      100 ≤ z → H = H₀*B^j → exp ((z+C)^C) ≤ H₀ → H₀^2 ≤ B →
      P ⊆ primes B → (∀ p, ((primes B).card:ℝ) * reciprocal P p ≤ exp (2*z)) →
      ∃ q : ℝ, 2 ≤ q ∧ q ≤ (z+C)^C ∧
        Minimax.Witness A.system P (B*H) (reciprocal P)
          (tests (B*H) (G (stageOrder (s+1) j - 1) q)) (exp (-z)) (exp (-q)) := by
  obtain ⟨c,hc,hd⟩ := hA.direct
  obtain ⟨a,ha,hf⟩ := high_family (Nat.succ_pos s) hc
  obtain ⟨b,hb⟩ := inverse_stages hs hi
  obtain ⟨C,hC,hscale⟩ := source_scale c b ha
  refine ⟨C,hC,?_⟩
  intro B H H₀ j P z hz hh h₀ hB hP hcap
  obtain ⟨d,hd₀,hdb,hinv⟩ := hb j
  obtain ⟨ht,ht',hq,hq'⟩ := hscale hz hd₀ hdb
  let p := 5*z+c
  let t := (p+a)^a
  let q := (t+1+d)^d
  have hp : (c:ℝ) ≤ p := by unfold p; linarith
  have hp' : 0 ≤ p := (Nat.cast_nonneg c).trans hp
  have he : exp t ≤ H₀ := (exp_le_exp.mpr ht').trans h₀
  have hhigh : High A.integer P (B*H) (reciprocal P) (stageOrder (s+1) j)
      (exp (-z)) (exp (-t)) :=
    hf hp' hh he hB hP (exp_pos (2*z)) (fun _ => Levels.Band.weight_nonneg _ _)
      hcap (hd p hp) (exp_pairing_budget c hz)
  have hH₀ : 0 < H₀ := Nat.cast_pos.mp ((exp_pos t).trans_le he)
  have hB' : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hN : 0 < B*H := by rw [hh]; positivity
  refine ⟨q,hq,hq', hhigh.witness ?_⟩
  intro f hfu hn
  refine hinv (t+1) (by change 2 ≤ t at ht; linarith) (B*H) hN f hfu ?_
  exact lt_of_lt_of_le (exp_lt_exp.mpr (by linarith : -(t+1) < -t)) hn

/-- When the test family is nested in its complexity parameter, a single
    prescribed complexity suffices. -/
theorem source_mono (hA : ArrayChowla.Direct.SourceBounds s A) (hs : 1 ≤ s) (hi : InverseFamily G)
    (hmono : ∀ k : ℕ, ∀ {q r : ℝ}, 2 ≤ q → q ≤ r → ∀ f, G k q f → G k r f) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {B H H₀ j : ℕ} {P : Finset ℕ} {z : ℝ},
      100 ≤ z → H = H₀*B^j → exp ((z+C)^C) ≤ H₀ → H₀^2 ≤ B →
      P ⊆ primes B → (∀ p, ((primes B).card:ℝ) * reciprocal P p ≤ exp (2*z)) →
      Minimax.Witness A.system P (B*H) (reciprocal P)
        (tests (B*H) (G (stageOrder (s+1) j - 1) ((z+C)^C))) (exp (-z)) (exp (-((z+C)^C))) := by
  obtain ⟨C,hC,h⟩ := source hA hs hi
  refine ⟨C,hC,?_⟩
  intro B H H₀ j P z hz hh hh₀ hB hP hcap
  obtain ⟨q,hq,hq',hw⟩ := h hz hh hh₀ hB hP hcap
  intro v hv f hfu hp
  obtain ⟨g,⟨u,hu,hgu⟩,hg⟩ := hw v hv f hfu hp
  exact ⟨g,⟨u,hmono _ hq hq' u hu,hgu⟩, (exp_le_exp.mpr (neg_le_neg hq')).trans hg⟩

end ArrayChowla.Witness
end
end

-- Chowla.Minimax.Main
/-! # The two cost-preserving approximations for a fixed source

The geometric inputs concern only the sparse test class. The wave
family used for the answer is the original one, at the original cost.
-/

noncomputable section
noncomputable section

namespace ArrayChowla.Minimax
open Wave Raise

variable {s : ℕ} {A : Source} {G : TestFamily}

/-- Control the whole walk at any sufficiently small power of log log log H. -/
theorem large_approx (hs : 1 ≤ s) (hA : Direct.SourceBounds s A)
    (hinv : InverseFamily G)
    (hmono : ∀ k : ℕ, ∀ {q r : ℝ}, 2 ≤ q → q ≤ r → ∀ f, G k q f → G k r f)
    (hlift : LargeLift A.system G) :
    ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t → LargeApprox A.system c := by
  obtain ⟨C,hC,hw⟩ := ArrayChowla.Witness.source_mono hA hs hinv hmono
  refine large_approx_of_witness (s := s+1) (by omega) hC hinv.bound ?_ hlift
  intro B H j P z hz he hb hP hcap
  exact hw (j := j) hz rfl he hb hP hcap

theorem approximations (hs : 1 ≤ s) (hA : Direct.SourceBounds s A)
    (hinv : InverseFamily G)
    (hmono : ∀ k : ℕ, ∀ {q r : ℝ}, 2 ≤ q → q ≤ r → ∀ f, G k q f → G k r f)
    (hsmall : SmallLift A.system G) (hlarge : LargeLift A.system G) :
    SmallApprox A.system ∧
      ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t → LargeApprox A.system c :=
  ⟨small_approx hs hA hinv hsmall, large_approx hs hA hinv hmono hlarge⟩

end ArrayChowla.Minimax
end
end

-- Chowla.Terminal.Roster
/-! # The terminal estimate for an arbitrary finite roster -/

noncomputable section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace ArrayChowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

open OAI.Erdos3 Real Direct
open scoped TensorProduct

variable {s d : ℕ} {G : Geometry s d} {h u : ℕ} {p q : ℝ} {f : Word} {D : Scene}

theorem roster_covers (B : Roster s q) (S : B.Selection) :
    Covers (B.source S).tests (fun i => intrinsicFamily (B.space i) q) := by
  intro w hw
  rcases (B.source_mem_iff S w).mp hw with hz|⟨i,a,_,g,rfl⟩
  · exact Or.inl hz
  exact Or.inr ⟨i,Geometry.retest a g,a.property.1,a.property.2,rfl⟩

theorem AllDescent.marked {b : ℝ} (hb : 1000000 ≤ b) (h : AllDescent b)
    {A : Wave.Source} (hn : NativeSource s q A) :
    Ladder.Marked A.system := by
  obtain ⟨B,S,rfl⟩ := hn
  exact Terminal.marked (roster_covers B S) (show 2 ≤ b by linarith)
    (fun i => h.estimate hb (B.space i) q)

end ArrayChowla.Terminal
end
end

-- Chowla.Projection.Point
/-! # Real projection of a modulated complex signal -/
noncomputable section
open Finset Filter
open scoped ComplexConjugate
namespace ArrayChowla.Projection
open Levels Levels.Harmonic Ladder Law

/-- The real array as a signal for the harmonic tests. -/
abbrev realSignal (y : ℕ → ℝ) (hy : ∀ n, |y n| ≤ 1) : Signal 0 where
  value := fun n => y n
  phase := fun p => if p = 0 then 1 else ↑(L p)
  bound n := by simpa using hy n
  unit p := by
    split
    · simp
    next h => simpa using abs_L_eq (Nat.pos_of_ne_zero h)

theorem real_at {y : ℕ → ℝ} (hy : ∀ n, |y n| ≤ 1) (n : ℕ) :
    @signalAt _ (realSignal y hy) n = (if n = 0 then 0 else (y n:ℂ)) := rfl

def read (s : Signal 0) (z : ℕ → ℂ) (n : ℕ) := (z n * @signalAt _ s n).re

variable {z : ℕ → ℂ} {W : Waves} {a : Word} {u h : ℕ}

lemma read_unit (s : Signal 0) (hz : ∀ n, ‖z n‖ = 1) (n : ℕ) : |read s z n| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,hz,one_mul]
  exact @signalAt_bound _ s _

lemma read_at (s : Signal 0) (hz : ∀ n, ‖z n‖ = 1) (n : ℕ) :
    @plain _ (realSignal (read s z) (read_unit s hz)) n = ↑(read s z n) := by
  change @signalAt _ (realSignal (read s z) (read_unit s hz)) n = _
  rw [real_at]
  split
  next he => simp [read, he,signalAt]
  rfl

lemma corr_peak (s : Signal 0) (ha : a ∈ W.atoms) (ho : On u h a) :
    ‖corr (@plain _ s) a (Ico u (u+h))‖ ≤ @peak _ s W u h := by
  refine le_csSup ?_ ⟨a,ha,ho,rfl⟩
  refine ⟨(h:ℝ),?_⟩
  rintro v ⟨g,hg,-,rfl⟩
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun n _ => ?_).trans (by simp)
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (W.bound hg n)).trans (@signalAt_bound _ s n)

lemma frozen (s : Signal 0) (ha : a ∈ W.atoms) (ho : On u h a)
    {c : ℂ} (hc : ‖c‖ = 1) :
    ‖∑ n ∈ Ico u (u+h), (((c * @signalAt _ s n).re:ℝ):ℂ) * conj (a n)‖ ≤
      @peak _ s W u h + @peak _ (mirror s) W u h := by
  let A := corr (@plain _ s) a (Ico u (u+h))
  let B := corr (@plain _ (mirror s)) a (Ico u (u+h))
  have e : (∑ n ∈ Ico u (u+h), (((c * @signalAt _ s n).re:ℝ):ℂ) * conj (a n)) =
      (c * A + conj c * B)/2 := by
    unfold A B corr
    rw [mul_sum,mul_sum,← sum_add_distrib,sum_div]
    refine sum_congr rfl fun n _ => ?_
    simp only [plain,mirror_at]
    have hr (x : ℂ) : ((x.re:ℝ):ℂ) = (x+conj x)/2 := by
      rw [eq_div_iff (by norm_num : (2:ℂ) ≠ 0)]
      apply Complex.ext <;> simp
      ring
    rw [hr,map_mul]; ring
  rw [e,norm_div,Complex.norm_ofNat]
  refine (div_le_self (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans ?_
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul, Complex.norm_conj,hc,one_mul,one_mul]
  exact add_le_add (corr_peak s ha ho) (corr_peak (mirror s) ha ho)

def drift (z : ℕ → ℂ) (u h : ℕ) : ℝ := ∑ n ∈ Ico u (u+h), ‖z n - z u‖

theorem projected_peak (s : Signal 0) (hz : ∀ n, ‖z n‖ = 1) (W : Waves) (u h : ℕ) :
    @peak _ (realSignal (read s z) (read_unit s hz)) W u h ≤
    @peak _ s W u h + @peak _ (mirror s) W u h + drift z u h := by
  refine csSup_le ⟨0,0,W.zero,fun n hn => (hn rfl).elim,by simp [corr]⟩ ?_
  rintro _ ⟨a,ha,ho,rfl⟩
  let g := fun n => (((z u * @signalAt _ s n).re:ℝ):ℂ) * conj (a n)
  have ht (x y : ℂ) : ‖x‖ ≤ ‖y‖ + ‖x-y‖ := by
    simpa using norm_add_le y (x-y)
  refine (ht _ (∑ n ∈ Ico u (u+h),g n)).trans
    (add_le_add (frozen s ha ho (hz u)) ?_)
  rw [corr,← sum_sub_distrib]
  refine (norm_sum_le ..).trans (sum_le_sum fun n _ => ?_)
  dsimp only [g]
  rw [read_at s hz n, read,← sub_mul,norm_mul,Complex.norm_conj,← Complex.ofReal_sub,
    ← Complex.sub_re,← sub_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (abs_nonneg _) (W.bound ha n)).trans
    ((Complex.abs_re_le_norm _).trans ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (@signalAt_bound _ s n)

end ArrayChowla.Projection
end
