import Mathlib
import Conjectures.Erdos.P436.C64Vertical

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- Chowla.Minimax.Large
/-! # The large-prime approximation at every level of the walk

Only two distinct orders of the inverse theorem occur. Their geometric
bounds can therefore be imposed at the same base length. The admissible
triple-logarithm exponent is chosen before the prime band and the level.
-/

noncomputable section
noncomputable section
open Finset Filter Real

namespace Chowla.Minimax
open Levels Wave Law Raise
open Ladder (triple)
open Chowla.Witness (stageOrder stageOrder_ge_two)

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

end Chowla.Minimax
end
end

-- Chowla.Minimax.Products
/-! # A finite list of source geometries

One product projection per source geometry suffices for the entire
cost-one hull. The zero orbit needs no geometric comparison.
-/

noncomputable section
noncomputable section
open Finset Filter Real
open scoped Classical

namespace Chowla.Minimax
open Levels Wave LocalLift

variable {A : Source} {S : Finset ℕ} {N m : ℕ} {T : Set (Block N)} {ε δ : ℝ}

/-- A roster can have no nonzero tests at all. -/
theorem lift_nonzero {ι : Type*} [Fintype ι] (U : ι → Set (ℤ → ℂ))
    (hcover : ∀ u ∈ A.tests, u ≠ 0 → ∃ i, u ∈ U i)
    (hε : 0 ≤ ε) {d : ι → ℝ} (hd : ∑ i, d i ≤ δ)
    (h : ∀ i, AtomicLift A.system (pieces (U i)) S N T m ε (d i)) :
    LiftPairing A.system S N T m ε δ := by
  intro f hf
  choose E hE he using fun i => h i f hf
  refine ⟨union E, ((fraction_union _ E).trans (sum_le_sum fun i _ => hE i)).trans hd, ?_⟩
  rintro p b hb a ha _ ⟨v,⟨u,hu,z,hz,I,hI,hv⟩,rfl⟩
  by_cases hzero : u = 0
  · have hz' : 0 ≤ a := by
      simpa only [front, Pi.zero_apply, Entropy.Row.pair, zero_mul, Entropy.Row.cav,
        mul_zero, sum_const_zero, Complex.zero_re] using ha 0 A.system.zero
    have hv' : v = 0 := by funext n; simp [hv,hzero]
    simpa [line,hv'] using add_nonneg hz' hε
  obtain ⟨i,hi⟩ := hcover u hu hzero
  exact he i p b (fun hh => hb (mem_biUnion.mpr ⟨i,mem_univ i,hh⟩)) a ha _
    ⟨u,hi,z,hz,I,hI,fun n => hv n⟩

/-- Finite list of geometries and the source words carried by each one. -/
structure Catalogue (A : Source) where
  ι : Type 1
  [finiteIndex : Fintype ι]
  space : ι → Track
  words : ι → Set (ℤ → ℂ)
  lip : ℝ
  nonneg : 0 ≤ lip
  cover : ∀ u ∈ A.tests, u ≠ 0 → ∃ i, u ∈ words i
  represents : ∀ i, (space i).SourceModel A lip (words i)

instance instCatalogueIndex {A : Source} (C : Catalogue A) : Fintype C.ι := C.finiteIndex

namespace Catalogue

variable (C : Catalogue A)

/-- Split a single exceptional budget among all the original source
spaces. Also meaningful for an empty list. -/
def share (δ : ℝ) : ℝ := δ / (Fintype.card C.ι + 1 : ℝ)

theorem share_pos (hδ : 0 < δ) : 0 < C.share δ := by unfold share; positivity

theorem share_total (hδ : 0 ≤ δ) : ∑ _ : C.ι, C.share δ ≤ δ := by
  rw [sum_const, card_univ, nsmul_eq_mul, share, ← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  linarith only [hδ]

def ProductEstimates (allow : Track → Prop) (m N : ℕ) (S : Finset ℕ)
    (K ε δ : ℝ) : Prop :=
  ∀ T : Fin m → Track, (∀ i, allow (T i)) → ∀ j,
    (Track.bundle T).Comparison (C.space j) S N K C.lip ε (C.share δ)

theorem lift {allow : Track → Prop} {Good : (ℤ → ℂ) → Prop} {K : ℝ}
    (hm : 0 < m) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (ht : Track.Tests allow K Good) (he : C.ProductEstimates allow m N S K ε δ) :
    LiftPairing A.system S N (tests N Good) m ε δ := by
  refine lift_nonzero C.words C.cover hε (C.share_total hδ) ?_
  intro i
  refine joint_atomic.{0} ?_
  intro f hf
  choose T hT hR using fun j => ht.rotated (hf j)
  exact Track.joint_of_comparison hK C.nonneg (Track.realizes_mean hm hK hR)
    (C.represents i) (he T hT i)

end Catalogue

/-- Allowed geometries of one witness factor. Only the sizes s and q
are used, before the prime band and the particular orbit are specified. -/
abbrev Geometries := ℕ → ℝ → Track → Prop

def Modeled (G : TestFamily) (allow : Geometries) : Prop :=
  ∀ s q, Track.Tests (allow s q) (exp q) (G s q)

namespace Catalogue

open Law
open Ladder (triple)
variable (C : Catalogue A) {G : TestFamily} {allow : Geometries}

theorem sparse_pos {τ : ℝ} (hτ : 0 < τ) : 0 < sparseSize τ := by
  have h := sparseSize_lower hτ
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero, zero_mul] at h
  norm_num at h

def Budget (allow : Geometries) (s N : ℕ) (S : Finset ℕ) (q κ : ℝ) : Prop :=
  C.ProductEstimates (allow s q) (sparseSize (exp (-q))) N S
    (exp q) (exp (-q)/20) (exp (-q)/(40*κ))

theorem lift_of_budget {q κ : ℝ} {s : ℕ} (hκ : 0 < κ) (h : Modeled G allow)
    (he : C.Budget allow s N S q κ) :
    LiftPairing A.system S N (tests N (G s q)) (sparseSize (exp (-q)))
      (exp (-q)/20) (exp (-q)/(40*κ)) :=
  C.lift (sparse_pos (exp_pos _)) (exp_pos _).le (by positivity)
    (by positivity) (h s q) he

def SmallGeometry (allow : Geometries) : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ q : ℝ, 2 ≤ q → ∀ κ : ℝ, 0 < κ →
    ∃ L : ℕ, ∀ᶠ H : ℕ in atTop, ∀ D : ℕ, log H ^ L ≤ (D:ℝ) →
      (↑(2*D):ℝ) ≤ root H → C.Budget allow s (D*H) (primes D) q κ

def LargeGeometry (allow : Geometries) : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∃ a : ℝ, 0 < a ∧
    ∀ᶠ H : ℕ in atTop, ∀ B : ℕ, 0 < B →
      (H:ℝ)^(1/20:ℝ) ≤ log B → log B ≤ (H:ℝ)^(1/10:ℝ) →
      ∀ j : ℕ, (j:ℝ)+4 ≤ Raise.scale H →
      ∀ q : ℝ, 2 ≤ q → q ≤ triple H ^ a →
        C.Budget allow s (B*(H*B^j)) (primes B) q (exp (2*q))

theorem small_lift (h : Modeled G allow) (hc : C.SmallGeometry allow) :
    SmallLift A.system G := by
  intro s hs q hq κ hκ
  obtain ⟨L,hL⟩ := hc s hs q hq κ hκ
  refine ⟨L,?_⟩
  filter_upwards [hL] with H hh
  exact fun D hd hr => C.lift_of_budget hκ h (hh D hd hr)

theorem large_lift (h : Modeled G allow) (hc : C.LargeGeometry allow) :
    LargeLift A.system G := by
  intro s hs
  obtain ⟨a,ha,hL⟩ := hc s hs
  refine ⟨a,ha,?_⟩
  filter_upwards [hL] with H hh
  exact fun B hb hl hu j hj q hq hq' =>
    C.lift_of_budget (exp_pos _) h (hh B hb hl hu j hj q hq hq')

end Catalogue
end Chowla.Minimax
end
end

-- Chowla.Minimax.Main
/-! # The two cost-preserving approximations for a fixed source

The geometric inputs concern only the sparse test class. The wave
family used for the answer is the original one, at the original cost.
-/

noncomputable section
noncomputable section

namespace Chowla.Minimax
open Wave Raise

variable {s : ℕ} {A : Source} {G : TestFamily}

/-- Control the whole walk at any sufficiently small power of log log log H. -/
theorem large_approx (hs : 1 ≤ s) (hA : Direct.SourceBounds s A)
    (hinv : InverseFamily G)
    (hmono : ∀ k : ℕ, ∀ {q r : ℝ}, 2 ≤ q → q ≤ r → ∀ f, G k q f → G k r f)
    (hlift : LargeLift A.system G) :
    ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t → LargeApprox A.system c := by
  obtain ⟨C,hC,hw⟩ := Chowla.Witness.source_mono hA hs hinv hmono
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

end Chowla.Minimax
end
end

-- Chowla.Minimax.Schedule
/-! # From the finite product comparison to both scales

For fixed accuracy the reference length for the comparison theorem can
be chosen as the fifth power of the logarithm of the prime scale. At the
later levels the original base length works uniformly for all levels.
-/

noncomputable section
noncomputable section
open Finset Real Filter

namespace Chowla.Minimax
open Wave Law
open Ladder (triple)

variable {A : Source} {G : TestFamily} {allow : Geometries}

def Nested (allow : Geometries) : Prop :=
  ∀ s : ℕ, ∀ q r : ℝ, q ≤ r → ∀ B, allow s q B → allow s r B

namespace Catalogue

variable (C : Catalogue A)

def Schedule (allow : Geometries) : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∃ (d e : ℕ), 2 ≤ d ∧ ∀ {q : ℝ} {m : ℕ},
    2 ≤ q → (m:ℝ) ≤ 5 * exp (2*q) →
    let p := exp ((q+d)^d)
    ∀ (P H₀ H : ℕ) (T : ℝ), H₀^2 ≤ P → H₀ ≤ H → 1 ≤ T → T ≤ exp p →
      log P ≤ (H₀:ℝ)^(1/5:ℝ) → (H₀:ℝ)^(1/20:ℝ) ≤ log P →
      exp ((p+e)^e) ≤ H₀ →
      ∀ R : Fin m → Track, (∀ i, allow s q (R i)) → ∀ i,
        (Track.bundle R).Comparison (C.space i) (primes P) (P*H)
          (exp q) C.lip (1/T) (1/T)

private theorem sparse_larger {q r : ℝ} (hq : 2 ≤ q) (hr : q ≤ r) :
    (sparseSize (exp (-q)):ℝ) ≤ 5 * exp (2*r) :=
  (sparseSize_exp (by linarith : 0 ≤ q)).trans <|
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hr])) (by norm_num)

theorem small_geometry (hn : Nested allow) (h : C.Schedule allow) :
    C.SmallGeometry allow := by
  intro s hs q hq κ hκ
  obtain ⟨d,e,hd,he⟩ := h s hs
  let M := Fintype.card C.ι
  let T : ℝ := tolerance q κ M
  let r := max q T
  have hr : q ≤ r := le_max_left _ _
  have hr' := hq.trans hr
  have hT : 1 ≤ T := by
    unfold T
    exact_mod_cast (show 1 ≤ tolerance q κ M from tolerance_pos q hκ M)
  have hT' : T ≤ exp (exp ((r+d)^d)) := (le_max_right q T).trans <|
    (enlarge_size hd hr').trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  refine ⟨1,?_⟩
  filter_upwards [small_room (exp ((exp ((r+d)^d)+e)^e))] with H hH
  intro P hp hu R hR i
  obtain ⟨H₀,h₁,h₂,h₃,h₄,h₅⟩ := hH P hp hu
  exact comparison_reduce (M:=M) hκ hr
    (he hr' (sparse_larger hq hr) P H₀ H T h₁ h₂ hT hT' h₃ h₄ h₅ R
      (fun j => hn s q r hr _ (hR j)) i)

theorem large_geometry (hn : Nested allow) (h : C.Schedule allow) :
    C.LargeGeometry allow := by
  intro s hs
  obtain ⟨d,e,hd,he⟩ := h s hs
  let M := Fintype.card C.ι
  let K := 80*((M:ℝ)+1)+1
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨a,ha,ht⟩ := tower_room hd e hK
  refine ⟨a,ha,?_⟩
  filter_upwards [ht,base_square,eventually_ge_atTop 1] with H hH hbase h₀
  intro B hb hl hu j _ q hq hqa R hR i
  let r := K+3*q
  have hr : q ≤ r := by unfold r; linarith only [hq,hK]
  have hr' := hq.trans hr
  let T : ℝ := tolerance q (exp (2*q)) M
  have hT : 1 ≤ T := by
    unfold T
    exact_mod_cast (show 1 ≤ tolerance q (exp (2*q)) M from tolerance_pos q (exp_pos _) M)
  have hT' : T ≤ exp (exp ((r+d)^d)) :=
    (tolerance_exp (by linarith only [hq] : 0 ≤ q) M).trans (exp_le_exp.mpr (enlarge_size hd hr'))
  have hh := hu.trans (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast h₀ : (1:ℝ) ≤ H) (by norm_num : (1/10:ℝ) ≤ 1/5))
  exact comparison_reduce (M:=M) (exp_pos _) hr
    (he hr' (sparse_larger hq hr) B H (H*B^j) T (hbase _ hb hl)
      (Nat.le_mul_of_pos_right _ (pow_pos hb _)) hT hT' hh hl (hH q hq hqa) R
      (fun k => hn s q r hr _ (hR k)) i)

theorem estimates {s : ℕ} (hs : 1 ≤ s) (hA : Direct.SourceBounds s A)
    (hinv : InverseFamily G)
    (hmono : ∀ k : ℕ, ∀ {q r : ℝ}, 2 ≤ q → q ≤ r → ∀ f, G k q f → G k r f)
    (hm : Modeled G allow) (hn : Nested allow) (h : C.Schedule allow) :
    SmallApprox A.system ∧
      ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t → Raise.LargeApprox A.system c :=
  approximations hs hA hinv hmono (C.small_lift hm (C.small_geometry hn h))
    (C.large_lift hm (C.large_geometry hn h))

end Catalogue
end Chowla.Minimax
end
end

-- Chowla.Minimax.Catalogue
/-! # The catalogue from a fixed roster of intrinsic models

A source uses the indicated roster if every nonzero word on it comes
from an observable whose entire orbit family is also in the source.
The witness class itself may use any geometry within the complexity bound.
-/

noncomputable section
noncomputable section

namespace Chowla.Minimax
open Direct Wave

variable {s : ℕ} {q : ℝ} (B : Roster s q) (A : Source)

def listed (i : B.I) : Set (ℤ → ℂ) :=
  {u | ∃ a : (B.space i).Observable q, (∀ t, Geometry.word a t ∈ A.tests) ∧
    ∃ g : (B.space i).Orbit, Geometry.word a g = u}

theorem listed_model (i : B.I) :
    (track (B.space i)).SourceModel A (Real.exp q) (listed B A i) := by
  rintro _ ⟨a,ha,g,rfl⟩
  refine ⟨a.val.observable,track_regular _ a,⟨g,track_word _ a g⟩,?_⟩
  intro t
  exact ⟨Geometry.word a t,ha t,track_word _ a t⟩

def Uses : Prop := ∀ u ∈ A.tests, u ≠ 0 → ∃ i, u ∈ listed B A i

def catalogue (hu : Uses B A) : Catalogue A where
  ι := B.I
  space i := track (B.space i)
  words := listed B A
  lip := Real.exp q
  nonneg := (Real.exp_pos _).le
  cover := hu
  represents := listed_model B A

theorem modeled : Modeled NativeWord admitted := track_tests

theorem admitted_nested : Nested admitted := by
  rintro k p r h _ ⟨d,D,hD,rfl⟩
  exact ⟨d,D,hD.mono _ h,rfl⟩

/-- Product comparisons are needed only for a fixed number of extra
dimensions. The dimension of the witness product is unrestricted. -/
def Comparisons (s : ℕ) (q : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, BundleComparison k s ⌈q⌉₊ C q

theorem schedule (hu : Uses B A) (h : Comparisons s q) :
    (catalogue B A hu).Schedule admitted := by
  intro k hk
  obtain ⟨C,d,hd,hc⟩ := h k hk
  refine ⟨d,C,hd,?_⟩
  intro r m hr hm p P H₀ H T h₁ h₂ h₃ h₄ h₅ h₆ h₇ R hR i
  have hi : B.dim i ≤ ⌈q⌉₊ := Nat.cast_le.mp ((B.bound i).1.trans (Nat.le_ceil _))
  exact hc hr hm P H₀ H T h₁ h₂ h₃ h₄ h₅ h₆ h₇ R hR hi (B.space i) (B.bound i)

theorem lifts_of_roster (hu : Uses B A) (h : Comparisons s q) :
    SmallLift A.system NativeWord ∧ LargeLift A.system NativeWord := by
  let C := catalogue B A hu
  have hc := schedule B A hu h
  exact ⟨C.small_lift modeled (C.small_geometry admitted_nested hc),
    C.large_lift modeled (C.large_geometry admitted_nested hc)⟩

theorem estimates_of_roster (hs : 1 ≤ s) (hA : Direct.SourceBounds s A) (hu : Uses B A)
    (hi : InverseFamily NativeWord) (h : Comparisons s q) :
    SmallApprox A.system ∧
      ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t → Raise.LargeApprox A.system c :=
  (catalogue B A hu).estimates hs hA hi (by
    intro k p r _ hpr f hf
    exact hf.mono hpr)
    modeled admitted_nested (schedule B A hu h)

end Chowla.Minimax
end
end

-- Chowla.Minimax.Source
/-! # Both approximation estimates for the intrinsic source -/

noncomputable section
namespace Chowla.Minimax
open Direct Wave

variable {A : Source} {s : ℕ} {q : ℝ}

theorem uses_source (B : Roster s q) (S : B.Selection) : Uses B (B.source S) := by
  intro u hu hn
  obtain ⟨i,a,ha,g,hg⟩ := ((B.source_mem_iff S u).mp hu).resolve_left hn
  exact ⟨i,a,fun t => (B.source_mem_iff S _).mpr (Or.inr ⟨i,a,ha,t,rfl⟩),g,hg⟩

theorem lifts_of_intrinsic_source (hu : NativeSource s q A) (h : Comparisons s q) :
    SmallLift A.system NativeWord ∧ LargeLift A.system NativeWord := by
  obtain ⟨B,S,rfl⟩ := hu
  exact lifts_of_roster B _ (uses_source B S) h

theorem estimates_of_intrinsic_source (hs : 1 ≤ s) (hA : Direct.SourceBounds s A)
    (hu : NativeSource s q A) (hi : InverseFamily NativeWord) (h : Comparisons s q) :
    SmallApprox A.system ∧
      ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t → Raise.LargeApprox A.system c := by
  obtain ⟨B,S,rfl⟩ := hu
  exact estimates_of_roster B _ hs hA (uses_source B S) hi h

end Chowla.Minimax
end

-- Chowla.Raising.Early
/-! # Supplying the raising input at the earlier lengths

The polynomial dictionaries suffice for both the four removal estimates
and the ascent. The sole prime-count input is the same theta estimate
used by the selection argument.
-/

noncomputable section
noncomputable section
open Filter
open Real (exp log)

namespace Chowla.Raise

open Levels
open Ladder (Small width z goal threshold triple)

variable {W : Waves} {c Z ξ η δ : ℝ} {B H k : ℕ} {P : Finset ℕ}

theorem WaveNets.nets (hn : WaveNets W) : Ladder.Nets W := by
  obtain ⟨C,hC,hcov⟩ := hn.cover
  refine ⟨1+4*C,by positivity,?_⟩
  filter_upwards [hcov,eventually_ge_atTop 4] with m h hm
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have hl := Real.log_le_log (by norm_num) hm'
  rw [one_div]
  refine Gram.loose_of_atom hn.relative h (by positivity) ?_
  rw [Real.log_mul (by norm_num) hp.ne']
  linarith [mul_le_mul_of_nonneg_left hl hC]

/-- Conditions shared by the two choices of narrow prime bands. -/
structure Ready (H : ℕ) (δ : ℝ) : Prop where
  pos : 0 < H
  small : Small δ
  large : 100 ≤ scale H
  height : 100 ≤ z δ
  cost : exp (z δ) ≤ scale H

theorem ready_eventually (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ H : ℕ in atTop, Ready H (threshold c H) := by
  filter_upwards [Ladder.usable_eventually hc hc', Ladder.room_eventually,
    scale_tendsto.eventually_ge_atTop 100,
    Ladder.log_smaller 1 (by norm_num) (by norm_num : (0:ℝ) < 1/100)]
    with H hu hr hs hl
  refine ⟨hu.pos,hu.ready.small,hs,?_,?_⟩
  · unfold z
    linarith [hu.ready.small.inv_sq_large (m := 100) (by decide)]
  · rw [Ladder.threshold_z c (by linarith [hr.third])]
    have hh : (triple H)^c ≤ triple H := by
      simpa using Real.rpow_le_rpow_of_exponent_le hr.third hc'.le
    have he : exp (triple H) = Ladder.R H := Real.exp_log (zero_lt_one.trans_le hr.loglog)
    exact (Real.exp_le_exp.mpr hh).trans (he.trans_le (hr.loglog_le.trans (by
      simpa [scale] using hl)))

namespace Ready

variable (h : Ready H δ)
include h

lemma log_lower (hl : (H:ℝ)^(1/20:ℝ) ≤ log B) : scale H ≤ log B :=
  (le_self_pow₀ (show 1 ≤ scale H by linarith [h.large]) (by decide : 5 ≠ 0)).trans
    ((scale_fifth H).trans_le hl)

lemma width_lower (hl : (H:ℝ)^(1/20:ℝ) ≤ log B) :
    100 / (log B)^2 ≤ exp (-z δ) := by
  have hg := h.log_lower hl
  have hp : 0 < log B := by linarith [h.large]
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by positivity) (Real.exp_pos _),
    one_mul, sq]
  exact mul_le_mul (h.large.trans hg) (h.cost.trans hg) (Real.exp_pos _).le hp.le

/-- The prime set may occupy any smaller subinterval at the lower
endpoint, as long as the log-width is at least exp(-z). -/
theorem of_band (hZ : 0 < Z) (hB : 0 < B) (he : Even B)
    (hl : (H:ℝ)^(1/20:ℝ) ≤ log B) (hu : log B ≤ (H:ℝ)^(1/10:ℝ))
    (hfit : (B:ℝ) ≤ Real.sqrt (log Z))
    (hη : exp (-z δ) ≤ η) (hξ : η ≤ ξ) (hξ' : ξ ≤ 1)
    (ht : Ladder.CountAt B)
    (hprime : ∀ p ∈ P, Nat.Prime p)
    (hr : ∀ p ∈ P, (B:ℝ) ≤ p ∧ (p:ℝ) ≤ B*(2:ℝ)^ξ)
    (hf : ∀ p : ℕ, Nat.Prime p → (B:ℝ) < p → (p:ℝ) < B*(2:ℝ)^η → p ∈ P) :
    Large H B P Z ξ (z δ) := by
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  refine ⟨h.pos,hB,h.large,h.height,h.cost,hl,hu,hη.trans hξ,hξ',hZ,hfit,hprime,
    ?_,fun p hp => (hr p hp).2,?_⟩
  · intro p hp
    have hle : B ≤ p := by exact_mod_cast (hr p hp).1
    refine hle.lt_of_ne ?_
    intro hbp
    have hd : 2 ∣ p := hbp ▸ even_iff_two_dvd.mp he
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hprime p hp)).mp hd
    have hbig : (2:ℝ) < B := by
      linarith [h.log_lower hl,h.large,Real.log_le_sub_one_of_pos hb]
    have hbig' : 2 < B := by exact_mod_cast hbig
    omega
  · have hc := ht η P ((h.width_lower hl).trans hη) (hξ.trans hξ') hf
    calc
      _ = exp (z δ) * (B * exp (-z δ)) := by
        rw [mul_left_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
      _ ≤ exp (z δ) * (B * η) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη hb.le) (Real.exp_pos _).le
      _ ≤ exp (z δ) * (32 * (P.card:ℝ) * log B) :=
        mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
      _ = _ := by ring

theorem dyadic (hZ : 0 < Z) (hn : Ladder.Narrow P k (width δ))
    (hf : Ladder.Full P k (width δ)) (hl : (H:ℝ)^(1/20:ℝ) ≤ log ((2:ℝ)^k))
    (hu : log ((2:ℝ)^k) ≤ (H:ℝ)^(1/10:ℝ))
    (hfit : (2:ℝ)^k ≤ Real.sqrt (log Z)) (ht : Ladder.CountAt ((2:ℝ)^k)) :
    Large H (2^k) P Z (width δ) (z δ) := by
  have hk : k ≠ 0 := by
    rintro rfl
    rw [pow_zero,Real.log_one] at hl
    have hp := h.pos
    exact (by positivity : 0 < (H:ℝ)^(1/20:ℝ)).not_ge hl
  have hw : exp (-z δ) ≤ goal δ := Real.exp_le_exp.mpr (by linarith [h.height])
  refine h.of_band hZ (by positivity) (Even.pow_of_ne_zero (by decide : Even (2:ℕ)) hk)
    (by push_cast; exact hl) (by push_cast; exact hu) (by push_cast; exact hfit)
    (hw.trans h.small.goal_le_width) le_rfl h.small.width_one (by push_cast; exact ht)
    hn.prime ?_ ?_
  · intro p hp
    push_cast
    exact ⟨(hn.range p hp).1,(hn.range p hp).2.le⟩
  · push_cast
    exact fun p hp hlo hhi => hf p hp hlo.le hhi

end Ready

/-- Supply the input to the early length iteration in §A.6. -/
theorem WaveNets.earlyRaising (hn : WaveNets W) (ha : LargeApprox W c)
    (hθ : Ladder.Theta) (hc : 0 < c) (hc' : c < 1) : Ladder.EarlyRaising W c := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp hθ.count
  filter_upwards [hn.raised ha 0,ready_eventually hc hc',
    scale_tendsto.eventually_ge_atTop M] with H h hr hH
  intro Z hz _ _ _ k P _ hP hf hl hu hfit _ _
  have hB : M ≤ (2:ℝ)^k := by
    have hl' : (H:ℝ)^(1/20:ℝ) ≤ log ((↑(2^k:ℕ)):ℝ) := by push_cast; exact hl
    have hm := hH.trans (hr.log_lower hl')
    push_cast at hm
    exact hm.trans (Real.log_le_self (by positivity))
  have hg := hr.dyadic (zero_lt_one.trans hz) hP hf hl hu hfit (hM _ hB)
  intros r K a
  have hrise := @h (2^k) P Z _ hg 0 le_rfl r K a
  simpa only [pow_zero,mul_one,one_mul,zero_add,pow_one,Nat.cast_pow,Nat.cast_ofNat,
    mul_comm Z,mul_comm H] using hrise

end Chowla.Raise
end
end

-- Chowla.Raising.Late
/-! # The ascent at the terminal prime ranges

For each even lower endpoint in the fixed first range, the chosen primes
fill the strip of width δ^10/32. We apply the same count and ascent as
at the earlier dyadic endpoints. The actual radius increment is charged
at the full width δ^10.
-/

noncomputable section
noncomputable section
open Filter
open Real (exp log)

namespace Chowla.Raise

open Levels
open Ladder (threshold z height R make narrow FixedBands)

variable {W : Waves} {a A D b c X Z δ : ℝ} {H i : ℕ}

/-- The loss of a factor 32 in the width is absorbed by the cost. -/
theorem Ready.final_width (h : Ready H δ) : exp (-z δ) ≤ δ^10/32 := by
  have hp := h.small.pos
  have hw : 32 ≤ (1/δ)^90 :=
    (show 32 ≤ 1/δ by linarith [h.small.inv_large]).trans
      (le_self_pow₀ h.small.inv_one (by decide : 90 ≠ 0))
  have hl : 32*(1/δ)^10 ≤ exp (z δ) := by
    calc
      _ ≤ (1/δ)^90 * (1/δ)^10 := mul_le_mul_of_nonneg_right hw (by positivity)
      _ = z δ := by rw [← pow_add]; rfl
      _ ≤ _ := by linarith [Real.add_one_le_exp (z δ)]
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hl
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num),one_mul,mul_comm]
  exact hl

/-- Compare log-endpoints of the final bands with the base length. -/
theorem final_range (ha : 0 < a) (hr : 2 ≤ R X) (hra : 2 / a^20 ≤ R X)
    (hh : H ≤ height X) (hh' : height X < 2*H) :
    (H:ℝ)^(1/20:ℝ) ≤ a * R X ∧ R X / 3 ≤ (H:ℝ)^(1/10:ℝ) := by
  have hp : 1 ≤ R X := by linarith
  have hrp : 0 < R X := by linarith
  have hr₁ : 2 ≤ a^20 * (R X)^8 := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (hra.trans (le_self_pow₀ hp (by decide : 8 ≠ 0)))
  have hH : (H:ℝ) ≤ (a * R X)^20 := by
    calc
      _ ≤ 2 * (R X)^12 := (Nat.cast_le.mpr hh).trans (Ladder.height_upper hp)
      _ ≤ a^20 * (R X)^8 * (R X)^12 := mul_le_mul_of_nonneg_right hr₁ (by positivity)
      _ = _ := by ring
  have hh₂ : (height X:ℝ) < 2*H := by exact_mod_cast hh'
  have ht : (R X)^10 ≤ (H:ℝ) := by
    have h₁ : 2 ≤ (R X)^2 := hr.trans (le_self_pow₀ hp (by decide))
    have h₂ : 2*(R X)^10 ≤ (height X:ℝ) := by
      calc
        _ ≤ (R X)^2*(R X)^10 := mul_le_mul_of_nonneg_right h₁ (by positivity)
        _ = (R X)^12 := by ring
        _ ≤ _ := Nat.le_ceil _
    linarith
  constructor
  · refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hH (by norm_num : (0:ℝ) ≤ 1/20)).trans ?_
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  · have hl := Real.rpow_le_rpow (by positivity) ht (by norm_num : (0:ℝ) ≤ 1/10)
    rw [← Real.rpow_natCast_mul hrp.le] at hl
    norm_num at hl
    linarith

/-- The entire final range also lies below sqrt(log Z). -/
theorem final_fit (hx : 1 < X) (hz : 2*X ≤ Z) (hi : 0 < i)
    (hr : 0 < R X) (hle : log i ≤ R X / 3) : (i:ℝ) ≤ Real.sqrt (log Z) := by
  have hXZ : X ≤ Z := by linarith
  have hlog := Real.log_pos (hx.trans_le hXZ)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_sqrt hlog.le]
  have hR : R X ≤ log (log Z) :=
    Real.log_le_log (Real.log_pos hx) (Real.log_le_log (zero_lt_one.trans hx) hXZ)
  linarith

theorem Ready.final_band (h : Ready H δ)
    (hx : 1 < X) (hz : 2*X ≤ Z) (hl : (H:ℝ)^(1/20:ℝ) ≤ a*R X)
    (hu : R X / 3 ≤ (H:ℝ)^(1/10:ℝ))
    (d : FixedBands X b a A D (δ^10)) (hi : i ∈ (make a A D (R X) (δ^10)).s) :
    Large H i (narrow (δ^10) i) Z (δ^10) (z δ) := by
  obtain ⟨hl',hu'⟩ := d.edge_bounds hi
  obtain ⟨he,hg⟩ := d.edge_even hi
  have hip : 0 < i := by omega
  have hcount : Ladder.CountAt (i:ℝ) := by
    obtain ⟨k,hk,hk'⟩ := Finset.mem_biUnion.mp hi
    exact d.first.count k hk i ((d.first.grid k hk).inside hk').1
  have hsub : δ^10/32 ≤ δ^10 := by linarith [show 0 ≤ δ^10 by positivity]
  have hfit := final_fit hx hz hip d.pos hu'
  refine h.of_band (by linarith) hip he (hl.trans hl') (hu'.trans hu)
    hfit h.final_width hsub d.small hcount (Ladder.strip_prime _ _) ?_ ?_
  · intro p hp
    obtain ⟨_,h₁,h₂⟩ := (Ladder.mem_strip (hsub.trans d.small)).mp hp
    exact ⟨h₁,h₂.le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hsub) (Nat.cast_nonneg _))⟩
  · intro p hp h₁ h₂
    exact (Ladder.mem_strip (hsub.trans d.small)).mpr ⟨hp,h₁.le,h₂⟩

/-- The raising component of the two last estimates for the fixed bands. -/
theorem WaveNets.lateRaising (hn : WaveNets W) (ha : LargeApprox W c)
    (hc : 0 < c) (hc' : c < 1) (ha₀ : 0 < a) (J : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℕ, H ≤ height X → height X < 2*H →
    ∀ Z : ℝ, 2*X ≤ Z → FixedBands X b a A D ((threshold c H)^10) →
    ∀ i ∈ (make a A D (R X) ((threshold c H)^10)).s,
      ∀ j : ℕ, j+1 < J →
      Ladder.Raised W (narrow ((threshold c H)^10) i) (Z*(i:ℝ)^j) (Z*(i:ℝ)^(j+1))
        (H*i^j) (H*i^(j+1)) ((threshold c H)^10) (z (threshold c H)) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((hn.raised ha J).and (ready_eventually hc hc'))
  filter_upwards [Ladder.height_tendsto.eventually_ge_atTop (2*M),
    Ladder.R_tendsto.eventually_ge_atTop (2/a^20),eventually_gt_atTop 1] with X hX hr hx
  intro H hh hh' Z hz d i hi j hj
  obtain ⟨hrise,h⟩ := hM H (by omega)
  obtain ⟨hl,hu⟩ := final_range ha₀ (by linarith [d.positive]) hr hh hh'
  have hg := h.final_band hx hz hl hu d hi
  intros r K u
  exact @hrise i _ Z _ hg j (by omega) r K u

end Chowla.Raise
end
end

-- Chowla.Raising.Source
/-! # The inverse-length dictionaries of a fixed source -/

noncomputable section
noncomputable section
open Filter
open Real (log)

namespace Chowla.Direct

theorem SourceBounds.waveNets {s : ℕ} {A : Wave.Source} (h : SourceBounds s A) :
    Raise.WaveNets A.system := by
  obtain ⟨C,hC,hnet⟩ := h.atomNet
  refine ⟨A.relative,3*C,by positivity,?_⟩
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,hlog.eventually_ge_atTop 1] with n hn hl
  have hm : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hp : (0:ℝ) < n := zero_lt_one.trans_le hm
  obtain ⟨D,hD,hd,hw,hcov⟩ := hnet n hn (n:ℝ)⁻¹ (by positivity)
    (inv_le_one_of_one_le₀ hm)
  refine ⟨D,hD,hd.trans ?_,hw,hcov⟩
  rw [size, one_div, inv_inv, Real.log_mul (by norm_num) hp.ne']
  have hl' := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  linarith [mul_le_mul_of_nonneg_left hl hC.le,mul_nonneg hC.le hl']

end Chowla.Direct
end
end

-- Chowla.Direct.Builder
/-! # Assembling a single fixed source from the intrinsic inputs

The direct estimate and the inverse need only agree on the degree.
Their complexity exponents, as well as the cost of passing to a finite
list of models, can be chosen independently.
-/

noncomputable section

open OAI.Erdos3 Real
open scoped TensorProduct

namespace Chowla.Direct

/-- The cyclic detector uses a single input indexed by Fin 1. The
inverse uses Unit. The relabeling incurs no loss. -/
theorem NativeWord.fin {s : ℕ} {p : ℝ} {u : ℤ → ℂ} (hu : NativeWord s p u) :
    ∃ d, ∃ D : Geometry s d, ∃ T : D.model.Niltest (fun _ : Fin 1 => 1),
      T.ComplexityLE p ∧ (fun n : ℤ => T.eval (fun _ => n)) = u := by
  obtain ⟨d,D,T,hT,_,rfl⟩ := hu
  let f := fun _ : Unit => (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ)
  have hf (i) : f i ∈ weightedSupportLE (fun _ : Fin 1 => 1) 1 :=
    weightedSupportLE_X (fun _ : Fin 1 => 1) 0
  let F := D.model.filtration.realification
  let S : D.model.Niltest (fun _ : Fin 1 => 1) :=
    {T with orbit := F.polynomialOrbitSubstitute f hf T.orbit}
  refine ⟨d,D,S,hT,funext fun n => ?_⟩
  exact congrArg (fun z : F.Group => T.observable (QuotientGroup.mk z))
    (F.polynomialOrbitSubstitute_eval f hf T.orbit (fun _ => n) (fun _ => n)
      (fun _ => MvPolynomial.aeval_X _ _))

theorem source_of_intrinsic (s : ℕ) (hs : 1 ≤ s) (δ : ℝ) (hδ : 0 < δ)
    (hinverse : ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 2 ≤ p → ∀ M : ℕ, 0 < M →
      Sieve.InverseOn (s + 1) M (exp (-p)) (exp (-((p + C)^C)))
        (NativeWord s ((p + C)^C)))
    (hfinite : ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → ∃ B : Roster s ((p + C)^C),
      ∀ u, NativeWord s p u → B.Realizes u)
    (hdirect : ∃ c : ℕ, 2 ≤ c ∧ ∀ p : ℝ, 0 ≤ p → ∀ u, NativeWord s p u →
      CyclicWitness s c p u) :
    ∃ (A : Wave.Source) (κ : ℝ), 0 < κ ∧
      (∀ M : ℕ, 0 < M → Sieve.InverseOn (s+1) M δ κ (fun u => u ∈ A.tests)) ∧
      SourceBounds s A ∧ ∃ q : ℝ, 0 ≤ q ∧ NativeSource s q A := by
  obtain ⟨C,_,hinv⟩ := hinverse
  obtain ⟨D,_,hroster⟩ := hfinite
  obtain ⟨c,_,hcycle⟩ := hdirect
  let p := max 2 (-log δ)
  have hp : 2 ≤ p := le_max_left _ _
  have hp0 : 0 ≤ p := by linarith
  have hδ' : exp (-p) ≤ δ := by
    rw [← exp_log hδ,exp_le_exp]
    linarith [show -log δ ≤ p from le_max_right _ _]
  let r := (p + C)^C
  have hr : 0 ≤ r := by unfold r; positivity
  have hi (M : ℕ) (hM : 0 < M) :
      Sieve.InverseOn (s+1) M δ (exp (-r)) (NativeWord s r) :=
    fun f hf hG => hinv p hp M hM f hf (hδ'.trans_lt hG)
  obtain ⟨B,hB⟩ := hroster r hr
  obtain ⟨A,hA,hI⟩ := B.exists_frozen_inverse hr hB δ hi
  have hq : 0 ≤ (r + D)^D := by positivity
  exact ⟨A,exp (-r) / 2,by positivity,hI,hA.bounds_of_cycle hs hq hcycle,_,hq,hA⟩

end Chowla.Direct
end

-- Chowla.Direct.NativeDetector
/-! # Cyclic and interval detectors for a frozen source -/

noncomputable section

open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

/-- Uniform cyclic detection for every intrinsic word of the given degree. -/
theorem exists_cyclic_intrinsic (s : ℕ) :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ p : ℝ, 0 ≤ p → ∀ u, NativeWord s p u → CyclicWitness s c p u := by
  obtain ⟨c,hc,hdet⟩ := exists_cyclicNiltestDetection.{0} s
  refine ⟨c,hc,?_⟩
  intro p hp u hu
  obtain ⟨_,D,T,hT,rfl⟩ := hu.fin
  exact hdet D.model (p + 8) (by linarith) (fun _ => 1) (fun _ => by decide)
    T (hT.mono (by linarith))

theorem NativeSource.bounds {s : ℕ} {q : ℝ} {A : Wave.Source}
    (hA : NativeSource s q A) (hs : 1 ≤ s) (hq : 0 ≤ q) : SourceBounds s A := by
  obtain ⟨c,_,hcycle⟩ := exists_cyclic_intrinsic s
  exact hA.bounds_of_cycle hs hq hcycle

end Chowla.Direct
end

-- Chowla.Direct.Main
/-! # A simultaneous intrinsic witness and detector

The source below may be chosen once for the required inverse threshold.
Its witnesses, dictionaries and direct estimates then work at every
positive interval length.
-/

noncomputable section

open OAI.Erdos3 Real

namespace Chowla.Direct

theorem exists_source (s : ℕ) (hs : 1 ≤ s) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (A : Wave.Source) (κ : ℝ), 0 < κ ∧
      (∀ M : ℕ, 0 < M → Sieve.InverseOn (s+1) M δ κ (fun u => u ∈ A.tests)) ∧
      SourceBounds s A ∧ ∃ q : ℝ, 0 ≤ q ∧ NativeSource s q A :=
  source_of_intrinsic s hs δ hδ (exists_intrinsic_inverse s hs) (exists_roster s) (exists_cyclic_intrinsic s)

end Chowla.Direct
end

-- Chowla.MarkedGraph.Native
noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology
namespace Chowla.Terminal


open Levels Ladder Law MarkedGraph Real

variable {a b B C : ℝ} {j : ℕ} {D : Scene}

open Direct

theorem intrinsic_detector (s : ℕ) : NativeDetector s := by
  obtain ⟨c,_,hdet⟩ := Direct.exists_cyclic_intrinsic s
  obtain ⟨A,hA,hprod⟩ := NativeWord.exists_mul
  refine ⟨c,A,hA,?_⟩
  intro p q hp hpq u v hu hv a b x
  have hp' : 0 ≤ p := by linarith only [hp]
  exact hdet q ((show 0 ≤ (p+A)^A by positivity).trans hpq) _
    ((hprod hp _ _ (hu.affine b (b*x:ℕ)).conj (hv.affine a (a*x:ℕ))).mono hpq)

theorem intrinsic_graph (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s k t : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d}
      (V : Finset ℕ) (f : V → Word),
      Blocks D.X D.h (fun i : V => i.val) → D.Y ≤ boost D.x k * V.card →
      (∀ i : V, D.Large (boost D.x k) i.val (f i)) →
      (∀ i : V, NativeTest G D.h (log (boost D.x t)) i.val (f i)) →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / boost D.x (k+2)) :=
  intrinsic_graph_of ha hb hB hC j s k t hs hk (intrinsic_detector s)

theorem intrinsic_graphical (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s k t : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d},
      D.Many (boost D.x k) (NativeTest G D.h (log (boost D.x t))) →
        D.Graphical (boost D.x k) (1 / boost D.x (k+2))
          (NativeTest G D.h (log (boost D.x t))) := by
  filter_upwards [intrinsic_graph ha hb hB hC j s k t hs hk] with D hg
  intro d G h
  exact h.graphical (hg (G:=G))

theorem intrinsic_comparisons (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j s A k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hc : Pair.Comparison s A) :
    ∀ᶠ D in scenes a b B C j, ∀ {d : ℕ} {G : Geometry s d} (V : Finset ℕ)
      (f : V → Word) (T : V → Nil G) (w : Fin d → ℕ),
      (∀ j, G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})) →
      Blocks D.X D.h (fun i : V => i.val) → D.Y ≤ boost D.x k * V.card →
      (∀ i : V, D.Large (boost D.x k) i.val (f i)) →
      (∀ i : V, Native G D.h (log (boost D.x k)) i.val (f i) (T i)) →
      (∀ i, VerticalTest (T i)) →
        ∃ E, Graph E (fun i : V => i.val) f D.U D.X D.h D.Q (1 / boost D.x (k+2)) ∧
          Comparisons D G (fun i : V => i.val) T E ((k+3)*A) :=
  intrinsic_comparisons_of ha hb hB hC j s A k hs hk hc (intrinsic_detector s)

end Chowla.Terminal
end
end

-- Chowla.Ladder.Apply
noncomputable section
noncomputable section
open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

def AtDepth {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (W : Waves) (a A B : ℝ) (J : ℕ) (x : ℝ) : Prop :=
  ∀ (P Q h : ℕ) (S : Finset ℕ),
    TerminalWindow x P Q h S (a/2) (A/2) (2*B) (2*((J:ℝ)+4)) →
    OnDyadic W (fun n => (F S (mark (Law.primes Q)) J n : ℂ)) x h

variable {W : Waves} {X Z b a A B ξ : ℝ} {J H i k : ℕ}

theorem Marked.choose (hm : Marked W) (b : ℝ) :
    ∃ a A B : ℝ, ∃ J : ℕ, Powers b a A B ∧ 2 ≤ J ∧ 20*B ≤ ((J-1:ℕ):ℝ)*a ∧
      ∀ᶠ d in arrays, @AtDepth _ (Chowla.Signal.profile d.sig) W a A B J d.x := by
  obtain ⟨B₀,hB₀,h⟩ := hm
  obtain ⟨a,B,hp⟩ := choose_powers b (show 1 ≤ 2*B₀ by linarith)
  have ha := hp.pos
  have h₁ := h (a/2) (2*B) (by positivity) (by linarith [hp.wide])
  obtain ⟨J,⟨hJ,hJ'⟩,h₂⟩ := ((levels_eventually ha B).and h₁).exists
  refine ⟨a,2*B₀,B,J,hp,hJ,hJ',?_⟩
  unfold AtDepth
  rw [show 2*B₀ / 2 = B₀ by ring]
  exact h₂ _ (by positivity)

theorem Space.close (e : Space X J) (hp : 0 < i) (hi : Real.log i ≤ R X / 3)
    (hz : 2*X ≤ Z) (hz' : Z ≤ 2*X*height X)
    {x : ℝ} (hx : Z*(i:ℝ)^(J-1)/16 ≤ x) (hx' : x ≤ 4*(Z*(i:ℝ)^(J-1))) :
    |Real.log x - Real.log X| ≤ ((J:ℝ)+10)*R X := by
  have h := e.nearby hp hi hz hz' hx hx'
  have hX' := zero_lt_one.trans e.gt
  have hpos := zero_lt_one.trans h.gt
  have ht := e.height_pos
  have h₁ : x ≤ (8*X*(height X:ℝ))*(i:ℝ)^(J-1) := by
    have h₂ := mul_le_mul_of_nonneg_right hz' (by positivity : 0 ≤ (i:ℝ)^(J-1))
    linarith
  have h₂ := Real.log_le_log hpos h₁
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at h₂
  have h₃ := Real.log_le_log hX' (show X ≤ 8*x by linarith [h.far])
  rw [Real.log_mul (by norm_num) (by positivity)] at h₃
  have hp' := log_power_bound (J := J) e.pos.le hi
  have h₄ := mul_nonneg (Nat.cast_nonneg (α := ℝ) J) e.pos.le
  rw [abs_le]
  constructor <;> linarith [e.large,e.log_height,
    Real.log_le_self (by norm_num : (0:ℝ)≤8)]

theorem FixedBands.sliding {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] (d : FixedBands X b a A B ξ)
    (e : Space X J)
    (hd : 32*4096 ≤ R X) (hd' : 32*(128*B) ≤ R X)
    (hj : 20*B ≤ ((J-1:ℕ):ℝ)*a)
    (hh : 0 < H) (hh' : H ≤ height X)
    (hz : 2*X ≤ Z) (hz' : Z ≤ 2*X*height X)
    (hr : ∀ x : ℝ, X/8 ≤ x → R x ≤ 2 * R X →
      |Real.log x - Real.log X| ≤ ((J:ℝ)+10)*R X → AtDepth W a A B J x)
    (hi : i ∈ (make a A B (R X) ξ).s) (hk : k ∈ lateBins A B (R X)) :
    Sliding.Estimate W (fun n => (F (narrow ξ i) (mark (row 1 k)) J n : ℂ))
      (Z*(i:ℝ)^(J-1)) (3*(H*i^(J-1))) (1*(Real.log i)^(-(1:ℝ))) := by
  have hx := e.gt
  have hZ : 0 < Z := by linarith
  have hp : 0 < i := lt_of_lt_of_le (by decide) (d.edge_even hi).2
  obtain ⟨hl,hu⟩ := d.edge_bounds hi
  rw [row_full_eq]
  apply onDyadic_estimate (by positivity)
  intro x hx hx'
  have h := e.nearby hp hu hz hz' hx hx'
  refine ⟨hr x h.far h.hi (e.close hp hu hz hz' hx hx') _ _ _ _ (d.window e h hd hd' hj hh hh' hi hk),?_⟩
  rw [one_mul,Real.rpow_neg_one,← one_div]
  exact one_div_le_one_div_of_le ((mul_pos d.exponents.pos d.pos).trans_le hl)
    (by linarith [h.lo,d.positive])

end Chowla.Ladder
end
end

-- Chowla.Ladder.Terminal
noncomputable section
noncomputable section
open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

variable {W : Waves} {c b a A B : ℝ} {J : ℕ}

theorem early (hθ : Theta) (hn : Raise.WaveNets W) (ha : Raise.LargeApprox W c)
    (hc : 0 < c) (hc' : c < 1) : ∃ M, Early W c M :=
  early_supply hθ hn.nets hc hc' (hn.earlyRaising ha hθ hc hc')

theorem late (hθ : Theta) (hn : Raise.WaveNets W) (ha : Raise.LargeApprox W c)
    (hc : 0 < c) (hc' : c < 1) (hb : 0 < b)
    (hp : Powers b a A B) (hj : 20*B ≤ ((J-1:ℕ):ℝ)*a)
    (hm : ∀ᶠ d in arrays, @AtDepth _ (Chowla.Signal.profile d.sig) W a A B J d.x) :
    ∀ᶠ d in arrays, @Late _ (Chowla.Signal.profile d.sig) W d.x a b c 1 1 J := by
  obtain ⟨M,_,ht⟩ := tail_exists (C := 1) hc hc' hb J 1
  have hraise := hn.lateRaising (b := b) (A := A) (D := B) ha hc hc' hp.pos J
  filter_upwards [base_large.eventually (fixed_eventually hθ hp),
    base_large.eventually (space_eventually J),
    (R_tendsto.comp base_large).eventually_ge_atTop (32*4096),
    (R_tendsto.comp base_large).eventually_ge_atTop (32*(128*B)),
    (height_tendsto.comp base_large).eventually_ge_atTop (2*M), base_large.eventually hraise,
    tests_eventually 1, shift_arrays hm ((J:ℝ)+10)]
    with ⟨sig,X⟩ h₁ e h₂ h₃ h₄ hr htst hdepth
  let _ := Chowla.Signal.profile (sig)
  change Late W X a b c 1 1 J
  change Space X J at e
  change TestsAt 1 X at htst
  change 2*M ≤ height X at h₄
  have hact : ∀ p : ℕ, p.Prime → Real.log p ≤ R X →
      ∀ n, signalAt (p*n) = rot p * signalAt n := by
    simpa using htst.acts
  refine ⟨fun p hp' h => hact p hp' (by linarith [e.fence_le,e.pos]), ?_⟩
  intro H hh hh' Z hz hz'
  have hl : M ≤ H := by omega
  have hH := (ht.usable H hl).pos
  obtain ⟨ht₁,ht₂,ht₃⟩ := ht.logs H hl
  have h₆ := (ht.usable H hl).ready.small
  have d := h₁ _ (base_shrink hc'.le e.toBase hh ht₁ ht₂ ht₃ hH)
    (pow_le_one₀ h₆.pos.le (by linarith [h₆.upper]))
  have hs := d.sound e.gt.le hb rfl
  refine ⟨_,hs,?_,?_,?_⟩
  · intro p hp'
    exact hact p (hs.prime₁ p hp') (by linarith [(d.first_bounds hp').2,e.pos])
  · intro i hi j hj
    exact hr H hh hh' Z hz d i hi j hj
  · intro i hi k hk
    exact d.sliding e h₂ h₃ hj hH hh hz hz' hdepth hi hk

theorem local_of_marked (hθ : Theta) (hn : Raise.WaveNets W)
    (ha : Raise.LargeApprox W c) (hm : Marked W)
    (hc : 0 < c) (hc' : c < 1) (hphase : Phased W) (hb : 0 < b) :
    ∃ D : ℕ, ∀ᶠ d in arrays, ∀ x h : ℕ, d.x = (x:ℝ) →
      D ≤ h → h ≤ x → @mean _ (Chowla.Signal.profile d.sig) W x h ≤ b := by
  obtain ⟨a,A,B,J,hp,hJ,hj,h⟩ := hm.choose b
  obtain ⟨N,hN⟩ := early hθ hn ha hc hc'
  obtain ⟨D,hd⟩ := uniform_at (C := 1) (η := 1) hc hc' hphase hN hb
    hp.pos (by norm_num) (by norm_num) hJ
  refine ⟨D,?_⟩
  filter_upwards [late hθ hn ha hc hc' hb hp hj h] with d hlate
  intro x k hx hk hk'
  rw [hx] at hlate
  exact hd x k hk hk' (_s := Chowla.Signal.profile d.sig) hlate

end Chowla.Ladder
end
end

-- Chowla.Minimax.Endpoint
noncomputable section
namespace Chowla.Minimax
open Direct Wave Real

def TerminalBound : Prop :=
  ∀ (s : ℕ) (q : ℝ) (A : Source),
    1 ≤ s → 0 ≤ q → NativeSource s q A → Ladder.Marked A.system

end Chowla.Minimax
end

-- Chowla.Minimax.Comparison
/-! # Native local comparison gives the two uniform raising estimates -/

noncomputable section

namespace Chowla.Minimax
open Direct Wave

def ComparisonBound : Prop :=
  ∀ s k : ℕ, ∃ C : ℕ, 2 ≤ C ∧ LocalLift.Comparison s k C

theorem comparisons (h : ComparisonBound) (s : ℕ) (q : ℝ) (hq : 0 ≤ q) :
    Comparisons s q := by
  intro k _
  obtain ⟨C,_,hc⟩ := h (max k s) ⌈q⌉₊
  exact ⟨C,bundle_comparison (s:=k) (s₀:=s) hc hq⟩

theorem intrinsic_estimates (h : ComparisonBound) {s : ℕ} {q : ℝ} {A : Source}
    (hs : 1 ≤ s) (hq : 0 ≤ q) (hA : SourceBounds s A) (hu : NativeSource s q A)
    (hi : InverseFamily NativeWord) :
    SmallApprox A.system ∧
      ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t → Raise.LargeApprox A.system c :=
  estimates_of_intrinsic_source hs hA hu hi (comparisons h s q hq)

end Chowla.Minimax
end

-- Chowla.Minimax.Complete
/-! # Product comparisons at every order and precision

The geometric comparison applies with the number of witness tracks
determined by the precision of separation. Only the dimension of the
original source factor enters the kernel bound. The same statement
therefore applies both to a fixed auxiliary accuracy and to the varying
accuracy of the walk.
-/

noncomputable section

namespace Chowla.Minimax

theorem all_comparisons (s : ℕ) (q : ℝ) (hq : 0 ≤ q) : Comparisons s q :=
  comparisons LocalLift.comparison s q hq

end Chowla.Minimax
end

-- Chowla.Horizontal.Piece
noncomputable section
open Finset Real
open scoped TensorProduct
namespace Chowla.Horizontal

open Terminal MarkedGraph Levels Direct
open Levels.Band (F mark)

variable {P U : Finset ℕ} {j h u : ℕ} {β V W : ℝ} {f : Word}

theorem score_diff {φ₀ : ℕ → ℂ} [σ₀ : Chowla.SignalOn φ₀] {ι : Type*} (A : Finset ι) (g : ι → Word)
    (he : ∀ n ∈ Ico u (u+h), ‖f n - ∑ i ∈ A, g i n‖ ≤ β) :
    ‖score P U j h u f‖ ≤ β * blockMass P U j h u +
      ∑ i ∈ A, ‖score P U j h u (g i)‖ := by
  have heq : score P U j h u f - ∑ i ∈ A, score P U j h u (g i) =
      ∑ n ∈ Ico u (u+h), (F P (mark U) j n : ℂ) * (f n - ∑ i ∈ A, g i n) := by
    simp only [score,mul_sub,mul_sum,sum_sub_distrib]
    rw [sum_comm (s := A)]
  apply (norm_le_norm_sub_add _ (∑ i ∈ A, score P U j h u (g i))).trans
  apply add_le_add _ (norm_sum_le _ _)
  rw [heq,blockMass,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  rw [norm_mul,F,mul_assoc,← Complex.ofReal_mul,mul_comm (mark U n),
    ← weight,norm_mul,Complex.norm_of_nonneg (weight_nonneg P U j n),mul_comm β]
  exact mul_le_mul (mul_le_of_le_one_left (weight_nonneg P U j n) (signalAt_bound n))
    (he n hn) (norm_nonneg _) (weight_nonneg _ _ _ _)

theorem retain {D : Scene} {ι : Type*} {A : Finset ι} (hA : A.Nonempty)
    (g : ι → Word) (hl : D.Large V u f) (hV : 0 ≤ V)
    (hb : 0 ≤ β) (hβ : 4*V*β ≤ 1)
    (he : ∀ n ∈ Ico u (u+D.h), ‖f n - ∑ i ∈ A, g i n‖ ≤ β)
    (hsize : 2*V*A.card ≤ W)
    (hbounded : ∀ i ∈ A, UnitTest (g i))
    (hsupp : ∀ i ∈ A, Supported u D.h (g i)) :
    ∃ i ∈ A, D.Large W u (g i) := by
  let _ := Chowla.Signal.profile (D.sig)
  obtain ⟨i,hi,hm⟩ := exists_max_image A (fun i => D.sizeAt u (g i)) hA
  refine ⟨i,hi,hsupp i hi,hbounded i hi,hl.mass,?_⟩
  have hbound : D.sizeAt u f ≤ β*(2*D.h) + (A.card:ℝ)*D.sizeAt u (g i) := by
    apply (score_diff (P := D.S) (U := D.U) (j := D.j) A g he).trans
    refine add_le_add (mul_le_mul_of_nonneg_left hl.mass hb) ?_
    exact (sum_le_sum hm).trans_eq (by rw [sum_const,nsmul_eq_mul])
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsize (D.size_nonneg u (g i)))
  have hcorr := hl.corr.trans (mul_le_mul_of_nonneg_left hbound hV)
  linarith only [hcorr,mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg D.h)]

variable {s d t e J M l r : ℕ} {G : Geometry s d} {E : Geometry t e}
    {p q : ℝ} {ψ : Word}

def piece (u h l r J M : ℕ) (ψ : Word) (S : ℕ × ℕ → Nil E) (i : ℕ × ℕ) : Word :=
  fun n => if n ∈ Ico l r ∧ (bucket u h J n,n % M) = i then
    ψ n * (S i).eval (fun _ => n) else 0

theorem piece_intrinsic {m : ℕ} (hL : u ≤ l) (hR : l ≤ r) (hT : r ≤ u+h)
    (hM : 0 < M) (hm : 0 < m) (hc : (M:ℝ)*m ≤ exp q)
    (hψ : Function.Periodic ψ m) (hψ' : UnitTest ψ)
    (S : ℕ × ℕ → Nil E) (i : ℕ × ℕ) (hs : (S i).ComplexityLE q)
    (hu : (S i).normBound ≤ 1) :
    Native E h q u (piece u h l r J M ψ S i) (S i) := by
  obtain ⟨a,b,ha,hab,hb,he⟩ := bucket_interval hL hR hT J i.1
  let ψ' : Word := fun n => if n % M = i.2 then ψ n else 0
  refine ⟨hs,hu,a,b,M*m,ha,hab,hb,Nat.mul_pos hM hm,by exact_mod_cast hc,
    ψ',?_,?_,?_⟩
  · intro n
    have he' : ψ (n + M*m) = ψ n := by simpa using hψ.nat_mul M n
    simp only [ψ',Nat.add_mul_mod_self_left,he']
  · intro n
    dsimp only [ψ']
    split
    · exact hψ' n
    · simp
  · intro n
    simp only [he]
    by_cases hn : n ∈ Ico l r <;> by_cases h₁ : bucket u h J n = i.1 <;>
      by_cases h₂ : n % M = i.2 <;> simp [piece,ψ',Prod.ext_iff,hn,h₁,h₂]

theorem intrinsic_bounds {T : Nil G} (hf : Native G h p u f T) :
    UnitTest f ∧ Supported u h f := by
  obtain ⟨a,b,m,ha,_,hb,_,_,w,_,hw,he⟩ := hf.data
  constructor
  · intro n
    rw [he]
    split
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw n)).trans
        ((T.norm_eval_le _).trans (by exact_mod_cast hf.norm))
    · simp
  · intro n hn
    rw [he] at hn
    split at hn
    · next h' => exact ⟨ha.trans (mem_Ico.mp h').1,(mem_Ico.mp h').2.trans_le hb⟩
    · contradiction

theorem piece_sum {T : Nil G} (hJ : 0 < J) (hM : 0 < M)
    (hψ : UnitTest ψ)
    (hf : ∀ n, f n = if n ∈ Ico l r then ψ n * T.eval (fun _ => n) else 0)
    (S : ℕ × ℕ → Nil E)
    (hb : 0 ≤ β)
    (he : ∀ i : ℕ × ℕ, ∀ n ∈ Ico u (u+h), bucket u h J n = i.1 → n % M = i.2 →
      ‖T.eval (fun _ => n) - (S i).eval (fun _ => n)‖ ≤ β)
    (n : ℕ) (hn : n ∈ Ico u (u+h)) :
    ‖f n - ∑ i ∈ range J ×ˢ range M, piece u h l r J M ψ S i n‖ ≤ β := by
  let i := (bucket u h J n,n % M)
  have hi : i ∈ range J ×ˢ range M :=
    mem_product.mpr ⟨mem_range.mpr (bucket_lt hJ hn),mem_range.mpr (Nat.mod_lt _ hM)⟩
  rw [sum_eq_single_of_mem i hi,hf]
  · by_cases h' : n ∈ Ico l r
    · rw [ite_eq_left h',piece,ite_eq_left (show n ∈ Ico l r ∧ (bucket u h J n,n % M) = i
        from ⟨h',rfl⟩),← mul_sub,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hψ n)).trans (he i n hn rfl rfl)
    · simpa [piece,h'] using hb
  · intro k _ hk
    rw [piece,ite_eq_right (fun h' => hk h'.2.symm)]

theorem piece_select {D : Scene} {T : Nil G} (hJ : 0 < J) (hM : 0 < M)
    (hf : Native G D.h p u f T) (hl : D.Large V u f) (hV : 0 ≤ V)
    (hb : 0 ≤ β) (hβ : 4*V*β ≤ 1)
    (hperiod : (M:ℝ)*exp p ≤ exp q)
    (hsize : 2*V*(J*M:ℕ) ≤ W)
    (S : ℕ × ℕ → Nil E)
    (hs : ∀ i, (S i).ComplexityLE q) (hu : ∀ i, (S i).normBound ≤ 1)
    (he : ∀ i : ℕ × ℕ, ∀ n ∈ Ico u (u+D.h), bucket u D.h J n = i.1 → n % M = i.2 →
      ‖T.eval (fun _ => n) - (S i).eval (fun _ => n)‖ ≤ β) :
    ∃ g, NativeTest E D.h q u g ∧ D.Large W u g := by
  obtain ⟨l,r,m,hL,hR,hT,hm,hc,w,hw,hw',heq⟩ := hf.data
  have hc' := (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg M)).trans hperiod
  let g := piece u D.h l r J M w S
  have hn (i : ℕ × ℕ) : Native E D.h q u (g i) (S i) :=
    piece_intrinsic hL hR hT hM hm hc' hw hw' S i (hs i) (hu i)
  have ha : (range J ×ˢ range M).Nonempty :=
    ⟨(0,0),mem_product.mpr ⟨mem_range.mpr hJ,mem_range.mpr hM⟩⟩
  obtain ⟨i,_,hi⟩ := retain ha g hl hV hb hβ (piece_sum hJ hM hw' heq S hb he)
    (by simpa only [card_product,card_range] using hsize)
    (fun i _ => (intrinsic_bounds (hn i)).1) (fun i _ => (intrinsic_bounds (hn i)).2)
  exact ⟨g i,⟨S i,hn i⟩,hi⟩

end Chowla.Horizontal
end
