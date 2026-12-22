import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A101Freeze
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A110Minimax
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A112MarkedGraph

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Minimax.Products
/-! # A finite list of source geometries

One product projection per source geometry suffices for the entire
cost-one hull. The zero orbit needs no geometric comparison.
-/

noncomputable section
noncomputable section
open Finset Filter Real
open scoped Classical

namespace ArrayChowla.Minimax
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
end ArrayChowla.Minimax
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

namespace ArrayChowla.Minimax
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
end ArrayChowla.Minimax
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

namespace ArrayChowla.Minimax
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

end ArrayChowla.Minimax
end
end

-- Chowla.Minimax.Source
/-! # Both approximation estimates for the intrinsic source -/

noncomputable section
namespace ArrayChowla.Minimax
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

end ArrayChowla.Minimax
end

-- Chowla.Minimax.Endpoint
/-! # The terminal estimate required for intrinsic sources

The final ordinary-correlation application is replaced by the array
argument in this project. Only the common input is declared here.
-/

noncomputable section
namespace ArrayChowla.Minimax
open Direct Wave Real

def TerminalBound : Prop :=
  ∀ (s : ℕ) (q : ℝ) (A : Source),
    1 ≤ s → 0 ≤ q → NativeSource s q A → Ladder.Marked A.system

end ArrayChowla.Minimax
end
