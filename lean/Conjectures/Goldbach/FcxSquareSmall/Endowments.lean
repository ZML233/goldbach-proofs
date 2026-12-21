import Conjectures.Goldbach.FcxSquareSmall.Funds
import Conjectures.Erdos.Oai14OrderTriple.Graph2

/-
SPDX-License-Identifier: Apache-2.0
Balanced flag data with unit total mass.
Adapted for the interval [1,2) from the OpenAI NumberTheory
constructions in Conjectures.Erdos.Oai14OrderTriple under Apache-2.0.
Source modules include Neutral, GraphTest, Graph2.
-/

noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
open Spectral
namespace Task
variable {L : Layers ι} {M : Task K L}
open Mass Weighted Cyclic Cyclic.Bridge
variable {y : Fin 2 → K} {k : CoverIso} {f : FinPlace K → Spectral.Flag}
    {w : FinPlace K → ℝ} {S : Finset (FinPlace K)}
lemma balanced_rateIso (h : ∀ v, 0 ≤ w v) (hb : BalancedIso k f w)
    (hs : ∀ v, v ∉ S → w v = 0) (hx : x ≠ 0) :
    ∑ v ∈ S, v.place.weight * bias (setWeights f w h v) x ≤ Energy.RIso k/2 := by
  by_cases ht : ∃ A : Spectral.Flag, A.cross x = 0
  · obtain ⟨A,hA⟩ := ht
    have ha := hb A
    unfold wsum at ha
    rw [finsum_eq_sum_of_support_subset _ (s:=S) (by
      intro v hv
      by_contra hn
      exact hv (by simp [excess,hs v hn]))] at ha
    refine le_trans ?_ (div_le_div_of_nonneg_right ha.le zero_le_two)
    rw [sum_div]
    apply sum_le_sum
    intro v _
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
    change (if (f v).cross x = 0 then w v*lp v/2 else -(w v*lp v/2)) ≤ _
    rw [excess]
    by_cases hl : (f v).cross x = 0
    · rw [ite_eq_left hl,ite_eq_left (parallel hx hA hl)]
    rw [ite_eq_right hl]
    split
    · exact neg_le_self (div_nonneg (mul_nonneg (h v) (lp_pos v).le) zero_le_two)
    rw [neg_div]
  apply le_trans _ (div_nonneg (Energy.mass_posIso k).le zero_le_two)
  apply sum_nonpos
  intro v _
  rw [bias,ite_eq_right (fun hh => ht ⟨_,hh⟩)]
  exact mul_nonpos_of_nonneg_of_nonpos v.place.weight_pos.le
    (neg_nonpos.mpr (div_nonneg (setWeights f w h v).w_nonneg zero_le_two))

end Task

end OrderTriple.Short
end
noncomputable section
namespace OrderTriple.Short
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Real NumberField Filter Finset Module
open scoped Classical Topology
variable {K : Type} [Field K] [NumberField K]
  {I D D' : Band} {x y : Row K} {v : FinPlace K} {d g t : ℝ}
open OrderTriple.Quadratic
variable {ι : Type} [Fintype ι] {p : Nat.Primes}
open Spectral
namespace Task
variable {L : Layers ι} {M : Task K L}
open Mass Weighted Cyclic Cyclic.Bridge
variable {y : Fin 2 → K} {k : CoverIso} {f : FinPlace K → Spectral.Flag}
    {w : FinPlace K → ℝ} {S : Finset (FinPlace K)}

lemma uniformIso [IsGalois ℚ K] (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0)
    (hy : Ready y) (h : ∀ v, 0 ≤ w v) (hw : w.HasFiniteSupport) (hb : BalancedIso k f w)
    (hR : Energy.RIso k ≤ L.R) (U : Finset (FinPlace K)) :
    ∃ M : Task K L, M.flags = setWeights f w h ∧ M.z = y 1/y 0 ∧ U ⊆ M.S ∧
      ∀ v, v ∉ M.S → w v = 0 := by
  obtain ⟨ζ,hζ⟩ := hy.guide
  obtain ⟨s⟩ := Quadratic.split hζ
  have hz : y 1/y 0 ≠ 0 := div_ne_zero (by simpa using hi 0) h₀
  have ho : ∀ᶠ v : FinPlace K in cofinite, ∀ τ : Gal(K/ℚ), v.abv (τ (y 1/y 0)) = 1 :=
    eventually_all.mpr fun τ =>
      Place.eventually_iff_fin.mp (Place.eventually_one ((map_ne_zero τ).mpr hz))
  obtain ⟨S,hS⟩ := (eventually_cofinite.mp
    ((ho.and s.detect).and ((total_wsum hw).eventually.and
      (show ∀ᶠ v in cofinite, v ∉ U from U.finite_toSet.compl_mem_cofinite)))).exists_finset_coe
  have hv (v) (hn : v ∉ S) := not_not.mp (fun he => hn (show v ∈ S from
    (show v ∈ (S : Set (FinPlace K)) by rw [hS]; exact he)))
  have hs (v) (hn : v ∉ S) : w v = 0 := (hv v hn).2.1
  exact ⟨⟨setWeights f w h,S,_,s,fun v hn => ((hv v hn).1.1 (frob v)).le,
    fun v hn => (hv v hn).1.2,ratio h₀ hi,fun _ hx =>
      (balanced_rateIso h hb hs hx).trans (div_le_div_of_nonneg_right hR zero_le_two)⟩,
    rfl,rfl,fun v hU => by_contra fun hn => (hv v hn).2.2 hU,hs⟩

end Task

end OrderTriple.Short
end
noncomputable section
namespace OrderTriple.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.NeutralSubstitution
open Cone WindowPrice ProbeCalculus Profile Spectral NumberField Real Filter
open OrderTriple.Short OrderTriple.Sym
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {X J H : Type} {A : Env X} {rank : H → ℕ} {d : H → ℝ}
  {k : ℕ} {p : Nat.Primes} {κ : ℝ} {v : FinPlace K}
  {ι ι' : Type} [Fintype ι] [Fintype ι'] {m : ℕ} [NeZero m]
  {L : Layers ι} {M : Task K L} {U : H → Gal(K/ℚ) → (ZMod m)ˣ → Layers ι'}
namespace Family
variable [Fintype H] [Fintype J] [Finite X] [Nonempty X] (Y : Family K A J rank)
  (hd : ∀ h, 0 ≤ d h) (hk : 0 < κ) (P : PriceSystem K) (T : Test K A)
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles

variable [IsGalois ℚ K] {y : Fin 2 → K} {cover : CoverIso}
  {f : FinPlace K → Spectral.Flag} {w : FinPlace K → ℝ} {I : Sector}
open Mass
include hd

theorem lawIso (lo : Jets.Lower K)
    (ht : ∀ h j, 0 ≤ (Y h).t j) (hT : T.Pure) (hI : ∀ h, (Y h).cut = .full I)
    {fee : ℝ} (hR : Energy.RIso cover ≤ L.R)
    (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0) (hy : Quadratic.Ready y)
    (h : ∀ v, 0 ≤ w v) (hw : w.HasFiniteSupport) (hb : BalancedIso cover f w)
    (hs : ∀ᶠ v in cofinite, Y.Fed T κ I L (y 1/y 0) U v)
    (hc : ∀ h σ, d h ≤ delta L (rank h) (U h σ))
    (hj : ∀ b : H → ℝ, ∀ hb : ∀ h, 0 ≤ b h, b ≤ d → Y.Joint hb hk P T fee)
    (S : Finset (FinPlace K)) (hS : ∀ v, v ∉ S → w v = 0) :
    Y.debt κ P T (Task.setWeights f w h) S ≤
      P.C.cost (T+Y.taps d)-P.C.cost (T+Y.taps 0)+fee := by
  obtain ⟨M,hf,hz,hsub,_⟩ := Task.uniformIso h₀ hi hy h hw hb hR S
  obtain ⟨δ,hδ,hδ'⟩ := step L rank U
  obtain ⟨B,hB⟩ := outer L U
  refine (Y.trim hk P T hT hsub (fun v hv => by simp [Task.setWeights,hS v hv])).trans ?_
  rw [← hf]
  apply Y.neutral hd hk P T lo ht hT hB hδ ((Energy.mass_posIso cover).trans_le hR) _ hc hj
  rw [hz]
  exact Y.release hk T lo ht hI hδ hδ' hs B

end Family

end OrderTriple.Neutral
end
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open OrderTriple.Mass
structure EndowmentIso (K : Type) [Field K] [NumberField K] where
  cover : CoverIso
  y : Fin 2 → K
  first : y 0 ≠ 0
  irr : ∀ t : ℚ, y 1 ≠ t*y 0
  ready : Quadratic.Ready y
  f : FinPlace K → Spectral.Flag
  w : FinPlace K → ℝ
  pos : ∀ v, 0 ≤ w v
  finite : w.HasFiniteSupport
  stable : BalancedIso cover f w

namespace EndowmentIso
variable (E : EndowmentIso K)
def flag := Task.setWeights E.f E.w E.pos
def z := E.y 1 / E.y 0
def includes (S : Finset (FinPlace K)) := ∀ v, v ∉ S → E.w v = 0

def core := (show (Function.support E.w).Finite from E.finite).toFinset

lemma core_includes : E.includes E.core := by
  intro v hv
  by_contra h'
  exact hv (by simp [core,Function.mem_support,h'])

end EndowmentIso

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
A mesh, a common symmetric order profile, and scalar offsets on a cyclotomic quotient.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement
variable {α : Type} [LinearOrder α] [Fintype α] {G : Mesh α} {E : EndowmentIso K}

structure TariffIso (E : EndowmentIso K) (G : Mesh α) (rank : H → ℕ) where
  origin : ℝ
  base : α → ℕ
  enough : Energy.RIso E.cover ≤ (Layers.mk (site G origin) base).R
  m : ℕ
  nz : NeZero m
  residue : Gal(K/ℚ) →* (ZMod m)ˣ
  lawIso : ∀ᶠ v : FinPlace K in cofinite, (residue (frob v):ZMod m) = v.resPrime.val
  offset : H → (ZMod m)ˣ → α → ℕ

namespace TariffIso
variable (a : TariffIso E G rank)
instance : NeZero a.m := a.nz

def profile : Layers α := ⟨site G a.origin,a.base⟩
def orders := countAt rank a.profile a.offset a.residue
def discount (h : H) := Short.delta a.profile (rank h)
  (fun i => ⟨a.profile.band,a.offset h i⟩)

omit [Fintype H] in
lemma discount_pos (h : H) : 0 ≤ a.discount h := by
  have hp : 0 < a.profile.R := (Energy.mass_posIso _).trans_le a.enough
  unfold discount Short.delta Scalar.mean
  have h₀ : 0 ≤ Quadratic.fraction a.m := by unfold Quadratic.fraction; positivity
  refine add_nonneg (mul_nonneg h₀ (sum_nonneg fun i _ => ?_)) (by positivity)
  exact sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (Band.width_pos _).le

omit [Fintype H] in
lemma discount_eq (h : H) (σ : Gal(K/ℚ)) :
    a.discount h = Short.delta a.profile (rank h) (rates a.profile a.offset a.residue h σ) :=
  (delta_eq _ _ _ _ _ _).symm

end TariffIso

end OrderTriple.Graph
end
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open OrderTriple.Tree OrderTriple.Tensor OrderTriple.Hall OrderTriple.Polar
open Bridge Matrix
open scoped Kronecker
variable {D : Type} [Fintype D] {q m : ℕ} {I : Sector} [DecidableEq P] [LinearOrder H]
variable (V : D × Channel P rank → Panel K q I) (M : Matrix D D (𝓞 K))
    (L : Forms K P rank) (F : Spectral.Flag) (m : ℕ) (s U : ℝ) (d : D → ℝ) (u : H → ℝ)
open Jets Profile ProbeCalculus.BProbe OrderTriple.Sweep Placement
variable {v : FinPlace K} {κ r : ℝ} {E : ScaledModel v κ} {W : World E.series}
    {z : W.Val (fun _ => Points V)} {A : Arc} {τ : Gal(K/ℚ)} {k : ℕ}
open OAI.NumberTheory.Beal.NeutralSubstitution
variable {α : Type} [LinearOrder α] [Fintype α] {G : Mesh α} {l : ℝ}
    {R : Layers α} {e : ℕ} [NeZero e] {ρ : Gal(K/ℚ) →* (ZMod e)ˣ}
    {O : H → (ZMod e)ˣ → α → ℕ}
    {T : Layout} {Y : ℕ → Pattern T K α} {f : P → Fin (n+1)}
variable {V M L m s U d u}

lemma Provides.comparisonIso [IsGalois ℚ K] {B : α → Arc}
    (hs : Provides V M L m s U d u Y f B κ)
    {w : ℝ} (hg : Tiers w U u) (hw : 1 ≤ w) (hd : ∀ i, 0 ≤ d i)
    {Z : EndowmentIso K} (a : TariffIso Z G rank)
    (hB : ∀ (v : FinPlace K) t, folded v κ 0 (B t) = site G a.origin t)
    (ho : Organized L Z.z Y f a.orders) (hk : 0 < κ)
    (hp : ∀ i, (V i).watch.Pure) (lo : Jets.Lower K)
    (C : PriceSystem K) (fee : ℝ)
    (hj : ∀ b : H → ℝ, ∀ hb : ∀ h, 0 ≤ b h, b ≤ a.discount →
      (coords V M d u).Joint hb hk C (capture V M L m s U d) fee)
    (S : Finset (FinPlace K)) (hS : Z.includes S) :
    (∑ v ∈ S, v.place.weight * loss V M L m s U d u κ C v (Z.flag v)) ≤
      discounted V M L m s U d u C a.discount + fee := by
  rw [← debt_eq,discounted,rebate_test,base_test]
  refine (coords V M d u).lawIso a.discount_pos hk C (capture V M L m s U d)
    lo (fun h j => ?_) (pure_capture _ _ _ _ _ _ _ hp) (I:=I) (fun _ => rfl)
    (L:=a.profile) a.enough Z.first Z.irr Z.ready Z.pos Z.finite Z.stable
    (hs.fed hg hw (G:=G) (R:=a.profile) rfl hB ho a.lawIso)
    (fun h σ => (a.discount_eq h σ).le) hj S hS
  exact add_nonneg (hd j.1) (hg.pos.le.trans (hg.bot h))

end OrderTriple.Graph
end
