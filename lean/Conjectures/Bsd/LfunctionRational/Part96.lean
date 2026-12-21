import Conjectures.Bsd.LfunctionRational.Part61
import Conjectures.Bsd.LfunctionRational.Part62
import Conjectures.Bsd.LfunctionRational.Part67
import Conjectures.Bsd.LfunctionRational.Part68
import Conjectures.Bsd.LfunctionRational.Part91
import Conjectures.Bsd.LfunctionRational.Part92
import Conjectures.Bsd.LfunctionRational.Part93
import Conjectures.Bsd.LfunctionRational.Part94
import Conjectures.Bsd.LfunctionRational.Part95
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Topology.Algebra.Group.Units

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Pad -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Bank

open Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G]
variable {ι : Type} {X : ι → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
variable (b : Bank G X) {s t : Set ι}

open Amp

lemma converges_clip {α : Type*} {l : Filter α} {S : α → Set ι}
    (A : Amp G) (h : ∀ i, ∀ᶠ a in l, i ∈ S a ↔ i ∈ s) :
    Converges l (fun a => A.push (b.clip (S a))) (A.push (b.clip s)) :=
  converges_push A (fun _ => b.continuous_clip _) (b.continuous_clip _)
    (fun _ => b.tendsto_clip (fun i => tendsto_fst.eventually (h i)) tendsto_snd)

lemma converges_finite_clip (A : Amp G) :
    Converges atTop (fun s : Finset ι => A.push (b.clip s)) A := by
  have e : A.push (b.clip Set.univ) = A := by
    rw [show (b.clip Set.univ : G → G) = id from funext (b.clip_univ)]
    exact A.push_id
  conv_rhs => rw [← e]
  exact b.converges_clip A (fun i => (eventually_ge_atTop ({i} : Finset ι)).mono
    fun _ h => iff_of_true (h (Finset.mem_singleton_self i)) trivial)

lemma clip_within (s) (A : Amp G) : (A.push (b.clip s)).Within (b.zone s) :=
  ((within_univ A).push _).mono (by rintro _ ⟨_,_,rfl⟩; exact b.clip_mem _ _)

lemma send_within {i} (hi : i ∈ s) (A : Amp (X i)) :
    (A.push (b.send i)).Within (b.zone s) :=
  ((within_univ A).push _).mono (by rintro _ ⟨_,_,rfl⟩; exact b.send_mem hi _)

lemma within_zone_iff {A : Amp G} : A.Within (b.zone s) ↔ A.push (b.clip s) = A :=
  ⟨fun h => (h.push_eq (b.continuous_clip s) continuous_id
    (fun _ hx => b.clip_of_mem hx)).trans A.push_id,
    fun e => e ▸ b.clip_within s A⟩

variable [IsTopologicalGroup G]

lemma amp_commute (d : Disjoint s t) {A B : Amp G}
    (ha : A.Within (b.zone s)) (hb : B.Within (b.zone t)) :
    Commute A B := ha.commute hb (fun _ hx _ hy => b.commute d hx hy)

lemma send_amp_commute {i j} (h : i ≠ j) (A : Amp (X i)) (B : Amp (X j)) :
    Commute (A.push (b.send i)) (B.push (b.send j)) :=
  b.amp_commute disjoint_compl_right (b.send_within (s := {i}) rfl A)
    (b.send_within (s := {i}ᶜ) h.symm B)


def pad (s : Set ι) : Amp G := Amp.sub (b.patch s)

lemma avg_pad (s) : (b.pad s).Avg (b.patch s) := avg_sub (b.compact_patch s)

lemma pad_within (s) : (b.pad s).Within (b.zone s) :=
  (b.avg_pad s).within.mono (b.patch_le_zone _)

@[simp] lemma pad_empty : b.pad ∅ = 1 := by simp [pad]
@[simp] lemma pad_mass (s) : (b.pad s).mass = 1 := (b.avg_pad s).mass
@[simp] lemma pad_star (s) : star (b.pad s) = b.pad s := (b.avg_pad s).star_eq

lemma pad_singleton (i) [IsTopologicalGroup (X i)] :
    b.pad {i} = (Amp.sub (b.std i)).push (b.send i) := by
  rw [pad, patch_singleton, sub_push_map (b.compact_std i) (b.continuous_send i)]

lemma pad_union (s t) : b.pad (s ∪ t) = b.pad s * b.pad t := by
  apply (b.avg_pad _).factor (b.avg_pad _) (b.avg_pad _)
    (b.patch_mono Set.subset_union_left) (b.patch_mono Set.subset_union_right)
  intro x hx
  refine ⟨_, ?_, _, ?_, b.clip_mul_compl s x⟩
  · exact b.patch_mono Set.inter_subset_left (b.clip_patch _ hx)
  · exact b.patch_mono (fun i (h : i ∈ sᶜ ∩ (s ∪ t)) => h.2.resolve_left h.1) (b.clip_patch _ hx)

lemma pad_commute (s t) : Commute (b.pad s) (b.pad t) := by
  unfold Commute SemiconjBy; rw [← pad_union, ← pad_union, Set.union_comm]

lemma push_clip_pad (s t) : (b.pad t).push (b.clip s) = b.pad (s ∩ t) := by
  rw [pad, sub_push_map (b.compact_patch _) (b.continuous_clip _), map_clip_patch, pad]

lemma converges_pad {α : Type*} {l : Filter α} {S : α → Set ι}
    (h : ∀ i, ∀ᶠ a in l, i ∈ S a ↔ i ∈ s) :
    Converges l (fun a => b.pad (S a)) (b.pad s) := by
  simpa [push_clip_pad] using b.converges_clip (b.pad Set.univ) h

lemma converges_finite_pad (s : Set ι) :
    Converges atTop (fun t : Finset ι => b.pad (s ∩ t)) (b.pad s) :=
  b.converges_pad (fun i => (eventually_ge_atTop ({i} : Finset ι)).mono
    fun _ h => ⟨fun e => e.1,fun e => ⟨e,h (Finset.mem_singleton_self i)⟩⟩)

lemma converges_tail_pad :
    Converges atTop (fun s : Finset ι => b.pad (s : Set ι)ᶜ) 1 := by
  rw [← b.pad_empty]
  exact b.converges_pad (fun i => (eventually_ge_atTop ({i} : Finset ι)).mono
    fun _ h => iff_of_false (not_not.mpr (h (Finset.mem_singleton_self i))) id)

lemma pad_induct {P : Amp G → Prop}
    (unit : P 1) (loc : ∀ i ∈ s, P (b.pad {i}))
    (mul : ∀ x y, P x → P y → P (x*y))
    (closed : ∀ (u : Finset ι → Amp G) A,
      Converges atTop u A → (∀ t, P (u t)) → P A) : P (b.pad s) := by
  refine closed _ _ (b.converges_finite_pad s) (fun t => ?_)
  classical
  induction t using Finset.induction_on with
  | empty => simpa
  | @insert i t _ ih =>
    rw [Finset.coe_insert, ← Set.singleton_union, Set.inter_union_distrib_left, pad_union]
    refine mul _ _ ?_ ih
    by_cases h : i ∈ s
    · rw [Set.inter_eq_right.mpr (by simpa)]
      exact loc i h
    · have : s ∩ {i} = ∅ := by rw [Set.inter_comm, Set.singleton_inter_of_notMem h]
      simpa [this]

lemma pad_commute_of_singleton {A : Amp G}
    (h : ∀ i ∈ s, Commute (b.pad {i}) A) : Commute (b.pad s) A :=
  b.pad_induct (P := (Commute · A)) (Commute.one_left _) h (fun _ _ => Commute.mul_left)
    (fun _ _ c a => c.commute (Eventually.of_forall a))

lemma pad_mul_eq_iff {A : Amp G} :
    b.pad s * A = A ↔ ∀ i ∈ s, b.pad {i} * A = A := by
  constructor
  · intro e i hi
    rw [← e, ← mul_assoc, ← pad_union, Set.union_eq_right.mpr (by simpa)]
  · intro h
    exact b.pad_induct (P := fun B => B * A = A) (one_mul _) h
      (fun _ _ e e' => by rw [mul_assoc,e',e])
      (fun _ _ c a =>
        ((c.mul_right A).congr (Eventually.of_forall a)).unique (converges_const A))

lemma pad_finset (s : Finset ι) :
    b.pad s = s.noncommProd (fun i => b.pad {i}) (fun _ _ _ _ _ => b.pad_commute _ _) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.coe_empty, pad_empty]; rfl
  | @insert i s h ih =>
    conv_lhs => rw [Finset.coe_insert, ← Set.singleton_union, pad_union, ih]
    exact (Finset.noncommProd_insert_of_notMem s i (fun i => b.pad {i}) _ h).symm

lemma pad_commute_window {A : Amp G} (h : A.Within (b.window s)) (d : Disjoint s t) :
    Commute A (b.pad t) := by
  apply h.commute_of_point
  intro x hx
  conv_lhs => rw [← b.clip_mul_compl t x, point_mul]
  have ht : b.clip t x ∈ b.patch t := by
    refine ⟨b.clip_mem _ _, fun i => ?_⟩
    rw [get_clip]
    split
    · exact hx i (Set.disjoint_left.mp d.symm ‹_›)
    · exact one_mem _
  refine Commute.mul_left ?_ ?_
  · exact ((b.avg_pad t).left _ ht).trans ((b.avg_pad t).right _ ht).symm
  exact b.amp_commute disjoint_compl_left
    ((within_point _).mono (Set.singleton_subset_iff.mpr (b.clip_mem _ _))) (b.pad_within _)

lemma eventually_commute_pad (A : Amp G) :
    ∀ᶠ s : Finset ι in atTop, ∀ t : Set ι, Disjoint (s : Set ι) t → Commute A (b.pad t) := by
  obtain ⟨S,c,w⟩ := A.exists_within
  exact (b.eventually_window c).mono fun _ h _ => b.pad_commute_window (w.mono h)

end OAI.NumberTheory.RankCircuits.LT.Bank
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.GL -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Ade

open Filter Topology
open XL.Auto GL2

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}

open Amp


def level (K : Type) [Field K] [NumberField K] (P : GL2 (Ade K) → Prop) : Prop :=
  ∀ᶠ h in 𝓝 1, getG none h = 1 → P h

def leftLevel (K : Type) [Field K] [NumberField K] (D : Amp (GL2 (Ade K))) : Prop :=
  level K (fun h => point h * D = D)

def rightLevel (K : Type) [Field K] [NumberField K] (D : Amp (GL2 (Ade K))) : Prop :=
  level K (fun h => D * point h = D)

lemma level_iff {P : GL2 (Ade K) → Prop} :
    level K P ↔ ∀ᶠ h in 𝓝 1, getG none h = 1 → P h := Iff.rfl

lemma level_mono {P Q : GL2 (Ade K) → Prop}
    (h : level K P) (m : ∀ h, P h → Q h) : level K Q :=
  level_iff.mpr <| (level_iff.mp h).mono fun x hx e => m x (hx e)

lemma level_and {P Q : GL2 (Ade K) → Prop}
    (h : level K P) (k : level K Q) : level K (fun x => P x ∧ Q x) :=
  level_iff.mpr <| ((level_iff.mp h).and (level_iff.mp k)).mono fun _ p e => ⟨p.1 e,p.2 e⟩

variable {D : Amp (GL2 (Ade K))}

lemma level_inv {P : GL2 (Ade K) → Prop} (h : level K P) :
    level K (fun x => P x⁻¹) := by
  rw [level_iff] at *
  have t := continuous_inv.tendsto (1 : GL2 (Ade K))
  rw [inv_one] at t
  exact (t.eventually h).mono fun _ e r => e (by rw [map_inv, r, inv_one])

lemma leftLevel.mul_right (d : leftLevel K D) (A : Amp (GL2 (Ade K))) :
    leftLevel K (D * A) :=
  level_mono d (by intro h e; rw [← mul_assoc, e])

lemma rightLevel.mul_left (d : rightLevel K D) (A : Amp (GL2 (Ade K))) :
    rightLevel K (A * D) :=
  level_mono d (by intro h e; rw [mul_assoc, e])

lemma leftLevel.star (d : leftLevel K D) : rightLevel K (star D) :=
  level_mono (level_inv d) fun _ e => by simpa using congrArg Star.star e

lemma rightLevel.star (d : rightLevel K D) : leftLevel K (star D) :=
  level_mono (level_inv d) fun _ e => by simpa using congrArg Star.star e

end OAI.NumberTheory.RankCircuits.LT.Ade
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Measure -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

open MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H]


variable {A : Amp G}

lemma Density.push_open {p : G → H} (hp : IsOpenEmbedding p)
    {μ : Measure H} {φ : G → ℂ} (d : A.Density (μ.comap p) φ) :
    (A.push p).Density μ (Function.extend p φ 0) := by
  let ψ := Function.extend p φ 0
  have e (x) : ψ (p x) = φ x := hp.injective.extend_apply _ _ _
  have z (y) (h : y ∉ Set.range p) : ψ y = 0 := Function.extend_apply' _ _ _ h
  have k := d.compact.image hp.continuous
  have s : Function.support ψ ⊆ p '' tsupport φ := by
    intro y hy
    by_cases h : y ∈ Set.range p
    · obtain ⟨x,rfl⟩ := h
      exact ⟨x,subset_tsupport _ (by simpa [Function.mem_support,e] using hy),rfl⟩
    exact (hy (z y h)).elim
  have c : Continuous ψ := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases h : y ∈ p '' tsupport φ
    · obtain ⟨x,_,rfl⟩ := h
      rw [← hp.continuousAt_iff, show ψ ∘ p = φ from funext e]
      exact d.cont.continuousAt
    exact continuousAt_const.congr (Filter.eventually_of_mem
      (k.isClosed.isOpen_compl.mem_nhds h) fun x hx =>
      (not_not.mp (show ¬ ψ x ≠ 0 from fun hn => hx (s hn))).symm)
  have t := d.push_map hp.continuous c (.of_support_subset_isCompact k s) e
  rw [hp.measurableEmbedding.map_comap] at t
  exact t.unrestrict z

lemma Smooth.push_open (a : A.Smooth) {p : G →* H} (hp : IsOpenEmbedding p) :
    (A.push p).Smooth := by
  have := Measure.IsHaarMeasure.comap (mH := inferInstance) Measure.haar hp
  obtain ⟨_,d⟩ := a.exists_density (Measure.haar.comap p)
  exact ⟨_, d.push_open hp⟩

variable {K : Subgroup G}

lemma density_sub (k : IsCompact (K : Set G)) (o : IsOpen (K : Set G))
    (μ : Measure G) [μ.IsHaarMeasure] :
    (sub K).Density μ ((K : Set G).indicator (fun _ => (μ.real K : ℂ)⁻¹)) := by
  let c : ℂ := (μ.real K : ℂ)⁻¹
  let φ := (K : Set G).indicator (fun _ => c)
  have s : Function.support φ ⊆ K := Set.support_indicator_subset ..
  have cnt : Continuous φ := continuous_const.indicator (by
    rw [(isClopen_iff_frontier_eq_empty.mp ⟨k.isClosed,o⟩)]
    simp)
  have d := density_ofDensity μ cnt (.of_support_subset_isCompact k s)
  have a : (ofDensity μ φ).Avg K := by
    refine ⟨d.within.mono s, ?_, ?_⟩
    · have r : 0 < μ.real K := ENNReal.toReal_pos
        (μ.measure_pos_of_mem_nhds (o.mem_nhds K.one_mem)).ne' k.measure_lt_top.ne
      rw [d.mass]
      unfold φ
      rw [integral_indicator o.measurableSet, setIntegral_const,Complex.real_smul]
      exact mul_inv_cancel₀ (by exact_mod_cast r.ne')
    · intro x hx
      have e : (fun y => φ (x⁻¹*y)) = φ := by
        classical
        funext y
        simp [φ, Set.indicator, K.mul_mem_cancel_left (K.inv_mem hx)]
      have d' := d.point_mul x
      rw [e] at d'
      exact d'.eq d
  rw [(avg_sub k).unique a]
  exact d

lemma has_sub (k : IsCompact (K : Set G)) (o : IsOpen (K : Set G)) :
    (sub K).Has ((K : Set G).indicator (fun _ => (Measure.haar.real (K : Set G) : ℂ)⁻¹)) :=
  density_sub k o _

lemma smooth_subgroup (o : IsOpen (K : Set G)) : (sub K).Smooth := by
  by_cases k : IsCompact (K : Set G)
  · exact (has_sub k o).smooth
  rw [sub_of_not_compact k]; exact smooth_zero

end OAI.NumberTheory.RankCircuits.LT.Amp
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Amp.Bank -/
section

end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Metronome -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

namespace Chimes

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

open Amp

lemma arch_commute (v w : Spot K none) (h j : Knob) : Commute (h.ade v) (j.ade w) := by
  rcases eq_or_ne v w with rfl|ne
  · exact h.commute_ade v j
  · have m : v.place ≠ w.place := by simpa [Spot.place]
    exact (Ade.placeG K).send_amp_commute m _ _

lemma beat_commute (v : Spot K (some p)) (w : Spot K none) (h : Knob) :
    Commute (beat v) (h.ade w) := by
  have ne : v.place ≠ w.place := by simp [Spot.place]
  have c (A : Amp (GL2 v.F)) : Commute (A.push v.place.postG) (h.ade w) :=
    (Ade.placeG K).send_amp_commute ne _ _
  have t : Commute v.T (h.ade w) := by
    rw [Spot.T, Spot.P, Spot.eK, ← Place.postG_diagA,
      ← push_point v.place.continuous_postG]
    exact (((c _).mul_left (c _)).mul_left (c _)).smul_left _
  have s := t.star_star
  rw [Knob.star_ade] at s
  exact (t.add_left s).smul_left _

variable {ι : Type} [Fintype ι]

lemma Killer.mutes {b : Chimes ι} {step : ι → ℝ} (kill : b.Killer step)
    {S : Set Nat.Primes} {w : Windows K} {Z : Set (Ade K)ˣ}
    {r : ι → Spot K none} {v : Spot K (some p)}
    (good : Good K p) (cp : v.P ∈ Z)
    (ca : ∀ i (z : (r i).Fˣ), IsSquare (z : (r i).F) → (r i).place.postU z ∈ Z)
    (x : ∀ i, (r i).Fˣ)
    (sq : ∀ i, IsSquare (x i))
    (st : ∀ i, step i = logSize ((r i).place.postU (x i)))
    (hr : (∏ i, (r i).place.postU (x i)) * v.P ∈ rest S w) :
    b.Mutes S w Z r v := by
  intro f cf up diag cent ball gv bv
  funext g
  have L : Level S w f := ⟨cf,up,diag,gv,bv⟩
  let X (n : ι → ℤ) := ∏ i, (r i).place.postU (x i) ^ n i
  have add n m : X (n+m) = X n * X m := by simp [X,zpow_add,Finset.prod_mul_distrib]
  have zero : X 0 = 1 := by simp [X]
  have sub n m : X (n-m) = X n * (X m)⁻¹ := by rw [← mul_left_inj (X m), ← add]; simp
  have xt i m : X (tooth i m) = (r i).place.postU (x i ^ m) := by
    classical
    unfold X
    rw [Finset.prod_eq_single i, map_zpow]
    · simp [tooth]
    · intro _ _ ne; simp [tooth,ne]
    · simp
  let A (k : ι × Knob) := k.2.ade (r k.1)
  let eval (P : Amp (GL2 (Ade K))) n := P.act (tilt (X n) f) g
  refine Eq.trans ?_ (kill (beat v) A eval (fun k => beat_commute ..)
    (fun k j => arch_commute ..) ?_ ?_)
  · simp only [eval,zero,tilt_one,total,Amp.act,A,Amp.sum_apply,Amp.smul_apply]
  · intro P n
    have h := beat_act L good (cent _ cp) ball
      (show X 1 * v.P ∈ rest S w by simpa [X])
    unfold eval
    rw [add,sub,mul_act _ _ (continuous_tilt cf _),tilt_act _ _ cf,h,
      tilt_add, ← tilt_mul, ← tilt_mul, act_add _ (continuous_tilt cf _) (continuous_tilt cf _)]
    rfl
  · intro P n i m h' h sh
    rw [st, ← logSize_zpow, ← map_zpow] at sh
    have H := side_ade L (fun z hz => cent _ (ca i z hz)) ((sq i).zpow m) sh
    have E (B : Amp (GL2 (Ade K))) y :
        (P * B).act (tilt y f) = P.act (tilt y (B.act f)) := by
      rw [mul_act _ _ (continuous_tilt cf _),tilt_act _ _ cf]
    simp only [eval,A,E]
    have ch : Continuous ((h.ade (r i)).act f) := (h.ade (r i)).continuous_act cf
    rw [H,add,sub,xt,tilt_smul,tilt_add, ← tilt_mul, ← tilt_mul,
      act_smul _ _ ((continuous_tilt ch _).add (continuous_tilt ch _)),
      act_add _ (continuous_tilt ch _) (continuous_tilt ch _),
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← div_eq_inv_mul]

end Chimes
end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Base.Dial -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}

lemma Ade.base_mapU_dial (f : K →+* L) (s : ℝ) : mapU f (dial K s) = dial L s := by
  refine Units.ext (ext fun q => ?_)
  cases q with
  | none =>
    simp [dial,mapU,postU]
    apply B.ext; intro a
    simp
  | some p =>
    have h : (some p : Row) ≠ none := by simp
    simp [dial,mapU,postU,post_apply_of_ne h]

lemma Ade.base_dial_pow (K : Type) [Field K] [NumberField K] (s : ℝ) (n : ℕ) :
    dial K s ^ n = dial K (n*s) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, dial_add]

namespace Flight
variable (t : Flight K L)

lemma NAU_map (x : (Ade K)ˣ) : t.NAU (Ade.mapU t.i x) = x ^ t.d :=
  Units.ext (by rw [Units.val_pow_eq_pow_val]; exact t.NA_i x.val)

lemma NAU_dial (s : ℝ) : t.NAU (Ade.dial L s) = Ade.dial K (t.d*s) := by
  rw [← Ade.base_mapU_dial t.i, t.NAU_map, Ade.base_dial_pow]
end Flight
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Synchrony -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

namespace Chimes

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]


lemma globalize (H : Subgroup (Ade E)ˣ) (hc : IsClosed (H : Set (Ade E)ˣ))
    (y : (Ade E)ˣ)
    (hy : ∀ p : Nat.Primes, ∀ v : Spot E (some p), v.place.postU (v.place.readU y) ∈ H) :
    y / (∏ v : Spot E none, v.place.postU (v.place.readU y)) ∈ H := by
  let A := (Set.range (Spot.place (r:=none) (K:=E)))
  let b := Ade.placeU E
  have i : Function.Injective (Spot.place (r:=none) (K:=E)) := by
    intro v w h; simpa [Spot.place] using h
  have a := b.batch_clip i Finset.univ y
  rw [Bank.batch, Finset.coe_univ, image_univ, Finset.noncommProd_eq_prod] at a
  change y / (∏ v : Spot E none, b.send v.place (b.get v.place y)) ∈ H
  simp only [Bank.read_apply] at a
  rw [a]
  convert show b.clip Aᶜ y ∈ H from ?_ using 1
  · exact (div_eq_iff_eq_mul').mpr (b.clip_mul_compl A y).symm
  refine hc.mem_of_tendsto (b.finite_clip (b.clip Aᶜ y)) (.of_forall fun s => ?_)
  rw [b.clip_noncommProd, Finset.noncommProd_eq_prod]
  refine H.prod_mem fun v _ => ?_
  rw [b.get_clip]
  split
  · rename_i hv
    rcases v with ⟨_|p,v⟩
    · exact (hv ⟨v,rfl⟩).elim
    · exact hy p v
  · rw [map_one]; exact H.one_mem

variable {S : Set Nat.Primes} {P : ∀ p : Nat.Primes, Spot E (some p) → Prop}
    {t : Flight F E}

lemma bridge_aux (aux : t.Aux S P)
    (H : Subgroup (Ade E)ˣ) (hc : IsClosed (H : Set (Ade E)ˣ))
    (diag : ∀ x : Eˣ, Ade.diagU x ∈ H)
    (good : ∀ p ∈ S, ∀ (v : Spot E (some p)) (z : v.Fˣ),
      ‖(z:v.F)‖ = 1 → v.place.postU z ∈ H)
    (bad : ∀ p ∉ S, ∀ v : Spot E (some p),
      ∀ᶠ z in 𝓝 1, v.place.postU z ∈ H) :
    ∃ p ∈ S, ∃ w : Spot E (some p), P p w ∧ t.Split (w.under t.i) ∧
      ∃ x : ∀ v : Spot E none, v.Fˣ, (∏ v : Spot E none, v.place.postU (x v)) * w.P ∈ H := by
  let s p := {y | p ∉ S → ∀ v : Spot E (some p), ∀ z : v.Fˣ,
    (z:v.F) = v.read y → v.place.postU z ∈ H}
  have m p : s p ∈ 𝓝 1 := by
    apply eventually_all.mpr; intro hp
    apply eventually_all.mpr; intro v
    have n := bad p hp v
    rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap,eventually_comap] at n
    exact (show Tendsto v.read (𝓝 1) (𝓝 1) by simpa using v.continuous_read.tendsto 1).eventually n
  obtain ⟨p,hp,w,pw,sp,α,π,out,near⟩ := aux s m
  have nz : α ≠ 0 := fun e => w.norm_p_pos.ne' (by rw [← π,e,map_zero,norm_zero])
  let a := Units.mk0 α nz
  let y := Ade.diagU a / w.P
  have loc q (v : Spot E (some q)) : v.place.postU (v.place.readU y) ∈ H := by
    have val : (v.place.readU (Ade.diagU a) : v.F) = v.diag α := v.place.read_diag α
    rcases eq_or_ne v.place w.place with e|e
    · have qp : q = p := Option.some.inj (congrArg Place.row e)
      subst q
      have vw : v = w := by simpa [Spot.place] using e
      subst v
      apply good p hp w
      have pi : w.place.readU w.P = w.pi := Units.ext (w.place.read_post w.pi.val)
      unfold y
      rw [map_div,pi, Units.val_div_eq_div_val, norm_div, val, π]
      simpa using div_self w.norm_p_pos.ne'
    · have ew : v.place.readU w.P = 1 := Units.ext (Place.read_post_of_ne e w.pi.val)
      unfold y
      rw [map_div,ew,div_one]
      by_cases hq : q ∈ S
      · apply good q hq v
        rw [val]; exact out q v e
      · exact near q hq hq v _ (by rwa [Spot.read_diag])
  refine ⟨p,hp,w,pw,sp,fun v => v.place.readU y,?_⟩
  convert H.div_mem (diag a) (globalize H hc y loc) using 1
  dsimp only [y]
  rw [div_div_eq_mul_div,mul_comm (Ade.diagU a),mul_div_assoc,div_div_cancel]

lemma cplx_pow (v : Spot F none) (d : v.deg = 2) (z : v.Fˣ) (n : ℕ) (hn : n ≠ 0) :
    ∃ y, y ^ n = z := by
  let e := v.cplx d
  obtain ⟨y,eq⟩ := complex_power n hn (Units.map e.toMonoidHom z)
  refine ⟨Units.map e.symm.toMonoidHom y,?_⟩
  rw [← map_pow,eq]
  exact Units.ext (e.symm_apply_apply _)

lemma arch_pow (v : Spot F none) (z : v.Fˣ) (sq : IsSquare (z:v.F)) (n : ℕ) (hn : n ≠ 0) :
    ∃ y, y ^ n = z := by
  rcases v.arch_cases with d|d
  · let e := v.real d
    let x := Units.map e.toMonoidHom z
    obtain ⟨y,eq⟩ := real_power n hn x (lt_of_le_of_ne (sq.map e).nonneg x.ne_zero.symm)
    refine ⟨Units.map e.symm.toMonoidHom y,?_⟩
    rw [← map_pow,eq]
    exact Units.ext (e.symm_apply_apply _)
  · exact cplx_pow v d z n hn

lemma send_order (t : Flight F E) {r} (w : Spot E r) (z : w.Fˣ) :
    t.NAU (w.place.postU z) = (w.under t.i).place.postU (t.NSpotU rfl z) :=
  Units.ext (Ade.normMap_spot _ rfl (z:w.F))

lemma synchronize (aux : t.Aux S P) (ac : AllComplex E)
    (goodF : ∀ p ∈ S, Good F p) (goodE : ∀ p ∈ S, Good E p)
    (wE : Windows E) (wF : Windows F) :
    ∃ p ∈ S, ∃ w : Spot E (some p), P p w ∧ t.Split (w.under t.i) ∧
      ∃ b : Chimes (Spot E none), b.response ≠ 0 ∧
        b.Mutes S wE univ id w ∧
        b.Mutes S wF (range t.NAU) (Spot.under t.i) (w.under t.i) := by
  let H := rest S wE ⊓ (rest S wF).comap t.NAU
  have c := Units.continuous_map (Ade.continuous_normMap t.i)
  have cl : IsClosed (H : Set (Ade E)ˣ) :=
    (rest_closed S wE).inter ((rest_closed S wF).preimage c)
  have diag x : Ade.diagU x ∈ H := by
    refine ⟨rest_diag _ _ _,?_⟩
    change t.NAU _ ∈ rest S wF
    rw [show t.NAU (Ade.diagU x) = Ade.diagU (t.NU x) from
      Units.ext (Ade.normMap_diag _ _)]
    exact rest_diag ..
  have gd p (hp : p ∈ S) (v : Spot E (some p)) (z : v.Fˣ) (hz : ‖(z:v.F)‖ = 1) :
      v.place.postU z ∈ H := by
    refine ⟨rest_good _ _ hp v z hz, ?_⟩
    change t.NAU _ ∈ rest S wF
    rw [send_order]
    refine rest_good S wF hp _ _ ((t.norm_NSpot rfl (z:v.F)).trans ?_)
    rw [hz, one_pow]
  have bd p (hp : p ∉ S) (v : Spot E (some p)) :
      ∀ᶠ z in 𝓝 1, v.place.postU z ∈ H := by
    have n : Tendsto (t.NSpotU (w:=v) rfl) (𝓝 1) (𝓝 1) :=
      map_one (t.NSpotU (w:=v) rfl) ▸
        (Units.continuous_map (Spot.continuous_normMap t.i rfl)).tendsto 1
    filter_upwards [rest_bad S wE hp v, n.eventually (rest_bad S wF hp (v.under t.i))]
      with z he hf
    refine ⟨he, ?_⟩
    change t.NAU _ ∈ rest S wF
    rwa [send_order]
  obtain ⟨p,hp,w,pw,sp,x,hx⟩ := bridge_aux aux H cl diag gd bd
  have sq v : IsSquare (x v) := by
    obtain ⟨y,e⟩ := cplx_pow v (ac v) (x v) 2 (by decide)
    exact ⟨y, by rw [← e, pow_two]⟩
  have pe : t.NAU w.P = (w.under t.i).P := by
    rw [t.NAU_P rfl]; simp [Flight.stretch, sp]
  obtain ⟨b,nz,k⟩ := exists_killer (fun v : Spot E none => logSize (v.place.postU (x v)))
  refine ⟨p,hp,w,pw,sp,b,nz,k.mutes (goodE p hp) trivial (by simp) x sq (fun _ => rfl) hx.1,
    k.mutes (goodF p hp) ⟨_,pe⟩ ?_ (fun v => t.NSpotU rfl (x v))
      (fun v => (sq v).map _) ?_ ?_⟩
  · intro v z hz
    obtain ⟨y,e⟩ := arch_pow (v.under t.i) z hz _ t.prime.ne_zero
    rw [← e,map_pow]
    exact ⟨_, t.NAU_map _⟩
  · intro v
    rw [← send_order]
    exact congrArg Real.log (Ade.normMap_mass _ _).symm
  · have h := hx.2
    change t.NAU _ ∈ rest S wF at h
    rw [map_mul,map_prod,pe] at h
    simpa only [send_order] using h

end Chimes
end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Symphony -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT


namespace Arch

theorem law : Law where
  match_nonsplit := match_nonsplit
  annihilate _ ac _ _ gf ge _ aux := Chimes.synchronize aux ac gf ge

end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Rotor -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    (t : Flight K L)

def motor : Deck L := { t.σ with commutes' := fun _ => by simp }
lemma motor_apply (x : L) : motor t x = t.job x := by rfl

lemma motor_pow (j : ℕ) : asHom (motor t ^ j) = t.deck j := by
  induction j with
  | zero => rw [pow_zero, t.deck_zero]; rfl
  | succ j ih => rw [pow_succ,t.deck_add,t.deck_one,←ih]; rfl

lemma motor_order : orderOf (motor t) = t.d := by
  have : Fact t.d.Prime := ⟨t.prime⟩
  refine orderOf_eq_prime (AlgEquiv.ext fun x => ?_) (fun e => ?_)
  · change asHom _ x = _
    rw [motor_pow,t.deck_d]; rfl
  · have a : t.σ = 1 := RingEquiv.ext (fun x => congrArg (fun g : Deck L => g x) e)
    exact t.prime.ne_one (by rw [← t.order, a, orderOf_one])

def rotor := Subgroup.zpowers (motor t)
lemma motor_mem : motor t ∈ rotor t := Subgroup.mem_zpowers _
lemma rotor_card : Nat.card (rotor t) = t.d := (Nat.card_zpowers _).trans (motor_order t)

def turn (j : ℕ) : rotor t := ⟨_, pow_mem (motor_mem t) j⟩
lemma turn_bijective : Function.Bijective (fun j : Fin t.d => turn t j.val) := by
  let := Fintype.ofFinite (rotor t)
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun i j h => Fin.ext ?_, by rw [Fintype.card_fin,Fintype.card_eq_nat_card,rotor_card]⟩
  have e : motor t ^ i.val = motor t ^ j.val := congrArg Subtype.val h
  rwa [pow_inj_mod,motor_order,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at e

lemma motor_rep {g} (h : g ∈ rotor t) : ∃ j : ℕ, motor t ^ j = g := by
  obtain ⟨j,e⟩ := (turn_bijective t).surjective ⟨g,h⟩
  exact ⟨j.val,congrArg Subtype.val e⟩

lemma rotor_cover : Cover t.i (rotor t) where
  fix g hg x := by
    obtain ⟨j,rfl⟩ := motor_rep t hg
    change asHom _ _ = _
    rw [motor_pow,t.deck_i]
  trans h := by
    obtain ⟨j, _, e⟩ := t.comp_trans h
    refine ⟨_, (rotor t).inv_mem (pow_mem (motor_mem t) j), ?_⟩
    rw [rig_inv,motor_pow,e]


lemma report (b : Emb L) {G : Type*} [Group G] (π : G →* GQ)
    (h : ∀ g, π g ∈ (b.comp t.i).den) :
    ∃ q : G →* rotor t, ∀ g, q g = 1 ↔ π g ∈ b.den := by
  choose f m r using fun g => ((b.cover_iff ..).mp (rotor_cover t) _).mp (h g)
  let q : G →* rotor t :=
    { toFun := fun g => ⟨_, m g⟩
      map_one' := Subtype.ext ((r _).unique (by rw [map_one]; exact .one))
      map_mul' := fun g k => Subtype.ext ((r _).unique (by rw [map_mul]; exact (r g).mul (r k))) }
  exact ⟨q,fun g => Subtype.ext_iff.trans (r g).ker⟩
end OAI.NumberTheory.RankCircuits.LT.CFT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Wind.Head -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

abbrev Parcel := Finset Nat.Primes
abbrev Ide (K : Type) [Field K] [NumberField K] := (Ade K)ˣ

variable {K : Type} [Field K] [NumberField K]

def runs (S : Parcel) : Set Row :=
  { r | match r with | none => True | some p => p ∈ S }

lemma runs_some {S : Parcel} {p : Nat.Primes} : some p ∈ runs S ↔ p ∈ S := Iff.rfl
lemma runs_none {S : Parcel} : none ∈ runs S := trivial

abbrev Trunk (S : Parcel) (K : Type) [Field K] [NumberField K] :=
  (r : runs S) → (B K r.1)ˣ

def trunk (S : Parcel) : Ide K →* Trunk S K :=
  MonoidHom.pi (fun r => Ade.getU r.1)


def head (S : Parcel) : Filter (Ide K) :=
  comap (trunk S) (𝓝 1)

variable {S : Parcel}

lemma tendsto_head {ι : Type*} {l : Filter ι} {f : ι → Ide K} :
    Tendsto f l (head S) ↔
      ∀ r ∈ runs S, Tendsto (fun i => Ade.getU r (f i)) l (𝓝 1) := by
  rw [head, tendsto_comap_iff, tendsto_pi_nhds]
  exact Subtype.forall

lemma head_get {r} (hr : r ∈ runs S) :
    Tendsto (Ade.getU r) (head (K := K) S) (𝓝 1) :=
  tendsto_head.mp tendsto_id _ hr

lemma head_none :
    Tendsto (Ade.getU none) (head (K := K) S) (𝓝 1) :=
  head_get runs_none

lemma head_some {p} (hp : p ∈ S) :
    Tendsto (Ade.getU (some p)) (head (K := K) S) (𝓝 1) :=
  head_get hp

lemma nhds_head : 𝓝 1 ≤ head (K := K) S := by
  rw [← tendsto_id', tendsto_head]
  intro r _
  simpa only [map_one, id_eq] using
    (show Continuous (Ade.getU r (K := K)) from Units.continuous_map
      (Ade.continuous_get r)).tendsto 1

lemma head_anti : Antitone (head (K := K)) := by
  intro S T h
  rw [← tendsto_id', tendsto_head]
  rintro (_|p) hp
  · exact head_none
  · exact head_some (h hp)

lemma tip_mul {ι : Type*} {l : Filter ι} {f g : ι → Ide K}
    (hf : Tendsto f l (head S)) (hg : Tendsto g l (head S)) :
    Tendsto (fun i => f i * g i) l (head S) :=
  tendsto_head.mpr (fun r hr => by
    simpa only [map_mul, mul_one] using
      (tendsto_head.mp hf r hr).mul (tendsto_head.mp hg r hr))

lemma tip_div {ι : Type*} {l : Filter ι} {f g : ι → Ide K}
    (hf : Tendsto f l (head S)) (hg : Tendsto g l (head S)) :
    Tendsto (fun i => f i / g i) l (head S) := by
  simp_rw [tendsto_head, map_div] at *
  exact fun r hr => by simpa only [div_one] using (hf r hr).div' (hg r hr)

lemma trunk_P {p} (hp : p ∉ S) (v : Spot K (some p)) :
    trunk S v.P = 1 := by
  funext r
  have ne : r.val ≠ some p := fun e => hp (runs_some.mp (e ▸ r.prop))
  exact Units.ext (Ade.post_apply_of_ne ne _)

lemma tip {P : Ide K → Prop} (h : ∀ᶠ x in head S, P x)
    {x} (hx : trunk S x = 1) : P x := by
  obtain ⟨_,hu,hu'⟩ := h
  exact hu' (by simpa [hx] using mem_of_mem_nhds hu)

lemma tip_adj {P : Ide K → Prop} (h : ∀ᶠ x in head S, P x) :
    ∀ᶠ x in head S, ∀ y, trunk S y = 1 → P (x / y) := by
  obtain ⟨u,hu,hu'⟩ := h
  refine ⟨u,hu, fun x hx y hy => hu' ?_⟩
  simpa only [Set.mem_preimage, map_div, hy, div_one]


class Gust : Prop where
  dense {K : Type} [Field K] [NumberField K] (S : Parcel) :
    DenseRange (fun x : Kˣ => trunk S (Ade.diagU x))

variable [Gust]

lemma adjust {P : Ide K → Prop} (h : ∀ᶠ x in head S, P x)
    (x : Ide K) : ∃ a, P (x * Ade.diagU a) := by
  obtain ⟨u,hu,hu'⟩ := h
  let t := trunk S x
  have h : ∀ᶠ z in 𝓝 t⁻¹, t * z ∈ u :=
    tendsto_const_nhds.mul tendsto_id (by simpa)
  obtain ⟨_, h, a, rfl⟩ := mem_closure_iff_nhds.mp (Gust.dense S t⁻¹) _ h
  exact ⟨a, hu' (by simpa using h)⟩


lemma correct {A : Type*} [CommMonoid A] (f : Ide K →* A)
    (near : ∀ᶠ a in comap Ade.diagU (head S), f (Ade.diagU a) = 1) :
    ∃ θ : Ide K →* A,
      (∀ a, θ (Ade.diagU a) = 1) ∧
      (∀ᶠ x in head S, θ x = f x) ∧
      Set.range θ ⊆ Set.range f := by
  obtain ⟨u, hu, kill⟩ := near
  obtain ⟨w, hw, b, hb, h⟩ := mem_prod_iff.mp (tip_div tendsto_fst tendsto_snd hu)
  obtain ⟨c,hc,d,hd,g⟩ := mem_prod_iff.mp (tip_mul tendsto_fst tendsto_snd hw)
  choose a ha using adjust (eventually_mem_set.mpr (inter_mem hb (inter_mem hc hd)))
  let θ (x : Ide K) := f (x * Ade.diagU (a x))
  have eq (x : Ide K) (z : Kˣ) (hz : x * Ade.diagU z ∈ w) :
      θ x = f (x * Ade.diagU z) := by
    have j : (x * Ade.diagU z) / (x * Ade.diagU (a x)) ∈ u :=
      h (a:=(_, _)) ⟨hz,(ha x).1⟩
    rw [mul_div_mul_left_eq_div, ← map_div] at j
    have s : f (Ade.diagU (z / a x)) = 1 := kill j
    unfold θ
    rw [← mul_one (f _), ← s, ← map_mul, map_div, mul_assoc,
      mul_div_cancel]
  have prin (y) : θ (Ade.diagU y) = 1 := by
    rw [eq _ y⁻¹, map_inv, mul_inv_cancel, map_one]
    simpa only [map_inv, mul_inv_cancel] using mem_of_mem_nhds (nhds_head hw)
  have mul (x y) : θ (x*y) = θ x * θ y := by
    rw [eq _ (a x * a y), map_mul Ade.diagU, mul_mul_mul_comm]
    · exact map_mul ..
    · rw [map_mul, mul_mul_mul_comm]
      exact g (a:=(_,_)) ⟨(ha x).2.1,(ha y).2.2⟩
  refine ⟨⟨⟨θ, by simpa using prin 1⟩, mul⟩, prin, ?_, ?_⟩
  · filter_upwards [hw] with x hx
    simpa using eq x 1 (by simpa)
  · rintro _ ⟨x,rfl⟩; exact ⟨_,rfl⟩
end OAI.NumberTheory.RankCircuits.LT.CFT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Prime -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

namespace Spot

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} (v : Spot K (some p))

def prime : V K := Seed.post p v.rep

@[simp] lemma prime_of (p : Nat.Primes) (a : Emb K) :
    (of (some p) a).prime = Seed.post p a :=
  ((post_spec p).fiber ..).mpr (of_eq.mp (of_rep (of (some p) a)))

@[simp] lemma prime_p : v.prime.p = p := post_p ..

lemma prime_injective :
    Function.Injective (prime (K := K) (p := p)) := by
  intro v w h
  rw [← v.of_rep, ← w.of_rep]
  exact of_eq.mpr (((post_spec p).fiber ..).mp h)

lemma prime_onto {v : V K} (hv : v.p = p) :
    ∃ w : Spot K (some p), w.prime = v := by
  obtain ⟨a, rfl⟩ := Seed.send hv
  exact ⟨_, prime_of ..⟩

lemma deg_prime : v.deg = v.prime.e * v.prime.f := by
  rw [← (post_spec p).count _ v.prime_p, deg, ← Set.ncard_coe_finset]
  congr 1
  ext a
  simp only [Finset.mem_coe, mem_fiber, Set.mem_ofPred_eq, ← prime_of]
  exact prime_injective.eq_iff.symm

lemma prime_norm {x : K} (hx : x ≠ 0) :
    ‖v.diag x‖ = v.prime.digit ^ v.prime.ord x := by
  rw [← norm_embed, embed_diag]
  exact post_norm p v.rep hx

end Spot
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Wind.Bill -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

lemma all_v {P : V K → Prop}
    (h : ∀ p, ∀ v : Spot K (some p), P v.prime) (v) : P v := by
  obtain ⟨w,e⟩ := Spot.prime_onto (v:=v) rfl
  exact e ▸ h _ w

lemma div_ext {x y : D K}
    (h : ∀ p, ∀ v : Spot K (some p), x v.prime = y v.prime) : x = y :=
  Finsupp.ext (all_v h)

variable {p : Nat.Primes} (v : Spot K (some p)) (x : Ide K)

lemma norm_digit {z : v.F} (hz : z ≠ 0) :
    ∃ j : ℤ, ‖z‖ = v.prime.digit ^ j := by
  obtain ⟨y,h⟩ := v.dense.exists_dist_lt z (norm_pos_iff.mpr hz)
  rw [← dist_zero_left] at h
  have eq := IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ _ _ (ne_of_gt h)
  rw [max_eq_left h.le, dist_zero_left, dist_zero_left] at eq
  have hy : y ≠ 0 := fun e => by simpa [e, hz] using eq.symm
  rw [← eq]
  exact ⟨_, v.prime_norm hy⟩

def fee : ℝ := ‖v.place.read x.val‖

lemma fee_def : fee v x = ‖v.place.read x.val‖ := rfl
lemma fee_unit : fee v x = ‖(v.place.readU x).val‖ := rfl
lemma fee_pos : 0 < fee v x := by rw [fee_unit]; exact norm_pos_iff.mpr (Units.ne_zero _)

lemma fee_inv : fee v x⁻¹ = (fee v x)⁻¹ := by
  rw [fee_unit, map_inv, Units.val_inv_eq_inv_val, norm_inv]; rfl

lemma fee_pair :
    (x.val (some p) ∈ B.int K (some p) ∧ x⁻¹.val (some p) ∈ B.int K (some p)) ↔
      ∀ v : Spot K (some p), fee v x = 1 := by
  simp only [B.int_iff, Spot.mem_int, ← forall_and]
  refine forall_congr' fun v => ?_
  change (fee v x ≤ 1 ∧ fee v x⁻¹ ≤ 1) ↔ _
  rw [fee_inv, inv_le_one₀ (fee_pos ..), le_antisymm_iff]

private lemma fee_ord : ∃ D : D K,
    ∀ p, ∀ v : Spot K (some p), fee v x = v.prime.digit ^ D v.prime := by
  have aux : ∀ w : V K, ∃ j : ℤ,
      ∀ p, ∀ v : Spot K (some p), v.prime = w → fee v x = v.prime.digit ^ j := by
    refine all_v fun p v => ?_
    obtain ⟨j,h⟩ := norm_digit v (v.place.readU x).ne_zero
    refine ⟨j, fun q u e => ?_⟩
    obtain rfl : q = p := by rw [← u.prime_p, e, v.prime_p]
    cases Spot.prime_injective e
    exact h
  choose j hj using aux
  obtain ⟨S,s⟩ := off_finset (cofinite_row.mp (x.val.late.and x⁻¹.val.late))
  refine ⟨Finsupp.ofSupportFinite j ((overP K S).finite_toSet.subset ?_),
    fun p v => hj _ p v rfl⟩
  refine all_v fun p v hv => mem_over.mpr ?_
  rw [v.prime_p]
  by_contra hh
  apply hv
  refine v.prime.digit_anti.injective ?_
  rw [zpow_zero, ← hj _ p v rfl]
  exact (fee_pair x).mp (s _ hh) v

def bill : D K := (fee_ord x).choose

lemma bill_digit : fee v x = v.prime.digit ^ bill x v.prime :=
  (fee_ord x).choose_spec _ _

lemma bill_zero : bill x v.prime = 0 ↔ fee v x = 1 := by
  rw [bill_digit, ← zpow_zero v.prime.digit]
  exact v.prime.digit_anti.injective.eq_iff.symm

lemma bill_one : bill (1 : Ide K) = 0 :=
  div_ext (fun p v => (bill_zero v 1).mpr (by simp [fee_def]))

lemma bill_mul (y) : bill (x * y) = bill x + bill y := by
  refine div_ext fun p v => v.prime.digit_anti.injective ?_
  rw [Finsupp.add_apply, zpow_add₀ v.prime.digit_pos.ne',
    ← bill_digit, ← bill_digit, ← bill_digit]
  simp [fee_def, norm_mul]

lemma bill_div (y) : bill (x / y) = bill x - bill y := by
  rw [eq_sub_iff_add_eq, ← bill_mul, div_mul_cancel]

def tally : Additive (Ide K) →+ D K where
  toFun x := bill x.toMul
  map_zero' := bill_one
  map_add' _ _ := bill_mul ..

lemma bill_diag (a : Kˣ) : bill (Ade.diagU a) = divisor (a : K) := by
  refine div_ext fun p v => v.prime.digit_anti.injective ?_
  rw [← bill_digit]
  change ‖v.place.read (Ade.diag (a : K))‖ = _
  rw [Place.read_diag]
  exact v.prime_norm a.ne_zero

lemma bill_arch (y : (B K none)ˣ) : bill (Ade.postU none y) = 0 := by
  refine div_ext fun p v => (bill_zero v _).mpr ?_
  change ‖v.read (Ade.post none y.val (some p))‖ = 1
  rw [Ade.post_apply_of_ne (by simp), map_one, norm_one]

lemma digit_p (h : Glassy K p) : v.prime.digit = (p.val : ℝ)⁻¹ := by
  simpa [h.e _ v.prime_p] using v.prime.digit_e

lemma glass_deg (h : Glassy K p) : v.deg = v.prime.f := by
  rw [v.deg_prime, h.e _ v.prime_p, one_mul]

lemma bill_P (h : Glassy K p) : bill v.P = v.prime.atom := by
  refine div_ext fun q w => w.prime.digit_anti.injective ?_
  rw [← bill_digit, V.atom_apply]
  change ‖w.place.read (v.place.post v.pi.val)‖ = _
  split
  · rename_i e
    obtain rfl : p=q := by rw [← v.prime_p, e, w.prime_p]
    cases Spot.prime_injective e
    rw [Place.read_post, zpow_one, digit_p _ h, Spot.coe_pi,
      ← map_natCast (algebraMap ℚ_[p] v.F), norm_algebraMap', Padic.norm_p]
  · rw [Place.read_post_of_ne, norm_one, zpow_zero]
    intro e
    have : q = p := by simpa using congrArg Place.row e
    subst q
    cases e
    contradiction
end OAI.NumberTheory.RankCircuits.LT.CFT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Wind.Gale -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

lemma bill_zero_rows {x : Ide K} :
    bill x = 0 ↔ ∀ r, x.val r ∈ B.int K r ∧ x⁻¹.val r ∈ B.int K r := by
  constructor
  · rintro h (_|p)
    · simp
    exact (fee_pair _).mpr fun v => (bill_zero ..).mp (by rw [h]; rfl)
  · exact fun h => div_ext fun p v =>
      (bill_zero ..).mpr ((fee_pair _).mp (h (some p)) v)

private lemma inv_tip {A : Type} [Group A] [TopologicalSpace A] [ContinuousInv A] :
    Tendsto Inv.inv (𝓝 (1 : A)) (𝓝 1) := by simpa using continuous_inv.tendsto (1 : A)

lemma bill_flat : ∀ᶠ x : Ide K in 𝓝 1, bill x = 0 := by
  have v : ∀ᶠ x : Ide K in 𝓝 1, ∀ r, x.val r ∈ B.int K r :=
    (Units.continuous_val.tendsto (1 : Ide K))
      ((Ade.open_box (K := K) (fun r => B.int K r) (fun _ => B.int_open) (by simp)).mem_nhds
        (fun r => by simp))
  filter_upwards [v, (inv_tip.eventually v)] with x hx hy
  exact bill_zero_rows.mpr fun r => ⟨hx r, hy r⟩

lemma calm {S : Parcel} :
    ∀ᶠ x : Ide K in head S, Away (overP K S) (bill x) := by
  refine (eventually_all_finset _).mpr ?_
  refine all_v (fun p v hv => ?_)
  have hp : p ∈ S := by simpa using hv
  let U := (B.int K (some p) : Set (B K (some p)))
  have uu : ∀ᶠ y : (B K (some p))ˣ in 𝓝 1, y.val ∈ U :=
    (Units.continuous_val.tendsto _) (B.int_open.mem_nhds (one_mem _))
  filter_upwards [(head_some hp).eventually (uu.and (inv_tip.eventually uu))]
    with x hx
  exact (bill_zero ..).mpr ((fee_pair _).mp ⟨hx.1, hx.2⟩ v)

lemma gale_le :
    (⨅ S, head (K:=K) S) ⊓ 𝓟 {x | bill x = 0} ≤ 𝓝 1 := by
  let l := (⨅ S, head (K:=K) S) ⊓ 𝓟 {x | bill x = 0}
  have row (r) : Tendsto (Ade.getU r) l (𝓝 1) := by
    obtain ⟨S,h⟩ : ∃ S, r ∈ runs S := by
      cases r with
      | none => exact ⟨∅, runs_none⟩
      | some p => exact ⟨{p}, runs_some.mpr (by simp)⟩
    exact (head_get h).mono_left (inf_le_left.trans (iInf_le _ _))
  have tail := tendsto_fst (f:=l) (g:=cofinite (α:=Row)) |>.eventually
    (le_principal_iff.mp inf_le_right)
  rw [← tendsto_id', Units.isEmbedding_embedProduct.tendsto_nhds_iff]
  refine Tendsto.prodMk_nhds ?_ ?_
  · refine Ade.tendsto.mpr ⟨fun r => ?_, tail.mono fun _ h => (bill_zero_rows.mp h _).1⟩
    rw [show (Units.val (1 : Ide K)).ap r = 1 by simp]
    exact (Units.continuous_val.tendsto _).comp (row r)
  · refine (MulOpposite.continuous_op.tendsto _).comp
      (f:= fun x : Ide K => x⁻¹.val) ?_
    refine Ade.tendsto.mpr ⟨fun r => ?_, tail.mono fun _ h => (bill_zero_rows.mp h _).2⟩
    rw [show (Units.val ((1 : Ide K)⁻¹)).ap r = 1 by simp]
    exact (Units.continuous_val.tendsto _).comp (inv_tip.comp (row r))

lemma gale {P : Ide K → Prop} (h : ∀ᶠ x in 𝓝 1, P x) :
    ∀ᶠ S in atTop, ∀ᶠ x in head S, bill x = 0 → P x := by
  obtain ⟨S,hS⟩ := (mem_iInf_of_directed head_anti.directed_ge _).mp
    (mem_inf_principal.mp (gale_le h))
  exact (eventually_ge_atTop S).mono fun _ e => head_anti e hS

lemma dodge {P : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, P p) :
    ∀ᶠ S : Parcel in atTop, ∀ p ∉ S, P p := by
  obtain ⟨S,hS⟩ := off_finset h
  exact (eventually_ge_atTop S).mono fun _ e _ hp => hS _ (fun m => hp (e m))

lemma late_clear (K : Type) [Field K] [NumberField K] :
    ∀ᶠ S in atTop, ClearSky K S :=
  dodge (glassy K)
end OAI.NumberTheory.RankCircuits.LT.CFT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.BillNorm -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    (t : Flight K L)
    {S : Parcel}

lemma bill_map (c : ClearSky L S) (f : K →+* L) (x : Ide K) :
    lay S (bill (Ade.mapU f x)) = fly f (lay S (bill x)) := by
  rw [fly_lay]
  refine Subtype.ext (div_ext fun p w => ?_)
  rw [lay_val,lay_val,cut_apply,cut_apply]
  split
  · rfl
  · rename_i hp
    have g := c p (by simpa using hp)
    let v := w.under f
    have e : w.prime.below f = v.prime := by
      obtain ⟨a,rfl⟩ := Spot.of_surjective w
      simp [v,below_post]
    rw [hoist_apply,e]
    refine w.prime.digit_anti.injective ?_
    rw [← bill_digit, digit_p w g, ← digit_p v (g.below f), ← bill_digit]
    change ‖w.read ((Ade.map f x.val) (some p))‖ = _
    rw [Ade.map_apply, Spot.norm_read_map f rfl]
    rfl

lemma sweep_range {A : Type*} [AddCommGroup A] (r : Dance (Deck L) A) (x : A) :
    r.sweep (rotor t) x = ∑ j ∈ Finset.range t.d, r (motor t ^ j) x := by
  let := Fintype.ofFinite (rotor t)
  rw [Dance.sweep_apply,Finset.sum_range]
  exact (Fintype.sum_bijective _ (turn_bijective t) _ _ (fun _ => rfl)).symm

lemma norm_tail (c : ClearSky L S) (x : Ide L) :
    fly t.i (lay S (bill (t.NAU x))) =
      tracks.sweep (rotor t) (lay S (bill x)) := by
  have e : Ade.mapU t.i (t.NAU x) =
      ∏ j ∈ Finset.range t.d, Ade.mapU (t.deck j) x := by
    refine Units.ext ?_
    change Ade.map t.i (t.NA x.val) = (Units.coeHom _) _
    rw [t.i_NA,map_prod]
    simp_rw [← t.deckA]
    rfl
  rw [← bill_map c,sweep_range]
  change lay S (tally (Additive.ofMul (Ade.mapU t.i (t.NAU x)))) = _
  rw [e,ofMul_prod,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tracks_fly,motor_pow]
  exact bill_map c _ x
end OAI.NumberTheory.RankCircuits.LT.CFT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Plate -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    (t : Flight K L)
    {S : Parcel} (b : Breath L S)

abbrev Plate := b.action.fixed (rotor t)
abbrev plus := b.action.plus (rotor t)
abbrev Scale := faces.Plus (rotor t)
abbrev Mark := b.action.Plus (rotor t) →+ Scale t

abbrev liftTok (x : Kˣ) := Token.lift t.i (Additive.ofMul x)

def plate (x : Kˣ) (hx : liftTok t x ∈ b.U) : Plate t b :=
  ⟨_, (rotor_cover t).secure b _ hx⟩

lemma plate_surj (z : Plate t b) : ∃ x h, plate t b x h = z := by
  have eq : t.σ z.val.val.raw = z.val.val.raw :=
    (motor_apply t _).symm.trans (congrArg (fun z : b.U => z.val.raw) (z.prop _ (motor_mem t)))
  obtain ⟨x,e⟩ := (t.fixed _).mp eq
  have h : x ≠ 0 := (map_ne_zero _).mp (e.symm ▸ z.val.val.ne)
  have j : liftTok t (Units.mk0 x h) = z.val.val := Token.ext e
  exact ⟨_, j.symm ▸ z.val.prop, Subtype.ext (Subtype.ext j)⟩

abbrev press (x : Kˣ) (hx : liftTok t x ∈ b.U) :=
  plus t b (plate t b x hx)

lemma press_all (z) : ∃ x h, press t b x h = z := by
  obtain ⟨w,rfl⟩ := b.action.plus_surj _ z
  obtain ⟨x,h,rfl⟩ := plate_surj t b w
  exact ⟨_,_,rfl⟩

lemma sweep_made (x : Kˣ)
    (e : ∃ y : b.U, (b.action.sweep (rotor t) y).val = liftTok t x) :
    ∃ y, t.NU y = x := by
  obtain ⟨y,e⟩ := e
  let f : b.U →+ Additive Lˣ := b.U.subtype
  refine ⟨y.val.toMul, Units.ext (t.i.injective ?_)⟩
  change t.i (t.N y.val.raw) = (liftTok t x).raw
  have sum_raw (z : ℕ → b.U) :
      (∑ j ∈ Finset.range t.d, z j).val.raw = ∏ j ∈ Finset.range t.d, (z j).val.raw := by
    change Units.val (f _).toMul = _
    rw [map_sum,toMul_sum]
    exact map_prod (Units.coeHom _) _ _
  rw [← e,sweep_range,sum_raw,t.i_N]
  refine Finset.prod_congr rfl fun j _ => ?_
  change _ = asHom (motor t ^ j) _
  rw [motor_pow,t.deck_iterate]
  rfl

lemma mark_extend (s : Kˣ →* Multiplicative (Scale t)) (kill : ∀ y, s (t.NU y) = 1) :
    ∃ σ : Mark t b, ∀ x h, σ (press t b x h) = (s x).toAdd := by
  choose x hx e using press_all t b
  let f z := (s (x z)).toAdd
  have val (u) (m) : f (press t b u m) = (s u).toAdd := by
    let z := press t b u m
    have he : plus t b (plate t b (x z) (hx z) - plate t b u m) = 0 :=
      (map_sub ..).trans (sub_eq_zero.mpr (e z))
    obtain ⟨y,ey⟩ := (b.action.plus_zero ..).mp he
    obtain ⟨w,ew⟩ := sweep_made t b (x z / u) ⟨y,by
      rw [ey]; exact (map_sub (Token.lift t.i) (Additive.ofMul (x z)) (Additive.ofMul u)).symm⟩
    have eq := kill w
    rw [ew,map_div,div_eq_one] at eq
    exact congrArg Multiplicative.toAdd eq
  have add (u v) : f (u+v) = f u + f v := by
    let w := x u * x v
    have a : liftTok t w = liftTok t (x u) + liftTok t (x v) :=
      map_add (Token.lift t.i) _ _
    have m : liftTok t w ∈ b.U := a.symm ▸ add_mem (hx u) (hx v)
    have b' : press t b w m = u + v :=
      (congrArg (plus t b) (Subtype.ext (Subtype.ext a))).trans
        ((map_add (plus t b) (plate t b (x u) (hx u)) (plate t b (x v) (hx v))).trans
          (congrArg₂ _ (e u) (e v)))
    rw [← b',val]
    exact congrArg Multiplicative.toAdd (map_mul s _ _)
  exact ⟨⟨⟨f, by simpa using (add 0 0).symm⟩,add⟩,val⟩



def Flag : Prop :=
  ∃ s : (B K none)ˣ →* Multiplicative (Scale t),
    (∀ᶠ x in 𝓝 1, s x = 1) ∧
    (∀ y, s (t.NBU none y) = 1) ∧
    Function.Surjective s
end OAI.NumberTheory.RankCircuits.LT.CFT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Wind.Gen -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
    {S : Parcel}

lemma gen (H : Subgroup (Ide K))
    (m : ∀ p ∉ S, ∀ v : Spot K (some p), v.P ∈ H)
    (c : ClearSky K S) {J} (j : Away (overP K S) J) :
    ∃ y ∈ H, trunk S y = 1 ∧ bill y = J := by
  have h : J ∈ ((H ⊓ (trunk S).ker).toAddSubgroup.map tally) := by
    rw [← J.sum_single]
    refine sum_mem (all_v fun p v hv => ?_)
    have hp : p ∉ S := fun hp => Finsupp.mem_support_iff.mp hv (j _ (by simpa))
    rw [← D.atom_z]
    refine zsmul_mem ?_ _
    exact ⟨Additive.ofMul v.P, ⟨m p hp v, trunk_P hp v⟩, bill_P v (c p hp)⟩
  obtain ⟨y,h,e⟩ := h
  exact ⟨y.toMul,h.1,h.2,e⟩

lemma trunk_lift (c : ClearSky K S) {J} (j : Away (overP K S) J) :
    ∃ y, trunk S y = 1 ∧ bill y = J := by
  obtain ⟨y,_,h⟩ := gen ⊤ (by simp) c j
  exact ⟨y,h⟩

variable [Gust]

lemma sweep_all (H : Subgroup (Ide K))
    (nh : ∀ᶠ x in 𝓝 1, x ∈ H)
    (prin : ∀ a, Ade.diagU a ∈ H)
    (m : ∀ᶠ p in cofinite, ∀ v : Spot K (some p), v.P ∈ H)
    (x) : x ∈ H := by
  obtain ⟨S, n, c, q⟩ := ((gale nh).and ((late_clear K).and (dodge m))).exists
  obtain ⟨a,h,b⟩ := adjust ((tip_adj n).and calm) x
  obtain ⟨y,m,t,e⟩ := gen H q c b
  have hy := h y t (by rw [bill_div,e,sub_self])
  simpa using H.div_mem (H.mul_mem hy m) (prin a)


lemma stop {A : Type*} [Monoid A] (θ : Ide K →* A)
    (nh : ∀ᶠ x in 𝓝 1, θ x = 1)
    (prin : ∀ a, θ (Ade.diagU a) = 1)
    (m : ∀ᶠ p in cofinite, ∀ v : Spot K (some p), θ v.P = 1)
    (x) : θ x = 1 := sweep_all θ.ker nh prin m x

omit [Gust] in
lemma cold {A : Type*} [Monoid A] [TopologicalSpace A] [T1Space A] (θ : Ide K →* A)
    (cont : Continuous θ) (fin : (Set.range θ).Finite) :
    ∀ᶠ x in 𝓝 1, θ x = 1 := by
  filter_upwards [(cont.tendsto 1).eventually (eventually_mem_set.mpr
    ((fin.sdiff (t:={1})).isClosed.isOpen_compl.mem_nhds (by simp)))] with x hx
  exact of_not_not (fun e => hx ⟨Set.mem_range_self _, e⟩)
end OAI.NumberTheory.RankCircuits.LT.CFT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Wind.Soft -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
    {S : Parcel}

lemma soft_iff {x : Kˣ} {d} :
    Soft S d ((x:K) - 1) ↔ ∀ p ∈ S,
      dist ((Ade.diagU x).val (some p)) 1 ≤ d := by
  change _ ↔ ∀ p ∈ S, dist ((Ade.diag (x:K)) (some p)) 1 ≤ d
  simp only [dist_eq_norm, Ade.diag_apply, B.norm_le_iff, B.sub_apply, B.diag_apply,
    B.one_apply, liftAir_some, Soft, map_sub, map_one]

lemma tip_soft {d} (hd : 0 < d) :
    ∀ᶠ x : Kˣ in comap Ade.diagU (head (K:=K) S), Soft S d ((x:K) - 1) := by
  simp only [soft_iff]
  refine (eventually_all_finset _).mpr fun p hp => ?_
  exact (((Units.continuous_val.tendsto _).comp (head_some hp)).comp tendsto_comap)
    (Metric.closedBall_mem_nhds _ hd)


lemma trim {U : Set (Ide K)} (h : U ∈ head S) :
    ∃ d > 0, ∀ x : Kˣ, Soft S d ((x:K)-1) →
      ∃ z, Ade.diagU x * Ade.postU none z ∈ U := by
  by_contra! bad
  obtain ⟨d, _,pos,lim⟩ := exists_seq_strictAnti_tendsto 0 (α := ℝ)
  choose x hx g using fun n => bad (d n) (pos n)
  let z d := (Ade.getU none (Ade.diagU (x d)))⁻¹
  have hh : Tendsto (fun n => Ade.diagU (x n) * Ade.postU none (z n)) atTop (head S) := by
    rw [tendsto_head]
    simp only [map_mul]
    rintro (_|p) hp
    · have eq (n) : Ade.getU none (Ade.postU none (z n)) = z n :=
        Units.ext (by simp [Ade.getU, Ade.postU])
      simpa only [eq,z,mul_inv_cancel] using tendsto_const_nhds
    · have eq (n) : Ade.getU (some p) (Ade.postU none (z n)) = 1 :=
        Units.ext (by simp [Ade.getU, Ade.postU, Ade.post_apply_of_ne (by simp : (some p : Row) ≠ none)])
      simp only [eq,mul_one]
      rw [Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff]
      exact tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _ => dist_nonneg) (fun n => soft_iff.mp (hx n) p hp) lim)
  obtain ⟨n,hn⟩ := (hh.eventually (eventually_mem_set.mpr h)).exists
  exact g n _ hn
end OAI.NumberTheory.RankCircuits.LT.CFT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Rim -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

open NumberField

variable {K : Type} [Field K] [NumberField K]

lemma allComplex_iff_tc :
    AllComplex K ↔ IsTotallyComplex K :=
  allComplex_iff.trans dark.symm

namespace Spot

private lemma rim_fiber (a b : Emb K) :
    InfinitePlace.mk a.air = InfinitePlace.mk b.air ↔ of none a = of none b := by
  rw [InfinitePlace.mk_eq_iff, ← Emb.air_conj,
    Emb.air.injective.eq_iff, Emb.air.injective.eq_iff, of_eq]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨Complex.conjAe, rfl⟩
  · rintro ⟨g,rfl⟩
    rcases galAir_arch g with rfl|rfl
    · left; simp
    · exact .inr rfl

def rim (v : Spot K none) : Rim K := InfinitePlace.mk v.rep.air

lemma rim_of (a : Emb K) :
    (of none a).rim = InfinitePlace.mk a.air :=
  (rim_fiber ..).mpr (of_rep _)

lemma rim_bijective :
    Function.Bijective (rim (K := K)) := by
  constructor
  · intro v w h
    simpa using (rim_fiber ..).mp h
  · intro v
    obtain ⟨a,e⟩ := Emb.air.surjective v.embedding
    exact ⟨of none a, by rw [rim_of,e,InfinitePlace.mk_embedding]⟩

lemma rim_under (v : Spot K none) (g : Deck K) :
    (v.under (g : K →+* K)).rim = rims g⁻¹ v.rim := by
  obtain ⟨a,rfl⟩ := of_surjective v
  rw [under_of,rim_of,rim_of]
  rfl
end Spot
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Wind.Law -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
    (a : Emb K)
    (χ : a.den →* ℂ)
    (cont : Continuous χ)
    (fin : (Set.range χ).Finite)

include cont fin

private lemma hum :
    ∃ H : Hum K, ∀ g : a.den, glow (H.val a g.1) = χ g := by
  have ev : ∀ᶠ g in 𝓝 1, χ g = 1 := by
    filter_upwards [(cont.tendsto 1).eventually
      ((fin.sdiff (t:={1})).isClosed.isOpen_compl.eventually_mem (by simp))]
      with g hg
    exact of_not_not (fun ne => hg ⟨Set.mem_range_self _,ne⟩)
  rw [nhds_subtype] at ev
  obtain ⟨U,n,b⟩ := ev
  have norm (g) : ‖χ g‖ = 1 := by
    have := fin.to_subtype
    obtain ⟨i,j,ne,h⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun i : ℕ => Set.rangeFactorization χ (g^i))
    have e : ‖χ g‖ ^ i = ‖χ g‖ ^ j := by
      rw [← norm_pow, ← norm_pow, ← map_pow, ← map_pow]
      exact congrArg (fun x => ‖x.val‖) h
    have pos : 0 < ‖χ g‖ := norm_pos_iff.mpr ((Group.isUnit g).map χ).ne_zero
    rcases lt_trichotomy ‖χ g‖ 1 with h|h|h
    · exact (ne ((pow_right_strictAnti₀ pos h).injective e)).elim
    · exact h
    · exact (ne ((pow_right_strictMono₀ h).injective e)).elim
  let v (g : GQ) : Phase := if h : g ∈ a.den then
    .ofMul ⟨χ ⟨g,h⟩,mem_sphere_zero_iff_norm.mpr (norm _)⟩ else 0
  have eq (g) (hg) : glow (v g) = χ ⟨g,hg⟩ := by rw [show v g = _ from dite_eq_left hg]; rfl
  obtain ⟨H,e⟩ := Hum.extend a v
    (fun g hg h hh => glow_injective (by rw [eq _ (a.den.mul_mem hg hh),
      glow_add, eq _ hg, eq _ hh, ← map_mul]; rfl))
    ((eventually_mem_set.mpr n).mono fun g m hg =>
      glow_eq_one.mp ((eq _ hg).trans (b m)))
  exact ⟨H,fun g => by rw [e _ g.prop]; exact eq _ _⟩

lemma law [Gust] [Ells] (tc : AllComplex K) :
    ∃ θ : Ide K →* ℂ,
      Continuous θ ∧ Set.range θ ⊆ Set.range χ ∧
      (∀ y, θ (Ade.diagU y) = 1) ∧
      ∀ᶠ p in cofinite, ∀ g : GQ,
        let v := Spot.of (some p) (g • a)
        ∃ h, θ v.P = χ ⟨g⁻¹ * fr p ^ v.deg * g, h⟩ := by
  have := allComplex_iff_tc.mp tc
  obtain ⟨H,e⟩ := hum a χ cont fin
  obtain ⟨S,hS,s⟩ := ((dodge H.usual).and
    (eventually_ge_atTop ({⟨2,Nat.prime_two⟩} : Parcel))).exists
  obtain ⟨n,r⟩ := (Ells.law (S:=S) ⟨_,s (Finset.mem_singleton_self _)⟩ hS).smooth
  obtain ⟨d,hd,m⟩ := near_of_soft (S:=S) (F:=deep (overP K S) n) (by simp)
  let f : Ide K →* ℂ :=
    { toFun := fun x => glow (H.tint (bill x))
      map_one' := by rw [bill_one,map_zero,glow_zero]
      map_mul' := fun x y => by rw [bill_mul,map_add,glow_add] }
  have fx (x) : f x = glow (H.tint (bill x)) := rfl
  obtain ⟨θ,prin,t,l⟩ := correct (S:=S) f (by
    filter_upwards [tip_soft hd] with y hy
    rw [fx,bill_diag,glow_eq_one]
    exact congrArg Subtype.val (r y (m _ hy)))
  refine ⟨θ, continuous_of_continuousAt_one _ ?_, l.trans ?_, prin, ?_⟩
  · rw [ContinuousAt,map_one]
    apply tendsto_const_nhds.congr'
    filter_upwards [t.filter_mono nhds_head, bill_flat] with x h b
    rw [h,fx,b,map_zero,glow_zero]
  · rintro _ ⟨x,rfl⟩
    obtain ⟨g,h,z⟩ := H.tint_mem (bill x) a
    exact ⟨⟨g,h⟩, by rw [fx, ← z]; exact (e ⟨g,h⟩).symm⟩
  · filter_upwards [fresh S] with p hp g
    let v := Spot.of (some p) (g • a)
    have vp : Seed.post p (g • a) = v.prime := (Spot.prime_of ..).symm
    have G := (hS p hp).glass
    have gm : fr p ^ v.deg ∈ (g • a).den := by
      rw [glass_deg v G, ← vp]; exact G.fixes _
    refine ⟨(a.den_smul ..).mp gm, ?_⟩
    rw [← e, tip t (trunk_P hp v), fx,bill_P v G,H.atom,
      H.ping_eq G _ vp, ← glass_deg v G, H.move g gm]
end OAI.NumberTheory.RankCircuits.LT.CFT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Scout -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

lemma prime_inj {A : Type*} [Group A] (h : (Nat.card A).Prime) :
    ∃ ι : A →* ℂ, Function.Injective ι := by
  have : Fact (Nat.card A).Prime := ⟨h⟩
  have : NeZero (Nat.card A) := ⟨h.ne_zero⟩
  let e := mulEquivOfPrimeCardEq (G:=A) rfl
    (Complex.isPrimitiveRoot_exp _ h.ne_zero).card_rootsOfUnity
  exact ⟨(Units.coeHom _).comp ((rootsOfUnity _ ℂ).subtype.comp e.toMonoidHom),
    fun _ _ h => e.injective (Subtype.ext (Units.ext h))⟩

variable {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    {M : Type} [Field M] [NumberField M]
    (t : Flight K L)
    (i : K →+* M)


lemma scanner [Gust] [Ells] (tc : AllComplex M) :
    ∃ (χ : Ide M →* ℂ) (s : rotor t → ℂ),
      (∀ᶠ x in 𝓝 1, χ x = 1) ∧
      (∀ a, χ (Ade.diagU a) = 1) ∧
      Set.range χ ⊆ Set.range s ∧
      ∀ᶠ p in cofinite, ∀ v : Spot M (some p),
        v.deg = 1 → χ v.P = 1 → t.Split (v.under i) := by
  let a : Emb M := Classical.arbitrary _
  obtain ⟨b,hb⟩ := (a.comp i).extend t.i
  obtain ⟨q,r⟩ := report t b a.den.subtype (by
    rw [hb]
    exact fun g => congrArg (fun a : Emb M => a.comp i) g.prop)
  obtain ⟨e,inje⟩ := prime_inj (A:=rotor t) (by rw [rotor_card]; exact t.prime)
  have sub : Set.range (e.comp q) ⊆ Set.range e := by rintro _ ⟨x,rfl⟩; exact ⟨q x,rfl⟩
  have fin := (Set.finite_range e).subset sub
  obtain ⟨χ,c,s,pr,f⟩ := law a (e.comp q) (by
    apply continuous_of_continuousAt_one
    rw [ContinuousAt,map_one]
    apply tendsto_const_nhds.congr'
    filter_upwards [(continuous_subtype_val.tendsto (1 : a.den)).eventually
      (b.den_open.eventually_mem (b.den.one_mem))] with g hg
    rw [MonoidHom.comp_apply,(r g).mpr hg,map_one]) fin tc
  refine ⟨χ,e,cold χ c (fin.subset s),pr,s.trans sub, ?_⟩
  filter_upwards [f,glassy L] with p fp gl v d h
  obtain ⟨g,eg⟩ := a.trans v.rep
  specialize fp g
  rw [show Spot.of (some p) (g • a) = v by rw [eg,v.of_rep]] at fp
  dsimp only at fp
  rw [d,h,pow_one] at fp
  obtain ⟨hg,eq⟩ := fp
  let w := Spot.of (some p) (g • b)
  have u : w.under t.i = v.under i := by
    rw [Spot.under_of,Emb.smul_comp,hb,← Emb.smul_comp,← Spot.under_of,eg,v.of_rep]
  have gw : fr p ∈ (g • b).den :=
    (b.den_smul ..).mpr ((r ⟨_,hg⟩).mp (inje (by rw [map_one]; exact eq.symm)))
  have one : w.deg = 1 := by
    rw [glass_deg w gl,Spot.prime_of]
    exact (gl.fixed _).mp gw
  by_contra ns
  rw [t.deg u, Flight.stretch, ite_eq_right ns, mul_eq_one] at one
  exact t.prime.ne_one one.2

lemma arch_connected (tc : AllComplex K) : ConnectedSpace (B K none)ˣ := by
  have conn (v : Spot K none) : ConnectedSpace v.Fˣ := by
    let e := v.cplx (tc v)
    refine Function.Surjective.connectedSpace
      (f:=Units.map e.symm.toRingHom.toMonoidHom) (fun x => ?_)
      (Units.continuous_map ?_)
    · exact ⟨Units.map e.toRingHom.toMonoidHom x,Units.ext (e.symm_apply_apply _)⟩
    · change Continuous e.symm
      rw [(v.cplx_isometry (tc v)).isEmbedding.continuous_iff]
      have : e ∘ e.symm = id := funext e.apply_symm_apply
      rw [this]; exact continuous_id
  let f (x : (v : Spot K none) → v.Fˣ) := ∏ v, Spot.postU v (x v)
  refine Function.Surjective.connectedSpace (f:=f) (fun y => ?_) ?_
  · refine ⟨fun v => v.readU y, Units.ext (B.ext_spot fun v => ?_)⟩
    unfold f
    change v.read ((Units.coeHom _) _) = _
    rw [map_prod,map_prod,Finset.prod_eq_single v]
    · exact v.read_post _
    · exact fun w _ h => Spot.read_post_of_ne h.symm _
    · simp
  · exact continuous_finsetProd _ (fun v _ =>
      (Units.continuous_map v.continuous_post).comp (continuous_apply v))

lemma arch_one (tc : AllComplex K) {A : Type*} [Monoid A] (θ : Ide K →* A)
    (nh : ∀ᶠ x in 𝓝 1, θ x = 1) (z : (B K none)ˣ) :
    θ (Ade.postU none z) = 1 := by
  have := arch_connected tc
  let H := (θ.comp (Ade.postU none)).ker
  have t : Continuous (Ade.postU none (K:=K)) := Units.continuous_map (Ade.continuous_post _)
  have u := t.tendsto 1
  rw [map_one] at u
  have op := H.isOpen_of_mem_nhds (u.eventually nh)
  have cl : IsClopen (H : Set (B K none)ˣ) := ⟨H.isClosed_of_isOpen op,op⟩
  have : z ∈ (H : Set (B K none)ˣ) := (cl.eq_univ ⟨_,H.one_mem⟩).symm ▸ trivial
  exact this
end OAI.NumberTheory.RankCircuits.LT.CFT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Wind.Dirichlet -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

private lemma finds (tc : AllComplex K) {S : Parcel} (c : ClearSky K S)
    {U : Set (Ide K)} (h : U ∈ head S)
    {J : D K} (j : Away (overP K S) J) :
    ∃ᶠ p in cofinite, ∃ v : Spot K (some p), p ∉ S ∧ v.deg = 1 ∧
      ∃ (a : Kˣ) (z : (B K none)ˣ), Ade.diagU a * Ade.postU none z ∈ U ∧
        divisor (a:K) = bill v.P + J := by
  have := allComplex_iff_tc.mp tc
  obtain ⟨_,hd,t⟩ := trim h
  obtain ⟨n,f⟩ := soft_of_near K S hd
  let F := deep (overP K S) n
  intro no
  obtain ⟨w, ⟨d,e⟩, nv, hp⟩ := ((F.ray_quot.find (-F.ray J)).and_eventually
    (V.p_cofinite.eventually (no.and (fresh S)))).exists
  generalize hw : w.p = p at nv hp
  obtain ⟨v, rfl⟩ := Spot.prime_onto hw
  apply nv
  refine ⟨v,hp, (glass_deg v (c p hp)).trans d, ?_⟩
  rw [bill_P v (c p hp)]
  have away : Away F.bad (v.prime.atom + J) := by
    rw [show F.bad = overP K S from deep_bad ..]
    exact (Away.atom (by simpa)).add j
  obtain ⟨a,r,g⟩ := (D.ray_zero away).mp (by rw [map_add,e,neg_add_cancel])
  obtain ⟨z,l⟩ := t a (f _ r)
  exact ⟨a,z,l,g⟩

lemma dirichlet [Gust] (tc : AllComplex K) (x : Ide K)
    (U : Set (Ide K)) (hU : U ∈ 𝓝 1) :
    ∃ᶠ p in cofinite, ∃ v : Spot K (some p), v.deg = 1 ∧
      ∃ (a : Kˣ) (z : (B K none)ˣ), ∃ u ∈ U,
        Ade.diagU a = v.P * x * Ade.postU none z * u := by
  obtain ⟨S, c, h⟩ := ((late_clear K).and (gale (eventually_mem_set.mpr hU))).exists
  obtain ⟨V, hv, W, hw, g⟩ := mem_prod_iff.mp ((tip_div tendsto_fst tendsto_snd) h)
  obtain ⟨a,m,j⟩ := adjust ((tip_adj (eventually_mem_set.mpr hw)).and calm) x
  refine (finds tc c hv j).mono ?_
  rintro p ⟨v,hp,d,b,z,y,e⟩
  have q : x * Ade.diagU a / v.P⁻¹ ∈ W := m _ (by rw [map_inv,trunk_P hp,inv_one])
  rw [div_inv_eq_mul,mul_comm] at q
  refine ⟨v,d,b/a,z⁻¹,_,g (a:=(_,_)) ⟨y,q⟩ ?_,?_⟩
  · rw [bill_div,bill_mul,bill_arch,add_zero,bill_diag,e,bill_mul v.P,sub_self]
  · rw [map_div,map_inv]
    rw [← mul_div_assoc, ← mul_assoc v.P x (Ade.diagU a), mul_assoc (v.P*x),
      mul_comm (Ade.diagU b), inv_mul_cancel_left, mul_div_mul_left_eq_div]
end OAI.NumberTheory.RankCircuits.LT.CFT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Double -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

private lemma square_near (L : Type)
    [NontriviallyNormedField L] [CompleteSpace L] [CharZero L] :
    ∀ᶠ x : L in 𝓝 1, ∃ y, y ^ 2 = x := by
  have h := (hasStrictDerivAt_pow 2 (1 : L)).map_nhds_eq (by simp)
  rw [one_pow] at h
  rw [← h]
  exact eventually_map.mpr (Eventually.of_forall fun x ↦ ⟨x, rfl⟩)

private lemma radicand (S : Finset Nat.Primes) :
    ∃ d : ℤ, d < 0 ∧ ∀ p ∈ S, ∃ y : Ground (some p), y ^ 2 = d := by
  let n := 2 * ∏ p ∈ S, p.val
  have zn : 1 < n := by
    have : 0 < ∏ p ∈ S, p.val := Finset.prod_pos (fun p _ => p.property.pos)
    unfold n
    omega
  let d (k : ℕ) : ℤ := 1 - (n : ℤ)^k
  have e : ∀ᶠ k in atTop, ∀ p ∈ S, ∃ y : Ground (some p), y ^ 2 = d k := by
    refine (eventually_all_finset S).mpr fun p hp ↦ ?_
    have t : Tendsto (fun k ↦ (d k : ℚ_[p.val])) atTop (𝓝 1) := by
      simp only [d, Int.cast_sub, Int.cast_one, Int.cast_pow, Int.cast_natCast]
      have hlt : ‖(n : ℚ_[p.val])‖ < 1 :=
        Padic.norm_natCast_lt_one_iff.mpr (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) _)
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).const_sub 1
    exact t.eventually (square_near _)
  obtain ⟨k, hk, h⟩ := ((eventually_gt_atTop 0).and e).exists
  exact ⟨_, sub_neg.mpr (one_lt_pow₀ (by exact_mod_cast zn) hk.ne'), h⟩

variable {K : Type} [Field K] [NumberField K] {d : ℤ}

private lemma fixed_spot {r : Row} {y : Ground r}
    (hy : y ^ 2 = d)
    (σ : K →+* K) (x : K) (hx : x ^ 2 = d)
    (w : Spot K r) (hw : w.under σ = w) :
    σ x = x := by
  obtain ⟨a, rfl⟩ := Spot.of_surjective w
  rw [Spot.under_of] at hw
  obtain ⟨g, h⟩ := Spot.of_eq.mp hw.symm
  apply a.injective
  apply (liftAir r).injective
  change liftAir r ((a.comp σ) x) = _
  rw [← h, Emb.smul_apply, lift_airLoc]
  have e : liftAir r (a x) ^ 2 = (algebraMap _ _ y : Air r)^2 := by
    rw [← map_pow, ← map_pow, hx, ← map_pow, hy]
    simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e <;> rw [e] <;> simp

private lemma no_root (hc : ¬AllComplex K) (hd : d < 0) (x : K) :
    x ^ 2 ≠ d := by
  intro h
  apply hc
  intro v
  rcases v.arch_cases with e|e
  · have j := congrArg ((v.real e).toRingHom.comp v.diag) h
    rw [map_pow, map_intCast] at j
    exact ((sq_nonneg _).not_gt (j.trans_lt (by exact_mod_cast hd))).elim
  · exact e

private lemma double_raw (hc : ¬ AllComplex K) (S : Finset Nat.Primes) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M)
      (i : K →+* M) (σ : M ≃+* M),
      AllComplex M ∧ orderOf σ = 2 ∧
      (∀ x, σ x = x ↔ ∃ y, i y = x) ∧
      ∀ p ∈ S, ∀ w : Spot M (some p), w.under σ.toRingHom ≠ w := by
  obtain ⟨d, hd, root⟩ := radicand S
  have : Fact (∀ x : K, x ^ 2 ≠ d + 0 * x) := ⟨by simpa using no_root hc hd⟩
  let M := QuadraticAlgebra K (d : K) 0
  let := NumberField.of_module_finite K M
  let x : M := ⟨0, 1⟩
  let σ : M ≃+* M :=
    RingEquiv.ofBijective (starRingEnd M) star_involutive.bijective
  have sq : x ^ 2 = d := by ext <;> simp [x, M, pow_two]
  have ns : σ x ≠ x := by
    change star x ≠ x
    intro e
    have ei : (-1 : K) = 1 := congrArg QuadraticAlgebra.im e
    norm_num at ei
  refine ⟨M, inferInstance, inferInstance, algebraMap K M, σ, ?_, ?_, ?_, ?_⟩
  · by_contra h
    exact no_root h hd x sq
  · refine orderOf_eq_prime ?_ ?_
    · rw [pow_two]
      exact RingEquiv.ext star_involutive
    · intro e
      rw [e] at ns
      exact ns rfl

  · intro z
    change star z = _ ↔ _
    constructor
    · intro e
      have : -z.im = z.im := congrArg QuadraticAlgebra.im e
      exact ⟨z.re, QuadraticAlgebra.ext rfl (neg_eq_self.mp this).symm⟩
    · rintro ⟨y, rfl⟩
      ext <;> simp [M]
  · intro p hp w e
    obtain ⟨y, hy⟩ := root p hp
    exact ns (fixed_spot hy _ x sq w e)

lemma double (hc : ¬ AllComplex K) (S : Finset Nat.Primes) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M)
      (t : Flight K M),
      AllComplex M ∧ ∀ p ∈ S, ∀ v : Spot K (some p), t.Split v := by
  obtain ⟨M, _, _, i, g, c, o, f, s⟩ := double_raw hc S
  refine ⟨M, _, _, ⟨2, Nat.prime_two, i, g, o, f⟩, c, fun p hp v ↦ ?_⟩
  obtain ⟨w, h⟩ := Spot.under_surjective i v
  exact ⟨w, h, s p hp w⟩
end OAI.NumberTheory.RankCircuits.LT.CFT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Upper -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    {M : Type} [Field M] [NumberField M]
    (t : Flight K L)
    [Gust] [Ells]
    {A : Type*} [CommGroup A]

lemma cap (i : K →+* M) (tc : AllComplex M) (θ : Ide M →* A)
    (nh : ∀ᶠ x in 𝓝 1, θ x = 1)
    (prin : ∀ a, θ (Ade.diagU a) = 1)
    (split : ∀ᶠ p in cofinite, ∀ v : Spot M (some p), t.Split (v.under i) → θ v.P = 1) :
    Nonempty (θ.range ↪ rotor t) := by
  obtain ⟨χ,s,ch,cpr,cs,detect⟩ := scanner t i tc
  have incl (x) (h : χ x = 1) : θ x = 1 := by
    obtain ⟨p, ⟨v,d,a,z,y,⟨hy,cy⟩,e⟩,sp,det⟩ := ((dirichlet tc x _ (show
      {y | θ y = 1 ∧ χ y = 1} ∈ 𝓝 1 from nh.and ch)).and_eventually
      (split.and detect)).exists
    have c := cpr a
    rw [e,map_mul,map_mul,map_mul,h,cy,arch_one tc χ ch,
      mul_one,mul_one,mul_one] at c
    have q := prin a
    rw [e,map_mul,map_mul,map_mul,hy,arch_one tc θ nh,sp v (det v d c),
      mul_one,mul_one,one_mul] at q
    exact q
  choose x hx using fun a : θ.range => a.prop
  choose g hg using fun a => cs (Set.mem_range_self (x a))
  refine ⟨⟨g, fun a b e => Subtype.ext ?_⟩⟩
  rw [←hx, ←hx, ← div_eq_one, ←map_div]
  apply incl
  rw [div_eq_mul_inv,map_mul, ← hg,e,hg, ← map_mul,mul_inv_cancel,map_one]

omit [Gust] [Ells] in
lemma NAU_diag (x : Lˣ) :
    t.NAU (Ade.diagU x) = Ade.diagU (t.NU x) :=
  Units.ext (Ade.normMap_diag ..)

omit [Gust] [Ells] in
lemma NAU_tip : Tendsto t.NAU (𝓝 1) (𝓝 1) := by
  have h : Continuous t.NAU :=
    Units.continuous_map (Ade.continuous_normMap _)
  simpa only [map_one] using h.tendsto 1

variable (θ : Ide K →* A)
    (nh : ∀ᶠ x in 𝓝 1, θ x = 1)
    (prin : ∀ a, θ (Ade.diagU a) = 1)
    (split : ∀ᶠ p in cofinite, ∀ v : Spot K (some p), t.Split v → θ v.P = 1)
include nh prin split

lemma cases_cap (S : Parcel) :
    ∃ H : Subgroup A, Nonempty (H ↪ rotor t) ∧
      ∀ p ∈ S, ∀ v : Spot K (some p), θ v.P ∈ H := by
  by_cases tc : AllComplex K
  · exact ⟨θ.range, cap t (RingHom.id K) tc θ nh prin (by simpa only [Spot.under_id] using split),
      fun _ _ _ => ⟨_,rfl⟩⟩
  obtain ⟨M,_,_,u,c,s⟩ := double tc S
  refine ⟨(θ.comp u.NAU).range,
    cap t u.i c _ ((NAU_tip u).eventually nh)
      (fun a => by rw [MonoidHom.comp_apply, NAU_diag, prin]) ?_, ?_⟩
  · filter_upwards [split] with p hp v hv
    rw [MonoidHom.comp_apply, u.NAU_P rfl, map_pow, hp _ hv, one_pow]
  · intro p hp v
    obtain ⟨w,h⟩ := Spot.under_surjective u.i v
    exact ⟨w.P, by rw [MonoidHom.comp_apply,u.NAU_P h,Flight.stretch,ite_eq_left (s p hp v),pow_one]⟩

lemma upper (onto : Function.Surjective θ) :
    Finite A ∧ Nat.card A ≤ t.d := by
  choose H h m using cases_cap t θ nh prin split
  let J : Subgroup A :=
    { carrier := {a | ∀ᶠ S in atTop, a ∈ H S}
      one_mem' := Eventually.of_forall (fun S => (H S).one_mem)
      mul_mem' := fun {_ _} x y => ((show ∀ᶠ S in atTop, _ from x).and y).mono
        (fun S a => (H S).mul_mem a.1 a.2)
      inv_mem' := fun {_} x => (show ∀ᶠ S in atTop, _ from x).mono
        (fun S a => (H S).inv_mem a) }
  have all (a) : ∀ᶠ S in atTop, a ∈ H S := by
    obtain ⟨x,rfl⟩ := onto a
    refine sweep_all (J.comap θ) (nh.mono fun x hx => ?_)
      (fun y => ?_) (Eventually.of_forall ?_) x
    · rw [Subgroup.mem_comap,hx]; exact J.one_mem
    · rw [Subgroup.mem_comap,prin]; exact J.one_mem
    · exact fun p v => (eventually_ge_atTop ({p} : Parcel)).mono
        (fun S s => m _ _ (s (by simp)) _)
  have le (u : Finset A) : u.card ≤ t.d := by
    obtain ⟨S,e⟩ := ((eventually_all_finset u).mpr (fun a _ => all a)).exists
    let f : u ↪ H S := ⟨fun a => ⟨_,e a.val a.prop⟩,
      fun _ _ e => Subtype.ext (congrArg (fun a : H S => a.val) e)⟩
    rw [show u.card = Nat.card u by simp, ← rotor_card t]
    exact Nat.card_le_card_of_injective _ (f.trans (h S).some).injective
  rcases finite_or_infinite A with hfin | inf
  · let := Fintype.ofFinite A
    exact ⟨hfin, by simpa [Nat.card_eq_fintype_card] using le Finset.univ⟩
  · obtain ⟨s,h⟩ := Infinite.exists_subset_card_eq A (t.d+1)
    exact (Nat.not_succ_le_self _ (h ▸ le s)).elim
end OAI.NumberTheory.RankCircuits.LT.CFT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Wind.Base -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

lemma doneGust : Gust where
  dense {K} _ _ S := by
    let f (x : ∀ r, (B K r)ˣ) : Trunk S K := fun r => x r
    have s : Function.Surjective f :=
      fun y => ⟨fun r => if h : r ∈ runs S then y ⟨r,h⟩ else 1,
        funext fun r => dite_eq_left r.prop⟩
    have e (x : Kˣ) : trunk S (Ade.diagU x) = f (fun r => B.diagU r x) :=
      funext fun _ => Units.ext (Ade.diag_apply ..)
    simp only [e]
    exact s.denseRange.comp (Ade.weakU K) (continuous_pi fun _ => continuous_apply _)

variable {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    {S : Parcel}

lemma head_norm (t : Flight K L) :
    Tendsto t.NAU (head S) (head S) :=
  tendsto_head.mpr (fun r hr => by
    have cont : Continuous (t.NBU r) :=
      Units.continuous_map (B.continuous_normMap ..)
    have p (x) : Ade.getU r (t.NAU x) = t.NBU r (Ade.getU r x) :=
      Units.ext (Ade.normMap_apply ..)
    simp only [p]
    simpa only [map_one,Function.comp_def] using (cont.tendsto 1).comp (head_get hr))
end OAI.NumberTheory.RankCircuits.LT.CFT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Mint -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    (t : Flight K L)
    {S : Parcel} (b : Breath L S)

private lemma mark [Gust] (fl : Flag t) :
    ∃ σ : Mark t b, Function.Surjective σ ∧
      ∀ᶠ x in comap Ade.diagU (head S), ∃ h, σ (press t b x h) = 0 := by
  obtain ⟨s,n,k,u⟩ := fl
  have kill (y) : (s.comp (B.diagU none)) (t.NU y) = 1 := by
    have : t.NBU none (B.diagU none y) = B.diagU none (t.NU y) :=
      Units.ext (B.normMap_diag ..)
    rw [MonoidHom.comp_apply, ← this,k]
  obtain ⟨σ,m⟩ := mark_extend t b _ kill
  obtain ⟨d,hd,f⟩ := b.open_ball
  have tip : ∀ᶠ x in head S, s (Ade.getU none x) = 1 ∧
      ∀ p ∈ S, dist (x.val (some p)) 1 ≤ d := by
    refine (head_none.eventually n).and ((eventually_all_finset S).mpr ?_)
    exact fun p hp => ((Units.continuous_val.tendsto _).comp (head_some hp))
      (Metric.closedBall_mem_nhds _ hd)
  have mem (a : Kˣ)
      (h : ∀ p ∈ S, dist ((Ade.diagU a).val (some p)) 1 ≤ d) :
      liftTok t a ∈ b.U := by
    apply f
    change Soft _ _ (t.i a.val - 1)
    simpa using (soft_iff.mpr h).map t.i
  have eq (a : Kˣ) : Ade.getU none (Ade.diagU a) = B.diagU none a :=
    Units.ext (Ade.diag_apply ..)
  refine ⟨σ,fun z => ?_, ?_⟩
  · obtain ⟨x,hx⟩ := u ((Multiplicative.ofAdd z)⁻¹)
    obtain ⟨a,ea,ha⟩ := adjust tip (Ade.postU none x)
    rw [map_mul,eq,show Ade.getU none (Ade.postU none x) = x from
      Units.ext (by simp [Ade.getU, Ade.postU]),map_mul,hx,inv_mul_eq_one] at ea
    have ma := mem a (fun p hp => by
      specialize ha p hp
      rw [Units.val_mul,Ade.mul_apply,
        show (Ade.postU none x).val (some p) = 1 from Ade.post_apply_of_ne (by simp) _,
        one_mul] at ha
      exact ha)
    exact ⟨_, (m a ma).trans (congrArg Multiplicative.toAdd ea.symm)⟩
  · filter_upwards [tendsto_comap.eventually tip] with a h
    refine ⟨mem a h.2, ?_⟩
    rw [m,MonoidHom.comp_apply, ← eq,h.1]; rfl

abbrev Mint (σ : Mark t b) := Multiplicative (b.Mint (rotor t) σ)

structure Strike (σ : Mark t b) (θ : Ide K →* Mint t b σ) : Prop where
  near : ∀ᶠ x in comap Ade.diagU (head S), ∃ h, σ (press t b x h) = 0
  surj : Function.Surjective σ
  nh : ∀ᶠ x in 𝓝 1, θ x = 1
  prin : ∀ a, θ (Ade.diagU a) = 1
  norm : ∀ y, θ (t.NAU y) = 1
  onto : Function.Surjective θ

lemma strike [Gust] (c : ClearSky L S) (fl : Flag t) :
    ∃ σ θ, Strike t b σ θ := by
  obtain ⟨σ,s,n⟩ := mark t b fl
  let j := (rotor_cover t).signet b σ
  let f : Ide K →* Mint t b σ :=
    { toFun := fun x => Multiplicative.ofAdd (j (bill x))
      map_one' := by rw [bill_one,map_zero]; rfl
      map_mul' := fun _ _ => by rw [bill_mul,map_add]; rfl }
  have fx (x) : f x = Multiplicative.ofAdd (j (bill x)) := rfl
  obtain ⟨θ,pr,l,_⟩ := correct (A:=Mint t b σ) (S:=S) f (by
    filter_upwards [n] with x hx
    obtain ⟨h,k⟩ := hx
    rw [fx,bill_diag]
    exact congrArg Multiplicative.ofAdd
      ((rotor_cover t).signet_div b σ c (Additive.ofMul x) h k))
  refine ⟨σ,θ,n,s, ?_, pr, ?_, ?_⟩
  · filter_upwards [l.filter_mono nhds_head,bill_flat] with x h k
    rw [h,fx,k,map_zero]; rfl
  · intro y
    have lift : ∀ᶠ z in head S, θ (t.NAU z) = 1 := by
      filter_upwards [(head_norm t).eventually l] with z h
      rw [h,fx]
      refine congrArg Multiplicative.ofAdd
        (((rotor_cover t).signet_zero b σ _).mpr ⟨0,by simp,
          lay S (bill z),by rw [norm_tail t c]; simp⟩)
    obtain ⟨a,h⟩ := adjust lift y
    rwa [map_mul,NAU_diag,map_mul,pr,mul_one] at h
  · intro z
    obtain ⟨J,g,e⟩ := (rotor_cover t).signet_onto b σ z.toAdd
    obtain ⟨x,h,k⟩ := trunk_lift (c.below t.i) g
    refine ⟨x, ?_⟩
    rw [tip l h,fx,k]
    exact congrArg Multiplicative.ofAdd e
end OAI.NumberTheory.RankCircuits.LT.CFT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Sharp -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    {t : Flight K L} {S : Parcel} {b : Breath L S}
    {σ : Mark t b} {θ : Ide K →* Mint t b σ}
    [Gust] [Ells]

lemma Strike.size (h : Strike t b σ θ) : Nat.card (b.Mint (rotor t) σ) = Nat.card (rotor t) := by
  have m : ∀ᶠ p in cofinite, ∀ v : Spot K (some p), t.Split v → θ v.P = 1 :=
    Eventually.of_forall fun p v s => by
      obtain ⟨w,u⟩ := Spot.under_surjective t.i v
      simpa [t.NAU_P u, Flight.stretch,s] using h.norm w.P
  obtain ⟨f,e⟩ := upper (A:=Mint t b σ) t θ h.nh h.prin m h.onto
  have : Finite (b.Mint (rotor t) σ) := f
  exact (b.sharp 1 (rotor t) σ (g:=motor t) rfl h.surj
    (by rw [rotor_card]; exact e)).1

lemma Strike.hasse_here (h : Strike t b σ θ) (c : ClearSky L S) :
    ∀ᶠ x : Kˣ in comap Ade.diagU (head S),
      ∀ y, t.NAU y = Ade.diagU x → ∃ a, t.NU a = x := by
  filter_upwards [h.near] with x hx y e
  obtain ⟨m,z⟩ := hx
  have ink : b.ink (plate t b x m).val = tracks.sweep (rotor t) (lay S (bill y)) := by
    rw [← norm_tail t c y,e,bill_diag,c.fly_div]
    rfl
  have : Finite (b.Mint (rotor t) σ) :=
    Nat.finite_of_card_ne_zero (by rw [h.size,rotor_card]; exact t.prime.ne_zero)
  obtain ⟨a,ea⟩ := b.sharp_sweep (rotor t) σ (g:=motor t) rfl
    h.surj h.size.le (plate t b x m) z ⟨_,ink.symm⟩
  exact sweep_made t b x ⟨a,congrArg Subtype.val ea⟩

lemma Strike.hasse (h : Strike t b σ θ) (c : ClearSky L S)
    (x : Kˣ) (y) (e : t.NAU y = Ade.diagU x) :
    ∃ a, t.NU a = x := by
  obtain ⟨U,u,H⟩ := h.hasse_here c
  obtain ⟨z,k⟩ := adjust ((head_norm t).eventually (eventually_mem_set.mpr u)) y
  have ee : t.NAU (y * Ade.diagU z) = Ade.diagU (x * t.NU z) := by
    rw [map_mul,e,NAU_diag,map_mul]
  obtain ⟨a,ea⟩ := H (show Ade.diagU (x * t.NU z) ∈ U by rwa [← ee]) _ ee
  exact ⟨a/z,by rw [map_div,ea,mul_div_cancel_right]⟩

lemma Strike.character (h : Strike t b σ θ) :
    ∃ χ : Ide K →* ℂ,
      Continuous χ ∧
      (∀ a, χ (Ade.diagU a) = 1) ∧
      (∀ y, χ (t.NAU y) = 1) ∧
      (∀ x, χ x ^ t.d = 1) ∧
      ∃ x, χ x ≠ 1 := by
  have e : Nat.card (Mint t b σ) = t.d := h.size.trans (rotor_card t)
  have p : (Nat.card (Mint t b σ)).Prime := e.symm ▸ t.prime
  obtain ⟨ι,i⟩ := prime_inj p
  refine ⟨ι.comp θ, continuous_of_continuousAt_one _ ?_,
    fun a => by rw [MonoidHom.comp_apply,h.prin,map_one],
    fun y => by rw [MonoidHom.comp_apply,h.norm,map_one],
    fun x => by rw [MonoidHom.comp_apply,← map_pow,←e,pow_card_eq_one' (x:=θ x),map_one], ?_⟩
  · rw [ContinuousAt,map_one]
    exact tendsto_const_nhds.congr' (h.nh.mono fun x m => by
      rw [MonoidHom.comp_apply,m,map_one])
  · have := Nat.finite_of_card_ne_zero p.ne_zero
    have := Finite.one_lt_card_iff_nontrivial.mp p.one_lt
    obtain ⟨a,hne⟩ := exists_ne (1 : Mint t b σ)
    obtain ⟨x,rfl⟩ := h.onto a
    exact ⟨x, fun e => hne (i (by rw [map_one]; exact e))⟩

omit [Ells] in
lemma ready (fl : Flag t) :
    ∃ S, ClearSky L S ∧
      ∃ (b : Breath L S), ∃ σ θ, Strike t b σ θ := by
  obtain ⟨S,c,m⟩ := ((late_clear L).and
    (eventually_ge_atTop ({⟨2,Nat.prime_two⟩} : Parcel))).exists
  obtain ⟨b,_⟩ := breath_exists L (S:=S) ⟨_,m (Finset.mem_singleton_self _)⟩ zero_lt_one
  exact ⟨S,c,b,strike t b c fl⟩
end OAI.NumberTheory.RankCircuits.LT.CFT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Flag -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    (t : Flight K L)

namespace Pennon

private def floor (u : Rim L) : Spot K none :=
  (Spot.rim_bijective.surjective u).choose.under t.i
private lemma floor_rim (w : Spot L none) : floor t w.rim = w.under t.i :=
  congrArg _ (Spot.rim_bijective.injective (Spot.rim_bijective.surjective w.rim).choose_spec)

private lemma constant (g : Deck L) (m : g ∈ rotor t) (u) :
    floor t (rims g u) = floor t u := by
  obtain ⟨w,rfl⟩ := Spot.rim_bijective.surjective u
  have e := w.rim_under g⁻¹
  rw [inv_inv] at e
  rw [← e,floor_rim,floor_rim,← Spot.under_comp]
  exact congrArg (fun f => w.under f)
    (RingHom.ext ((rotor_cover t).fix _ (inv_mem m)))

private lemma free (w : Spot L none) (s : t.Split (w.under t.i)) :
    rims.Free (rotor t) w.rim := by
  intro g hg eq
  have h : w.under (asHom g) = w := by
    apply Spot.rim_bijective.injective
    exact (w.rim_under g).trans ((congrArg _ eq.symm).trans (rims.inv_act g w.rim))
  obtain ⟨i,hi⟩ := (turn_bijective t).surjective ⟨g,hg⟩
  have hir : motor t ^ i.val = g := congrArg Subtype.val hi
  rw [← hir, motor_pow] at h
  have ih : i.val = 0 :=
    t.split_inj rfl s (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr t.prime.pos)
      (by beta_reduce; rw [h, t.under_deck]; rfl)
  rw [← hir,ih,pow_zero]

private lemma deg {v : Spot K none} (s : ¬ t.Split v) : v.deg = 1 ∧ t.d = 2 := by
  obtain ⟨w,h⟩ := Spot.under_surjective t.i v
  have a := t.deg h
  rw [Flight.stretch,ite_eq_right s] at a
  have := t.prime.two_le
  rcases v.arch_cases with d|d <;> rw [d] at a <;> have := w.arch_cases <;> omega

private abbrev Cloth := faces.fixed (rotor t)

private lemma clear (x : Cloth t)
    (h : ∀ w : Spot L none, ¬ t.Split (w.under t.i) → 2 ∣ x.val w.rim) :
    faces.plus (rotor t) x = 0 := by
  apply (faces.plus_zero ..).mpr
  let y : Face L := fun u => x.val u / 2
  have my : y ∈ Cloth t := (rims.row_fixed ..).mpr fun g m u =>
    congrArg (· / 2) ((rims.row_fixed ..).mp x.prop _ m u)
  have dy : t.d • y ∈ (faces.sweep (rotor t)).range :=
    ⟨y, by rw [faces.sweep_card _ my,rotor_card]⟩
  let z := x.val - t.d • y
  have mz : z ∈ Cloth t := sub_mem x.prop (nsmul_mem my _)
  have dz : z ∈ (faces.sweep (rotor t)).range := by
    refine ⟨_,rims.sweep_slice (rotor t) z ((rims.row_fixed ..).mp mz) ?_⟩
    intro u nz
    obtain ⟨w,rfl⟩ := Spot.rim_bijective.surjective u
    refine free t w (by_contra fun s => nz ?_)
    change x.val _ - t.d • (x.val _ / 2) = 0
    rw [(deg t s).2, two_smul]
    have := h w s
    omega
  simpa only [z,sub_add_cancel] using add_mem dz dy

private def bit (x : ℝ) : ℤ := if x < 0 then 1 else 0

private lemma bit_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    2 ∣ bit (x*y) - (bit x + bit y) := by
  simp only [bit,mul_neg_iff]
  split_ifs <;> first | omega | grind

private def tint (x : (B K none)ˣ) (v : Spot K none) : ℤ :=
  if s : ¬ t.Split v then bit (v.real (deg t s).1 (v.readU x)) else 0

private def dye (x : (B K none)ˣ) : Cloth t :=
  ⟨fun u => tint t x (floor t u),
    (rims.row_fixed ..).mpr (fun g m u => congrArg _ (constant t g m u))⟩

private lemma dye_eval (x : (B K none)ˣ) {w : Spot L none} {v}
    (h : w.under t.i = v) (s : ¬ t.Split v) :
    (dye t x).val w.rim = bit (v.real (deg t s).1 (v.readU x)) := by
  change tint _ _ _ = _
  rw [floor_rim,h,tint,dite_eq_left s]

private abbrev stamp x := faces.plus (rotor t) (dye t x)

private lemma stamp_mul (x y) : stamp t (x*y) = stamp t x + stamp t y := by
  rw [stamp,stamp,stamp,← map_add,← sub_eq_zero,← map_sub]
  refine clear t _ (fun w s => ?_)
  change 2 ∣ (dye _ _).val _ - ((dye _ _).val _ + (dye _ _).val _)
  simp only [dye_eval t _ rfl s,map_mul,Units.val_mul]
  apply bit_mul <;> exact (map_ne_zero _).mpr (Units.ne_zero _)

private lemma stamp_clear (x : (B K none)ˣ)
    (h : ∀ v : Spot K none, ∀ s : ¬ t.Split v, 0 ≤ v.real (deg t s).1 (v.readU x)) :
    stamp t x = 0 :=
  clear t (dye t x) fun _ s => by
    rw [dye_eval t _ rfl s,bit,ite_eq_right (not_lt_of_ge (h _ s))]
    exact dvd_zero _

private lemma stamp_nh : ∀ᶠ x in 𝓝 1, stamp t x = 0 := by
  refine Eventually.mono (eventually_all.mpr ?_) (stamp_clear t)
  refine fun v => eventually_all.mpr fun s => ?_
  let f (x : (B K none)ˣ) := v.real (deg t s).1 (v.readU x)
  have c : Continuous f :=
    (v.real_isometry _).continuous.comp (Units.continuous_val.comp v.continuous_readU)
  exact (c.tendsto 1).eventually (le_mem_nhds (by simp [f]))

private lemma stamp_norm (y) : stamp t (t.NBU none y) = 0 := by
  refine stamp_clear t _ fun v s => ?_
  obtain ⟨w,h⟩ := Spot.under_surjective t.i v
  change 0 ≤ v.real _ (v.read (t.NB _ y.val))
  rw [t.nonsplit_read h s]
  apply IsSquare.nonneg
  apply IsSquare.map
  apply IsSquare.map
  obtain ⟨a,b⟩ := deg t s
  have d : w.deg = 2 := by rw [t.deg h,a,Flight.stretch,ite_eq_right s,b,one_mul]
  obtain ⟨z,e⟩ := (w.cplx d).symm.surjective (w.read y.val)
  rw [←e]
  exact (Complex.isSquare z).map _

private lemma stamp_surj (z : Scale t) : ∃ x, stamp t x = z := by
  obtain ⟨a,rfl⟩ := faces.plus_surj _ z
  choose above hab using Spot.under_surjective (r := none) t.i
  obtain ⟨x,hx⟩ := B.mkU (fun v =>
    if 2 ∣ a.val (above v).rim then 1 else -1)
  refine ⟨x,sub_eq_zero.mp ?_⟩
  rw [stamp,←map_sub]
  refine clear t _ fun w s => ?_
  change 2 ∣ (dye _ _).val _ - a.val _
  rw [dye_eval t _ rfl s,hx,t.nonsplit_unique rfl s (hab _),bit]
  split <;> norm_num <;> omega

lemma flag : Flag t := by
  refine ⟨⟨⟨fun x => .ofAdd (stamp t x),?a⟩,?b⟩,?_,?_,?_⟩
  case a => exact congrArg Multiplicative.ofAdd (stamp_nh t).self_of_nhds
  case b => exact fun _ _ => congrArg Multiplicative.ofAdd (stamp_mul t _ _)
  · exact (stamp_nh t).mono fun _ h => congrArg Multiplicative.ofAdd h
  · exact fun _ => congrArg Multiplicative.ofAdd (stamp_norm t _)
  · intro z
    obtain ⟨x,h⟩ := stamp_surj t z.toAdd
    exact ⟨x,congrArg Multiplicative.ofAdd h⟩
end Pennon
end OAI.NumberTheory.RankCircuits.LT.CFT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Tri -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

namespace Three

private def rock (p : Nat.Primes) : ℚˣ := Units.mk0 p.val (by exact_mod_cast p.prop.ne_zero)
abbrev dot (p) := (default : Spot ℚ (some p))

private lemma pair : ∃ q : Nat.Primes → Nat.Primes, Tendsto q cofinite cofinite ∧
    ∀ m : ℕ, 0 < m → ∀ᶠ p in cofinite, m ∣ (q p).val + p.val := by
  have aux (p : Nat.Primes) :
      ∃ q : Nat.Primes, p.val < q.val ∧ (p.val - 1).factorial ∣ q.val + p.val := by
    have cop : p.val.Coprime (p.val-1).factorial := by
      rw [p.prop.coprime_iff_not_dvd, p.prop.dvd_factorial]
      have := p.prop.pos
      omega
    obtain ⟨q, gt, pq, e⟩ := Nat.forall_exists_prime_gt_and_zmodEq p.val
      (a:= -(p.val : ℤ)) (Nat.factorial_ne_zero (p.val-1)) (by apply IsCoprime.neg_left; simpa using cop)
    refine ⟨⟨q,pq⟩, gt, ?_⟩
    rw [← Int.natCast_dvd_natCast]
    simpa using Int.modEq_iff_dvd.mp e.symm
  choose q g d using aux
  refine ⟨q, ?_, fun m hm => (cofinite_large m).mono fun p hp =>
    (Nat.dvd_factorial hm (by omega)).trans (d p)⟩
  intro s hs
  have f : sᶜ.Finite := hs
  refine ((eventually_all_finite f).mpr (fun r _ => cofinite_large r.val)).mono ?_
  exact fun p hp => of_not_not (fun e => (g p).not_gt (hp (q p) e))

private lemma bill_p (p : Nat.Primes) :
    bill (Ade.diagU (rock p)) = bill (dot p).P := by
  refine div_ext fun s v => v.prime.digit_anti.injective ?_
  rw [←bill_digit,←bill_digit]
  change ‖v.place.read (Ade.diag (p.val:ℚ))‖ =
    ‖v.place.read ((dot p).place.post (dot p).pi.val)‖
  rw [Place.read_diag,map_natCast]
  by_cases e : s=p
  · subst s; obtain rfl : v = dot p := Subsingleton.elim ..
    rw [Place.read_post,Spot.coe_pi]
  · have ne : v.place ≠ (dot p).place := fun h => e (by simpa using congrArg Place.row h)
    rw [Place.read_post_of_ne ne,norm_one, ← map_natCast (algebraMap ℚ_[s] v.F), norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr
      ((Nat.coprime_primes s.prop p.prop).mpr (Subtype.val_injective.ne e))

private def ratio (q p : Nat.Primes) : ℚˣ := (-1) * rock q / rock p

private def sweep (a : ℚˣ) : Ide ℚ :=
  Ade.diagU a / Ade.postU none (B.diagU none a)

private lemma bill_ratio (q p : Nat.Primes) :
    bill (sweep (ratio q p)) = bill ((dot q).P / (dot p).P) := by
  have neg : bill (Ade.diagU (-1:ℚˣ)) = 0 :=
    div_ext fun s v => (bill_zero ..).mpr (by
      change ‖v.place.read (Ade.diag (-1))‖ = 1
      simp)
  rw [sweep,bill_div,bill_arch,sub_zero,ratio,map_div,map_mul,bill_div,bill_mul,
    neg,zero_add,bill_p,bill_p,bill_div]

private lemma ratio_limit (s : Nat.Primes) (q : Nat.Primes → Nat.Primes)
    (h : ∀ m : ℕ, 0 < m → ∀ᶠ p in cofinite, m ∣ (q p).val + p.val) :
    Tendsto (fun p => ((ratio (q p) p).val : ℚ_[s])) cofinite (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hs : ‖(s.val:ℚ_[s])‖ < 1 := Padic.norm_natCast_lt_one_iff.mpr dvd_rfl
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one he hs
  filter_upwards [h (s.val ^ n) (pow_pos s.prop.pos n), eventually_cofinite_ne s] with p hp ne
  have norm : ‖(p.val : ℚ_[s])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes s.prop p.prop).mpr
      (Subtype.val_injective.ne (Ne.symm ne)))
  have nz : (p.val : ℚ_[s]) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  obtain ⟨k,e⟩ := hp
  rw [dist_eq_norm, ratio, Units.val_div_eq_div_val, Units.val_mul]
  change ‖↑((-1) * ((q p).val:ℚ) / (p.val:ℚ)) - (1:ℚ_[s])‖ < _
  push_cast
  rw [div_sub_one nz,neg_one_mul, ← neg_add', norm_div, norm, div_one, norm_neg,
    ← Nat.cast_add,e,Nat.cast_mul,Nat.cast_pow,norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)).trans_lt hn

private lemma sweep_tip (S : Parcel) (q : Nat.Primes → Nat.Primes)
    (h : ∀ m : ℕ, 0 < m → ∀ᶠ p in cofinite, m ∣ (q p).val + p.val) :
    Tendsto (fun p => sweep (ratio (q p) p)) cofinite (head S) := by
  rw [tendsto_head]
  rintro (_|s) _
  · have eq (a) : Ade.getU none (sweep a) = 1 := by
      rw [sweep,map_div,div_eq_one]
      refine Units.ext ?_
      change Ade.diag a.val none = Ade.post none _ none
      rw [Ade.post_apply, Ade.diag_apply]
      rfl
    simp [eq]
  · have eq (a) : (Ade.getU (some s) (sweep a)).val =
        algebraMap ℚ_[s] _ (a.val : ℚ_[s]) := by
      rw [sweep,map_div]
      rw [show Ade.getU (some s) (Ade.postU none _) = 1 from
        Units.ext (by simp [Ade.getU, Ade.postU, Ade.post_apply_of_ne (by simp : (some s : Row) ≠ none)]), div_one]
      change Ade.diag a.val (some s) = _
      exact DFunLike.congr_fun (Subsingleton.elim ((Ade.get (some s)).comp (Ade.diag (K:=ℚ)))
        ((algebraMap ℚ_[s] _).comp (Rat.castHom _))) a.val
    rw [Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff]
    simpa only [Function.comp_def,eq,map_one,Units.val_one] using
      ((continuous_algebraMap ℚ_[s] (B ℚ (some s))).tendsto 1).comp (ratio_limit s q h)

variable (θ : Ide ℚ →* ℂ)
    (prin : ∀ a, θ (Ade.diagU a) = 1)
    (quad : ∀ x, θ x ^ 2 = 1)

include quad prin

private lemma sweep_eq (q p : Nat.Primes) :
    θ (sweep (ratio q p)) = θ (Ade.postU none (-1)) := by
  have ev (p : Nat.Primes) : θ (Ade.postU none (B.diagU none (rock p))) = 1 := by
    have pos : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
    let y := Units.map (algebraMap ℝ (B ℚ none)).toMonoidHom
      (Units.mk0 (Real.sqrt p.val) (by positivity))
    have e : y ^ 2 = B.diagU none (rock p) := by
      refine Units.ext ?_
      rw [Units.val_pow_eq_pow_val]
      change algebraMap ℝ _ (Real.sqrt p.val) ^ 2 = B.diag none (p.val:ℚ)
      rw [← map_pow, Real.sq_sqrt pos.le, map_natCast, map_natCast]
    rw [← e,map_pow,map_pow,quad]
  have ediv (x y) : θ (x / y) = θ x * θ y := by
    rw [← mul_one (θ (x/y)), ← quad y,sq,← mul_assoc, ← map_mul,div_mul_cancel]
  rw [sweep,ediv,prin,one_mul,ratio,map_div,map_div,ediv,
    map_mul,map_mul,map_mul,ev,ev,mul_one,mul_one]
  congr 2
  refine Units.ext ?_
  change B.diag none (-1:ℚ) = -1; simp

lemma compute (nh : ∀ᶠ x in 𝓝 1, θ x = 1)
    (kills : ∀ᶠ p : Nat.Primes in cofinite, p.val % 3 = 1 → θ (dot p).P = 1) :
    ∀ᶠ p : Nat.Primes in cofinite, p.val % 3 ≠ 1 →
      θ (dot p).P = θ (Ade.postU none (-1)) := by
  obtain ⟨q,t,m⟩ := pair
  obtain ⟨S,h⟩ := (gale nh).exists
  have fresh : ∀ᶠ p in cofinite, p ∉ S := S.finite_toSet.compl_mem_cofinite
  filter_upwards [cofinite_large 3, m 3 (by decide), t.eventually kills, fresh,
    t.eventually fresh, (sweep_tip S q m).eventually (tip_adj h)]
    with p lp d eq up uq k np
  have mod : (q p).val % 3 = 1 := by
    have : ¬ 3 ∣ p.val :=
      (Nat.prime_three.coprime_iff_not_dvd).mp
        ((Nat.coprime_primes Nat.prime_three p.prop).mpr lp.ne)
    omega
  let y := (dot (q p)).P / (dot p).P
  have k1 : θ (sweep (ratio (q p) p)) = θ y := by
    rw [← div_mul_cancel (sweep _) y,map_mul]
    rw [k y (by simp [y,trunk_P up,trunk_P uq]) (by
      rw [bill_div,bill_ratio]; exact sub_self _),one_mul]
  rw [← sweep_eq θ prin quad (q p) p,k1]
  rw [← mul_one (θ y), ← quad (dot p).P, sq, ← mul_assoc, ← map_mul]
  unfold y
  rw [div_mul_cancel, eq mod, one_mul]

end Three

open Three

lemma tri [Gust] {L : Type} [Field L] [NumberField L]
    (t : Flight ℚ L) (d : t.d = 2)
    (hs : ∀ᶠ p in cofinite, ∀ v : Spot ℚ (some p),
      t.Split v ↔ p.val % 3 = 1)
    (θ : (Ade ℚ)ˣ →* ℂ) (cont : Continuous θ)
    (prin : ∀ a, θ (Ade.diagU a) = 1)
    (norm : ∀ y, θ (t.NAU y) = 1)
    (nontriv : ∃ x, θ x ≠ 1) :
    θ (Ade.postU none (-1)) = -1 ∧
    ∀ᶠ p in cofinite, ∀ v : Spot ℚ (some p),
      θ v.P = if t.Split v then 1 else -1 := by
  have quad (x) : θ x ^ 2 = 1 := by
    have e : t.NAU (Ade.mapU t.i x) = x ^ t.d := by
      refine Units.ext ?_
      rw [Units.val_pow_eq_pow_val]
      exact t.NA_i x.val
    rw [← d, ← map_pow, ← e, norm]
  have kills {p} (v : Spot ℚ (some p)) (h : t.Split v) : θ v.P = 1 := by
    obtain ⟨w,u⟩ := Spot.under_surjective t.i v
    simpa [t.NAU_P u,Flight.stretch,h] using norm w.P
  have nh := cold θ cont (by
    refine (Set.toFinite ({1,-1}:Set ℂ)).subset ?_
    rintro _ ⟨x,rfl⟩
    exact sq_eq_one_iff.mp (quad x))
  have m := compute θ prin quad nh (hs.mono fun p s h => kills _ ((s _).mpr h))
  have f : ∀ᶠ p in cofinite, ∀ v : Spot ℚ (some p),
      θ v.P = if t.Split v then 1 else θ (Ade.postU none (-1)) := by
    filter_upwards [hs,m] with p s h v
    obtain rfl : v = dot p := Subsingleton.elim ..
    split
    · exact kills _ ‹_›
    · exact h (mt (s _).mpr ‹_›)
  rcases sq_eq_one_iff.mp (quad (Ade.postU none (-1))) with e|e
  · obtain ⟨x,ne⟩ := nontriv
    simp only [e, ite_self] at f
    exact (ne (stop θ nh prin f x)).elim
  · rw [e] at f
    exact ⟨e,f⟩
end OAI.NumberTheory.RankCircuits.LT.CFT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Local.Index -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT.Local

open Subgroup

variable {X : Type} [CommGroup X]
    (D N : X →* X)

lemma step (P : Subgroup X) (hP : P.index ≠ 0)
    (hD : P.comap D = P ⊔ D.ker) (h : N.ker = D.range)
    (hN : N.range ≤ D.ker) (hNP : P.map N ≤ P) :
    N.range.relIndex D.ker = (P.map N).relIndex (P ⊓ D.ker) := by
  have key : (P.map N).relIndex N.range = P.relIndex D.ker := by
    rw [← index_comap, comap_map_eq, h]
    have hz : P.relIndex D.range ≠ 0 := mt index_eq_zero_of_relIndex_eq_zero hP
    apply mul_left_cancel₀ hz
    conv_rhs =>
      rw [← index_comap, hD, mul_comm, ← relIndex_sup_left, relIndex_mul_index le_sup_left]
    rw [← relIndex_sup_left, relIndex_mul_index le_sup_left]
  have le : P.map N ≤ P ⊓ D.ker := le_inf hNP ((P.map_le_range N).trans hN)
  have hz : P.relIndex D.ker ≠ 0 := mt index_eq_zero_of_relIndex_eq_zero hP
  apply mul_left_cancel₀ hz
  conv_rhs =>
    rw [mul_comm, ← inf_relIndex_right P, relIndex_mul_relIndex _ _ _ le inf_le_right]
  rw [← key, relIndex_mul_relIndex _ _ _ (map_le_range ..) hN]

lemma span_relIndex (H : Subgroup X) (x : X) (d : ℕ)
    (h : ∀ n : ℤ, x ^ n ∈ H ↔ (d : ℤ) ∣ n) : H.relIndex (zpowers x) = d := by
  have e : zpowers x = (zpowersHom X x).range := rfl
  have a : H.comap (zpowersHom X x) = AddSubgroup.toSubgroup (.zmultiples (d : ℤ)) := by
    ext n
    change x ^ n.toAdd ∈ H ↔ n.toAdd ∈ AddSubgroup.zmultiples (d : ℤ)
    rw [h, Int.mem_zmultiples_iff]
  rw [e, ← index_comap, a, AddSubgroup.index_toSubgroup, Int.index_zmultiples, Int.natAbs_natCast]


structure Dry (U : Subgroup X) : Prop where
  downD : ∀ x ∈ U, D x ∈ U
  downN : ∀ x ∈ U, N x ∈ U
  upD : ∀ x ∈ U, N x = 1 → x ∈ U.map D
  upN : ∀ x ∈ U, D x = 1 → x ∈ U.map N

lemma norm_index (h : N.ker = D.range) (hN : N.range ≤ D.ker)
    (d : ℕ) (hd : d ≠ 0)
    (x : X) (hx : D x = 1) (hxN : N x = x ^ d)
    (U : Subgroup X) (dry : Dry D N U)
    (small : ∀ i : ℤ, x ^ i ∈ U → i = 0)
    (fin : (U ⊔ zpowers x).index ≠ 0) :
    N.range.relIndex D.ker = d := by
  let P := U ⊔ zpowers x
  have up : U ≤ P := le_sup_left
  have xp : zpowers x ≤ P := le_sup_right
  have xp' : x ∈ P := xp (mem_zpowers _)
  have pp : P.map N ≤ P :=
    map_le_iff_le_comap.mpr (sup_le
      (fun _ hy ↦ up (dry.downN _ hy))
      (zpowers_le.mpr (by rw [mem_comap, hxN]; exact pow_mem xp' _)))
  have hcom : P.comap D = P ⊔ D.ker := by
    refine le_antisymm ?_ (sup_le
      (sup_le (fun _ hy ↦ up (dry.downD _ hy))
        (zpowers_le.mpr (by rw [mem_comap, hx]; exact P.one_mem)))
      (fun _ hy ↦ by rw [mem_comap, D.mem_ker.mp hy]; exact P.one_mem))
    intro y hy
    obtain ⟨u, hu, _, ⟨j, rfl⟩, e⟩ := mem_sup.mp hy
    have n : N (D y) = 1 := N.mem_ker.mp (h.symm ▸ ⟨y, rfl⟩)
    have je : (d : ℤ) * j = 0 := by
      apply small
      have n' := n
      change u * (x ^ j) = D y at e
      rw [← e, map_mul, map_zpow, hxN] at n'
      rw [zpow_mul, zpow_natCast, eq_inv_of_mul_eq_one_right n']
      exact U.inv_mem (dry.downN _ hu)
    have hyU : D y ∈ U := by
      simpa [← e, (mul_eq_zero.mp je).resolve_left (by exact_mod_cast hd)]
    rw [← comap_map_eq]
    exact map_mono up (dry.upD _ hyU n)

  have eig : P ⊓ D.ker = P.map N ⊔ zpowers x := by
    refine le_antisymm ?_ (sup_le (le_inf pp ((P.map_le_range _).trans hN))
      (le_inf xp (zpowers_le.mpr hx)))
    rintro y ⟨hy, dy⟩
    obtain ⟨u, hu, j, hj, rfl⟩ := mem_sup.mp hy
    have dj : D j = 1 := show j ∈ D.ker from (zpowers_le.mpr hx) hj
    have du : D u = 1 := by simpa [dj] using D.mem_ker.mp dy
    exact mem_sup.mpr ⟨_, map_mono up (dry.upN _ hu du), _, hj, rfl⟩

  rw [step D N P fin hcom h hN pp, eig, relIndex_sup_left]
  refine span_relIndex _ _ _ (fun i ↦ ?_)
  constructor
  · rintro ⟨y, hy, e⟩
    obtain ⟨u, hu, _, ⟨j, rfl⟩, rfl⟩ := mem_sup.mp hy
    refine ⟨j, sub_eq_zero.mp (small _ ?_)⟩
    rw [zpow_sub, zpow_mul, zpow_natCast, ← hxN, ← map_zpow, ← e, map_mul, mul_inv_cancel_right]
    exact dry.downN _ hu
  · rintro ⟨j, rfl⟩
    rw [zpow_mul, zpow_natCast, ← hxN, ← map_zpow]
    exact ⟨_, zpow_mem xp' _, rfl⟩
end OAI.NumberTheory.RankCircuits.LT.CFT.Local
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Local.Dry -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT.Local

open scoped Classical

variable {G A : Type} [Group G] [Fintype G] [AddCommGroup A]
    {σ : G}

def shift (g : G) (a : G → A) (h : G) := a (g⁻¹*h)

lemma shift_sum (a : G → A) (h : G) :
    (∑ g : G, shift g a) h = ∑ g : G, a g := by
  rw [Finset.sum_apply]
  exact (((Equiv.inv G).trans (Equiv.mulRight h)).sum_comp a)

omit [Fintype G] [AddCommGroup A] in
lemma constant (gen : ∀ g, g ∈ Subgroup.zpowers σ)
    (f : G → A) (e : ∀ g, f (σ*g) = f g) (g : G) : f g = f 1 := by
  obtain ⟨i, rfl⟩ := gen g
  change f (σ ^ i) = _
  induction i using Int.induction_on with
  | zero => simp
  | succ _ ih => rwa [add_comm, zpow_add, zpow_one, e]
  | pred _ ih =>
    rw [← e]
    rwa [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, mul_inv_cancel_left]

lemma invariant (gen : ∀ g, g ∈ Subgroup.zpowers σ)
    (a : G → A) (ha : a = shift σ a) :
    ∃ b, ∑ g : G, shift g b = a := by
  refine ⟨Pi.single 1 (a 1), funext fun h => ?_⟩
  rw [shift_sum, constant gen a _ h]
  · simp [Pi.single_apply]
  · intro g
    simpa [shift] using congrFun ha (σ*g)

lemma coboundary (gen : ∀ g, g ∈ Subgroup.zpowers σ)
    (a : G → A) (ha : ∑ g, shift g a = 0) :
    ∃ b, b - shift σ b = a := by
  let d : (G → A) →+ (G → A) := {
    toFun b := b - shift σ b
    map_zero' := sub_self _
    map_add' x y := add_sub_add_comm x y _ _ }
  let q := QuotientAddGroup.mk' d.range
  suffices q a = 0 from (QuotientAddGroup.eq_zero_iff _).mp this
  have c (x : A) (g : G) : q (Pi.single g x) = q (Pi.single 1 x) := by
    refine constant gen (fun h => q (Pi.single h x)) ?_ g
    intro h
    have key : d (Pi.single h x) = Pi.single h x - Pi.single (σ*h) x := by
      change Pi.single h x - shift σ (Pi.single h x) = _
      congr 1
      funext k
      simp [shift, Pi.single_apply, inv_mul_eq_iff_eq_mul]
    symm
    rw [← sub_eq_zero, ← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_, key⟩
  have e : a = ∑ g, Pi.single g (a g) := by
    funext x; rw [Finset.sum_apply, Fintype.sum_pi_single]
  have ta : ∑ g, a g = 0 := by rw [← shift_sum a 1, ha]; rfl
  rw [e, map_sum]
  simp_rw [fun g => c (a g) g]
  rw [← map_sum]
  convert map_zero q
  funext g
  simp [Finset.sum_apply, Pi.single_apply, ta]

lemma dry_regular (gen : ∀ g, g ∈ Subgroup.zpowers σ)
    {X : Type} [CommGroup X] {D N : X →* X} {U : Subgroup X}
    (f : (G → A) → X) (inj : Function.Injective f)
    (z : f 0 = 1)
    (image : ∀ x, x ∈ U ↔ ∃ a, f a = x)
    (d : ∀ a, D (f a) = f (a - shift σ a))
    (n : ∀ a, N (f a) = f (∑ g, shift g a)) :
    Dry D N U := by
  have mem (a) : f a ∈ U := (image _).mpr ⟨_, rfl⟩
  constructor
  all_goals
    intro x hx
    obtain ⟨a, rfl⟩ := (image _).mp hx
  · rw [d]; apply mem
  · rw [n]; apply mem
  · rw [n, ← z, inj.eq_iff]
    intro ha
    obtain ⟨b, hb⟩ := coboundary gen a ha
    exact ⟨f b, mem _, by rw [d, hb]⟩
  · rw [d, ← z, inj.eq_iff, sub_eq_zero]
    intro ha
    obtain ⟨b, hb⟩ := invariant gen a ha
    exact ⟨f b, mem _, by rw [n, hb]⟩
end OAI.NumberTheory.RankCircuits.LT.CFT.Local
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.CFT.Local.Orbit -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT.Local
open Filter Topology
open scoped Classical

variable {K L : Type} [NontriviallyNormedField K] [NontriviallyNormedField L]
  [NormedAlgebra K L] [FiniteDimensional K L] [IsGalois K L]

variable [CompleteSpace K]

private def read : (Gal(L/K) → K) ≃L[K] L :=
  (IsGalois.normalBasis K L).equivFun.symm.toContinuousLinearEquiv

private lemma read_shift (g : Gal(L/K)) (x : Gal(L/K) → K) :
    read (shift g x) = g (read x) := by
  change (IsGalois.normalBasis K L).equivFun.symm (shift g x) =
    g ((IsGalois.normalBasis K L).equivFun.symm x)
  rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply, map_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft g)]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [map_smul, Equiv.coe_mulLeft, shift, inv_mul_cancel_left,
    IsGalois.normalBasis_apply (g*h), IsGalois.normalBasis_apply h]
  rfl

variable [IsUltrametricDist K]

private lemma cube {B : Set L} (hb : B ∈ 𝓝 0) :
          ∃ (A : AddSubgroup K) (r : (Gal(L/K) → A) →+ L),
            Function.Injective r ∧ Set.range r ∈ 𝓝 0 ∧
            (∀ x, r x ∈ B) ∧
            ∀ g x, r (shift g x) = g (r x) := by
        have t : Tendsto (read (K := K) (L := L)) (𝓝 0) (𝓝 0) := by
          simpa using (read (K:=K) (L:=L)).continuous.tendsto 0
        obtain ⟨ε, hε, w⟩ := Metric.mem_nhds_iff.mp (t hb)
        let A : AddSubgroup K := {
          carrier := {x | ‖x‖ < ε}
          zero_mem' := by simpa
    /- -/ add_mem' := fun {a b} (hx : ‖a‖ < ε) (hy : ‖b‖ < ε) =>
            show ‖a + b‖ < ε from (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt hx hy)
          neg_mem' := by simp }
        let r : (Gal(L/K) → A) →+ L := {
          toFun x := read (fun g => (x g).val)
          map_zero' := map_zero _
          map_add' x y := map_add _ (fun g => (x g).val) (fun g => (y g).val) }
        refine ⟨A, r, ?_, ?_, ?_, fun g x => read_shift g (fun h => (x h).val)⟩
        · exact fun _ _ h => funext fun g ↦ Subtype.ext (congrFun (read.injective h) g)

        · have s : Tendsto (read (K:=K) (L:=L)).symm (𝓝 0) (𝓝 0) := by
            simpa using (read (K:=K) (L:=L)).symm.continuous.tendsto 0
          filter_upwards [s (Metric.ball_mem_nhds _ hε)] with x hx
          rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε] at hx
          exact ⟨fun g ↦ ⟨_, hx g⟩, read.apply_symm_apply x⟩
        · intro x
          refine w (a := fun g => (x g).val) ?_
          rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
          exact fun g => (x g).property

open NormedSpace Additive
variable [CharZero K] [CompleteSpace L]

lemma orbit
    (hr : 0 < (expSeries K L).radius)
    {T : Set L} (ht : T ∈ 𝓝 1) :
    ∃ (A : AddSubgroup K) (r : (Gal(L/K) → A) →+ Additive Lˣ),
      Function.Injective r ∧
      Set.range (fun x => toMul (r x)) ∈ 𝓝 1 ∧
      (∀ x, ((toMul (r x) : Lˣ) : L) ∈ T) ∧
      ∀ g x, toMul (r (shift g x)) = g • toMul (r x) := by
  have h : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl K L : L →L[K] L) 0 :=
    hasStrictFDerivAt_exp_zero_of_radius_pos hr
  have m : map exp (𝓝 (0 : L)) = 𝓝 1 := by simpa using h.map_nhds_eq_of_equiv
  obtain ⟨A, c, hc, n, small, sync⟩ := cube (K := K)
    (inter_mem (Metric.eball_mem_nhds _ hr)
      (inter_mem h.eventually_left_inverse (mem_map.mp (m.symm ▸ ht))))
  let r : (Gal(L/K) → A) →+ Additive Lˣ := {
    toFun x := ofMul (isUnit_exp_of_mem_ball (small x).1).unit
    map_zero' := toMul.injective <| Units.ext <| show exp (c 0) = 1 by simp
    map_add' x y := toMul.injective <| Units.ext <| show exp (c (x+y)) = exp (c x) * exp (c y) by
      rw [map_add, exp_add_of_mem_ball (small x).1 (small y).1] }

  refine ⟨A, r, ?_, ?_, fun x ↦ (small x).2.2, ?_⟩
  · intro x y e
    have e' : exp (c x) = exp (c y) := congrArg (fun z ↦ (toMul z : Lˣ).val) e
    exact hc <| ((small x).2.1.symm.trans (congrArg _ e')).trans (small y).2.1
  · have j : Tendsto Units.val (𝓝 (1 : Lˣ)) (𝓝 1) :=
      Units.continuous_val.tendsto 1
    rw [← m] at j
    filter_upwards [j (image_mem_map n)] with u hu
    obtain ⟨_, ⟨x, rfl⟩, e⟩ := hu
    exact ⟨x, Units.ext e⟩
  · intro g x
    have cg : Continuous g :=
      g.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
    refine Units.ext (show exp (c (shift g x)) = g (exp (c x)) from ?_)
    rw [sync, map_exp_of_mem_ball g cg _ (small x).1]
end OAI.NumberTheory.RankCircuits.LT.CFT.Local
end
end
end

