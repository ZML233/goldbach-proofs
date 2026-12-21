import Conjectures.Goldbach.FcxValues.GWMass
import Conjectures.Goldbach.FcxValues.GWMeasure

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.GWBalance.
-/

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
Three intervals of orders one, two and one on [8,23).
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
variable {y : Fin 2 → K} {k : Cover} {f : FinPlace K → Spectral.Flag}
    {w : FinPlace K → ℝ} {S : Finset (FinPlace K)}

lemma balanced_rateGW (h : ∀ v, 0 ≤ w v) (hb : BalancedGW k f w)
    (hs : ∀ v, v ∉ S → w v = 0) (hx : x ≠ 0) :
    ∑ v ∈ S, v.place.weight * bias (setWeights f w h v) x ≤ Energy.RGW k/2 := by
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
  apply le_trans _ (div_nonneg (Energy.mass_posGW k).le zero_le_two)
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
variable {y : Fin 2 → K} {k : Cover} {f : FinPlace K → Spectral.Flag}
    {w : FinPlace K → ℝ} {S : Finset (FinPlace K)}

lemma uniformGW [IsGalois ℚ K] (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0)
    (hy : ReadyGW y) (h : ∀ v, 0 ≤ w v) (hw : w.HasFiniteSupport) (hb : BalancedGW k f w)
    (hR : Energy.RGW k ≤ L.R) (U : Finset (FinPlace K)) :
    ∃ M : Task K L, M.flags = setWeights f w h ∧ M.z = y 1/y 0 ∧ U ⊆ M.S ∧
      ∀ v, v ∉ M.S → w v = 0 := by
  obtain ⟨s⟩ := hy.split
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
      (balanced_rateGW h hb hs hx).trans (div_le_div_of_nonneg_right hR zero_le_two)⟩,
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

variable [IsGalois ℚ K] {y : Fin 2 → K} {cover : Cover}
  {f : FinPlace K → Spectral.Flag} {w : FinPlace K → ℝ} {I : Sector}
open Mass
include hd

theorem lawGW (lo : Jets.Lower K)
    (ht : ∀ h j, 0 ≤ (Y h).t j) (hT : T.Pure) (hI : ∀ h, (Y h).cut = .full I)
    {fee : ℝ} (hR : Energy.RGW cover ≤ L.R)
    (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0) (hy : Quadratic.ReadyGW y)
    (h : ∀ v, 0 ≤ w v) (hw : w.HasFiniteSupport) (hb : BalancedGW cover f w)
    (hs : ∀ᶠ v in cofinite, Y.Fed T κ I L (y 1/y 0) U v)
    (hc : ∀ h σ, d h ≤ delta L (rank h) (U h σ))
    (hj : ∀ b : H → ℝ, ∀ hb : ∀ h, 0 ≤ b h, b ≤ d → Y.Joint hb hk P T fee)
    (S : Finset (FinPlace K)) (hS : ∀ v, v ∉ S → w v = 0) :
    Y.debt κ P T (Task.setWeights f w h) S ≤
      P.C.cost (T+Y.taps d)-P.C.cost (T+Y.taps 0)+fee := by
  obtain ⟨M,hf,hz,hsub,_⟩ := Task.uniformGW h₀ hi hy h hw hb hR S
  obtain ⟨δ,hδ,hδ'⟩ := step L rank U
  obtain ⟨B,hB⟩ := outer L U
  refine (Y.trim hk P T hT hsub (fun v hv => by simp [Task.setWeights,hS v hv])).trans ?_
  rw [← hf]
  apply Y.neutral hd hk P T lo ht hT hB hδ ((Energy.mass_posGW cover).trans_le hR) _ hc hj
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
structure EndowmentGW (K : Type) [Field K] [NumberField K] where
  cover : Cover
  y : Fin 2 → K
  first : y 0 ≠ 0
  irr : ∀ t : ℚ, y 1 ≠ t*y 0
  ready : Quadratic.ReadyGW y
  f : FinPlace K → Spectral.Flag
  w : FinPlace K → ℝ
  pos : ∀ v, 0 ≤ w v
  finite : w.HasFiniteSupport
  stable : BalancedGW cover f w

namespace EndowmentGW
variable (E : EndowmentGW K)
def flag := Task.setWeights E.f E.w E.pos
def z := E.y 1 / E.y 0
def includes (S : Finset (FinPlace K)) := ∀ v, v ∉ S → E.w v = 0

def core := (show (Function.support E.w).Finite from E.finite).toFinset

lemma core_includes : E.includes E.core := by
  intro v hv
  by_contra h'
  exact hv (by simp [core,Function.mem_support,h'])

end EndowmentGW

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
open Placement
variable {α : Type} [LinearOrder α] [Fintype α] {G : Mesh α} {E : EndowmentGW K}

structure TariffGW (E : EndowmentGW K) (G : Mesh α) (rank : H → ℕ) where
  origin : ℝ
  base : α → ℕ
  enough : Energy.RGW E.cover ≤ (Layers.mk (site G origin) base).R
  m : ℕ
  nz : NeZero m
  residueGW : Gal(K/ℚ) →* (ZMod m)ˣ
  law : ∀ᶠ v : FinPlace K in cofinite, (residueGW (frob v):ZMod m) = v.resPrime.val
  offset : H → (ZMod m)ˣ → α → ℕ

namespace TariffGW
variable (a : TariffGW E G rank)
instance : NeZero a.m := a.nz

def profile : Layers α := ⟨site G a.origin,a.base⟩
def orders := countAt rank a.profile a.offset a.residueGW
def discount (h : H) := Short.delta a.profile (rank h)
  (fun i => ⟨a.profile.band,a.offset h i⟩)

omit [Fintype H] in
lemma discount_pos (h : H) : 0 ≤ a.discount h := by
  have hp : 0 < a.profile.R := (Energy.mass_posGW _).trans_le a.enough
  unfold discount Short.delta Scalar.mean
  have h₀ : 0 ≤ Quadratic.fraction a.m := by unfold Quadratic.fraction; positivity
  refine add_nonneg (mul_nonneg h₀ (sum_nonneg fun i _ => ?_)) (by positivity)
  exact sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (Band.width_pos _).le

omit [Fintype H] in
lemma discount_eq (h : H) (σ : Gal(K/ℚ)) :
    a.discount h = Short.delta a.profile (rank h) (rates a.profile a.offset a.residueGW h σ) :=
  (delta_eq _ _ _ _ _ _).symm

end TariffGW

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

lemma Provides.comparisonGW [IsGalois ℚ K] {B : α → Arc}
    (hs : Provides V M L m s U d u Y f B κ)
    {w : ℝ} (hg : Tiers w U u) (hw : 1 ≤ w) (hd : ∀ i, 0 ≤ d i)
    {Z : EndowmentGW K} (a : TariffGW Z G rank)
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
  refine (coords V M d u).lawGW a.discount_pos hk C (capture V M L m s U d)
    lo (fun h j => ?_) (pure_capture _ _ _ _ _ _ _ hp) (I:=I) (fun _ => rfl)
    (L:=a.profile) a.enough Z.first Z.irr Z.ready Z.pos Z.finite Z.stable
    (hs.fed hg hw (G:=G) (R:=a.profile) rfl hB ho a.law)
    (fun h σ => (a.discount_eq h σ).le) hj S hS
  exact add_nonneg (hd j.1) (hg.pos.le.trans (hg.bot h))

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
open OrderTriple.Tree OrderTriple.Tensor OrderTriple.Hall OrderTriple.Polar Bridge
open OrderTriple.Press OrderTriple.Scale Matrix
open scoped Kronecker
variable {D : Type} [Fintype D] {q m : ℕ} {I : Sector} [DecidableEq P] [LinearOrder H]
variable (V : D × Channel P rank → Panel K q I) (M : Matrix D D (𝓞 K))
    (L : Forms K P rank) (m : ℕ) (s U : ℝ) (d : D → ℝ) (u : H → ℝ)
    {v : FinPlace K} {κ w₀ t : ℝ} {E : EndowmentGW K} {g : Rate}
    {c : D × Channel P rank → ℝ} {C : PriceSystem K}

local instance : Costs := Cone.costs
local instance : Bose := bose

lemma ordinary_lossGW (hk : 0 < κ) (hv : E.w v = 0)
    (hs : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, Allow C v κ t m s (exp (g.r 100010)) (g.r 4) (c i) (V i))
    (hu : Tiers w₀ U u) (hd : ∀ i, d i + U ≤ g.r 60004)
    (he : Limit g 1 (Module.finrank ℚ K)) :
    q*I.mass*((∑ i, c i) - Fintype.card (D × Channel P rank)*(t*g.r 170000)) ≤
      loss V M L m s U d u κ C v (E.flag v) := by
  have hb : ∀ i : D × Channel P rank, paired d (heat (P:=P) U u) i ≤ g.r 60004 := by
    rintro ⟨i,j|j⟩
    · exact hd i
    exact le_trans (add_le_add le_rfl
      ((le_add_of_nonneg_right hu.pos.le).trans (hu.bound j.1))) (hd i)
  rw [loss]
  refine (exponent_saving h profiles hk hs hb he (M ⊗ₖ diff L)).trans
    (sub_le_sub le_rfl ?_)
  change (C.W v κ).cost _ ≤ (C.W v κ).cost (primeTest V M (diff L) m s d (heat U u))
  rw [base_test,flag_test]
  exact (coords V M d u).free (f:=E.flag) (v:=v) hk C _ (by simp [EndowmentGW.flag,Task.setWeights,hv])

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
open Atlas Jets Jets.Prism Jets.Frame OrderTriple.Column
variable [LinearOrder H] {α : Type} [Fintype α]
    {v : FinPlace K} {f : α → Band} {V : Prism v.resPrime K} {M : Mosaic v.resPrime f}
    {q : α → ℕ} {O : H → Orders K α} {d : 𝓞 K} {x : Fin 2 → 𝓞 K}
    {L : Forms K P rank} {F : Spectral.Flag} {w : α → Gal(K/ℚ) → P → ℕ}
    {N₀ : ℕ} {g : ℝ} {C : Fontaine v.resPrime}
open OrderTriple.Mass OrderTriple.Energy Cyclic Weighted Cyclic.Bridge
variable {E : EndowmentGW K} {r : FinPlace K → ℝ}

namespace EndowmentGW

def principal (E : EndowmentGW K) (r : FinPlace K → ℝ) (v : FinPlace K) :=
  (r v + Energy.contactGW E.cover v.resPrime/2)/lp v + Shape.square.penalty (E.f v)*E.w v

lemma normal (E : EndowmentGW K) : E.y 0 * E.z = E.y 1 := mul_div_cancel₀ _ E.first

lemma lift_point (E : EndowmentGW K) :
    ∃ x : Fin 2 → 𝓞 K, x 0 ≠ 0 ∧ (x 0:K)*E.z = x 1 := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) E.y
  choose y hy using hd
  have he (j) : (y j:K) = (d.val:K)*E.y j := hy j
  refine ⟨y,?_,?_⟩
  · have hz := mul_ne_zero (show (d.val:K) ≠ 0 by
      exact_mod_cast nonZeroDivisors.coe_ne_zero d) E.first
    rw [← he] at hz
    exact_mod_cast hz
  rw [he,he,mul_assoc,normal]

lemma recenter (h : AcceptGW E.cover E.y v (E.w v) (r v) (E.f v))
    (h₀ : x 0 ≠ 0) (he : (x 0:K)*E.z = x 1) :
    (E.flag v).pivot (position x) ≠ 0 ∧
      ∀ C : Fontaine v.resPrime,
        PayGW C (emb v 1 ((E.flag v).slope (position x))) E.cover (E.w v) (E.principal r v) := by
  have h₁ : position x 0 ≠ 0 := by unfold position; exact_mod_cast h₀
  change position x 0 * E.z = position x 1 at he
  have hp : (E.flag v).pivot E.y ≠ 0 := h.2.1
  rw [pivot_monic E.normal] at hp
  refine ⟨by rw [pivot_monic he]; exact mul_ne_zero h₁ (right_ne_zero_of_mul hp),?_⟩
  rw [slope_monic he h₁,← slope_monic E.normal E.first]
  exact h.2.2.2

end EndowmentGW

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
open Atlas Jets Jets.Prism Jets.Frame OrderTriple.Column
variable [LinearOrder H] {α : Type} [Fintype α]
    {v : FinPlace K} {f : α → Band} {V : Prism v.resPrime K} {M : Mosaic v.resPrime f}
    {q : α → ℕ} {O : H → Orders K α} {d : 𝓞 K} {x : Fin 2 → 𝓞 K}
    {L : Forms K P rank} {F : Spectral.Flag} {w : α → Gal(K/ℚ) → P → ℕ}
    {N₀ : ℕ} {g : ℝ} {C : Fontaine v.resPrime}
open OrderTriple.Mass OrderTriple.Energy Cyclic Weighted Cyclic.Bridge
variable {E : EndowmentGW K} {r : FinPlace K → ℝ}
variable [IsGalois ℚ K]
    (hpay : ∀ v, AcceptGW E.cover E.y v (E.w v) (r v) (E.f v))
    (hs : DepictsGW f q E.cover) (hf : ∀ i j, i ≠ j → ∀ r ∈ f i, r ∉ f j)

def SelectedGW (E : EndowmentGW K) (r : FinPlace K → ℝ) (q : α → ℕ)
    (x : Fin 2 → 𝓞 K) (v : FinPlace K) (M : Mosaic v.resPrime f) :=
  ∃ hp : (E.flag v).pivot (position x) ≠ 0,
    Nonempty (Portfolio (ground v) M q hp (E.principal r v))

include hpay hs hf in
lemma select_portfolioGW (h₀ : x 0 ≠ 0) (he : (x 0:K)*E.z = x 1) (v : FinPlace K) :
    ∃ M : Mosaic v.resPrime f, SelectedGW E r q x v M := by
  obtain ⟨hp,hp'⟩ := EndowmentGW.recenter (hpay v) h₀ he
  obtain ⟨M,hM⟩ := portfolioGW hp hs (uniform_coherent _) (E.pos v) rfl (hp' (ground v)) hf
  exact ⟨M,hp,hM⟩

variable [DecidableEq P]
lemma chosen_ordersGW
    (T : ∀ i τ, Adapted L E.z τ (w i τ) (demand rank q O i τ))
    (hw : ∀ i τ j, w i τ j ≤ N₀) (h₀ : x 0 ≠ 0) (he : (x 0:K)*E.z = x 1)
    (hv : Available v ((ground v).prism K)) (hM : SelectedGW E r q x v M) :
    Late ((ground v).prism K) f w N₀ L (E.flag v) M.base
      (fun u => netAt T M (ground v) (E.flag v) N₀ (E.principal r v) +
        obligation f (demand rank q O) u) := by
  obtain ⟨d,hd,J,hJ⟩ := factor_boards h₀ he T
  obtain ⟨_,⟨D⟩⟩ := hM
  exact net_bid J T hJ h₀ hd hw he D hv

end OrderTriple.Graph
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open Placement.Terrace Atlas OrderTriple.Graph OrderTriple.Column Spectral
variable {K : Type} [Field K] [NumberField K] {H J α : Type} [Fintype H] [Fintype J]
    [LinearOrder H] [DecidableEq J] [LinearOrder α] [Fintype α] {rank : H → ℕ} {T : Layout}
    {G : Mesh α} {Y : ℕ → Pattern T K α} {n : ℕ} {sym : J → Fin (n+1)}
    {E : EndowmentGW K} {A₁ : TariffGW E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
def extraOrderGW (A₁ : TariffGW E G rank) (h : H) : Orders K α :=
  fun i τ => A₁.offset h (A₁.residueGW τ) i

variable [IsGalois ℚ K]
local instance : Costs := Cone.costs
local instance : Bose := bose

def scoreGW (ho : Organized R E.z Y sym A₁.orders)
    (M : Mosaic v.resPrime (tile G A₁.origin)) (r : FinPlace K → ℝ) :=
  netAt (q:=A₁.base) (O:=extraOrderGW A₁) ho M (ground v) (E.flag v) (Fintype.card T.Loc)
    (E.principal r v)

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentGW K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffGW E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
def MatchesGW (a : TariffGW E G rank) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1)) :=
  volumes G a.origin Y (Graph.symbols rank sym) =
    finrank ℚ K * ∑ i : BlockIndex rank, a.discount i.1

omit [DecidableEq J] [LinearOrder H'] in
lemma remove_widthGW (a : TariffGW E G rank) (X : Tensor.RowData K (Channel J rank))
    (hm : MatchesGW a Y sym) (W : ℝ) (m : ℕ) :
    Graph.saving G a.orders X a.discount (finrank ℚ K*(W-log m)) +
      volumes G a.origin Y (Graph.symbols rank sym)*W =
    Graph.saving G a.orders X a.discount 0 +
      log m * volumes G a.origin Y (Graph.symbols rank sym) := by
  have he : ∀ x : ℝ, Graph.saving G a.orders X a.discount x =
      Graph.saving G a.orders X a.discount 0 - (∑ i : BlockIndex rank, a.discount i.1)*x := by
    intro x
    rw [Graph.saving,Graph.saving,Finset.sum_mul,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he,show volumes G a.origin Y (Graph.symbols rank sym) = finrank ℚ K * ∑ i : BlockIndex rank, a.discount i.1 from hm]
  ring

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Cascade
open Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K]
open Cyclic OrderTriple.Graph
lemma supply_denseGW (E : EndowmentGW K) (τ : K →+* ℂ) : DenseRange (intEmb τ) := by
  obtain ⟨w,hw⟩ := E.ready.cube
  obtain ⟨a,ha⟩ := E.ready.two
  have hw' : w^2+w+1=0 := by simpa [Shape.Root,Shape.e] using hw
  have hx : w^3=1 := by linear_combination (w-1)*hw'
  have hw₀ : IsIntegral ℤ w := IsIntegral.of_pow (by decide : 0 < 3)
    (hx.symm ▸ isIntegral_one)
  have ha₀ : IsIntegral ℤ a := IsIntegral.of_pow (by decide : 0 < 2) (by
    rw [ha,show (2:K) = 1+1 by ring]
    exact isIntegral_one.add isIntegral_one)
  have ht : (τ a)^2=2 := by rw [← map_pow,ha,show (2:K) = 1+1 by ring,map_add,map_one]; ring
  have hi : (τ w).im ≠ 0 := by
    intro he
    have hc := congrArg Complex.re (congrArg τ hw')
    simp [pow_two,he] at hc
    nlinarith [sq_nonneg ((τ w).re+1/2)]
  intro x
  exact full_plane (intEmb τ).range ⟨(⟨a,ha₀⟩ : 𝓞 K),rfl⟩ ht
    ⟨(⟨w,hw₀⟩ : 𝓞 K),rfl⟩ hi x

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open Placement.Terrace Atlas OrderTriple.Graph OrderTriple.Column Spectral
variable {K : Type} [Field K] [NumberField K] {H J α : Type} [Fintype H] [Fintype J]
    [LinearOrder H] [DecidableEq J] [LinearOrder α] [Fintype α] {rank : H → ℕ} {T : Layout}
    {G : Mesh α} {Y : ℕ → Pattern T K α} {n : ℕ} {sym : J → Fin (n+1)}
    {E : EndowmentGW K} {A₁ : TariffGW E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
open Relief Module
variable {Q : Finset Nat.Primes} {A D : ℝ}
    {C : RationalForms K J rank} {γ : BlockIndex rank → ℝ}
    {β : α → Gal(K/ℚ) → BlockIndex rank → ℕ}
    {size : Channel J rank → ℝ}
open Short

omit [Fintype J] [DecidableEq J] [LinearOrder H] in
lemma flag_voidGW (v : FinPlace K) (X : Tensor.RowData K (Channel J rank))
    (h : E.w v = 0) : effect X (E.flag v) = flagPay K (E.flag v) γ D := by
  have he : (E.flag v).w = 0 := by change E.w v * lp v = 0; rw [h,zero_mul]
  simp [effect,flagPay,flagWeight,he]

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
Three intervals of orders one, two and one on [8,23).
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] [IsTotallyComplex K]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (hs : Stage G Y n g F.ε z) (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentGW K} (a₀ : TariffGW E G rank) (sym : J → Fin (n+1))
    (R' : Forms K J rank) {d : H' → ℝ}
open Spectral
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles

include hp hx in
theorem compare_trialGW [IsGalois ℚ K] (ht : Stage G Y n g F.ε a₀.origin)
    (hg : Tiers w₀ U' d) (hw : 1 ≤ w₀) (hf : Formula L.C)
    (ho : Organized R' E.z Y sym a₀.orders)
    (m : ℕ) (S' : Finset (FinPlace K)) (hS : E.includes S') :
    let Q := Reduction.current L.office X' a j (Graph.symbols rank sym)
    let p := Tensor.raised L.floor X'.depth
    let κ := V.graphDilation a j a₀.origin
    (∑ v ∈ S', v.place.weight * loss Q X'.mat R' m L.top U' p d κ L.C v (E.flag v)) ≤
      discounted Q X'.mat R' m L.top U' p d L.C a₀.discount +
        billTotal L X' a (Graph.symbols rank sym) a₀.origin := by
  have hr := hp.ready (Nat.zero_le _)
  have hk : 0 < V.graphDilation a j a₀.origin := exp_pos _
  have hb := current_supply (s:=sym) (L':=R') (m:=m) (c₀:=j) (t:=d)
    L hk profiles hx hr.sign hr.pad (hg.pos.le.trans hg.top)
    (hr.range 0 (Nat.zero_le _)).height
  refine hb.comparisonGW hg hw (fun i => hx.floor.le.trans (hx.height i).1) a₀
    (V.dilation_folds a j a₀.origin) ho hk (fun i => ?_) hp.low L.C _ ?_ S' hS
  · exact (L.unit _ _ _).pure
  intro d' hd' _
  obtain ⟨b,t,hb',ht',hh⟩ := paid_capture hp ht j hx sym m R'
  exact joint_budget _ hd' hk hf hb' ht' hh

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] [IsTotallyComplex K]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (hs : Stage G Y n g F.ε z) (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable [IsGalois ℚ K] (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentGW K} (sym : J → Fin (n+1)) (R' : Forms K J rank) {d : H' → ℝ}

include hp h hs hf se in
lemma old_lossGW (hg : Tiers w₀ U' d) (hm : m ≤ 2*g.n 50000)
    (hv : g.r 2 ≤ log v.resPrime.val) (hS : E.includes S₀) :
    let sym' := Graph.symbols rank sym
    let p := Tensor.raised L.floor X'.depth
    q*I.mass*((∑ i, currentRefund L X' a j sym' z v i) -
      Fintype.card (A' × Channel J rank)*(fraction g v.resPrime*g.r 170000)) ≤
      loss (Reduction.current L.office X' a j sym') X'.mat R' (D^m) L.top U' p d
        (V.graphDilation a j z) L.C v (E.flag v) := by
  have hr := fraction_range g v.resPrime
  exact ordinary_lossGW _ _ _ _ _ _ _ _ (exp_pos _) (hS _ (hf.free _ hv).1)
    ⟨hr.1.le,hr.2⟩ (current_allowance hp hs j h hf se (Graph.symbols rank sym) hm hv)
    hg (h.bound hp) hp.coeff.degree

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] [IsTotallyComplex K]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (hs : Stage G Y n g F.ε z) (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable [IsGalois ℚ K] (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentGW K} (sym : J → Fin (n+1)) (R' : Forms K J rank) {d : H' → ℝ}
variable (hb : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))

include hp hs h hf se hb in
lemma large_primesGW (hg : Tiers w₀ U' d) (hm : m ≤ 2*g.n 50000)
    (hS : E.includes S₀) :
    let sym' := Graph.symbols rank sym
    let p := Tensor.raised L.floor X'.depth
    let Q := Reduction.current L.office X' a j sym'
    ∃ S₁ : Finset (FinPlace K), Disjoint S₀ S₁ ∧
      billTotal L X' a sym' z - terminal L X' a sym' z -
        q*I.mass*(Fintype.card (A' × Channel J rank)*g.r (-1000000)) ≤
      ∑ v ∈ S₁, v.place.weight * loss Q X'.mat R' (D^m) L.top U' p d
        (V.graphDilation a j z) L.C v (E.flag v) := by
  obtain ⟨Q,hQ,hq,hw⟩ := old_pool hp.toPlaced h.level j hf.size hf.estimate
  have hv (v : FinPlace K) (hv : v ∈ places K Q) := hQ _ (mem_places.mp hv)
  have ht := all_balance hp hs h.level j hf (Graph.symbols rank sym) hb
    (P':=Q) (fun x p h => hq p ⟨x,h⟩) X'
  refine ⟨places K Q,Finset.disjoint_left.mpr fun {v} he hu =>
    (hf.free v (hv v hu)).1 he,?_⟩
  exact aggregate (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) I.mass_pos.le)
    hw ht (fun v hu => old_lossGW hp hs j h hf se sym R' hg hm (hv v hu) hS)

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] [IsTotallyComplex K]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (hs : Stage G Y n g F.ε z) (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) (j : Fin (g.n 100)) (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable [IsGalois ℚ K] (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentGW K} (sym : J → Fin (n+1)) (R' : Forms K J rank) {d : H' → ℝ}
variable (hb : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))

include hp h se hb in
lemma restricted_comparisonGW (a₀ : TariffGW E G rank) (ht : Stage G Y n g F.ε a₀.origin)
    (hg : Tiers w₀ U' d) (hw : 1 ≤ w₀) (hF : Formula L.C)
    (ho : Organized R' E.z Y sym a₀.orders)
    (hm : m ≤ 2*g.n 50000) (hS : E.includes S₀) (hw' : Wide G a₀.origin S₀ g) :
    let sym' := Graph.symbols rank sym
    let Q := Reduction.current L.office X' a j sym'
    let p := Tensor.raised L.floor X'.depth
    let κ := V.graphDilation a j a₀.origin
    (∑ v ∈ S₀, v.place.weight * loss Q X'.mat R' (D^m) L.top U' p d κ L.C v (E.flag v)) ≤
      discounted Q X'.mat R' (D^m) L.top U' p d L.C a₀.discount +
        terminal L X' a sym' a₀.origin +
        q*I.mass*(Fintype.card (A' × Channel J rank)*g.r (-1000000)) := by
  obtain ⟨S₁,hn,h₁⟩ := large_primesGW hp ht j h hw' se sym R' hb hg hm hS
  have hs' : E.includes (S₀∪S₁) := fun v hv =>
    hS v (fun h => hv (mem_union_left _ h))
  have hc := compare_trialGW hp j h.toPrimed a₀ sym R' ht hg hw hF ho (D^m) _ hs'
  dsimp only at hc ⊢
  rw [sum_union hn] at hc
  linarith only [h₁,hc]

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentGW K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffGW E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [Nonempty A'] (ch : Checked L v₀ a j X' (Graph.symbols rank sym) U' R₁ paid)
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesGW A₁ Y sym)

include ch hb ho ht hd in
lemma Checked.width_rebateGW :
    meanCut L X' a j (Graph.symbols rank sym) R₁ (heat U' (d-A₁.discount)) ≤
      q*I.mass*Fintype.card A'*((𝔼 i, Graph.saving G A₁.orders R₁ A₁.discount
        (L.office.total (stepAt D g i) X')) + g.r (-35)) := by
  have hc := credit_bound ho V.room.empty hb.mat hb.rank_eq ch.cal.entry
  have hf : Falling R₁.rank (heat U' (d-A₁.discount)) U' := by
    rw [hb.rank_eq]
    exact ht.rebate _ _ hd
  exact ch.refund hf (fun y => forecast_sub _ _ _ _ _ hb.depth A₁.discount_pos hc)

include ch hm in
omit [Nonempty A'] in
lemma Checked.width_freeGW :
    (𝔼 i, Graph.saving G A₁.orders R₁ A₁.discount (L.office.total (stepAt D g i) X')) +
      volumes G A₁.origin Y (Graph.symbols rank sym) * L.office.meanWidth X' =
    Graph.saving G A₁.orders R₁ A₁.discount 0 +
      (𝔼 i, log (stepAt D g i) * volumes G A₁.origin Y (Graph.symbols rank sym)) := by
  let _ : Nonempty (Fin (g.n 50000)) := ⟨⟨0,g.n_pos _⟩⟩
  have hh := expect_congr (s:=univ) (t:=univ) rfl
    (fun i _ => remove_widthGW A₁ R₁ hm (L.office.meanWidth X') (stepAt D g i))
  rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const,Fintype.expect_const] at hh
  simp only [ch.short.width]
  exact hh

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentGW K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffGW E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [Nonempty A'] (ch : Checked L v₀ a j X' (Graph.symbols rank sym) U' R₁ paid)
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesGW A₁ Y sym)
variable {B : ∀ v : FinPlace K, Bank G z v} {t₀ : FinPlace K → ℝ}
    {Q : Finset Nat.Primes} (hD : D = productPrimes Q)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
variable (hv' : ∀ v ∈ places K Q, Payable (U':=U') (B v) Y sym (R₂ v) D g (t₀ v))
    (hf' : Remote g) (hz : Limit g 1 (exp (-z)))

def advantageGW (B : ∀ v : FinPlace K, Bank G z v) (Y : ℕ → Pattern T K α)
    (sym : J → Fin (n+1)) (A₁ : TariffGW E G rank) (d : H' → ℝ)
    (R₁ : Tensor.RowData K (Channel J rank))
    (R₂ : FinPlace K → Tensor.RowData K (Channel J rank))
    (t₀ : FinPlace K → ℝ) (Q : Finset Nat.Primes) :=
  ∑ v ∈ places K Q, v.place.weight *
    ((B v).deposits Y (Graph.symbols rank sym) + t₀ v -
      (Graph.shift R₁ (R₂ v) d (E.flag v) + pivotFee G A₁.orders d))

include ch hb ho ht hD hv hv' hf' hz se in
lemma Checked.lowerGW [Nonempty J] :
    q*I.mass*Fintype.card A'*
      ((𝔼 i, log (stepAt D g i) * volumes G z Y (Graph.symbols rank sym)) +
      advantageGW B Y sym A₁ d R₁ R₂ t₀ Q - supportWeight K Q*g.r (-30)) ≤
      ∑ v ∈ places K Q, v.place.weight *
        meanGap L X' a j (Graph.symbols rank sym) z v R₁ (R₂ v) := by
  refine sum_balances hD B Y (Graph.symbols rank sym) g t₀
    (fun v => Graph.shift R₁ (R₂ v) d (E.flag v) + pivotFee G A₁.orders d) _ _ ?_
  intro v hv₀
  obtain ⟨hc,hs,u,hu,hg,l,hl,h⟩ := hv' v hv₀
  have hm := hv v hv₀
  have hd := credit_bound ho V.room.empty hb.mat hb.rank_eq ch.cal.entry
  have he : v.resPrime.val ∣ D := (prime_factor hv₀).trans hD.symm.dvd
  refine ch.loss (s:=sym) (e:=Sum.inl) (R':=R₂ v) se (fun _ => rfl) he hu hg hl h hf' hz hc hs ?_
  intro y
  exact
    forecast_mixed R₁ (R₂ v) d U' y (E.flag v) hb.depth hm.depth (hb.lengths hm)
      (fun i => ht.pos.le.trans (ht.bot i)) hd

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentGW K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffGW E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [Nonempty A'] (ch : Checked L v₀ a j X' (Graph.symbols rank sym) U' R₁ paid)
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesGW A₁ Y sym)
variable {B : ∀ v : FinPlace K, Bank G z v} {t₀ : FinPlace K → ℝ}
    {Q : Finset Nat.Primes} (hD : D = productPrimes Q)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
variable [IsGalois ℚ K] [IsTotallyComplex K]
    (hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))
    (hst : Stage G Y n g F.ε A₁.origin) (hw : 1 ≤ w₀) (hF : Formula L.C)
    (hS : E.includes (places K Q)) (hw' : Wide G A₁.origin (places K Q) g)

include ch hb ho ht hv hbal hst hw hF hS hw' se in
omit [Nonempty A'] in
lemma Checked.upper_meanGW :
    (∑ v ∈ places K Q, v.place.weight *
      meanGap L X' a j (Graph.symbols rank sym) A₁.origin v R₁ (R₂ v)) ≤
    meanCut L X' a j (Graph.symbols rank sym) R₁ (heat U' (d-A₁.discount)) +
      terminal L X' a (Graph.symbols rank sym) A₁.origin +
      q*I.mass*(Fintype.card (A' × Channel J rank)*g.r (-1000000)) := by
  let _ : Nonempty (Fin (g.n 50000)) := ⟨⟨0,g.n_pos _⟩⟩
  have he (i : Fin (g.n 50000)) := restricted_comparisonGW ch.mount j ch.short se sym R
    hbal A₁ hst ht hw hF ho (m:=i.val+1) (by omega) hS hw'
  have hg := expect_le_expect (s:=univ) fun i _ => he i
  dsimp only [meanGap,meanCut] at hg ⊢
  rw [expect_sum_comm,expect_add_distrib,expect_add_distrib,Fintype.expect_const,
    Fintype.expect_const] at hg
  simp only [hb.mat,hb.depth,stepAt,Ladder.prefixList]
  refine le_trans (sum_le_sum ?_) hg
  intro v hx
  rw [mul_expect,(hv v hx).mat,(hv v hx).depth]
  exact le_rfl

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentGW K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffGW E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [Nonempty A'] (ch : Checked L v₀ a j X' (Graph.symbols rank sym) U' R₁ paid)
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesGW A₁ Y sym)
variable {B : ∀ v : FinPlace K, Bank G z v} {t₀ : FinPlace K → ℝ}
    {Q : Finset Nat.Primes} (hD : D = productPrimes Q)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
variable [IsGalois ℚ K] [IsTotallyComplex K]
    (hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))
    (hst : Stage G Y n g F.ε A₁.origin) (hw : 1 ≤ w₀) (hF : Formula L.C)
    (hS : E.includes (places K Q)) (hw' : Wide G A₁.origin (places K Q) g)

include ch hb ho ht hd hm hv hbal hst hw hF hS hw' se in
lemma Checked.upperGW :
    (∑ v ∈ places K Q, v.place.weight *
      meanGap L X' a j (Graph.symbols rank sym) A₁.origin v R₁ (R₂ v)) ≤
    q*I.mass*Fintype.card A'*
      ((𝔼 i, log (stepAt D g i) * volumes G A₁.origin Y (Graph.symbols rank sym)) +
       (Graph.saving G A₁.orders R₁ A₁.discount 0 +
        nominal G A₁.origin F.ε Y (Graph.symbols rank sym)) +
        (g.r (-35)+Fintype.card (Channel J rank)*g.r (-1000000))) := by
  have h₁ := ch.upper_meanGW se hb ho ht hv hbal hst hw hF hS hw'
  have h₂ := ch.width_rebateGW hb ho ht hd
  have h₃ := ch.width_freeGW hm
  rw [terminal_eq,Fintype.card_prod,Nat.cast_mul] at h₁
  refine le_trans (h₁.trans (add_le_add (add_le_add h₂ le_rfl) le_rfl)) ?_
  exact le_of_eq (by linear_combination q*I.mass*Fintype.card A' * h₃)

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentGW K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffGW E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [Nonempty A'] (ch : Checked L v₀ a j X' (Graph.symbols rank sym) U' R₁ paid)
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesGW A₁ Y sym)
variable {B : ∀ v : FinPlace K, Bank G z v} {t₀ : FinPlace K → ℝ}
    {Q : Finset Nat.Primes} (hD : D = productPrimes Q)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
variable [IsGalois ℚ K] [IsTotallyComplex K]
    (hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))
    (hst : Stage G Y n g F.ε A₁.origin) (hw : 1 ≤ w₀) (hF : Formula L.C)
    (hS : E.includes (places K Q)) (hw' : Wide G A₁.origin (places K Q) g)
variable [Nonempty J] {banks : ∀ v, Bank G A₁.origin v}
    (hp' : ∀ v ∈ places K Q, Payable (U':=U') (banks v) Y sym (R₂ v) D g (t₀ v))

include ch hb ho ht hd hm hD hv hp' hbal hst hw hF hS hw' se in
lemma Checked.netGW :
    advantageGW banks Y sym A₁ d R₁ R₂ t₀ Q ≤
      Graph.saving G A₁.orders R₁ A₁.discount 0 +
      nominal G A₁.origin F.ε Y (Graph.symbols rank sym) +
      trialError K (Channel J rank) Q g := by
  have hlo := ch.lowerGW se hb ho ht hD hv hp' hst.far hw'.lower
  have hup := ch.upperGW se hb ho ht hd hm hv hbal hst hw hF hS hw'
  have h₁ := (mul_le_mul_iff_right₀ (volume_pos I q A')).mp (hlo.trans hup)
  unfold trialError
  linarith only [h₁]

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentGW K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffGW E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [Nonempty A'] (ch : Checked L v₀ a j X' (Graph.symbols rank sym) U' R₁ paid)
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesGW A₁ Y sym)
variable {B : ∀ v : FinPlace K, Bank G z v} {t₀ : FinPlace K → ℝ}
    {Q : Finset Nat.Primes} (hD : D = productPrimes Q)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
variable [IsGalois ℚ K] [IsTotallyComplex K]
    (hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))
    (hst : Stage G Y n g F.ε A₁.origin) (hw : 1 ≤ w₀) (hF : Formula L.C)
    (hS : E.includes (places K Q)) (hw' : Wide G A₁.origin (places K Q) g)
variable [Nonempty J] {banks : ∀ v, Bank G A₁.origin v}
    (hp' : ∀ v ∈ places K Q, Payable (U':=U') (banks v) Y sym (R₂ v) D g (t₀ v))

include hb ho ht hd hm hD hv hp' hbal hst hw hF hS hw' se in
lemma dossier_costGW (hx : Dossier L v₀ U' (Graph.symbols rank sym) R₁) :
    advantageGW banks Y sym A₁ d R₁ R₂ t₀ Q ≤
      Graph.saving G A₁.orders R₁ A₁.discount 0 +
      nominal G A₁.origin F.ε Y (Graph.symbols rank sym) +
      trialError K (Channel J rank) Q g := by
  obtain ⟨A,fi,pop,dec,a₁,X₀,i₀,p₀,hh,h₁,h₂,h₃⟩ := hx
  have eq : dec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst dec
  have hc : Checked L v₀ a₁ i₀ X₀ (Graph.symbols rank sym) U' R₁ p₀ :=
    ⟨hh,h₁,h₂,h₃⟩
  exact hc.netGW se hb ho ht hd hm hD hv hbal hst hw hF hS hw' hp'

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentGW K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffGW E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}

variable [IsGalois ℚ K] [IsTotallyComplex K] [Nonempty J]
    {Q : Finset Nat.Primes} {banks : ∀ v, Bank G A₁.origin v} {t₀ : FinPlace K → ℝ}
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesGW A₁ Y sym)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
    (hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))
    (hw : 1 ≤ w₀) (hS : E.includes (places K Q))
    (hem : ∀ k, Y 0 k = ∅)
    (hdr : 1 < productPrimes Q)
    (hwt : ∀ v ∈ places K Q, ∀ i : BlockIndex rank, 2*|Short.flagWeight (E.flag v) i.2| ≤ w₀)
    (hp' : ∀ v ∈ places K Q, Bid (banks v) Y sym R U' d (E.flag v) (t₀ v))
include hb ho ht hd hm hv hbal hw hS hem hdr hwt hp' se in
theorem all_historiesGW (he : 0 < ε) :
    ∀ᶠ g : Rate in atTop,
      advantageGW banks Y sym A₁ d R₁ R₂ t₀ Q ≤
        Graph.saving G A₁.orders R₁ A₁.discount 0 +
        nominal G A₁.origin ε Y (Graph.symbols rank sym) +
        trialError K (Channel J rank) Q g := by
  obtain ⟨C₁,hC⟩ := supply_prices (supply_denseGW E)
  have hf : Falling R₁.rank R₁.depth U' := by
    rw [hb.rank_eq,hb.depth]
    exact ht.untouched J rank
  have hi : Function.Injective R₁.rank := by rw [hb.rank_eq]; apply distinct
  have hc := calibration profiles bose se (frames K) hdr he hem
    (ht.pos.le.trans ht.top) hb.normal hi hf.ordered hf.bound hb.width
  have hj : ∀ᶠ g : Rate in atTop, ∀ v ∈ places K Q,
      Payable (U':=U') (banks v) Y sym (R₂ v) (productPrimes Q) g (t₀ v) :=
    (eventually_all_finset _).mpr fun v hx =>
      (hp' v hx).payable (hv v hx) (hwt v hx) (Nat.zero_lt_of_lt hdr) ht
  filter_upwards [hc,hj,stage (G:=G) (Y:=Y) (n:=n) A₁.origin he,wide G A₁.origin (places K Q)]
    with g hg hj hs hw'
  obtain ⟨p,⟨r⟩⟩ := hg C₁
  rw [← p.tolerance] at hs ⊢
  exact dossier_costGW se hb ho ht hd hm rfl hv hbal hs hw
    (by rw [p.data.price]; exact hC) hS hw' hj r

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q]
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentGW K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffGW E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}

variable [IsGalois ℚ K] [IsTotallyComplex K] [Nonempty J]
    {Q : Finset Nat.Primes} {banks : ∀ v, Bank G A₁.origin v} {t₀ : FinPlace K → ℝ}
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesGW A₁ Y sym)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
    (hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))
    (hw : 1 ≤ w₀) (hS : E.includes (places K Q))
    (hem : ∀ k, Y 0 k = ∅)
    (hdr : 1 < productPrimes Q)
    (hwt : ∀ v ∈ places K Q, ∀ i : BlockIndex rank, 2*|Short.flagWeight (E.flag v) i.2| ≤ w₀)
    (hp' : ∀ v ∈ places K Q, Bid (banks v) Y sym R U' d (E.flag v) (t₀ v))

include hb ho ht hd hm hv hbal hw hS hem hdr hwt hp' se in
theorem graph_balanceGW :
    advantageGW banks Y sym A₁ d R₁ R₂ t₀ Q ≤
      Graph.saving G A₁.orders R₁ A₁.discount 0 +
      nominal G A₁.origin 0 Y (Graph.symbols rank sym) := by
  have he := (nominal_cont G A₁.origin Y (Graph.symbols rank sym)).continuousWithinAt
    (x:=0) (s:=Set.Ioi 0)
  refine ge_of_tendsto (tendsto_const_nhds.add he) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hh := all_historiesGW se hb ho ht hd hm hv hbal hw hS hem hdr hwt hp' hε
  simpa only [add_zero] using ge_of_tendsto
    (tendsto_const_nhds.add (trial_error K (Channel J rank) Q)) hh

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open Placement.Terrace Atlas OrderTriple.Graph OrderTriple.Column Spectral
variable {K : Type} [Field K] [NumberField K] {H J α : Type} [Fintype H] [Fintype J]
    [LinearOrder H] [DecidableEq J] [LinearOrder α] [Fintype α] {rank : H → ℕ} {T : Layout}
    {G : Mesh α} {Y : ℕ → Pattern T K α} {n : ℕ} {sym : J → Fin (n+1)}
    {E : EndowmentGW K} {A₁ : TariffGW E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
variable [IsGalois ℚ K]
open OrderTriple.Mass
variable (ho : Organized R E.z Y sym A₁.orders)
    (hpay : ∀ v, AcceptGW E.cover E.y v (E.w v) (r v) (E.f v))
    (hs : DepictsGW (tile G A₁.origin) A₁.base E.cover)
open Relief Module
variable [IsTotallyComplex K] [Nonempty J] {Q : Finset Nat.Primes}
    {M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin)}
    {X : Tensor.RowData K (Channel J rank)} {X' : FinPlace K → Tensor.RowData K (Channel J rank)}
    (hx : Graph.Fixed R (Reduction.bare G Y (Graph.symbols rank sym)) X)
    (hy : ∀ v, Combo R (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v) (fun _ => true) (X' v))
structure SessionGW (A₁ : TariffGW E G rank) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    (Q : Finset Nat.Primes) : Prop where
  hm : MatchesGW A₁ Y sym
  hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val)
  hS : E.includes (places K Q)
  hem : ∀ k, Y 0 k = ∅
  hdr : 1 < productPrimes Q

def revenueGW (ho : Organized R E.z Y sym A₁.orders) (r : FinPlace K → ℝ)
    (M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin))
    (X' : FinPlace K → Tensor.RowData K (Channel J rank)) (Q : Finset Nat.Primes) (ε : ℝ) :=
  ∑ v ∈ places K Q, v.place.weight *
    ((station (M v)).deposits Y (Graph.symbols rank sym) + scoreGW ho (M v) r -
      effect (X' v) (E.flag v) - ε)

omit [DecidableEq J] [IsTotallyComplex K] [Nonempty J] in
lemma revenue_contGW : Continuous (revenueGW ho r M X' Q) := by
  unfold revenueGW
  fun_prop

omit [Nonempty J] in
include hy in
lemma revenue_eqGW {Z : Tensor.RowData K (Channel J rank)}
    {Z' : FinPlace K → Tensor.RowData K (Channel J rank)}
    (hb : Graph.Basis R U d (Reduction.bare G Y (Graph.symbols rank sym)) Z)
    (hv : ∀ v ∈ places K Q, Variant R U d (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v) (Z' v)) :
    revenueGW ho r M X' Q ε = advantageGW (fun v => station (M v)) Y sym A₁ d Z Z'
      (fun v => scoreGW ho (M v) r + pivotFee G A₁.orders d - ε) Q := by
  refine sum_congr rfl fun v he => ?_
  rw [hb.shift_eq (hv v he),effect,effect,((hv v he).combo.equal (hy v))]
  ring

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open Placement.Terrace Atlas OrderTriple.Graph OrderTriple.Column Spectral
variable {K : Type} [Field K] [NumberField K] {H J α : Type} [Fintype H] [Fintype J]
    [LinearOrder H] [DecidableEq J] [LinearOrder α] [Fintype α] {rank : H → ℕ} {T : Layout}
    {G : Mesh α} {Y : ℕ → Pattern T K α} {n : ℕ} {sym : J → Fin (n+1)}
    {E : EndowmentGW K} {A₁ : TariffGW E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
open Relief Module
variable {Q : Finset Nat.Primes} {A D : ℝ}
    {C : RationalForms K J rank} {γ : BlockIndex rank → ℝ}
    {β : α → Gal(K/ℚ) → BlockIndex rank → ℕ}
    {size : Channel J rank → ℝ}
variable {M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin)}
    (D₀ : Delivery C E.z Y sym A₁.orders)
    (e : Enlargement C (Reduction.bare G Y (Graph.symbols rank sym)) A)
    {X : Tensor.RowData K (Channel J rank)} {X' : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [IsGalois ℚ K]
def grossAtGW (A₁ : TariffGW E G rank) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    (r : FinPlace K → ℝ) (v : FinPlace K) (M : Mosaic v.resPrime (tile G A₁.origin)) :=
  (station M).deposits Y (Graph.symbols rank sym) +
    totalIndex rank * monicIncome M (ground v) A₁.base E.z (E.flag v) (E.principal r v) +
    means ((ground v).prism K) M rank A₁.base (extraOrderGW A₁) -
    packetCharges ((ground v).prism K) M (Graph.counts Y sym)

def grossGW (A₁ : TariffGW E G rank) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    (r : FinPlace K → ℝ) (M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin))
    (Q : Finset Nat.Primes) :=
  localSum Q (fun v => grossAtGW A₁ Y sym r v (M v))

lemma gross_identityGW :
    ∀ᶠ Q in atTop, ∀ X', revenueGW (delivered D₀ e) r M X' Q 0 =
      grossGW A₁ Y sym r M Q -
        (totalPrice D₀ e G A₁.origin - ∑ j, volume G A₁.origin (Y (sym j).val) * log (e.t j)) -
        localSum Q (fun v => effect (X' v) (E.flag v)) := by
  filter_upwards [integrated_chart D₀ e G A₁.origin] with Q hQ X'
  rw [← hQ,grossGW,← local_sub,← local_sub]
  refine sum_congr rfl fun v _ => ?_
  simp only [scoreGW,netAt,grossAtGW]
  congr 1
  exact (show ∀ a b c d e f : ℝ, a+(b+c-d-e)-f-0 = a+b+c-e-d-f by intros; ring) _ _ _ _ _ _

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open Placement.Terrace Atlas OrderTriple.Graph OrderTriple.Column Spectral
variable {K : Type} [Field K] [NumberField K] {H J α : Type} [Fintype H] [Fintype J]
    [LinearOrder H] [DecidableEq J] [LinearOrder α] [Fintype α] {rank : H → ℕ} {T : Layout}
    {G : Mesh α} {Y : ℕ → Pattern T K α} {n : ℕ} {sym : J → Fin (n+1)}
    {E : EndowmentGW K} {A₁ : TariffGW E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
open Relief Module
variable {Q : Finset Nat.Primes} {A D : ℝ}
    {C : RationalForms K J rank} {γ : BlockIndex rank → ℝ}
    {β : α → Gal(K/ℚ) → BlockIndex rank → ℕ}
    {size : Channel J rank → ℝ}
variable {M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin)}
    (D₀ : Delivery C E.z Y sym A₁.orders)
    (e : Enlargement C (Reduction.bare G Y (Graph.symbols rank sym)) A)
    {X : Tensor.RowData K (Channel J rank)} {X' : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [IsGalois ℚ K]
def fixedPayGW (A₁ : TariffGW E G rank) (γ : BlockIndex rank → ℝ) (D : ℝ) :=
  ∑ i : BlockIndex rank, A₁.discount i.1 *
    (assigned G A₁.orders i - finrank ℚ K * (γ i - D))

omit [IsGalois ℚ K] [DecidableEq J] [LinearOrder H] in
lemma fixed_payGW (hm : MatchesGW A₁ Y sym)
    (h : ∀ i, |Graph.length X (.inr i) - finrank ℚ K * (γ i-A)| ≤ finrank ℚ K * D) :
    Graph.saving G A₁.orders X A₁.discount 0 ≤ fixedPayGW A₁ γ D +
      volumes G A₁.origin Y (Graph.symbols rank sym) * A := by
  rw [show volumes G A₁.origin Y (Graph.symbols rank sym) =
    finrank ℚ K * ∑ i : BlockIndex rank, A₁.discount i.1 from hm,Graph.saving,fixedPayGW,
    Finset.mul_sum,Finset.sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have ha := (abs_le.mp (h i)).1
  linarith [mul_le_mul_of_nonneg_left ha (A₁.discount_pos i.1)]

omit [IsGalois ℚ K] [DecidableEq J] [LinearOrder H] in
lemma enlargement_costGW (hem : ∀ k, Y 0 k = ∅) :
    volumes G A₁.origin Y (Graph.symbols rank sym) * A + narrow G A₁.origin Y sym ≤
      ∑ j, volume G A₁.origin (Y (sym j).val) * log (e.t j) := by
  rw [pure_volumes rank hem,volumes,narrow,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (e.log_min j) (unit_cost_nonneg ..)

end OrderTriple.Press
end
