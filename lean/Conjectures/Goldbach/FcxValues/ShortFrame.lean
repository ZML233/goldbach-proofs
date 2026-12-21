import Conjectures.Goldbach.FcxValues.ShortPort

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.ShortFrame.
-/

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.Frame with distinct profile names.
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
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

lemma balanced_rateGLG (h : ∀ v, 0 ≤ w v) (hb : BalancedGLG k f w)
    (hs : ∀ v, v ∉ S → w v = 0) (hx : x ≠ 0) :
    ∑ v ∈ S, v.place.weight * bias (setWeights f w h v) x ≤ Energy.RGLG k/2 := by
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
  apply le_trans _ (div_nonneg (Energy.mass_posGLG k).le zero_le_two)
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

lemma uniformGLG [IsGalois ℚ K] (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0)
    (hy : ReadyGLG y) (h : ∀ v, 0 ≤ w v) (hw : w.HasFiniteSupport) (hb : BalancedGLG k f w)
    (hR : Energy.RGLG k ≤ L.R) (U : Finset (FinPlace K)) :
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
      (balanced_rateGLG h hb hs hx).trans (div_le_div_of_nonneg_right hR zero_le_two)⟩,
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

theorem lawGLG (lo : Jets.Lower K)
    (ht : ∀ h j, 0 ≤ (Y h).t j) (hT : T.Pure) (hI : ∀ h, (Y h).cut = .full I)
    {fee : ℝ} (hR : Energy.RGLG cover ≤ L.R)
    (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0) (hy : Quadratic.ReadyGLG y)
    (h : ∀ v, 0 ≤ w v) (hw : w.HasFiniteSupport) (hb : BalancedGLG cover f w)
    (hs : ∀ᶠ v in cofinite, Y.Fed T κ I L (y 1/y 0) U v)
    (hc : ∀ h σ, d h ≤ delta L (rank h) (U h σ))
    (hj : ∀ b : H → ℝ, ∀ hb : ∀ h, 0 ≤ b h, b ≤ d → Y.Joint hb hk P T fee)
    (S : Finset (FinPlace K)) (hS : ∀ v, v ∉ S → w v = 0) :
    Y.debt κ P T (Task.setWeights f w h) S ≤
      P.C.cost (T+Y.taps d)-P.C.cost (T+Y.taps 0)+fee := by
  obtain ⟨M,hf,hz,hsub,_⟩ := Task.uniformGLG h₀ hi hy h hw hb hR S
  obtain ⟨δ,hδ,hδ'⟩ := step L rank U
  obtain ⟨B,hB⟩ := outer L U
  refine (Y.trim hk P T hT hsub (fun v hv => by simp [Task.setWeights,hS v hv])).trans ?_
  rw [← hf]
  apply Y.neutral hd hk P T lo ht hT hB hδ ((Energy.mass_posGLG cover).trans_le hR) _ hc hj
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
structure EndowmentGLG (K : Type) [Field K] [NumberField K] where
  cover : Cover
  y : Fin 2 → K
  first : y 0 ≠ 0
  irr : ∀ t : ℚ, y 1 ≠ t*y 0
  ready : Quadratic.ReadyGLG y
  f : FinPlace K → Spectral.Flag
  w : FinPlace K → ℝ
  pos : ∀ v, 0 ≤ w v
  finite : w.HasFiniteSupport
  stable : BalancedGLG cover f w

namespace EndowmentGLG
variable (E : EndowmentGLG K)
def flag := Task.setWeights E.f E.w E.pos
def z := E.y 1 / E.y 0
def includes (S : Finset (FinPlace K)) := ∀ v, v ∉ S → E.w v = 0

def core := (show (Function.support E.w).Finite from E.finite).toFinset

lemma core_includes : E.includes E.core := by
  intro v hv
  by_contra h'
  exact hv (by simp [core,Function.mem_support,h'])

end EndowmentGLG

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
variable {α : Type} [LinearOrder α] [Fintype α] {G : Mesh α} {E : EndowmentGLG K}

structure TariffGLG (E : EndowmentGLG K) (G : Mesh α) (rank : H → ℕ) where
  origin : ℝ
  base : α → ℕ
  enough : Energy.RGLG E.cover ≤ (Layers.mk (site G origin) base).R
  m : ℕ
  nz : NeZero m
  residueGLG : Gal(K/ℚ) →* (ZMod m)ˣ
  law : ∀ᶠ v : FinPlace K in cofinite, (residueGLG (frob v):ZMod m) = v.resPrime.val
  offset : H → (ZMod m)ˣ → α → ℕ

namespace TariffGLG
variable (a : TariffGLG E G rank)
instance : NeZero a.m := a.nz

def profile : Layers α := ⟨site G a.origin,a.base⟩
def orders := countAt rank a.profile a.offset a.residueGLG
def discount (h : H) := Short.delta a.profile (rank h)
  (fun i => ⟨a.profile.band,a.offset h i⟩)

omit [Fintype H] in
lemma discount_pos (h : H) : 0 ≤ a.discount h := by
  have hp : 0 < a.profile.R := (Energy.mass_posGLG _).trans_le a.enough
  unfold discount Short.delta Scalar.mean
  have h₀ : 0 ≤ Quadratic.fraction a.m := by unfold Quadratic.fraction; positivity
  refine add_nonneg (mul_nonneg h₀ (sum_nonneg fun i _ => ?_)) (by positivity)
  exact sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (Band.width_pos _).le

omit [Fintype H] in
lemma discount_eq (h : H) (σ : Gal(K/ℚ)) :
    a.discount h = Short.delta a.profile (rank h) (rates a.profile a.offset a.residueGLG h σ) :=
  (delta_eq _ _ _ _ _ _).symm

end TariffGLG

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

lemma Provides.comparisonGLG [IsGalois ℚ K] {B : α → Arc}
    (hs : Provides V M L m s U d u Y f B κ)
    {w : ℝ} (hg : Tiers w U u) (hw : 1 ≤ w) (hd : ∀ i, 0 ≤ d i)
    {Z : EndowmentGLG K} (a : TariffGLG Z G rank)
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
  refine (coords V M d u).lawGLG a.discount_pos hk C (capture V M L m s U d)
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
    {v : FinPlace K} {κ w₀ t : ℝ} {E : EndowmentGLG K} {g : Rate}
    {c : D × Channel P rank → ℝ} {C : PriceSystem K}

local instance : Costs := Cone.costs
local instance : Bose := bose

lemma ordinary_lossGLG (hk : 0 < κ) (hv : E.w v = 0)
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
  exact (coords V M d u).free (f:=E.flag) (v:=v) hk C _ (by simp [EndowmentGLG.flag,Task.setWeights,hv])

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
variable {E : EndowmentGLG K} {r : FinPlace K → ℝ}

namespace EndowmentGLG

def principal (E : EndowmentGLG K) (r : FinPlace K → ℝ) (v : FinPlace K) :=
  (r v + Energy.contactGLG E.cover v.resPrime/2)/lp v + Shape.square.penalty (E.f v)*E.w v

lemma normal (E : EndowmentGLG K) : E.y 0 * E.z = E.y 1 := mul_div_cancel₀ _ E.first

lemma lift_point (E : EndowmentGLG K) :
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

lemma recenter (h : AcceptGLG E.cover E.y v (E.w v) (r v) (E.f v))
    (h₀ : x 0 ≠ 0) (he : (x 0:K)*E.z = x 1) :
    (E.flag v).pivot (position x) ≠ 0 ∧
      ∀ C : Fontaine v.resPrime,
        PayGLG C (emb v 1 ((E.flag v).slope (position x))) E.cover (E.w v) (E.principal r v) := by
  have h₁ : position x 0 ≠ 0 := by unfold position; exact_mod_cast h₀
  change position x 0 * E.z = position x 1 at he
  have hp : (E.flag v).pivot E.y ≠ 0 := h.2.1
  rw [pivot_monic E.normal] at hp
  refine ⟨by rw [pivot_monic he]; exact mul_ne_zero h₁ (right_ne_zero_of_mul hp),?_⟩
  rw [slope_monic he h₁,← slope_monic E.normal E.first]
  exact h.2.2.2

end EndowmentGLG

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
variable {E : EndowmentGLG K} {r : FinPlace K → ℝ}
variable [IsGalois ℚ K]
    (hpay : ∀ v, AcceptGLG E.cover E.y v (E.w v) (r v) (E.f v))
    (hs : DepictsGLG f q E.cover) (hf : ∀ i j, i ≠ j → ∀ r ∈ f i, r ∉ f j)

def SelectedGLG (E : EndowmentGLG K) (r : FinPlace K → ℝ) (q : α → ℕ)
    (x : Fin 2 → 𝓞 K) (v : FinPlace K) (M : Mosaic v.resPrime f) :=
  ∃ hp : (E.flag v).pivot (position x) ≠ 0,
    Nonempty (Portfolio (ground v) M q hp (E.principal r v))

include hpay hs hf in
lemma select_portfolioGLG (h₀ : x 0 ≠ 0) (he : (x 0:K)*E.z = x 1) (v : FinPlace K) :
    ∃ M : Mosaic v.resPrime f, SelectedGLG E r q x v M := by
  obtain ⟨hp,hp'⟩ := EndowmentGLG.recenter (hpay v) h₀ he
  obtain ⟨M,hM⟩ := portfolioGLG hp hs (uniform_coherent _) (E.pos v) rfl (hp' (ground v)) hf
  exact ⟨M,hp,hM⟩

variable [DecidableEq P]
lemma chosen_ordersGLG
    (T : ∀ i τ, Adapted L E.z τ (w i τ) (demand rank q O i τ))
    (hw : ∀ i τ j, w i τ j ≤ N₀) (h₀ : x 0 ≠ 0) (he : (x 0:K)*E.z = x 1)
    (hv : Available v ((ground v).prism K)) (hM : SelectedGLG E r q x v M) :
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
    {E : EndowmentGLG K} {A₁ : TariffGLG E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
def extraOrderGLG (A₁ : TariffGLG E G rank) (h : H) : Orders K α :=
  fun i τ => A₁.offset h (A₁.residueGLG τ) i

variable [IsGalois ℚ K]
local instance : Costs := Cone.costs
local instance : Bose := bose

def scoreGLG (ho : Organized R E.z Y sym A₁.orders)
    (M : Mosaic v.resPrime (tile G A₁.origin)) (r : FinPlace K → ℝ) :=
  netAt (q:=A₁.base) (O:=extraOrderGLG A₁) ho M (ground v) (E.flag v) (Fintype.card T.Loc)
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
    {E : EndowmentGLG K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffGLG E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
def MatchesGLG (a : TariffGLG E G rank) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1)) :=
  volumes G a.origin Y (Graph.symbols rank sym) =
    finrank ℚ K * ∑ i : BlockIndex rank, a.discount i.1

omit [DecidableEq J] [LinearOrder H'] in
lemma remove_widthGLG (a : TariffGLG E G rank) (X : Tensor.RowData K (Channel J rank))
    (hm : MatchesGLG a Y sym) (W : ℝ) (m : ℕ) :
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
lemma supply_denseGLG (E : EndowmentGLG K) (τ : K →+* ℂ) : DenseRange (intEmb τ) := by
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
    {E : EndowmentGLG K} {A₁ : TariffGLG E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
open Relief Module
variable {Q : Finset Nat.Primes} {A D : ℝ}
    {C : RationalForms K J rank} {γ : BlockIndex rank → ℝ}
    {β : α → Gal(K/ℚ) → BlockIndex rank → ℕ}
    {size : Channel J rank → ℝ}
open Short

omit [Fintype J] [DecidableEq J] [LinearOrder H] in
lemma flag_voidGLG (v : FinPlace K) (X : Tensor.RowData K (Channel J rank))
    (h : E.w v = 0) : effect X (E.flag v) = flagPay K (E.flag v) γ D := by
  have he : (E.flag v).w = 0 := by change E.w v * lp v = 0; rw [h,zero_mul]
  simp [effect,flagPay,flagWeight,he]

end OrderTriple.Press
end
