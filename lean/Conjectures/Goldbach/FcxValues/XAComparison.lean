import Conjectures.Goldbach.FcxValues.XAProfile
import Conjectures.Erdos.Oai14OrderTriple.SpectralPrice2

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.XAComparison.
-/

/-
SPDX-License-Identifier: Apache-2.0
Local quotes and stability for the two frequency intervals.
Adapted for the interval [2,5) and [5,8) from the OpenAI NumberTheory
constructions in Conjectures.Erdos.Oai14OrderTriple under Apache-2.0.
Source modules include FourthRoots, Stability.
-/

noncomputable section
namespace OrderTriple
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K] {k : CoverXA}

def QuoteXA (k : CoverXA) (y : Fin 2 → K) (v : FinPlace K) (r : ℝ) : Prop :=
  ∃ (F : Flag) (c d : ℝ), 0 ≤ c ∧ d ≤ c ∧ F.pivot y ≠ 0 ∧
    JBound (v.embedding (F.slope y)) c d ∧
    OfferXA (Shape.hex.penalty F) c d k v.resPrime.val (r/lp v)

lemma ae_freeXA (k : CoverXA) {y : Fin 2 → K} (hy : y 0 ≠ 0) :
    ∀ᶠ v : FinPlace K in cofinite, QuoteXA k y v 0 := by
  let F := Shape.bare !![1, 0; 0, 1] (by simp [Matrix.det_fin_two])
  filter_upwards [ae_jet (F.slope y)] with v hv
  refine ⟨F,0,0,le_rfl,le_rfl,?_,hv,?_⟩
  · simpa [F,Shape.bare,Flag.pivot,Flag.β] using hy
  rw [zero_div]
  exact OfferXA.trivial _ _ _

namespace Height
open Shape
variable {a b w z : K}
lemma quote_adjXA (v : FinPlace K) (hz : z^3 = a/b) {d : ℝ}
    (hl : LocalXA k (v.embedding w) (v.embedding a) (v.embedding b) d) :
    QuoteXA k (hex.row w z) v (d * lp v - adj w z a b v) := by
  obtain ⟨F,c,t,r,hc,ht,hne,hj,ho,hr⟩ :=
    hl (v.embedding z) (by rw [← map_pow,hz,map_div₀])
  have he : (fun j => v.embedding (hex.row w z j)) = hex.row (v.embedding w) (v.embedding z) :=
    funext (hex.map_row _ _ _)
  refine ⟨F,c,t,hc,ht,?_,?_,ho.mono ?_⟩
  · rw [← he,← Flag.map_pivot] at hne
    exact (map_ne_zero _).mp hne
  · rwa [Flag.map_slope,he]
  rw [adj,corr,sub_div,add_div, mul_div_cancel_right₀ _ (lp_pos v).ne',
    mul_div_cancel_right₀ _ (lp_pos v).ne']
  unfold lp
  linarith only [hr]

end Height
end OrderTriple
end

noncomputable section
namespace OrderTriple
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column

variable {E : Type} [Field E] [NumberField E] {k : CoverXA}

def ReadXA (k : CoverXA) (y : Fin 2 → E) (v : FinPlace E) (w r : ℝ) : Prop :=
  ∃ A : Flag, 0 ≤ w ∧ A.pivot y ≠ 0 ∧
    VBound v.resPrime.val (v.embedding (A.slope y)) 0 ∧
    ∀ F : Jets.Fontaine v.resPrime, PayXA F (v.embedding (A.slope y)) k w
      ((r + contactXA k v.resPrime/2)/lp v + Shape.hex.penalty A*w)

end OrderTriple
end

noncomputable section
namespace OrderTriple.Mass
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Spectral Weighted NumberField Real Cyclic.Bridge
open Column Energy
variable {K : Type} [Field K] [NumberField K]
variable {y : Fin 2 → K} {k : CoverXA} {v : FinPlace K} {w r : ℝ} {A : Flag}

def AcceptXA (k : CoverXA) (y : Fin 2 → K) (v : FinPlace K) (w r : ℝ) (A : Flag) : Prop :=
  0 ≤ w ∧ A.pivot y ≠ 0 ∧ VBound v.resPrime.val (v.embedding (A.slope y)) 0 ∧
    ∀ F : Jets.Fontaine v.resPrime, PayXA F (v.embedding (A.slope y)) k w
      ((r + contactXA k v.resPrime/2)/lp v + Shape.hex.penalty A*w)

lemma val_slopeXA (hn : A.cross y ≠ 0) (hh : AcceptXA k y v w r A) :
    VExact v.resPrime.val (v.embedding (A.slope y)) (depth A y v/lp v) := by
  obtain ⟨_,hp,hv,_⟩ := hh
  have he : ‖v.embedding (A.slope y)‖ ≤ 1 := by simpa [VBound] using hv
  rw [v.norm_embedding,Flag.slope,map_div₀,
    div_le_iff₀ (v.abv.pos hp),one_mul] at he
  have hn' : v.embedding (A.slope y) ≠ 0 :=
    (map_ne_zero _).mpr (div_ne_zero hn hp)
  have hl : -log ‖v.embedding (A.slope y)‖ = depth A y v := by
    rw [depth,delta,v.norm_embedding,Flag.slope,map_div₀,log_div (v.abv.pos hn).ne'
      (v.abv.pos hp).ne',A.max_abv_eq,max_eq_left he]
    ring
  rw [← hl]
  exact VExact.of_log hn'

lemma local_capsXA (hn : A.cross y ≠ 0) (h : AcceptXA k y v w r A) :
    r ≤ contactXA k v.resPrime/2 + Column.BXA k/2*(w*lp v) - Shape.hex.penalty A*(w*lp v) ∧
    r ≤ contactXA k v.resPrime/2 + RXA k*depth A y v - Column.BXA k/2*(w*lp v) -
      Shape.hex.penalty A*(w*lp v) := by
  obtain ⟨F⟩ := Jets.nonempty_fontaine v.resPrime
  have hs := (val_slopeXA hn h).coe
  have hp := lp_pos v
  obtain ⟨hu,hv⟩ := envelopeXA hs (hs.bound_iff.mp h.2.2.1.coe) h.1 (h.2.2.2 F)
  have he : contactXA k v.resPrime = lp v*scalarXA k v.resPrime := by
    rw [contact_eqXA,scalarXA,OrderTriple.lp]
  have hu' := mul_le_mul_of_nonneg_right hu hp.le
  have hv' := mul_le_mul_of_nonneg_right hv hp.le
  rw [add_mul,div_mul_cancel₀ _ hp.ne'] at hu' hv'
  rw [sub_mul,add_mul,mul_assoc (RXA k),div_mul_cancel₀ _ hp.ne'] at hv'
  rw [he] at hu' hv' ⊢
  constructor <;> linarith only [hu',hv']

end OrderTriple.Mass
end
noncomputable section
namespace OrderTriple.Mass
open Real Energy Column

lemma base_nonnegXA (k : CoverXA) : 0 ≤ BXA k :=
  by exact add_nonneg (log_nonneg (by norm_num)) (log_nonneg (by norm_num))

lemma scalar_boundXA (k : CoverXA) : CXA k - BXA k*RXA k ≤ archXA k := by
  have hΓ : Γ ≤ 2.8 := by
    have h := log_le_log (by positivity : 0 < 2*π) (show 2*π ≤ (2:ℝ)^3 by linarith [pi_lt_four])
    rw [log_pow,Nat.cast_ofNat] at h
    unfold Γ
    linarith only [h,log_two_lt_d9,eulerMascheroniConstant_lt_two_thirds]
  rw [arch_valXA,C_valXA,BXA,R_valXA]
  linarith only [hΓ,log_two_gt_d9,log_three_lt_d9,log_five_gt_d9,lx7.2,lx13.1]

end OrderTriple.Mass
end

noncomputable section
namespace OrderTriple.Mass
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Spectral Weighted NumberField Real Cyclic.Bridge
open Energy Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {y : Fin 2 → K} {k : CoverXA} {v : FinPlace K}

def BalancedXA (k : CoverXA) (f : FinPlace K → Flag) (w : FinPlace K → ℝ) : Prop :=
  ∀ A : Flag, wsum (excess A f w) < RXA k

lemma column_boundXA (A : Flag) (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0)
    {f : FinPlace K → Flag} {w : FinPlace K → ℝ} {r : ℝ}
    (h : AcceptXA k y v (w v) r (f v)) :
    r ≤ contactXA k v.resPrime/2 + RXA k*depth A y v -
      (Column.BXA k/2+Shape.hex.penalty A)*excess A f w v := by
  obtain ⟨h₁,h₂⟩ := local_capsXA (nonzero _ h₀ hi) h
  rw [excess]
  split
  next h =>
    rw [(aligned_eq h y v).1,(aligned_eq h y v).2]
    linarith only [h₂]
  have hw := mul_nonneg h.1 (lp_pos v).le
  linarith only [h₁,mul_nonneg (mass_posXA k).le (depth_nonneg A (nonzero A h₀ hi) v),
    mul_nonneg (penalty_nonneg A) hw, mul_nonneg (penalty_nonneg (f v)) hw]

lemma unbalancedXA (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0)
    {f : FinPlace K → Flag} {w r : FinPlace K → ℝ} {T : ℝ}
    (hw : w.HasFiniteSupport) (hr : Total r T) (h : ∀ v, AcceptXA k y v (w v) (r v) (f v))
    (hu : ¬BalancedXA k f w) : T ≤ RXA k * (ht .hex y/2) + archXA k/2 := by
  unfold BalancedXA at hu
  push Not at hu
  obtain ⟨A,hA⟩ := hu
  have hx := total_wsum' (f:=excess A f w) (by
    filter_upwards [(total_wsum hw).eventually] with v hv
    simp [excess,hv])
  have hy : y ≠ 0 := fun e => h₀ (by rw [e]; rfl)
  obtain ⟨D,hD,hd⟩ := total_depth .hex A (nonzero A h₀ hi) hy
  have hs := hr.le ((((total_contactXA K k).div 2).add (hD.mul (RXA k))).sub
    (hx.mul (Column.BXA k/2 + Shape.hex.penalty A))) (fun v => column_boundXA A h₀ hi (h v))
  have hm := mul_le_mul_of_nonneg_left hd (mass_posXA k).le
  have hp := mul_le_mul_of_nonneg_left hA
    (add_nonneg (div_nonneg (base_nonnegXA k) (by norm_num : (0:ℝ) ≤ 2)) (penalty_nonneg A))
  linarith only [scalar_boundXA k,hs,hm,hp]

end OrderTriple.Mass
end

/-
SPDX-License-Identifier: Apache-2.0
Balanced flag data with mass 27/40.
Adapted for the interval [2,5) and [5,8) from the OpenAI NumberTheory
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
variable {y : Fin 2 → K} {k : CoverXA} {f : FinPlace K → Spectral.Flag}
    {w : FinPlace K → ℝ} {S : Finset (FinPlace K)}
lemma balanced_rateXA (h : ∀ v, 0 ≤ w v) (hb : BalancedXA k f w)
    (hs : ∀ v, v ∉ S → w v = 0) (hx : x ≠ 0) :
    ∑ v ∈ S, v.place.weight * bias (setWeights f w h v) x ≤ Energy.RXA k/2 := by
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
  apply le_trans _ (div_nonneg (Energy.mass_posXA k).le zero_le_two)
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
variable {y : Fin 2 → K} {k : CoverXA} {f : FinPlace K → Spectral.Flag}
    {w : FinPlace K → ℝ} {S : Finset (FinPlace K)}

lemma uniformXA [IsGalois ℚ K] (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0)
    (hy : ReadyXA y) (h : ∀ v, 0 ≤ w v) (hw : w.HasFiniteSupport) (hb : BalancedXA k f w)
    (hR : Energy.RXA k ≤ L.R) (U : Finset (FinPlace K)) :
    ∃ M : Task K L, M.flags = setWeights f w h ∧ M.z = y 1/y 0 ∧ U ⊆ M.S ∧
      ∀ v, v ∉ M.S → w v = 0 := by
  obtain ⟨ζ,hζ⟩ := hy.guide
  obtain ⟨s⟩ := Quadratic.splitXA hζ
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
      (balanced_rateXA h hb hs hx).trans (div_le_div_of_nonneg_right hR zero_le_two)⟩,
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

variable [IsGalois ℚ K] {y : Fin 2 → K} {cover : CoverXA}
  {f : FinPlace K → Spectral.Flag} {w : FinPlace K → ℝ} {I : Sector}
open Mass
include hd

theorem lawXA (lo : Jets.Lower K)
    (ht : ∀ h j, 0 ≤ (Y h).t j) (hT : T.Pure) (hI : ∀ h, (Y h).cut = .full I)
    {fee : ℝ} (hR : Energy.RXA cover ≤ L.R)
    (h₀ : y 0 ≠ 0) (hi : ∀ t : ℚ, y 1 ≠ t*y 0) (hy : Quadratic.ReadyXA y)
    (h : ∀ v, 0 ≤ w v) (hw : w.HasFiniteSupport) (hb : BalancedXA cover f w)
    (hs : ∀ᶠ v in cofinite, Y.Fed T κ I L (y 1/y 0) U v)
    (hc : ∀ h σ, d h ≤ delta L (rank h) (U h σ))
    (hj : ∀ b : H → ℝ, ∀ hb : ∀ h, 0 ≤ b h, b ≤ d → Y.Joint hb hk P T fee)
    (S : Finset (FinPlace K)) (hS : ∀ v, v ∉ S → w v = 0) :
    Y.debt κ P T (Task.setWeights f w h) S ≤
      P.C.cost (T+Y.taps d)-P.C.cost (T+Y.taps 0)+fee := by
  obtain ⟨M,hf,hz,hsub,_⟩ := Task.uniformXA h₀ hi hy h hw hb hR S
  obtain ⟨δ,hδ,hδ'⟩ := step L rank U
  obtain ⟨B,hB⟩ := outer L U
  refine (Y.trim hk P T hT hsub (fun v hv => by simp [Task.setWeights,hS v hv])).trans ?_
  rw [← hf]
  apply Y.neutral hd hk P T lo ht hT hB hδ ((Energy.mass_posXA cover).trans_le hR) _ hc hj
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
structure EndowmentXA (K : Type) [Field K] [NumberField K] where
  cover : CoverXA
  y : Fin 2 → K
  first : y 0 ≠ 0
  irr : ∀ t : ℚ, y 1 ≠ t*y 0
  ready : Quadratic.ReadyXA y
  f : FinPlace K → Spectral.Flag
  w : FinPlace K → ℝ
  pos : ∀ v, 0 ≤ w v
  finite : w.HasFiniteSupport
  stable : BalancedXA cover f w

namespace EndowmentXA
variable (E : EndowmentXA K)
def flag := Task.setWeights E.f E.w E.pos
def z := E.y 1 / E.y 0
def includes (S : Finset (FinPlace K)) := ∀ v, v ∉ S → E.w v = 0

def core := (show (Function.support E.w).Finite from E.finite).toFinset

lemma core_includes : E.includes E.core := by
  intro v hv
  by_contra h'
  exact hv (by simp [core,Function.mem_support,h'])

end EndowmentXA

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
variable {α : Type} [LinearOrder α] [Fintype α] {G : Mesh α} {E : EndowmentXA K}

structure TariffXA (E : EndowmentXA K) (G : Mesh α) (rank : H → ℕ) where
  origin : ℝ
  base : α → ℕ
  enough : Energy.RXA E.cover ≤ (Layers.mk (site G origin) base).R
  m : ℕ
  nz : NeZero m
  residue : Gal(K/ℚ) →* (ZMod m)ˣ
  lawXA : ∀ᶠ v : FinPlace K in cofinite, (residue (frob v):ZMod m) = v.resPrime.val
  offset : H → (ZMod m)ˣ → α → ℕ

namespace TariffXA
variable (a : TariffXA E G rank)
instance : NeZero a.m := a.nz

def profile : Layers α := ⟨site G a.origin,a.base⟩
def orders := countAt rank a.profile a.offset a.residue
def discount (h : H) := Short.delta a.profile (rank h)
  (fun i => ⟨a.profile.band,a.offset h i⟩)

omit [Fintype H] in
lemma discount_pos (h : H) : 0 ≤ a.discount h := by
  have hp : 0 < a.profile.R := (Energy.mass_posXA _).trans_le a.enough
  unfold discount Short.delta Scalar.mean
  have h₀ : 0 ≤ Quadratic.fraction a.m := by unfold Quadratic.fraction; positivity
  refine add_nonneg (mul_nonneg h₀ (sum_nonneg fun i _ => ?_)) (by positivity)
  exact sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (Band.width_pos _).le

omit [Fintype H] in
lemma discount_eq (h : H) (σ : Gal(K/ℚ)) :
    a.discount h = Short.delta a.profile (rank h) (rates a.profile a.offset a.residue h σ) :=
  (delta_eq _ _ _ _ _ _).symm

end TariffXA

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

lemma Provides.comparisonXA [IsGalois ℚ K] {B : α → Arc}
    (hs : Provides V M L m s U d u Y f B κ)
    {w : ℝ} (hg : Tiers w U u) (hw : 1 ≤ w) (hd : ∀ i, 0 ≤ d i)
    {Z : EndowmentXA K} (a : TariffXA Z G rank)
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
  refine (coords V M d u).lawXA a.discount_pos hk C (capture V M L m s U d)
    lo (fun h j => ?_) (pure_capture _ _ _ _ _ _ _ hp) (I:=I) (fun _ => rfl)
    (L:=a.profile) a.enough Z.first Z.irr Z.ready Z.pos Z.finite Z.stable
    (hs.fed hg hw (G:=G) (R:=a.profile) rfl hB ho a.lawXA)
    (fun h σ => (a.discount_eq h σ).le) hj S hS
  exact add_nonneg (hd j.1) (hg.pos.le.trans (hg.bot h))

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
Pass from the local marks to the bound for the sum over primes.
Adapted for the interval [2,5) and [5,8) from the OpenAI NumberTheory
constructions in Conjectures.Erdos.Oai14OrderTriple under Apache-2.0.
Source modules include ClosePrime.
-/

noncomputable section
namespace OrderTriple.Completion
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column Mass
open scoped Classical BigOperators
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {k : CoverXA} {ε : ℝ}
def NeededXA (k : CoverXA) (K : Type) [Field K] [NumberField K] (ε : ℝ) :=
  ∀ (y : Fin 2 → K), y 0 ≠ 0 → (∀ t : ℚ, y 1 ≠ t*y 0) → Quadratic.ReadyXA y →
    ∀ (f : FinPlace K → Flag) (w r : FinPlace K → ℝ) (T : ℝ),
      w.HasFiniteSupport → Total r T → (∀ v, AcceptXA k y v (w v) (r v) (f v)) →
      BalancedXA k f w → T ≤ RXA k * (ht .hex y/2) + archXA k/2 + ε

def SufficesXA (k : CoverXA) :=
  ∀ ε : ℝ, 0 < ε → ∀ d : ℕ, ∃ M : ℕ, M.Prime ∧
    ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K] {ζ : K},
      IsPrimitiveRoot ζ M → Module.finrank ℚ K ≤ d*M → NeededXA k K ε

def MarkBoundXA (k : CoverXA) (K : Type) [Field K] [NumberField K] (ε : ℝ) :=
  ∀ (y : Fin 2 → K), y 0 ≠ 0 → (∀ t : ℚ, y 1 ≠ t*y 0) → Quadratic.ReadyXA y →
    ∀ (g : FinPlace K → ℝ) (G : ℝ), Total g G →
      (∀ v, QuoteXA k y v (g v)) → G ≤ ht .hex y / 2 + (k.fee+ε)

end OrderTriple.Completion
end

/-
SPDX-License-Identifier: Apache-2.0
Pass from the approximate balanced estimate to the original local offers.
-/
noncomputable section
namespace OrderTriple.Completion
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column Mass
open scoped Classical BigOperators
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {k : CoverXA} {ε : ℝ}
private lemma quote_read {y : Fin 2 → E} {v : FinPlace E} {g : ℝ} (h : QuoteXA k y v g) :
    ∃ w, ReadXA k y v w (RXA k*g-contactXA k v.resPrime/2) := by
  obtain ⟨A,c,d,hc,_,ha,hj,ho⟩ := h
  obtain ⟨w,hw,h⟩ := one_chargeXA (p:=v.resPrime) hj.val.coe hc
    (fun F => deriv_val F hj) ho
  refine ⟨w,A,hw,ha,hj.val.mono hc,fun F => ?_⟩
  rw [sub_add_cancel,show RXA k*g/lp v = g/lp v * RXA k by ring]
  exact h F

private lemma free_read (k : CoverXA) {y : Fin 2 → E} (hy : y 0 ≠ 0) :
    ∀ᶠ v : FinPlace E in cofinite, ReadXA k y v 0 (RXA k*0-contactXA k v.resPrime/2) := by
  let A := Shape.bare !![1, 0; 0, 1] (by simp [Matrix.det_fin_two])
  filter_upwards [ae_jet (A.slope y)] with v hv
  refine ⟨A,le_rfl,?_,hv.val,fun F => ?_⟩
  · simpa [A,Shape.bare,Flag.pivot,Flag.β] using hy
  rw [sub_add_cancel,mul_zero,zero_div,mul_zero,add_zero]
  have h := two_seg F hv.val.coe (deriv_val F hv) le_rfl (le_refl 0)
  exact .iso (h _ _) (one_seg F hv.val.coe _ _ _) (by simp [amount,two,one])


lemma mark_boundXA (heps : 0 < ε) (h : NeededXA k K (RXA k*ε)) : MarkBoundXA k K ε := by
  intro y hy hir hq' g G hg hq
  have he (v : FinPlace K) : ∃ w, ReadXA k y v w (RXA k*g v-contactXA k v.resPrime/2) :=
    quote_read (hq v)
  have hh (v : FinPlace K) : ∃ w, ReadXA k y v w (RXA k*g v-contactXA k v.resPrime/2) ∧
      (ReadXA k y v 0 (RXA k*g v-contactXA k v.resPrime/2) → w = 0) := by
    by_cases h₀ : ReadXA k y v 0 (RXA k*g v-contactXA k v.resPrime/2)
    · exact ⟨0,h₀,fun _ => rfl⟩
    exact ⟨_,(he v).choose_spec,fun h' => (h₀ h').elim⟩
  choose w hw hw₀ using hh
  have hf : w.HasFiniteSupport := by
    refine eventually_cofinite.mp ?_
    filter_upwards [hg.eventually,free_read k hy] with v hv hz
    exact hw₀ v (by rwa [hv])
  let r := fun v => RXA k*g v-contactXA k v.resPrime/2
  have hr : Total r (RXA k * G - CXA k/2) := (hg.mul (RXA k)).sub ((total_contactXA K k).div 2)
  have hh' (v) : ∃ a, AcceptXA k y v (w v) (r v) a := hw v
  choose f hf' using hh'
  have hR := mass_posXA k
  have hb : RXA k * G - CXA k/2 ≤ RXA k * (ht .hex y/2) + archXA k/2 + RXA k*ε := by
    by_cases ha : BalancedXA k f w
    · exact h y hy hir hq' f w r _ hf hr hf' ha
    exact (unbalancedXA hy hir hf hr hf' ha).trans (le_add_of_nonneg_right (by positivity))
  rw [← OrderTriple.fee_eqXA,← add_assoc,← sub_le_iff_le_add,← sub_le_iff_le_add',
    le_div_iff₀ (by positivity)]
  linarith only [hb]

end OrderTriple.Completion
end

/-
SPDX-License-Identifier: Apache-2.0
Sum the approximate mark inequalities over a finite family in one field.
-/
noncomputable section
namespace OrderTriple.Completion
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column Mass
open scoped Classical BigOperators
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {k : CoverXA} {ε : ℝ}
variable {ι : Type} [Fintype ι]
lemma MarkBoundXA.sum (h : MarkBoundXA k K ε)
    {y : ι → Fin 2 → K} (hy : ∀ i, y i 0 ≠ 0 ∧ ∀ t : ℚ, y i 1 ≠ t*y i 0)
    (hw : ∀ i, Quadratic.ReadyXA (y i))
    {b : FinPlace K → ℝ} {B : ℝ} (hb : Total b B)
    (hh : ∀ v, ∃ d : ι → ℝ, (∀ i, QuoteXA k (y i) v (d i)) ∧ b v ≤ ∑ i, d i) :
    B ≤ ∑ i, (ht .hex (y i)/2 + (k.fee+ε)) := by
  classical
  have h₁ (v : FinPlace K) : ∃ d : ι → ℝ, (∀ i, QuoteXA k (y i) v (d i)) ∧ b v ≤ ∑ i, d i ∧
      (b v = 0 → (∀ i, QuoteXA k (y i) v 0) → d = 0) := by
    by_cases hv : b v = 0 ∧ ∀ i, QuoteXA k (y i) v 0
    · exact ⟨0,hv.2,by simp [hv.1],by simp⟩
    obtain ⟨d,hd,he⟩ := hh v
    exact ⟨d,hd,he,fun hv₁ hv₂ => (hv ⟨hv₁,hv₂⟩).elim⟩
  choose d hd hsum hout using h₁
  have hzero (i) : ∀ᶠ v in cofinite, d v i = 0 := by
    filter_upwards [hb.eventually,eventually_all.mpr (fun j => ae_freeXA k (hy j).1)] with v hv hu
    rw [hout v hv hu]
    rfl
  have ht' (i) := total_wsum' (hzero i)
  exact (hb.le (Total.sum (fun i _ => ht' i)) hsum).trans
    (Finset.sum_le_sum fun i _ => h _ (hy i).1 (hy i).2 (hw i) _ _ (ht' i) (fun v => hd v i))

end OrderTriple.Completion
end

/-
SPDX-License-Identifier: Apache-2.0
Simultaneous local inequalities in a fixed enlarged field.
-/
noncomputable section
namespace OrderTriple.Completion
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column Mass
open scoped Classical BigOperators
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {k : CoverXA} {ε : ℝ}
open Shape OrderTriple.Height
variable {ι : Type} [Fintype ι] [Nonempty ι]
private lemma sum_bound {T S C : ι → ℝ} {D L G H : ℝ}
    (he : ∀ i, T i / 2 + C i = S i + D)
    (hb : (Fintype.card ι:ℝ) * G - ∑ i, C i ≤ ∑ i, (T i/2 + L))
    (ha : ∑ i, S i ≤ Fintype.card ι * H) :
    G ≤ H+D+L := by
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => he i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs hb
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card ι:ℝ))
  linarith only [hs,hb,ha]

theorem MarkBoundXA.field (h : MarkBoundXA k K ε)
    {w : K} {a b z : ι → K} {H : ℝ} {g : Nat.Primes → ℝ}
    (hw : hex.Root w) (h₂ : ∃ t : K, t^2 = 2)
    (h₃ : ∀ i, ∃ ζ, Quadratic.GuidedXA (Quadratic.slope w (z i)) ζ) (hne : ∀ i, a i ≠ 0 ∧ b i ≠ 0)
    (hz : ∀ i, z i ^ 3 = a i/b i) (hnr : ∀ i, Nonrational w (z i) ∧ Quadratic.FoundXA (Quadratic.slope w (z i)))
    (hg : g.HasFiniteSupport)
    (ha : ∀ σ : K →+* ℂ, ∑ i, termInfinity (σ (a i)) (σ (b i)) ≤ Fintype.card ι * H)
    (hl : ∀ v : FinPlace K, ∃ d : ι → ℝ,
      (∀ i, LocalXA k (v.embedding w) (v.embedding (a i)) (v.embedding (b i)) (d i)) ∧
        Fintype.card ι * g v.resPrime ≤ ∑ i, d i) :
    primeSum g ≤ H + log 3/4 + (k.fee+ε) := by
  have h₀ (i) : z i ≠ 0 := by
    have hzi := div_ne_zero (hne i).1 (hne i).2
    rw [← hz i] at hzi
    exact fun h => hzi (by simp [h])
  choose C hC he using fun i => total_adj hw (hne i).2 (h₀ i) ((eq_div_iff (hne i).2).mp (hz i))
  apply sum_bound he
  · have hp : Total (fun v : FinPlace K => g v.resPrime * lp v) (primeSum g) :=
      total_resPrime K (hg.mul_left (fun p => log p.val))
    refine h.sum (fun i => mark_nr hw (hnr i).1)
      (fun i => Quadratic.readyXA hw h₂ (hnr i).2 (h₃ i))
      ((hp.mul (Fintype.card ι)).sub (Total.sum fun i _ => hC i)) ?_
    intro v
    obtain ⟨d,hd,hg'⟩ := hl v
    refine ⟨_,fun i => quote_adjXA v (hz i) (hd i),?_⟩
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,← mul_assoc]
    exact sub_le_sub (mul_le_mul_of_nonneg_right hg' (lp_pos v).le) le_rfl
  · rw [← Finset.expect_sum_comm]
    exact Finset.expect_le Finset.univ_nonempty (fun σ _ => ha σ)

end OrderTriple.Completion
end

/-
SPDX-License-Identifier: Apache-2.0
A Galois realizationXA with degree at most the earlier degree times the auxiliary prime.
-/
noncomputable section
namespace OrderTriple.Completion
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column Mass
open scoped Classical BigOperators
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {k : CoverXA} {ε : ℝ}
local instance : Algebra.IsAlgebraic ℚ Qbar := Bridge.qbar_alg
local instance : IsAlgClosure ℚ Qbar := Bridge.qbar_algClosure

open Module
lemma realizationXA {S : Set Qbar} (h : S.Finite) (H : SufficesXA k) (he : 0 < ε) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K) (f : K →+* Qbar),
      S ⊆ Set.range f ∧ (IsTotallyComplex K → MarkBoundXA k K ε) := by
  have := h.to_subtype
  let P := FiniteGaloisIntermediateField.adjoin ℚ S
  let F := P.toIntermediateField
  have hF : IsGalois ℚ F := P.isGalois
  have hD : FiniteDimensional ℚ F := P.finiteDimensional
  obtain ⟨M,hM,hH⟩ := H (RXA k*ε) (mul_pos (mass_posXA k) he) (finrank ℚ F)
  have : NeZero M := ⟨hM.ne_zero⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar M
  let L := IntermediateField.adjoin ℚ {ζ}
  have hL : IsCyclotomicExtension {M} ℚ L :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hG : IsGalois ℚ L := IsCyclotomicExtension.isGalois {M} ℚ L
  have hd : finrank ℚ L ≤ M := by
    rw [IsCyclotomicExtension.finrank L (Polynomial.cyclotomic.irreducible_rat hM.pos)]
    exact Nat.totient_le _
  let E : IntermediateField ℚ Qbar := F ⊔ L
  have hE : NumberField E := NumberField.of_module_finite ℚ E
  have hf : F ≤ E := le_sup_left
  have hl : L ≤ E := le_sup_right
  have hz : ζ ∈ E := hl (IntermediateField.mem_adjoin_simple_self ℚ _)
  have heζ : IsPrimitiveRoot (⟨ζ,hz⟩ : E) M := hζ.of_map_of_injective E.val.injective
  refine ⟨E,inferInstance,hE,inferInstance,E.val.toRingHom,?_,?_⟩
  · exact fun x hx => ⟨⟨x,hf (FiniteGaloisIntermediateField.subset_adjoin ℚ S hx)⟩,rfl⟩
  intro htot
  exact mark_boundXA he (hH heζ ((F.finrank_sup_le L).trans (Nat.mul_le_mul_left _ hd)))

end OrderTriple.Completion
end

/-
SPDX-License-Identifier: Apache-2.0
Pass to the comparison by letting the cyclotomic precision tend to zero.
-/
noncomputable section
namespace OrderTriple.Completion
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column Mass
open scoped Classical BigOperators
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {k : CoverXA} {ε : ℝ}
local instance : Algebra.IsAlgebraic ℚ Qbar := Bridge.qbar_alg
local instance : IsAlgClosure ℚ Qbar := Bridge.qbar_algClosure

open Module
private lemma totally_complex {K : Type} [Field K] {s : Shape} {w : K} (h : s.Root w) :
    IsTotallyComplex K := by
  constructor
  intro v
  refine ⟨v.embedding, fun hv ↦ ?_, v.mk_embedding⟩
  exact (h.map v.embedding).conj_ne (RingHom.congr_fun hv w)

theorem SufficesXA.comparison {k : CoverXA} (H₀ : SufficesXA k) : ComparisonXA k := by
  intro ι _ _ w a b H g hw hn hr hg hcomplex hpadic
  refine le_of_forall_pos_le_add fun ε heps => ?_
  choose z hz using fun i => IsAlgClosed.exists_pow_nat_eq (a i / b i) (show 0<3 by decide)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (2:Qbar) (show 0<2 by decide)
  choose η hη using fun i => Quadratic.guideXA (hr i _ (hz i)).2
  obtain ⟨K,_,_,_,f,hf',hK⟩ := realizationXA
    ((((((Set.finite_range a).union (Set.finite_range b)).union (Set.finite_range z)).insert w).insert t).union
      (Set.finite_range η)) H₀ heps
  have hft := Set.Subset.trans Set.subset_union_left hf'
  choose η' hη' using fun i => hf' (show η i ∈ _ from .inr ⟨i,rfl⟩)
  obtain ⟨t',rfl⟩ := hft (Set.mem_insert _ _)
  have hf := Set.Subset.trans (Set.subset_insert _ _) hft
  have ht' : t'^2 = 2 := f.injective (by rw [map_pow,map_ofNat,ht])
  obtain ⟨w',rfl⟩ := hf (Set.mem_insert _ _)
  choose a' ha using fun i => hf (show a i ∈ _ from .inr (.inl (.inl ⟨i, rfl⟩)))
  choose b' hb using fun i => hf (show b i ∈ _ from .inr (.inl (.inr ⟨i, rfl⟩)))
  choose z' he using fun i => hf (show z i ∈ _ from .inr (.inr ⟨i, rfl⟩))
  have hw' : Shape.hex.Root w' := f.injective (by simpa [Shape.Root] using hw)
  have := totally_complex hw'
  have hz' (i) : z' i ^ 3 = a' i / b' i :=
    f.injective (by rw [map_pow,he,hz,map_div₀,ha,hb])
  have hgc (i) : ∃ ζ, Quadratic.GuidedXA (Quadratic.slope w' (z' i)) ζ := by
    refine ⟨η' i,Quadratic.GuidedXA.of_map f ?_⟩
    simpa [Quadratic.slope,he,hη'] using hη i
  rw [add_assoc (H + log 3/4)]
  refine (hK (totally_complex hw')).field hw' ⟨t',ht'⟩ hgc ?_ hz' ?_ hg ?_ ?_
  · intro i
    simpa only [← ha i,← hb i,map_ne_zero] using hn i
  · intro i
    obtain ⟨⟨h₁,h₂⟩,hs⟩ := hr i _ (hz i)
    refine ⟨⟨?_,?_⟩,Quadratic.FoundXA.of_map f (by simpa [Quadratic.slope,he] using hs)⟩
    · intro h₃
      apply h₁
      simpa only [map_sub,map_one,he,map_zero] using congrArg f h₃
    intro t h₃
    apply h₂ t
    simpa only [map_sub,map_mul,map_ratCast,map_pow,map_one,he] using congrArg f h₃
  · intro σ
    obtain ⟨τ,rfl⟩ := Emb.exists_comp_eq f σ
    simpa only [RingHom.comp_apply,ha,hb] using hcomplex τ
  intro v
  obtain ⟨τ,hτ⟩ := Emb.exists_comp_eq f v.embedding
  rw [← hτ]
  simpa only [RingHom.comp_apply,ha,hb] using hpadic v.resPrime τ

end OrderTriple.Completion
end
