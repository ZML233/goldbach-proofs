import Mathlib
import Conjectures.Erdos.P436.C23Sieve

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

-- Chowla.CentralLift.Powers
/-! # Explicit powers with boundedly many horizontal colours -/

noncomputable section
noncomputable section
open Finset Chowla.Lift Chowla.Clusters
namespace Chowla.CentralLift.Scheme

variable {α ι : Type*} [Fintype α] [DecidableEq α] (F : Scheme α ι) {C : ℝ}

/-- The threshold N^0.99 gives a cost O(N^0.02) per original vertex. -/
theorem covering_power (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (hN : 1 ≤ F.N)
    (hpack : (F.packConst C : ℝ) ≤ F.N^((98 : ℝ)/100))
    (ht : F.occupancy < F.threshold) :
    ∃ K bad, F.Covers C F.threshold K ∧ bad ⊆ F.pool ∧
      (∀ z ∉ bad, F.Regular C F.threshold z) ∧
      (∑ T ∈ K, T.card) ≤ 3 * Fintype.card α * F.P.card ∧
      (bad.card : ℝ) ≤ (F.packConst C : ℝ) * Fintype.card α * F.N^((2 : ℝ)/100) := by
  have hp := zero_lt_one.trans_le hN
  have hk : F.N^((198:ℝ)/100) ≤ (F.threshold : ℝ)^2 := by
    rw [show (198:ℝ)/100 = 99/100 * (↑(2:ℕ) : ℝ) by norm_num,Real.rpow_mul_natCast hp.le]
    exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
  have hwin : F.packConst C * F.P.card ≤ F.threshold^2 := by
    have h : (F.packConst C : ℝ)*F.N ≤ (F.threshold : ℝ)^2 := by
      apply (mul_le_mul_of_nonneg_right hpack hp.le).trans
      rw [show F.N^((98:ℝ)/100)*F.N = F.N^((198:ℝ)/100) by
        rw [show (198:ℝ)/100 = 98/100 + 1 by norm_num,Real.rpow_add hp,Real.rpow_one]]
      exact hk
    change (F.packConst C : ℝ)*(F.P.card : ℝ) ≤ (F.threshold : ℝ)^2 at h
    exact_mod_cast h
  obtain ⟨K,bad,hK,hb,hr,hsize,he⟩ := F.covering hC hs ht hwin
  refine ⟨K,bad,hK,hb,hr,hsize,?_⟩
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp ((198:ℝ)/100))
  apply (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)).trans
  rw [mul_assoc _ (F.N^((2 : ℝ)/100)), ← Real.rpow_add hp,
    show (2 : ℝ)/100 + 198/100 = 2 by norm_num, Real.rpow_two]
  change (bad.card : ℝ)*(F.threshold : ℝ)^2 ≤
    (F.packConst C : ℝ)*Fintype.card α*(F.P.card : ℝ)^2
  exact_mod_cast he

/-- Common exceptional set of size at most 2 moveConst(C)|A|N^1.05. -/
theorem exceptional_power {r : ℕ} (hr : r ∈ F.P) (hs : F.Small C) :
    ((F.exceptional C r F.cutoff).card : ℝ) ≤
      2 * (F.moveConst C : ℝ) * Fintype.card α * F.N^((105 : ℝ)/100) := by
  have h := F.pos.ge_one ⟨r,hr⟩
  have hp := zero_lt_one.trans_le h
  have ha : ((F.exceptional C r F.cutoff).card : ℝ) * F.cutoff ≤
      (F.moveConst C : ℝ) * Fintype.card α * F.N^2 := by
    change ((F.exceptional C r F.cutoff).card : ℝ) * F.cutoff ≤
      (F.moveConst C : ℝ) * Fintype.card α * (F.P.card:ℝ)^2
    exact_mod_cast F.exceptional_le hr hs F.cutoff
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp ((95:ℝ)/100))
  apply (mul_le_mul_of_nonneg_left (F.pos.cutoff_upper h) (Nat.cast_nonneg _)).trans
  rw [mul_left_comm _ (2 : ℝ)]
  apply (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [mul_assoc _ (F.N ^ ((105 : ℝ)/100)), ← Real.rpow_add hp,
    show (105 : ℝ)/100 + 95/100 = 2 by norm_num, Real.rpow_two]
  exact le_of_eq (by ring)

omit [DecidableEq α] in
theorem good_power {e : Arc α} {r : ℕ} (h : F.Good C r F.cutoff e) :
    ((F.first C r e).card : ℝ) ≤ F.N^((95 : ℝ)/100) ∧
    ((F.second C r e).card : ℝ) ≤ F.N^((195 : ℝ)/100) := by
  have hn : 0 ≤ F.N := Nat.cast_nonneg _
  refine ⟨(Nat.cast_le.mpr h.1).trans F.pos.cutoff_le, ?_⟩
  apply (Nat.cast_le.mpr h.2).trans
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left F.pos.cutoff_le hn).trans
  apply le_of_eq
  rw [show (195 : ℝ)/100 = 1 + 95/100 by norm_num,
    Real.rpow_add_of_nonneg hn (by norm_num) (by norm_num), Real.rpow_one]

/-- Movement at the stated 0.989 source exponent, retaining at least half. -/
theorem move_power {r p q : ℕ} {x y : α} {E : Edges α} {S : Finset (Pt α)}
    (he : F.Respects E) (hC : F.base ≤ C) (hs : F.Small (F.grow C))
    (hbig : 8 ≤ F.N ^ ((28 : ℝ)/1000))
    (hwidth : (2 : ℝ) * F.occupancy < F.N^((989 : ℝ)/1000))
    (hxy : (p,q) ∈ E x y) (hg : (x,y,p,q) ∉ F.exceptional C r F.cutoff)
    (hc : F.Cluster C S) (hz : (x,r) ∈ S) (hm : F.N^((989 : ℝ)/1000) ≤ S.card)
    (hmatch : ∀ a ∈ S, ∃ b, (p,q) ∈ E a.1 b) :
    ∃ T, F.Cluster (F.outer C) T ∧ (y,r) ∈ T ∧ S.card ≤ 2*T.card ∧
      ∀ v ∈ T, ∃ a, (a,v.2) ∈ S ∧ (p,q) ∈ E a v.1 := by
  have hN := F.pos.ge_one ⟨p,(he.1 hxy).1⟩
  obtain ⟨h₁,h₂⟩ := F.pos.cutoff_comparison hN hbig hm
  have hL : 2 * F.occupancy < S.card := by exact_mod_cast hwidth.trans_le hm
  exact F.move_except he hC hs hxy hg hc hz hL h₁ h₂ hmatch

end Chowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Step
/-! # Combining the covering with movement

The source points used in transport may lie in a larger covering
cluster. The conclusion records both this source subcluster and its
image, since they enter the root comparison at the last step.
-/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
open scoped Classical
namespace Chowla.CentralLift.Scheme

variable {α ι : Type*} (F : Scheme α ι) {E : Edges α} {p q r : ℕ}
variable {x y : α} {C R ξ m : ℝ}

open Chowla.Clusters.Frame (useful mem_useful)

lemma cluster_relax {S : Finset (Pt α)} (h : F.Cluster C S) (hle : C ≤ R) :
    F.Cluster R S :=
  ⟨h.1,fun _ hu _ hv => F.D_mono (h.2 _ hu _ hv) hle⟩

def nextRadius (C : ℝ) := F.outer (F.outer C)

lemma le_nextRadius (hC : 0 ≤ C) : C ≤ F.nextRadius C :=
  (F.le_outer hC).trans (F.le_outer (hC.trans (F.le_outer hC)))

def Matched (E : Edges α) (r p q : ℕ) (x y : α) (R m : ℝ) : Prop :=
  ∃ A B, F.Cluster R A ∧ F.Cluster R B ∧ (x,r) ∈ A ∧ (y,r) ∈ B ∧
    m ≤ (A.card : ℝ) ∧ m ≤ (B.card : ℝ) ∧
    ∀ v ∈ B, ∃ a, (a,v.2) ∈ A ∧ (p,q) ∈ E a v.1

variable [Fintype α] [DecidableEq α] {K : Finset (Finset (Pt α))}

/-- A retained edge whose useful fraction is at least ξ transports a
cluster of size m to one of size at least ξm/2. -/
theorem step {S : Finset (Pt α)}
    (he : F.Respects E) (hC : F.base ≤ C) (hs : F.Small (F.grow (F.outer C)))
    (hbig : 8 ≤ F.N ^ ((28 : ℝ)/1000))
    (hwidth : (2 : ℝ) * F.occupancy < F.N^((989 : ℝ)/1000))
    (hxy : (p,q) ∈ E x y) (hg : (x,y,p,q) ∉ F.exceptional (F.outer C) r F.cutoff)
    (hk : F.Covers C F.threshold K)
    (huse : ∀ T ∈ K, (x,r) ∈ T → ξ * T.card ≤ ((useful E p q T).card : ℝ))
    (hξ : 0 ≤ ξ) (hm : F.N^((99 : ℝ)/100) ≤ m)
    (hξm : F.N^((989 : ℝ)/1000) ≤ ξ*m)
    (hc : F.Cluster C S) (hz : (x,r) ∈ S) (hsize : m ≤ S.card) :
    F.Matched E r p q x y (F.nextRadius C) (ξ*m/2) := by
  have hC' : 0 ≤ C := by linarith [F.base_ge]
  have hR := hC'.trans (F.le_outer hC')
  have hthr := F.pos.threshold_le.mpr (hm.trans hsize)
  obtain ⟨T, hT, hxt, hst⟩ := hk.2 S hc hthr _ hz
  let A := useful E p q T
  have hA := F.cluster_mono (hk.1 _ hT) (show A ⊆ T from fun _ ha => (mem_useful.mp ha).1)
  have hxA : (x,r) ∈ A := mem_useful.mpr ⟨hxt, y,hxy⟩
  have hsizeA : ξ*m ≤ (A.card : ℝ) :=
    (mul_le_mul_of_nonneg_left (hsize.trans (Nat.cast_le.mpr hst)) hξ).trans (huse T hT hxt)
  obtain ⟨B,hB,hyB,hsizeB,hpre⟩ := F.move_power he (hC.trans (F.le_outer hC')) hs
    hbig hwidth hxy hg hA hxA (hξm.trans hsizeA) (fun _ ha => (mem_useful.mp ha).2)
  have hsizeB' : (A.card : ℝ) ≤ 2 * B.card := by exact_mod_cast hsizeB
  exact ⟨A,B,F.cluster_relax hA (F.le_outer hR),hB,hxA,hyB,
    by linarith [Nat.cast_nonneg (α := ℝ) A.card], by linarith, hpre⟩

end Chowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Propagate
/-! # Radii and size thresholds for one lifting round

The size at stage (i,j) allows i strong moves and j weak moves.
The seventh weak move checks an edge between reached vertices.
-/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Clusters.Frame Chowla.Lift
open scoped Classical
namespace Chowla.CentralLift.Scheme

variable {α ι : Type*} (F : Scheme α ι)
variable {C σ θ ξ m : ℝ} {i j : ℕ}

def radii (C : ℝ) : ℕ → ℝ
  | 0 => C
  | i+1 => F.nextRadius (radii C i)

@[simp] lemma radii_zero (C : ℝ) : F.radii C 0 = C := rfl

lemma radii_succ (C : ℝ) (i : ℕ) : F.radii C (i+1) = F.nextRadius (F.radii C i) := rfl

lemma radii_ge (hC : 0 ≤ C) (i : ℕ) : C ≤ F.radii C i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (F.le_nextRadius (hC.trans ih))

lemma radii_mono (hC : 0 ≤ C) : Monotone (F.radii C) :=
  monotone_nat_of_le_succ fun i => F.le_nextRadius (hC.trans (F.radii_ge hC i))

def size (σ θ : ℝ) (i j : ℕ) : ℝ := σ * F.N * (θ/2)^i * (F.weak/2)^j

@[simp] lemma size_zero (σ θ : ℝ) : F.size σ θ 0 0 = σ * F.N := by simp [size]

lemma size_strong (σ θ : ℝ) (i j : ℕ) :
    F.size σ θ (i+1) j = θ * F.size σ θ i j / 2 := by unfold size; rw [pow_succ]; ring

lemma size_weak (σ θ : ℝ) (i j : ℕ) :
    F.size σ θ i (j+1) = F.weak * F.size σ θ i j / 2 := by unfold size; rw [pow_succ]; ring

/-- The chosen prime label at x lies in a sufficiently large cluster. -/
def reached (r : ℕ) (C m : ℝ) (x : α) : Prop :=
  ∃ S, F.Cluster C S ∧ (x,r) ∈ S ∧ m ≤ (S.card : ℝ)

/-- Simultaneous numeric hypotheses at one terminal radius. -/
structure Ready (C σ θ : ℝ) : Prop where
  hC : F.base ≤ C
  hN : 1 ≤ F.N
  hbig : 2 ≤ F.N ^ ((3 : ℝ)/10000)
  hsmall : F.Small (F.grow (F.outer (F.radii C 11)))
  hwidth : (2 : ℝ) * F.occupancy < F.N^((989 : ℝ)/1000)
  hσ : F.weak ≤ σ
  hθ : F.weak ≤ θ
  upper : θ ≤ 1

variable [Fintype α] [DecidableEq α]

/-- The two movement conditions on retained edges at a single radius. -/
def Gate (E E' : Edges α) (V : Finset α) (r : ℕ) (ξ C : ℝ) : Prop :=
  ∃ K, F.Covers C F.threshold K ∧
    ∀ ⦃x y p q⦄, x ∈ V → y ∈ V → (p,q) ∈ E' x y →
      (p,q) ∈ E x y ∧ (x,y,p,q) ∉ F.exceptional (F.outer C) r F.cutoff ∧
      ∀ S ∈ K, (x,r) ∈ S → ξ * S.card ≤ ((useful E p q S).card : ℝ)

end Chowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Loss
/-! # The numerical losses in four strong and seven weak moves -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters
namespace Chowla.CentralLift.Scheme.Ready

variable {α ι : Type*} {F : Scheme α ι} {C σ θ : ℝ} {i j : ℕ}

lemma pos (h : F.Ready C σ θ) : 0 < F.N := zero_lt_one.trans_le h.hN

lemma weak_pos (h : F.Ready C σ θ) : 0 < F.weak := Real.rpow_pos_of_pos h.pos _

lemma weak_one (h : F.Ready C σ θ) : F.weak ≤ 1 := h.hθ.trans h.upper

lemma theta_pos (h : F.Ready C σ θ) : 0 < θ := h.weak_pos.trans_le h.hθ

lemma nonneg (h : F.Ready C σ θ) : 0 ≤ C := (by norm_num : (0:ℝ) ≤ 1/10).trans (F.base_ge.trans h.hC)

lemma radius (h : F.Ready C σ θ) (i : ℕ) : F.base ≤ F.radii C i :=
  h.hC.trans (F.radii_ge h.nonneg i)

lemma small (h : F.Ready C σ θ) (hi : i ≤ 11) :
    F.Small (F.grow (F.outer (F.radii C i))) :=
  F.small_mono (F.monotone (F.outer_mono (F.radii_mono h.nonneg hi))) h.hsmall

lemma big (h : F.Ready C σ θ) : 8 ≤ F.N ^ ((28 : ℝ)/1000) := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h.hbig 3
  rw [← Real.rpow_mul_natCast h.pos.le] at he
  calc
    _ = (2:ℝ)^3 := by norm_num
    _ ≤ _ := he
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num)

lemma weak_half (h : F.Ready C σ θ) : F.N ^ ((-4:ℝ)/10000) ≤ F.weak/2 := by
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  refine (mul_le_mul_of_nonneg_left h.hbig (Real.rpow_nonneg h.pos.le _)).trans ?_
  rw [← Real.rpow_add h.pos, show (-4:ℝ)/10000 + 3/10000 = -1/10000 by norm_num]
  exact le_rfl

lemma lower (h : F.Ready C σ θ) (hi : i ≤ 4) (hj : j ≤ 7) :
    F.N ^ ((995 : ℝ)/1000) ≤ F.size σ θ i j := by
  have hN := h.pos
  let z := F.N ^ ((-4 : ℝ)/10000)
  have hz : 0 ≤ z := Real.rpow_nonneg h.pos.le _
  have hz' : z ≤ θ/2 := h.weak_half.trans (div_le_div_of_nonneg_right h.hθ (by norm_num))
  have hθ := h.theta_pos
  have hσ := h.weak_pos.trans_le h.hσ
  have hw := h.weak_pos
  have hi' : (i : ℝ) ≤ 4 := by exact_mod_cast hi
  have hj' : (j : ℝ) ≤ 7 := by exact_mod_cast hj
  calc
    _ ≤ F.weak * F.N * z^i * z^j := by
      unfold z Scheme.weak Frame.weak
      rw [← Real.rpow_mul_natCast hN.le, ← Real.rpow_mul_natCast hN.le,
        show F.N^((-1:ℝ)/10000) * F.N = F.N^((-1:ℝ)/10000 + 1) by
          rw [Real.rpow_add hN, Real.rpow_one],
        ← Real.rpow_add hN, ← Real.rpow_add hN]
      exact Real.rpow_le_rpow_of_exponent_le h.hN (by linarith only [hi',hj'])
    _ ≤ _ := by
      unfold size
      apply mul_le_mul _ (pow_le_pow_left₀ hz h.weak_half j) (by positivity) (by positivity)
      apply mul_le_mul _ (pow_le_pow_left₀ hz hz' i) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right h.hσ hN.le

lemma large (h : F.Ready C σ θ) (hi : i ≤ 4) (hj : j ≤ 7) :
    F.N ^ ((99 : ℝ)/100) ≤ F.size σ θ i j :=
  (Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num : (99:ℝ)/100 ≤ 995/1000)).trans
    (h.lower hi hj)

lemma sufficient (h : F.Ready C σ θ) (hi : i ≤ 4) (hj : j ≤ 7) :
    F.N ^ ((989 : ℝ)/1000) ≤ F.size σ θ i j :=
  (Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num : (989:ℝ)/1000 ≤ 99/100)).trans
    (h.large hi hj)

lemma size_pos (h : F.Ready C σ θ) (i j : ℕ) : 0 < F.size σ θ i j := by
  have hθ := h.theta_pos
  have hσ := h.weak_pos.trans_le h.hσ
  have hw := h.weak_pos
  have hn := h.pos
  unfold size
  positivity

lemma width_threshold (h : F.Ready C σ θ) : F.occupancy < F.threshold := by
  have ht := Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num : (989:ℝ)/1000 ≤ 99/100)
  have hk : (2 : ℝ) * F.occupancy < F.threshold :=
    h.hwidth.trans_le (ht.trans (Nat.le_ceil _))
  have h' : 2 * F.occupancy < F.threshold := by exact_mod_cast hk
  omega

end Chowla.CentralLift.Scheme.Ready
end
end

-- Chowla.CentralLift.Reach
/-! # Transport through the four strong and six weak graph steps -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift.Scheme

variable {α ι : Type*} [Fintype α] [DecidableEq α] (F : Scheme α ι)
variable {C σ θ ξ m m' : ℝ} {V S : Finset α} {E E' Es Ew : Edges α}
variable {T Ts Tw : α → α → ℝ} {i p q r n : ℕ} {x y : α}

/-- A selected edge suffices for a matched pair of clusters, without
any restriction on the route used to reach the source. -/
theorem matched_at (h : F.Ready C σ θ) (he : F.Respects E)
    (hi : i ≤ 10) (hg : F.Gate E E' V r ξ (F.radii C i))
    (hξ : 0 ≤ ξ) (hm : F.N^((99:ℝ)/100) ≤ m)
    (hm' : F.N^((989:ℝ)/1000) ≤ m') (hstep : m' = ξ*m/2)
    (hx : x ∈ V) (hy : y ∈ V) (hxy : (p,q) ∈ E' x y)
    (hr : F.reached r (F.radii C i) m x) :
    F.Matched E r p q x y (F.radii C (i+1)) m' := by
  obtain ⟨K,hK,hg⟩ := hg
  obtain ⟨hxy',hgood,huse⟩ := hg hx hy hxy
  obtain ⟨A,hA,hz,hsize⟩ := hr
  have hpos : 0 ≤ F.N^((989:ℝ)/1000) := Real.rpow_nonneg h.pos.le _
  have hij : i ≤ 11 := by omega
  rw [hstep, radii_succ]
  exact F.step he (h.radius i) (h.small hij) h.big h.hwidth hxy'
    hgood hK huse hξ hm (by linarith) hA hz hsize

/-- Propagation in a graph of positive transitions, allowing a vertex to
remain fixed at any step. -/
theorem propagate_segment {a : ℕ} {m : ℕ → ℝ}
    (h : F.Ready C σ θ) (he : F.Respects E)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) (hlen : a+n ≤ 11)
    (hg : ∀ i < n, F.Gate E E' V r ξ (F.radii C (a+i)))
    (ht : ∀ ⦃x y⦄, 0 < T x y → Link E' V x y)
    (hl : ∀ i ≤ n, F.N^((99:ℝ)/100) ≤ m i)
    (hm : ∀ i < n, m (i+1) = ξ * m i / 2)
    (hstart : ∀ x ∈ S, F.reached r (F.radii C a) (m 0) x)
    (hx : Paths.Reaches T S n x) :
    F.reached r (F.radii C (a+n)) (m n) x := by
  induction n generalizing x with
  | zero => exact hstart x hx
  | succ n ih =>
    have hn : n < n+1 := Nat.lt_succ_self n
    have hprev : ∀ y, Paths.Reaches T S n y → F.reached r (F.radii C (a+n)) (m n) y :=
      fun _ hy => ih (by omega) (fun i hi => hg i (by omega))
        (fun i hi => hl i (by omega)) (fun i hi => hm i (by omega)) hy
    rcases hx with hx | ⟨y,hy,hxy⟩
    · obtain ⟨A,hA,hz,hsize⟩ := hprev x hx
      have hm0 := (Real.rpow_nonneg h.pos.le _).trans (hl n hn.le)
      have hdecr : m (n+1) ≤ m n := by
        rw [hm n hn]
        linarith only [mul_le_mul_of_nonneg_right hξ' hm0,hm0]
      exact ⟨A,F.cluster_relax hA (F.radii_mono h.nonneg (by omega)),hz,hdecr.trans hsize⟩
    · obtain ⟨hyV,hxV,⟨p,q⟩,hE⟩ := ht hxy
      have hlow := (Real.rpow_le_rpow_of_exponent_le h.hN
        (by norm_num : (989:ℝ)/1000 ≤ 99/100)).trans (hl (n+1) le_rfl)
      obtain ⟨_,B,_,hB,_,hz,_,hsize,_⟩ := F.matched_at h he (by omega : a+n ≤ 10)
        (hg n hn) hξ (hl n hn.le) hlow (hm n hn) hyV hxV hE (hprev y hy)
      exact ⟨B,hB,hz,hsize⟩

/-- A four-step strong route followed by a six-step weak route. -/
theorem propagate (h : F.Ready C σ θ) (he : F.Respects E)
    (hgs : ∀ i < 4, F.Gate E Es V r θ (F.radii C i))
    (hgw : ∀ i < 6, F.Gate E Ew V r F.weak (F.radii C (4+i)))
    (hs : ∀ ⦃x y⦄, 0 < Ts x y → Link Es V x y)
    (hw : ∀ ⦃x y⦄, 0 < Tw x y → Link Ew V x y)
    (hstart : ∀ x ∈ S, F.reached r C (σ*F.N) x)
    (hx : ∃ y, Paths.Reaches Ts S 4 y ∧ Paths.Reaches Tw {y} 6 x) :
    F.reached r (F.radii C 10) (F.size σ θ 4 6) x := by
  obtain ⟨y, hy, hx⟩ := hx
  have hfirst : F.reached r (F.radii C 4) (F.size σ θ 4 0) y := by
    exact F.propagate_segment (a := 0) (m := fun i => F.size σ θ i 0) h he
      h.theta_pos.le h.upper (by decide) (fun i hi => by simpa using hgs i hi) hs
      (fun _ hi => h.large hi (by decide)) (fun _ _ => F.size_strong _ _ _ _)
      (fun z hz => by simpa using hstart z hz) hy
  exact F.propagate_segment (a := 4) (m := fun j => F.size σ θ 4 j) h he
    h.weak_pos.le h.weak_one (by decide) hgw hw
    (fun j hj => h.large le_rfl (by omega)) (fun _ _ => F.size_weak _ _ _ _)
    (fun z hz => (mem_singleton.mp hz).symm ▸ hfirst) hx

/-- The seventh weak step retains matching preimages for the comparison
of the two chosen roots. -/
theorem matched_last (h : F.Ready C σ θ) (he : F.Respects E)
    (hg : F.Gate E Ew V r F.weak (F.radii C 10))
    (hx : x ∈ V) (hy : y ∈ V) (hxy : (p,q) ∈ Ew x y)
    (hr : F.reached r (F.radii C 10) (F.size σ θ 4 6) x) :
    F.Matched E r p q x y (F.radii C 11) (F.size σ θ 4 7) :=
  F.matched_at h he le_rfl hg h.weak_pos.le (h.large le_rfl (by decide))
    (h.sufficient le_rfl le_rfl) (F.size_weak σ θ 4 6) hx hy hxy hr

/-- At a reached regular vertex the regular union contains the incoming
and every outgoing cluster, simultaneously. -/
theorem last_union (h : F.Ready C σ θ)
    (hreg : F.Regular (F.radii C 11) F.threshold (x,r))
    (hr : F.reached r (F.radii C 10) (F.size σ θ 4 6) x) :
    let U := F.through (F.radii C 11) F.threshold (x,r)
    (x,r) ∈ U ∧ F.Cluster F.limit U ∧
      ∀ T, F.Cluster (F.radii C 11) T → (x,r) ∈ T →
        F.size σ θ 4 7 ≤ (T.card : ℝ) → T ⊆ U := by
  obtain ⟨S,hS,hs,hsize⟩ := hr
  have hS' := F.cluster_relax hS (F.radii_mono h.nonneg (by decide : 10 ≤ 11))
  have hm := F.pos.threshold_le.mpr ((h.large le_rfl (by decide : 6 ≤ 7)).trans hsize)
  refine ⟨F.subset_through hS' hm hs hs,F.cluster_relax (F.through_cluster hreg) h.hsmall,?_⟩
  intro T hT hz ht
  exact F.subset_through hT (F.pos.threshold_le.mpr ((h.large le_rfl le_rfl).trans ht)) hz

end Chowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Paths
/-! # The marked comparison rule and the branch identities

The path relation records only nonconstant central coefficients. Right
horizontal factors are constant, so their alternating products contribute
only to degree zero. Paths have at most three comparisons, each scaled by
one additional prime. The uniqueness hypothesis concerns a single direct
comparison and a path on exactly the same two inputs.
-/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift

/-- Marked horizontal uniqueness, in the form used for one lift.
Path n x y a b A compares g_x(at) to g_y(bt) through n links. -/
structure Marked {α ι : Type*} (F : Scheme α ι) where
  bad : α → Finset ℕ
  Path : ℕ → α → α → ℕ → ℕ → Coeff → Prop
  one : ∀ ⦃x y p q r c A⦄, p ∈ F.P → q ∈ F.P → r ∈ F.P →
    F.Comp F.limit (x,p) (y,q) c A → Path 1 x y (q*r) (p*r) (shift r A)
  append : ∀ ⦃n x y z a b d A B⦄, n ≤ 2 → Path n x y a b A → Path 1 y z b d B →
    Path (n+1) x z a d (A+B)
  unique : ∀ ⦃n x y p q b A B⦄, n ≤ 3 → p ∈ F.P → q ∈ F.P →
    p ∉ bad x → q ∉ bad x → Path 1 x y (p*q) b A → Path n x y (p*q) b B →
    ∀ i : ℕ, 0 < i → i ≤ F.pos.d → A i = B i

namespace Marked

variable {α ι : Type*} {F : Scheme α ι} (M : Marked F)
    {p q r s k : ℕ} {x y x' y' : α} {A B D L : Coeff} {a b c e : Hor ι}

/-- Triangle comparison. Repeated r=s is allowed and gives consistency
between different members with a common label. -/
lemma triangle (hk : k ∈ F.P) (hr : r ∈ F.P) (hs : s ∈ F.P)
    (hxr : r ∉ M.bad x) (hxs : s ∉ M.bad x)
    (hA : F.Comp F.limit (x,k) (x',r) a A)
    (hB : F.Comp F.limit (x,k) (y',s) b B)
    (hL : F.Comp F.limit (x',r) (y',s) e L) :
    Level F.pos.d k (shift r B - shift s A) := by
  have h₁ := M.one hk hr hs hA
  have h₂ := M.one hr hs hk hL
  rw [Nat.mul_comm s k,Nat.mul_comm r k] at h₂
  have hthree := M.append (by decide : 1 ≤ 2) h₁ h₂
  have hd := M.one hk hs hr hB
  rw [Nat.mul_comm s r] at hd
  intro i hi hdi
  have h := M.unique (by decide : 1+1 ≤ 3) hr hs hxr hxs hd hthree i hi hdi
  rw [Pi.sub_apply,h,Pi.add_apply,add_sub_cancel_left]
  exact dvd_mul_right _ _

/-- The direct edge and the route via two matching branches. -/
lemma square (hk : k ∈ F.P) (hr : r ∈ F.P) (hp : p ∈ F.P) (hq : q ∈ F.P)
    (hxq : q ∉ M.bad x) (hxr : r ∉ M.bad x)
    (hD : F.Comp F.limit (x,p) (y,q) c D)
    (hA : F.Comp F.limit (x,k) (x',r) a A)
    (hB : F.Comp F.limit (y,k) (y',r) b B)
    (hL : F.Comp F.limit (x',p) (y',q) e L) :
    Level F.pos.d k (shift r D - shift q A + shift p B) := by
  have hd := M.one hp hq hr hD
  have h₁ := M.one hk hr hq hA
  have h₂ := M.one hp hq hk hL
  have h₃ := M.one hr hk hp (F.reverse hB)
  rw [Nat.mul_comm r q] at h₁
  rw [Nat.mul_comm q k] at h₂
  rw [Nat.mul_comm k p,Nat.mul_comm r p] at h₃
  have hpath := M.append (by decide : 1 + 1 ≤ 2) (M.append (by decide : 1 ≤ 2) h₁ h₂) h₃
  intro i hi hdi
  have h := M.unique (by decide : 1+1+1 ≤ 3) hq hr hxq hxr hd hpath i hi hdi
  rw [Pi.add_apply,Pi.sub_apply,h]
  refine ⟨L i, ?_⟩
  simp only [Pi.add_apply,shift,Pi.neg_apply]
  ring

end Marked
end Chowla.CentralLift
end
end

-- Chowla.CentralLift.Geometry
/-! # Comparison data before any central correction

All coefficients are in the original variable. The level, the central
correction and the graph will vary during the iteration. The comparison
geometry, the palette and the marked primes are fixed.
-/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift

/-- A comparison at the original level and a branch with one extra prime
dilation. The branch records only the positive-degree coefficients. Its
constant may be changed on composing integral horizontal translations. -/
structure Geometry (α ι : Type*) where
  pos : Frame α
  base : ℝ
  limit : ℝ
  grow : ℝ → ℝ
  base_ge : 1/10 ≤ base
  grows : ∀ ⦃C⦄, 0 ≤ C → C ≤ grow C
  monotone : Monotone grow
  Comp : ℝ → Pt α → Pt α → Hor ι → Coeff → Prop
  degree : ∀ ⦃C u v c D⦄, Comp C u v c D → Degree pos.d D
  location : ∀ ⦃C u v c D⦄, Comp C u v c D → |pos.loc u - pos.loc v| ≤ C*pos.Q
  extend : ∀ ⦃C R u v c D⦄, Comp C u v c D → C ≤ R → Comp R u v c D
  reverse : ∀ ⦃C u v c D⦄, Comp C u v c D → Comp C v u (-c) (-D)
  Branch : ℝ → Pt α → Pt α → ℕ → Hor ι → Coeff → Prop
  palette : ℝ → Pt α → Pt α → Finset (Hor ι)
  J : ℕ
  J₀ : ℕ
  colors : ∀ ⦃C u v a c D⦄, C ≤ limit → Branch C u v a c D → c ∈ palette C u v
  color_cap : ∀ ⦃C⦄, C ≤ limit → ∀ u v, (palette C u v).card ≤ J
  initial_cap : ∀ u v, (palette base u v).card ≤ J₀
  two : ∀ ⦃C⦄ ⦃u v a : Pt α⦄ ⦃c e D B⦄, C ≤ limit →
    u.2 ∈ pos.P → v.2 ∈ pos.P → a.2 ∈ pos.P →
    Comp C u a c D → Comp C v a e B →
    Branch C u v a.2 (c-e) (shift v.2 D - shift u.2 B)
  three : ∀ ⦃C x x' y y' p q r s c e f D B A⦄, C ≤ limit →
    p ∈ pos.P → q ∈ pos.P → r ∈ pos.P → s ∈ pos.P →
    Comp C (x,p) (y,q) c D → Comp C (x',p) (y',q) e B →
    Comp C (x,r) (x',s) f A →
    Branch C (y,r) (y',s) p (f-c+e) (shift q A - shift s D + shift r B)
  descend : ∀ ⦃C u v a b c A B⦄, C ≤ limit → a ∈ pos.P → b ∈ pos.P → a ≠ b →
    Branch C u v a c A → Branch C u v b c B →
    ∃ e D, Comp (grow C) u v e D ∧
      ∀ i : ℕ, 0 < i → i ≤ pos.d → A i = (a:ℤ)^i * D i ∧ B i = (b:ℤ)^i * D i

/-- The one-time exclusion of horizontal coincidences. Paths are at
the original level, with no reference to any future lifting primes. -/
structure Separation {α ι : Type*} (F : Geometry α ι) where
  bad : α → Finset ℕ
  Path : ℕ → α → α → ℕ → ℕ → Coeff → Prop
  one : ∀ ⦃x y p q r c A⦄, p ∈ F.pos.P → q ∈ F.pos.P → r ∈ F.pos.P →
    F.Comp F.limit (x,p) (y,q) c A → Path 1 x y (q*r) (p*r) (shift r A)
  append : ∀ ⦃n x y z a b d A B⦄, n ≤ 2 → Path n x y a b A → Path 1 y z b d B →
    Path (n+1) x z a d (A+B)
  unique : ∀ ⦃n x y p q b A B⦄, n ≤ 3 → p ∈ F.pos.P → q ∈ F.pos.P →
    p ∉ bad x → q ∉ bad x → Path 1 x y (p*q) b A → Path n x y (p*q) b B →
    ∀ i : ℕ, 0 < i → i ≤ F.pos.d → A i = B i

namespace Geometry
variable {α ι : Type*} (F : Geometry α ι)

/-- Graph input in the original coordinates. -/
def Respects (E : Edges α) : Prop :=
  F.pos.Respects E ∧ ∀ ⦃x y p q⦄, (p,q) ∈ E x y → ∃ c A, F.Comp F.base (x,p) (y,q) c A

/-- The physical, unscaled congruence on every retained edge. -/
def Corrects (E : Edges α) (m : ℕ) (τ : α → Coeff) : Prop :=
  (∀ x, Degree F.pos.d (τ x)) ∧ ∀ ⦃x y p q⦄, (p,q) ∈ E x y →
    ∀ ⦃c A⦄, F.Comp F.base (x,p) (y,q) c A →
      Level F.pos.d m (A + shift q (τ x) - shift p (τ y))

end Geometry
end Chowla.CentralLift
end
end

-- Chowla.CentralLift.Solve
/-! # Solving the simultaneous congruences on the regular unions -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift.Marked

variable {α ι : Type*} {F : Scheme α ι} (M : Marked F)
variable {x y : α} {p q k : ℕ} {A B : Finset (Pt α)} {τ σ : Coeff}
variable {S : α → Finset (Pt α)}

/-- Every eligible branch, including all comparisons to a repeated label. -/
def Solves (x : α) (k : ℕ) (A : Finset (Pt α)) (τ : Coeff) : Prop :=
  ∀ ⦃x' r a D⦄, (x',r) ∈ A → r ≠ k → r ∉ M.bad x →
    F.Comp F.limit (x,k) (x',r) a D → Level F.pos.d k (D + shift r τ)

lemma local_solution (hk : k ∈ F.P) (x : α) (hA : F.Cluster F.limit A) :
    ∃ τ, Degree F.pos.d τ ∧ M.Solves x k A τ := by
  let R (r : ℕ) (D : Coeff) := r ≠ k ∧ r ∉ M.bad x ∧
    ∃ x' a, (x',r) ∈ A ∧ F.Comp F.limit (x,k) (x',r) a D
  have hcop (r D) (hR : R r D) : Nat.Coprime r k := by
    obtain ⟨hne,_,x',a,hx',_⟩ := hR
    exact (Nat.coprime_primes (F.pos.prime _ (hA.1 _ hx')) (F.pos.prime _ hk)).mpr hne
  have hcompat (r D) (hR : R r D) (s L) (hS : R s L) :
      Level F.pos.d k (shift r L - shift s D) := by
    obtain ⟨_,hxr,x',a,hx',hD⟩ := hR
    obtain ⟨_,hxs,y',b,hy',hL⟩ := hS
    obtain ⟨e,B,hB⟩ := hA.2 _ hx' _ hy'
    exact M.triangle hk (hA.1 _ hx') (hA.1 _ hy') hxr hxs hD hL hB
  obtain ⟨τ,hτ,hsol⟩ := simultaneous F.pos.d k R hcop hcompat
  exact ⟨τ,hτ,fun _ _ _ _ hv hn hb hd => hsol _ _ ⟨hn,hb,_,_,hv,hd⟩⟩

lemma joint_solution (hk : k ∈ F.P) (W : Finset α)
    (hS : ∀ x ∈ W, F.Cluster F.limit (S x)) :
    ∃ τ : α → Coeff, (∀ x, Degree F.pos.d (τ x)) ∧
      ∀ x ∈ W, M.Solves x k (S x) (τ x) := by
  classical
  have hc (x) : ∃ t, Degree F.pos.d t ∧ (x ∈ W → M.Solves x k (S x) t) := by
    by_cases hx : x ∈ W
    · obtain ⟨t,ht,hs⟩ := M.local_solution hk x (hS x hx)
      exact ⟨t,ht,fun _ => hs⟩
    · exact ⟨0,fun _ _ => rfl,fun h => (hx h).elim⟩
  exact ⟨fun x => (hc x).choose,fun x => (hc x).choose_spec.1,
    fun x hx => (hc x).choose_spec.2 hx⟩

/-- Excluded labels may vary with the vertex. -/
def banned (k : ℕ) (x y : α) := insert k (M.bad x ∪ M.bad y)

lemma label_survives (hB : F.Cluster F.limit B)
    (hbig : (1 + (M.bad x).card + (M.bad y).card) * width F.limit < B.card) :
    ∃ v ∈ B, v.2 ≠ k ∧ v.2 ∉ M.bad x ∧ v.2 ∉ M.bad y := by
  by_contra! hn
  have hmap (v) (hv : v ∈ B) : v.2 ∈ M.banned k x y := by
    by_cases he : v.2 = k
    · exact mem_insert.mpr (.inl he)
    by_cases hb : v.2 ∈ M.bad x
    · exact mem_insert_of_mem (mem_union_left _ hb)
    exact mem_insert_of_mem (mem_union_right _ (hn v hv he hb))
  have hh : (M.banned k x y).card ≤ 1 + (M.bad x).card + (M.bad y).card := by
    unfold banned
    apply (card_insert_le _ _).trans
    have hm := card_union_le (M.bad x) (M.bad y)
    omega
  apply hbig.not_ge
  apply (card_le_mul_card_image_of_maps_to (f := Prod.snd) hmap (width F.limit)
    (fun a _ => F.thin_cluster hB a)).trans
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_right _ hh

lemma along_edge {E : Edges α} {D : Coeff} {c : Hor ι}
    (he : F.Respects E) (hbase : F.base ≤ F.limit)
    (hk : k ∈ F.P) (hxq : q ∉ M.bad x)
    (hxy : (p,q) ∈ E x y) (hD : F.Comp F.limit (x,p) (y,q) c D)
    (hA : F.Cluster F.limit A) (hB : F.Cluster F.limit B) (hx : (x,k) ∈ A) (hy : (y,k) ∈ B)
    (hτ : M.Solves x k A τ) (hσ : M.Solves y k B σ)
    {U : Finset (Pt α)} (hU : U ⊆ B)
    (hbig : (1 + (M.bad x).card + (M.bad y).card) * width F.limit < U.card)
    (hpre : ∀ v ∈ U, ∃ a, (a,v.2) ∈ A ∧ (p,q) ∈ E a v.1) :
    Level F.pos.d k (D + shift q τ - shift p σ) := by
  obtain ⟨v,hv,hne,hrx,hry⟩ := M.label_survives (k := k) (F.cluster_mono hB hU) hbig
  obtain ⟨a,ha,he'⟩ := hpre v hv
  obtain ⟨_,_,hL⟩ := F.D_mono (he.2 he') hbase
  obtain ⟨_,_,h₁⟩ := hA.2 _ hx _ ha
  obtain ⟨_,_,h₂⟩ := hB.2 _ hy _ (hU hv)
  have hr := hB.1 _ (hU hv)
  have hcop := (Nat.coprime_primes (F.pos.prime _ hr) (F.pos.prime _ hk)).mpr hne
  exact correct_edge hcop
    (M.square hk hr (he.1 hxy).1 (he.1 hxy).2.1 hxq hrx hD h₁ h₂ hL)
    (hτ ha hne hrx h₁) (hσ (hU hv) hne hry h₂)

end Chowla.CentralLift.Marked
end
end

-- Chowla.CentralLift.Group
/-! # Two-step multiplication in the comparison coordinates -/

noncomputable section
noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift
variable {ι : Type*}

def vec (c : Hor ι) : ι → ℝ := fun i => c i

@[simp] lemma vec_add (a b : Hor ι) : vec (a+b) = vec a + vec b := by
  funext i
  simp [vec]

@[simp] lemma vec_sub (a b : Hor ι) : vec (a-b) = vec a - vec b := by
  funext i
  simp [vec]

@[simp] lemma vec_neg (a : Hor ι) : vec (-a) = -vec a := by
  funext i
  simp [vec]

variable [Fintype ι]
variable {B : Bracket ι} {a b c : Hor ι} {x y z e f : ι → ℝ} {u v w A D g j : ℝ}

def lattice (B : Bracket ι) (a b : Hor ι) : ℤ := ∑ j, (∑ i, B.M i j * a i) * b j

lemma lattice_real (B : Bracket ι) (a b : Hor ι) :
    (lattice B a b:ℝ) = B.apply (vec a) (vec b) := by
  simp [lattice,vec,Bracket.apply]

lemma negL (B : Bracket ι) (x y : ι → ℝ) : B.apply (-x) y = - B.apply x y := by
  simpa using B.smul_left (-1) x y

lemma negR (B : Bracket ι) (x y : ι → ℝ) : B.apply x (-y) = - B.apply x y := by
  simpa using B.smul_right (-1) x y

lemma subL (B : Bracket ι) (x y z : ι → ℝ) :
    B.apply (x-y) z = B.apply x z - B.apply y z := by
  simp only [sub_eq_add_neg,B.add_left,negL]

lemma subR (B : Bracket ι) (x y z : ι → ℝ) :
    B.apply x (y-z) = B.apply x y - B.apply x z := by
  simp only [sub_eq_add_neg,B.add_right,negR]

/-- The equality (x,u) = (e,g)(y,v)(a,A) pointwise. -/
structure Match (B : Bracket ι) (x y : ι → ℝ) (u v : ℝ) (a : Hor ι) (A : ℝ)
    (e : ι → ℝ) (g : ℝ) : Prop where
  horiz : x = e + y + vec a
  central : u-v = A + g + B.apply e y + B.apply (e+y) (vec a)

namespace Match

lemma reverse (h : Match B x y u v a A e g) : Match B y x v u (-a) (-A) (-e) (-g) := by
  constructor
  · rw [h.horiz,vec_neg]
    abel
  rw [h.horiz, vec_neg]
  simp only [B.add_left,B.add_right,negL,negR,B.self]
  have hh := h.central
  rw [B.add_left] at hh
  linarith

lemma chain (h : Match B x y u v a A e g) (k : Match B y z v w b D f j) :
    Match B x z u w (a+b) (A+D+lattice B b a) (e+f) (g+j+B.apply e f) := by
  constructor
  · rw [h.horiz,k.horiz,vec_add]
    abel
  have hh := h.central
  have hk := k.central
  rw [k.horiz] at hh
  simp only [lattice_real,vec_add,B.add_left,B.add_right] at hh hk ⊢
  linarith

lemma same (h : Match B x y u v a A e g) (k : Match B x y u v a D f j) :
    e = f ∧ A-D = j-g := by
  have he := add_right_cancel (add_right_cancel (h.horiz.symm.trans k.horiz))
  subst f
  exact ⟨rfl,by linarith [h.central,k.central]⟩

/-- The horizontal discrepancy enters through the commutator evaluated
at the source. Its remaining terms have bounded size or are integral. -/
lemma difference (h : Match B x y u v a A e g) (k : Match B x y u v b D f j) :
    2 * B.apply x (vec (a-b)) + (A-D+lattice B a b) = j-g+B.apply e f := by
  have hf : f = e + vec a - vec b := by
    have hxy := h.horiz.symm.trans k.horiz
    calc
      f = (f + y + vec b) - y - vec b := by abel
      _ = _ := by rw [← hxy]; abel
  have hh := h.central
  have hk := k.central
  rw [hf] at hk
  rw [h.horiz,hf]
  simp only [lattice_real,vec_sub,B.add_left,B.add_right,subL,subR,B.self] at hh hk ⊢
  rw [B.flip (vec a) y,B.flip (vec b) y] at hk
  linarith

end Match
end Chowla.CentralLift
end
end

-- Chowla.CentralLift.Advance
/-! # A single central lift on the surviving vertices

Each vertex receives one integer polynomial. The conclusion holds on
every retained arc with the original comparison constants.
-/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift

variable {α ι : Type*} {F : Scheme α ι}
variable {C σ θ : ℝ} {E E' Es Ew : Edges α} {V W S : Finset α} {r : ℕ}

theorem Scheme.Ready.base_le (h : F.Ready C σ θ) : F.base ≤ F.limit := by
  have hc := h.nonneg.trans (F.radii_ge h.nonneg 11)
  have h₁ := F.le_outer hc
  exact ((h.radius _).trans h₁).trans ((F.le_grow (hc.trans h₁)).trans h.hsmall)

def Lifted (F : Scheme α ι) (E' : Edges α) (r : ℕ) (τ : α → Coeff) : Prop :=
  (∀ x, Degree F.pos.d (τ x)) ∧ ∀ ⦃x y p q⦄, (p,q) ∈ E' x y →
    ∀ ⦃c A⦄, F.Comp F.base (x,p) (y,q) c A →
      Level F.pos.d r (A + shift q (τ x) - shift p (τ y))

namespace Marked
variable [Fintype α] [DecidableEq α] (M : Marked F)

/-- At least one matched label avoids the two forbidden sets. -/
def Room : Prop := ∀ x y : α,
  ((1 + (M.bad x).card + (M.bad y).card : ℝ) * width F.limit) < F.N^((995:ℝ)/1000)

theorem complete (h : F.Ready C σ θ) (he : F.Respects E) (hr : r ∈ F.P)
    (hroom : M.Room) (hg : F.Gate E Ew V r F.weak (F.radii C 10))
    (hw : W ⊆ V) (hreg : ∀ x ∈ W, F.Regular (F.radii C 11) F.threshold (x,r))
    (hreach : ∀ x ∈ W, F.reached r (F.radii C 10) (F.size σ θ 4 6) x)
    (hsub : ∀ ⦃x y p q⦄, (p,q) ∈ E' x y → x ∈ W ∧ y ∈ W ∧ (p,q) ∈ Ew x y)
    (hmark : ∀ ⦃x y p q⦄, (p,q) ∈ E' x y → q ∉ M.bad x) :
    ∃ τ : α → Coeff, Lifted F E' r τ := by
  let U (x : α) := F.through (F.radii C 11) F.threshold (x,r)
  have hu x hx := F.last_union h (hreg x hx) (hreach x hx)
  obtain ⟨τ,hτ,hsol⟩ := M.joint_solution (S := U) hr W (fun x hx => (hu x hx).2.1)
  refine ⟨τ,hτ,?_⟩
  intro x y p q hxy c A hA
  obtain ⟨hx,hy,hE⟩ := hsub hxy
  obtain ⟨S₁,S₂,hS₁,hS₂,hx',hy',hm₁,hm₂,hmatch⟩ :=
    F.matched_last h he hg (hw hx) (hw hy) hE (hreach x hx)
  have h₁ := (hu x hx).2.2 S₁ hS₁ hx' hm₁
  have h₂ := (hu y hy).2.2 S₂ hS₂ hy' hm₂
  have hbig : (1 + (M.bad x).card + (M.bad y).card) * width F.limit < S₂.card := by
    exact_mod_cast (hroom x y).trans_le ((h.lower le_rfl le_rfl).trans hm₂)
  have hxy' := (hg.choose_spec.2 (hw hx) (hw hy) hE).1
  refine M.along_edge he h.base_le hr (hmark hxy) hxy' (F.extend hA h.base_le)
    (hu x hx).2.1 (hu y hy).2.1 (hu x hx).1 (hu y hy).1 (hsol x hx) (hsol y hy)
    h₂ hbig ?_
  intro v hv
  obtain ⟨a,ha,hv'⟩ := hmatch v hv
  exact ⟨a,h₁ ha,hv'⟩

theorem advance {Ts Tw : α → α → ℝ} (h : F.Ready C σ θ) (he : F.Respects E)
    (hr : r ∈ F.P) (hroom : M.Room)
    (hgs : ∀ i < 4, F.Gate E Es V r θ (F.radii C i))
    (hgw : ∀ i < 7, F.Gate E Ew V r F.weak (F.radii C (4+i)))
    (hs : ∀ ⦃x y⦄, 0 < Ts x y → Link Es V x y)
    (hw : ∀ ⦃x y⦄, 0 < Tw x y → Link Ew V x y)
    (hstart : ∀ x ∈ S, F.reached r C (σ*F.N) x)
    (hW : W ⊆ V) (hreg : ∀ x ∈ W, F.Regular (F.radii C 11) F.threshold (x,r))
    (hpath : ∀ x ∈ W, ∃ y, Paths.Reaches Ts S 4 y ∧ Paths.Reaches Tw {y} 6 x)
    (hsub : ∀ ⦃x y p q⦄, (p,q) ∈ E' x y → x ∈ W ∧ y ∈ W ∧ (p,q) ∈ Ew x y)
    (hmark : ∀ ⦃x y p q⦄, (p,q) ∈ E' x y → q ∉ M.bad x) :
    ∃ τ : α → Coeff, Lifted F E' r τ := by
  have hreach (x) (hx : x ∈ W) := F.propagate h he hgs (fun i hi => hgw i (by omega))
    hs hw hstart (hpath x hx)
  exact M.complete h he hr hroom (hgw 6 (by decide)) hW hreg hreach hsub hmark

end Marked
end Chowla.CentralLift
end
end

-- Chowla.CentralLift.Normal
/-! # Transport of the comparison geometry to a corrected level

No lifting prime needs to be fresh. Even when a branch label divides
the old level, the two different labels in descent are relatively prime
to each other and Bézout recovers divisibility by the whole old level.
-/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift

variable {m r s d : ℕ} {A B D : Coeff}

theorem Level.of_coprime_scales (h : Level d m (shift r D))
    (k : Level d m (shift s D)) (hcop : Nat.Coprime r s) : Level d m D := by
  intro i hi hd
  obtain ⟨x,hx⟩ := h i hi hd
  obtain ⟨y,hy⟩ := k i hi hd
  let a := (r^i).gcdA (s^i)
  let b := (r^i).gcdB (s^i)
  have hbez : (r:ℤ)^i * a + (s:ℤ)^i * b = 1 := by
    rw [← Int.natCast_pow, ← Int.natCast_pow, ← Nat.gcd_eq_gcd_ab,
      (hcop.pow i i).gcd_eq_one, Int.natCast_one]
  refine ⟨a*x+b*y,?_⟩
  simp only [shift] at hx hy
  linear_combination a * hx + b * hy - D i * hbez

/-- B is the nonconstant part in the variable mt of a physical correction A. -/
def Normal (d m : ℕ) (A B : Coeff) : Prop :=
  Degree d B ∧ ∀ i, 0 < i → i ≤ d → A i = (m:ℤ)^i * B i

lemma Level.normal (h : Level d m A) : ∃ B, Normal d m A B := by
  choose f hf using fun i : ℕ => show ∃ b : ℤ,
      (0 < i → i ≤ d → A i = (m:ℤ)^i * b) ∧ (d < i → b = 0) from by
    by_cases hi : 0 < i ∧ i ≤ d
    · obtain ⟨b,hb⟩ := h i hi.1 hi.2
      exact ⟨b,fun _ _ => hb,fun hd => (not_lt.mpr hi.2 hd).elim⟩
    exact ⟨0,fun h₁ h₂ => (hi ⟨h₁,h₂⟩).elim,fun _ => rfl⟩
  exact ⟨f,fun i => (hf i).2,fun i => (hf i).1⟩

lemma Normal.level (h : Normal d m A B) : Level d m A :=
  fun i hi hd => ⟨B i,h.2 i hi hd⟩

namespace Geometry

variable {α ι : Type*} (F : Geometry α ι) (m : ℕ) (τ : α → Coeff)

def At (C : ℝ) (u v : Pt α) (c : Hor ι) (B : Coeff) : Prop :=
  ∃ A, F.Comp C u v c A ∧ Normal F.pos.d m (A + shift v.2 (τ u.1) - shift u.2 (τ v.1)) B

def Via (C : ℝ) (u v : Pt α) (a : ℕ) (c : Hor ι) : Prop :=
  ∃ D, F.Branch C u v a c D ∧
    Level F.pos.d m (D + shift (v.2*a) (τ u.1) - shift (u.2*a) (τ v.1))

variable {m τ F} {C : ℝ} {u v w : Pt α} {c e f : Hor ι}

lemma At.reverse (h : F.At m τ C u v c B) : F.At m τ C v u (-c) (-B) := by
  obtain ⟨A,hA,hB⟩ := h
  refine ⟨-A,F.reverse hA,fun i hi => by simp [hB.1 i hi],?_⟩
  intro i hi hd
  simp only [Pi.sub_apply,Pi.add_apply,Pi.neg_apply]
  have h := hB.2 i hi hd
  simp only [Pi.sub_apply,Pi.add_apply] at h
  linear_combination -h

lemma At.two (hC : C ≤ F.limit) (hu : u.2 ∈ F.pos.P) (hv : v.2 ∈ F.pos.P)
    (hw : w.2 ∈ F.pos.P) (h : F.At m τ C u w c A) (k : F.At m τ C v w e B) :
    F.Via m τ C u v w.2 (c-e) := by
  obtain ⟨D,hD,hA⟩ := h
  obtain ⟨L,hL,hB⟩ := k
  refine ⟨_,F.two hC hu hv hw hD hL,?_⟩
  convert (hA.level.scale v.2).sub (hB.level.scale u.2) using 1
  funext i
  simp only [Pi.sub_apply,Pi.add_apply,shift,Nat.cast_mul,mul_pow]
  ring

lemma At.three {x x' y y' : α} {p q r s : ℕ} (hC : C ≤ F.limit)
    (hp : p ∈ F.pos.P) (hq : q ∈ F.pos.P) (hr : r ∈ F.pos.P) (hs : s ∈ F.pos.P)
    (h : F.At m τ C (x,p) (y,q) c D) (k : F.At m τ C (x',p) (y',q) e B)
    (l : F.At m τ C (x,r) (x',s) f A) :
    F.Via m τ C (y,r) (y',s) p (f-c+e) := by
  obtain ⟨D',hD,h₁⟩ := h
  obtain ⟨B',hB,h₂⟩ := k
  obtain ⟨A',hA,h₃⟩ := l
  refine ⟨_,F.three hC hp hq hr hs hD hB hA,?_⟩
  convert ((h₃.level.scale q).sub (h₁.level.scale s)).add (h₂.level.scale r) using 1
  funext i
  simp only [Pi.sub_apply,Pi.add_apply,shift,Nat.cast_mul,mul_pow]
  ring

lemma Via.descend {a b : ℕ} (hC : C ≤ F.limit)
    (ha : a ∈ F.pos.P) (hb : b ∈ F.pos.P) (hne : a ≠ b)
    (h : F.Via m τ C u v a c) (k : F.Via m τ C u v b c) :
    ∃ e D, F.At m τ (F.grow C) u v e D := by
  obtain ⟨A,hA,h₁⟩ := h
  obtain ⟨B,hB,h₂⟩ := k
  obtain ⟨e,D,hD,he⟩ := F.descend hC ha hb hne hA hB
  suffices hl : Level F.pos.d m (D + shift v.2 (τ u.1) - shift u.2 (τ v.1)) by
    obtain ⟨D',hD'⟩ := hl.normal
    exact ⟨e,D',D,hD,hD'⟩
  apply Level.of_coprime_scales (r := a) (s := b) _ _
    ((Nat.coprime_primes (F.pos.prime _ ha) (F.pos.prime _ hb)).mpr hne)
  · intro i hi hd
    convert h₁ i hi hd using 1
    simp only [Pi.sub_apply,Pi.add_apply,shift,Nat.cast_mul,mul_pow,(he i hi hd).1]
    ring
  intro i hi hd
  convert h₂ i hi hd using 1
  simp only [Pi.sub_apply,Pi.add_apply,shift,Nat.cast_mul,mul_pow,(he i hi hd).2]
  ring

end Geometry
end Chowla.CentralLift
end
end

-- Chowla.Sieve.Recurrence
/-! # Polynomial recurrence on a dyadic band of primes

At each fixed degree the denominator bound and the loss in the
conclusion are polynomial in reciprocal density. The original input
tolerance survives even if it is much smaller than an inverse
polynomial. The only size condition on the prime scale is stated
explicitly. -/

noncomputable section
noncomputable section
open Filter Finset
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

variable {j P T U V : ℕ}

theorem Recurs.mono (h : Recurs j P T U) (hu : U ≤ V) :
    Recurs j P T V := by
  intro α η hη hv S hs hc hnear
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) hη
  obtain ⟨b, hb, hb', a, ha⟩ := h α η hη (he.trans hv) S hs hc hnear
  exact ⟨b, hb, hb'.trans hu, a, ha.trans (div_le_div_of_nonneg_right he (by positivity))⟩

/-- Main prime recurrence theorem in the single-degree form. -/
theorem prime_recurrence (j : ℕ) (hj : 0 < j) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ T : ℕ in atTop, ∀ P : ℕ, 2^(T^d) ≤ P →
      ∀ α η : ℝ, 0 ≤ η → (T:ℝ)^d*η ≤ 1 →
        ∀ S ⊆ primes P, (primes P).card ≤ T*S.card →
          (∀ p ∈ S, Near η (α*(p:ℝ)^j)) →
            ∃ b : ℕ, 0 < b ∧ b ≤ T^d ∧ Near ((T:ℝ)^d*η/(P:ℝ)^j) (b*α) := by
  simpa only [Recurs, Nat.cast_pow] using
    recurrence_of_monomial j hj (fun hd hp hw => monomial_bound hj hd hp hw)

/-- One exponent and one density cutoff suffice for every degree
between 1 and J. -/
theorem prime_recurrence_uniform (J : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ T : ℕ in atTop, ∀ P : ℕ, 2^(T^d) ≤ P →
      ∀ j : ℕ, 0 < j → j ≤ J → Recurs j P T (T^d) := by
  induction J with
  | zero => exact ⟨1, by decide, Eventually.of_forall fun _ _ _ _ h h' => by omega⟩
  | succ J ih =>
    obtain ⟨a, ha, hold⟩ := ih
    obtain ⟨b, _, hnew⟩ := recurrence_of_monomial (J+1) (Nat.succ_pos _)
      (fun hd hp hw => monomial_bound (Nat.succ_pos _) hd hp hw)
    refine ⟨max a b, ha.trans_le (le_max_left _ _), ?_⟩
    filter_upwards [eventually_gt_atTop 0, hold, hnew] with T ht h1 h2
    intro P hp j hj hj'
    rcases lt_or_eq_of_le hj' with he | rfl
    · have hu := Nat.pow_le_pow_right ht (le_max_left a b)
      exact (h1 P ((Nat.pow_le_pow_right (by decide) hu).trans hp)
        j hj (by omega)).mono hu
    · have hu := Nat.pow_le_pow_right ht (le_max_right a b)
      exact (h2 P ((Nat.pow_le_pow_right (by decide) hu).trans hp)).mono hu

/-- For one coefficient the implication fails on at most a 1/T fraction
of the band. -/
theorem Recurs.exceptional (h : Recurs j P T U) (α η : ℝ) (hη : 0 ≤ η)
    (hu : U*η ≤ 1) :
    ∃ E ⊆ primes P, T*E.card ≤ (primes P).card ∧
      ∀ p ∈ primes P, p ∉ E → Near η (α*(p:ℝ)^j) →
        ∃ b : ℕ, 0 < b ∧ b ≤ U ∧ Near (U*η/(P:ℝ)^j) (b*α) := by
  classical
  let S := (primes P).filter fun p : ℕ => Near η (α*(p:ℝ)^j)
  by_cases hc : (primes P).card ≤ T*S.card
  · refine ⟨∅, empty_subset _, by simp, fun _ _ _ _ => ?_⟩
    exact h α η hη hu S (filter_subset _ _) hc (fun _ hn => (mem_filter.mp hn).2)
  · exact ⟨S, filter_subset _ _, (lt_of_not_ge hc).le,
      fun _ hp he hh => False.elim (he (mem_filter.mpr ⟨hp,hh⟩))⟩

end Chowla.Sieve
end
end

-- Chowla.Sieve.Simultaneous
/-! # One exceptional set for a finite list of coefficients

The list may vary with all scales. The estimates are uniform in its
members and pay only the cardinality of the list. -/

noncomputable section
noncomputable section
open Filter Finset
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

variable {ι : Type*} {P T U J : ℕ}

theorem recurrence_list (I : Finset ι) (j : ι → ℕ) (α η : ι → ℝ)
    (hrec : ∀ i ∈ I, Recurs (j i) P T U)
    (hη : ∀ i ∈ I, 0 ≤ η i) (hu : ∀ i ∈ I, U * η i ≤ 1) :
    ∃ E ⊆ primes P, T*E.card ≤ I.card * (primes P).card ∧
      ∀ p ∈ primes P, p ∉ E → ∀ i ∈ I, Near (η i) (α i*(p:ℝ)^(j i)) →
        ∃ b : ℕ, 0 < b ∧ b ≤ U ∧ Near (U * η i / (P:ℝ)^(j i)) (b * α i) := by
  classical
  choose! E he hm hr using fun i hi =>
    (hrec i hi).exceptional (α i) (η i) (hη i hi) (hu i hi)
  refine ⟨I.biUnion E, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, hp'⟩ := mem_biUnion.mp hp
    exact he i hi hp'
  · calc
      _ ≤ T * ∑ i ∈ I, (E i).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i ∈ I, T * (E i).card := mul_sum _ _ _
      _ ≤ ∑ _i ∈ I, (primes P).card := sum_le_sum hm
      _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
  · intro p hp hbad i hi
    exact hr i hi p hp fun h => hbad (mem_biUnion.mpr ⟨i, hi, h⟩)

/-- Clearing the small scale H in each coefficient changes the final
tolerance to the corresponding power of the product PH. -/
theorem recurrence_dilated (I : Finset ι) (j : ι → ℕ) (α : ι → ℝ)
    (hrec : ∀ n : ℕ, 0 < n → n ≤ J → Recurs n P T U)
    (hj : ∀ i ∈ I, 0 < j i ∧ j i ≤ J)
    {Q H : ℝ} (hH : 1 ≤ H) (hQ : 0 ≤ Q) (hu : U*Q ≤ H) :
    ∃ E ⊆ primes P, T*E.card ≤ I.card * (primes P).card ∧
      ∀ p ∈ primes P, p ∉ E → ∀ i ∈ I, Near (Q/H^(j i)) (α i*(p:ℝ)^(j i)) →
        ∃ b : ℕ, 0 < b ∧ b ≤ U ∧ Near (U*Q/(P*H)^(j i)) (b * α i) := by
  have hH' : 0 < H := zero_lt_one.trans_le hH
  have hsmall (i) (hi : i ∈ I) : U * (Q/H^(j i)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one (by positivity)]
    exact hu.trans (le_self_pow₀ hH (hj i hi).1.ne')
  obtain ⟨E, hs, he, h⟩ := recurrence_list I j α (fun i => Q/H^(j i))
    (fun i hi => hrec _ (hj i hi).1 (hj i hi).2) (fun _ _ => by positivity) hsmall
  refine ⟨E, hs, he, fun p hp hp' i hi hn => ?_⟩
  obtain ⟨b,hb,hb',ht⟩ := h p hp hp' i hi hn
  refine ⟨b,hb,hb',?_⟩
  rw [mul_pow, mul_comm ((P:ℝ)^(j i)), ← div_div, mul_div_assoc]
  exact ht

end Chowla.Sieve
end
end

-- Chowla.Transport.Grid
/-! # Exact denominator arithmetic for affine pullback

A coordinate integral after multiplication by pʲ is already integral
if its small rational approximation can be cleared by a denominator
strictly less than p. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport

def Whole (x : ℝ) : Prop := ∃ z : ℤ, (z:ℝ) = x

def OnGrid {ι : Type*} (q : ℕ) (x : ι → ℝ) : Prop :=
  ∀ i, Whole ((q:ℝ) * x i)

namespace Whole

variable {x y : ℝ}

protected lemma zero : Whole 0 := ⟨0, Int.cast_zero⟩
lemma of_int (m : ℤ) : Whole (m:ℝ) := ⟨m, rfl⟩
lemma of_nat (m : ℕ) : Whole (m:ℝ) := ⟨m, by simp⟩

lemma add (hx : Whole x) (hy : Whole y) : Whole (x+y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a+b, by push_cast; rfl⟩

lemma sub (hx : Whole x) (hy : Whole y) : Whole (x-y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a-b, by push_cast; rfl⟩

lemma mul (hx : Whole x) (hy : Whole y) : Whole (x*y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a*b, by push_cast; rfl⟩

lemma pow (hx : Whole x) (k : ℕ) : Whole (x^k) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨a^k, by push_cast; rfl⟩

lemma sum {ι : Type*} {f : ι → ℝ} {S : Finset ι} (h : ∀ i ∈ S, Whole (f i)) :
    Whole (∑ i ∈ S, f i) := by
  classical
  choose! a ha using h
  exact ⟨∑ i ∈ S, a i, by rw [Int.cast_sum]; exact sum_congr rfl ha⟩

lemma eq_zero (hx : Whole x) (hs : |x| < 1) : x = 0 := by
  obtain ⟨a, rfl⟩ := hx
  have ha : |a| < 1 := by exact_mod_cast hs
  rw [abs_lt] at ha
  have : a = 0 := by omega
  simp [this]

lemma coprime {m n : ℕ} (hm : Whole (m*x)) (hn : Whole (n*x)) (hc : m.Coprime n) :
    Whole x := by
  obtain ⟨a, b, h⟩ := hc.isCoprime
  have he : (a:ℝ)*m + (b:ℝ)*n = 1 := by exact_mod_cast h
  have hs := ((of_int a).mul hm).add ((of_int b).mul hn)
  rwa [← mul_assoc, ← mul_assoc, ← add_mul, he, one_mul] at hs

/-- No denominators depending on the inverse theorem survive this step. -/
theorem remove_prime {p j b : ℕ} (hp : p.Prime) (hb : 0 < b) (hbp : b < p)
    (hx : Whole ((p:ℝ)^j * x)) (a : ℤ)
    (hs : |(p:ℝ)^j * (b*x-a)| < 1) : Whole x := by
  have hi : Whole ((p:ℝ)^j * (b*x-a)) := by
    rw [mul_sub, mul_left_comm _ (b:ℝ)]
    exact ((of_nat b).mul hx).sub (((of_nat p).pow j).mul (of_int a))
  have he := (mul_eq_zero.mp (hi.eq_zero hs)).resolve_left
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))
  have hb' : Whole (b*x) := ⟨a, (sub_eq_zero.mp he).symm⟩
  have hcop : p.Coprime b := hp.coprime_iff_not_dvd.mpr (fun hd => hbp.not_ge
    (Nat.le_of_dvd hb hd))
  apply coprime (m := p^j) _ hb' (hcop.pow_left j)
  rwa [Nat.cast_pow]

end Whole

end Chowla.Transport
end
end

-- Chowla.Transport.Scalar
/-! # Removing the prime from a single lifted coefficient

The order-zero coordinate is handled separately in the triangular step.
At positive order j the recurrence test is at precision Q/Hʲ. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Sieve Chowla.Law

def Detects (P U p j : ℕ) (Q H θ : ℝ) : Prop :=
  Near (Q/H^j) (θ * (p:ℝ)^j) →
    ∃ b : ℕ, 0 < b ∧ b ≤ U ∧ Near (U*Q/(P*H)^j) (b*θ)

variable {P U p J j : ℕ} {Q H x y : ℝ}

theorem Detects.whole (h : Detects P U p j Q H (x+y)) (hp : p ∈ primes P)
    (hj : 0 < j) (hj' : j ≤ J) (hH : 1 ≤ H)
    (hU : U < P) (hsize : ((2:ℝ)^J+1) * U * Q < H)
    (hx : |x * (p:ℝ)^j| * H^j ≤ Q) (hy : Whole ((p:ℝ)^j * y)) :
    Whole y := by
  obtain ⟨⟨hp₁,hp₂⟩,hp'⟩ := mem_primes.mp hp
  have hP : 0 < P := by omega
  have hH' := zero_lt_one.trans_le hH
  have hn : Near (Q/H^j) ((x+y) * (p:ℝ)^j) := by
    obtain ⟨z, hz⟩ := hy
    refine ⟨z, ?_⟩
    rw [hz, add_mul, mul_comm y, add_sub_cancel_right]
    exact (le_div_iff₀ (by positivity)).mpr hx
  obtain ⟨b, hb, hbU, a, ha⟩ := h hn
  apply Whole.remove_prime hp' hb (by omega : b < p) hy a
  have ha' := (le_div_iff₀ (by positivity : 0 < (P*H)^j)).mp ha
  have hs : (p:ℝ)^j * H^j ≤ 2^J * (P*H)^j := by
    calc
      _ ≤ (2*(P:ℝ))^j * H^j :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hp₂.le) _) (by positivity)
      _ = 2^j * (P*H)^j := by rw [mul_pow, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj') (by positivity)
  have ha'' : |(p:ℝ)^j * (b*(x+y)-a)| * H^j ≤ 2^J * (U*Q) := by
    rw [abs_mul, abs_pow, Nat.abs_cast, mul_comm ((p:ℝ)^j), mul_assoc]
    exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left ha' (by positivity))
  have hb' : |b * (x*(p:ℝ)^j)| * H^j ≤ U*Q := by
    rw [abs_mul, Nat.abs_cast, mul_assoc]
    exact mul_le_mul (Nat.cast_le.mpr hbU) hx (by positivity) (Nat.cast_nonneg _)
  have hz : |(p:ℝ)^j * (b*y-a)| * H^j ≤ ((2:ℝ)^J+1)*U*Q := by
    rw [show (p:ℝ)^j * (b*y-a) =
      (p:ℝ)^j * (b*(x+y)-a) - b*(x*(p:ℝ)^j) by ring]
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity : 0 ≤ H^j)).trans ?_
    rw [add_mul]
    exact (add_le_add ha'' hb').trans_eq (by ring)
  apply (mul_lt_mul_iff_left₀ (show 0 < H^j by positivity)).mp
  rw [one_mul]
  exact (hz.trans_lt hsize).trans_le (le_self_pow₀ hH hj.ne')

end Chowla.Transport
end
end

-- Chowla.Transport.Matrix
/-! # A graded triangular change of variable

A row of degree j has diagonal pʲ. Its coefficient in any column of
higher degree i is bounded by K pⁱ and has denominator dividing L.
Only the number J of degrees enters the exponent of the inverse bound. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport

variable {ι : Type*} [Fintype ι]

def Smooth (d : ι → ℕ) (H E : ℝ) (x : ι → ℝ) : Prop :=
  ∀ i, |x i| * H^(d i) ≤ E

def expanded (J D : ℕ) (K E : ℝ) : ℝ := E * (1 + D*K)^(J+1)

structure Triangle (d : ι → ℕ) (p L : ℕ) (K : ℝ)
    (f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) : Prop where
  row : ∀ i, ∃ c : ι → ℝ,
    (∀ k, d k ≤ d i → c k = 0) ∧
    (∀ k, Whole (L * c k)) ∧
    (∀ k, |c k| ≤ K * (p:ℝ)^(d k)) ∧
    (∀ x, f x i = (p:ℝ)^(d i) * x i + ∑ k, c k * x k)

variable {d : ι → ℕ} {p L J : ℕ} {K E H : ℝ}
  {f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} {x : ι → ℝ}

omit [Fintype ι] in
lemma Smooth.mono {M : ℝ} (h : Smooth d H E x) (hm : 0 ≤ M) (hm' : M ≤ H) :
    Smooth d M E x := fun i => (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hm hm' _) (abs_nonneg _)).trans (h i)

omit [Fintype ι] in
lemma Smooth.abs (h : Smooth d H E x) (hh : 1 ≤ H) (i : ι) : |x i| ≤ E :=
  (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hh)).trans (h i)

lemma expanded_nonneg (J D : ℕ) (hk : 0 ≤ K) (he : 0 ≤ E) : 0 ≤ expanded J D K E := by
  unfold expanded
  positivity

theorem Triangle.smooth (h : Triangle d p L K f) (hd : ∀ i, d i ≤ J)
    (hk : 0 ≤ K) (he : 0 ≤ E) (hh : 1 ≤ H) (hf : Smooth d H E (f x)) :
    Smooth d (p*H) (expanded J (Fintype.card ι) K E) x := by
  let B := 1 + (Fintype.card ι : ℝ) * K
  have hb : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hb' := zero_le_one.trans hb
  have hh' := zero_le_one.trans hh
  have descent (t : ℕ) : ∀ i, J+1 ≤ d i+t → |x i| * (p*H)^(d i) ≤ E * B^t := by
    induction t with
    | zero =>
      intro i hi
      have := hd i
      omega
    | succ t ih =>
      intro i hi
      obtain ⟨c, hz, _, hc, hout⟩ := h.row i
      have hterm (k : ι) : |c k * x k| * H^(d i) ≤ K * (E * B^t) := by
        rcases le_or_gt (d k) (d i) with hk' | hk'
        · rw [hz k hk', zero_mul, abs_zero, zero_mul]
          positivity
        · rw [abs_mul]
          calc
            _ ≤ K * (p:ℝ)^(d k) * |x k| * H^(d k) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hc k) (abs_nonneg _))
                (pow_le_pow_right₀ hh hk'.le) (by positivity) (by positivity)
            _ = K * (|x k| * (p*H)^(d k)) := by rw [mul_pow]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (ih k (by omega)) hk
      have hsum : |∑ k, c k * x k| * H^(d i) ≤
          (Fintype.card ι : ℝ) * (K * (E * B^t)) := by
        refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _)
          (show 0 ≤ H^(d i) by positivity)).trans ?_
        rw [sum_mul]
        exact (sum_le_sum fun k _ => hterm k).trans_eq
          (by rw [sum_const, card_univ, nsmul_eq_mul])
      have hdiag : |x i| * (p*H)^(d i) =
          |f x i - ∑ k, c k * x k| * H^(d i) := by
        rw [hout, add_sub_cancel_right, abs_mul, abs_pow, Nat.abs_cast, mul_pow]
        ring
      rw [hdiag]
      calc
        _ ≤ (|f x i| + |∑ k, c k * x k|) * H^(d i) :=
          mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)
        _ ≤ E * B^t + (Fintype.card ι:ℝ) * (K * (E * B^t)) := by
          rw [add_mul]
          exact add_le_add ((hf i).trans (le_mul_of_one_le_right he (one_le_pow₀ hb))) hsum
        _ = E * B^(t+1) := by rw [pow_succ]; unfold B; ring
  exact fun i => descent (J+1) i (by omega)

theorem Triangle.injective (h : Triangle d p L K f) (hd : ∀ i, d i ≤ J)
    (hp : 0 < p) (hk : 0 ≤ K) : Function.Injective f := by
  intro u v he
  have hz : Smooth d 1 0 (f (u-v)) := by
    rw [map_sub, he, sub_self]
    intro i
    simp
  have hx := h.smooth hd hk le_rfl le_rfl hz
  have hp' : (1:ℝ) ≤ p*1 := by simpa using (show (1:ℝ) ≤ p by exact_mod_cast hp)
  apply sub_eq_zero.mp
  ext i
  have hi := hx.abs hp' i
  simpa [expanded] using hi

theorem Triangle.surjective (h : Triangle d p L K f) (hd : ∀ i, d i ≤ J)
    (hp : 0 < p) (hk : 0 ≤ K) : Function.Surjective f :=
  LinearMap.injective_iff_surjective.mp (h.injective hd hp hk)

end Chowla.Transport
end
end

-- Chowla.Transport.Vector
/-! # Exact triangular transport on a real vector quotient

The affine pullback is inverted first. The error is automatically
small at the global scale. The provisional rational part has only
powers of p obstructing the desired denominator bound. Removing these
one degree at a time keeps the two transported factors exact. -/

noncomputable section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Sieve Chowla.Law

variable {ι : Type*} [Fintype ι] {d : ι → ℕ} {p L q D J P U : ℕ}
  {K Q H E : ℝ} {f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} {x y v : ι → ℝ}

def Tests (d : ι → ℕ) (P U p M : ℕ) (Q H : ℝ) (v : ι → ℝ) : Prop :=
  ∀ i, 0 < d i → ∀ m : ℕ, 0 < m → m ≤ M → Detects P U p (d i) Q H (m * v i)

omit [Fintype ι] in
lemma Tests.whole (h : Tests d P U p D Q H (x+y)) (hp : p ∈ primes P)
    (hd : ∀ i, d i ≤ J) (hH : 1 ≤ H) (hu : U < P)
    (hs : ((2:ℝ)^J+1) * U * Q < H) (hx : Smooth d (p*H) E x)
    (hq : D*E ≤ Q)
    (i : ι) (m : ℕ) (hm : 0 < m) (hm' : m ≤ D)
    (hy : Whole ((p:ℝ)^(d i) * (m*y i))) : Whole (m*y i) := by
  by_cases hi : d i = 0
  · simpa only [hi, pow_zero, one_mul] using hy
  have hdet := h i (Nat.pos_of_ne_zero hi) m hm hm'
  rw [Pi.add_apply, mul_add] at hdet
  apply hdet.whole hp (Nat.pos_of_ne_zero hi) (hd i) hH hu hs _ hy
  rw [abs_mul, abs_mul, Nat.abs_cast, abs_pow, Nat.abs_cast]
  have he' := (mul_le_mul (Nat.cast_le.mpr hm') (hx i) (by positivity) (Nat.cast_nonneg _)).trans hq
  rw [mul_pow] at he'
  exact le_of_eq_of_le (by ring) he'

theorem Triangle.grid (h : Triangle d p L K f) (hd : ∀ i, d i ≤ J)
    (hL : 0 < L) (hq : 0 < q) (hq' : q ≤ D) (hp : p ∈ primes P)
    (hH : 1 ≤ H) (hu : U < P) (hs : ((2:ℝ)^J+1) * U * Q < H)
    (hx : Smooth d (p*H) E x) (hQ : (↑(D*L^(J+1):ℕ):ℝ)*E ≤ Q)
    (hy : OnGrid q (f y))
    (hdet : Tests d P U p (D*L^(J+1)) Q H (x+y)) :
    OnGrid (q*L^(J+1)) y := by
  have down (t : ℕ) (ht : t ≤ J+1) : ∀ i, J+1 ≤ d i+t →
      Whole ((↑(q*L^t:ℕ):ℝ) * y i) := by
    induction t with
    | zero =>
      intro i hi
      have := hd i
      omega
    | succ t ih =>
      intro i hi
      have ht' : t ≤ J+1 := by omega
      have ih' := ih ht'
      obtain ⟨c,hz,hc,_,hout⟩ := h.row i
      have hsum : Whole ((↑(q*L^(t+1):ℕ):ℝ) * (∑ k, c k * y k)) := by
        rw [mul_sum]
        apply Whole.sum
        intro k _
        rcases le_or_gt (d k) (d i) with hk | hk
        · rw [hz k hk, zero_mul, mul_zero]
          exact Whole.zero
        · have hk' := (hc k).mul (ih' k (by omega))
          rw [show (↑(q*L^(t+1):ℕ):ℝ)*(c k*y k) =
            (L*c k)*((↑(q*L^t:ℕ):ℝ)*y k) by push_cast; rw [pow_succ]; ring]
          exact hk'
      have hf : Whole ((↑(q*L^(t+1):ℕ):ℝ) * f y i) := by
        rw [Nat.cast_mul, mul_comm (q:ℝ), mul_assoc]
        exact (Whole.of_nat _).mul (hy i)
      have hm : q*L^(t+1) ≤ D*L^(J+1) :=
        Nat.mul_le_mul hq' (Nat.pow_le_pow_right hL ht)
      apply hdet.whole hp hd hH hu hs hx hQ i _ (by positivity) hm
      have hz' := hf.sub hsum
      rw [hout, mul_add, add_sub_cancel_right, mul_left_comm] at hz'
      exact hz'
  exact fun i => down (J+1) le_rfl i (by omega)

/-- The global decomposition has the prescribed local components
exactly, with denominator growth independent of p. -/
theorem Triangle.pullback (h : Triangle d p L K f) (hd : ∀ i, d i ≤ J)
    (hL : 0 < L) (hk : 0 ≤ K) (he : 0 ≤ E)
    (hq : 0 < q) (hq' : q ≤ D) (hp : p ∈ primes P)
    (hH : 1 ≤ H) (hu : U < P) (hs : ((2:ℝ)^J+1) * U * Q < H)
    (hQ : (↑(D*L^(J+1):ℕ):ℝ)*expanded J (Fintype.card ι) K E ≤ Q)
    (hdet : Tests d P U p (D*L^(J+1)) Q H v)
    (hxy : f v = x+y) (hx : Smooth d H E x) (hy : OnGrid q y) :
    ∃ r : ι → ℝ, OnGrid (q*L^(J+1)) r ∧
      Smooth d (P*H) (expanded J (Fintype.card ι) K E) (v-r) ∧
      f (v-r) = x ∧ f r = y := by
  obtain ⟨r,hr⟩ := h.surjective hd (mem_primes.mp hp).2.pos hk y
  have hv : f (v-r) = x := by rw [map_sub, hxy, hr, add_sub_cancel_right]
  have ha := h.smooth hd hk he hH (x := v-r) (hv.symm ▸ hx)
  have hH' := zero_le_one.trans hH
  refine ⟨r, ?_, ha.mono (by positivity) (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (mem_primes.mp hp).1.1) hH'), hv, hr⟩
  exact h.grid hd hL hq hq' hp hH hu hs ha hQ (hr.symm ▸ hy) (by rw [sub_add_cancel]; exact hdet)

end Chowla.Transport
end
end
