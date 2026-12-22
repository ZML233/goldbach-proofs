import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A044Clusters

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.CentralLift.Powers
/-! # Explicit powers with boundedly many horizontal colours -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Lift ArrayChowla.Clusters
namespace ArrayChowla.CentralLift.Scheme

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

end ArrayChowla.CentralLift.Scheme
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
open Finset ArrayChowla.Clusters ArrayChowla.Lift
open scoped Classical
namespace ArrayChowla.CentralLift.Scheme

variable {α ι : Type*} (F : Scheme α ι) {E : Edges α} {p q r : ℕ}
variable {x y : α} {C R ξ m : ℝ}

open ArrayChowla.Clusters.Frame (useful mem_useful)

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

end ArrayChowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Propagate
/-! # Radii and size thresholds for one lifting round

The size at stage (i,j) allows i strong moves and j weak moves.
The seventh weak move checks an edge between reached vertices.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Clusters ArrayChowla.Clusters.Frame ArrayChowla.Lift
open scoped Classical
namespace ArrayChowla.CentralLift.Scheme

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

end ArrayChowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Loss
/-! # The numerical losses in four strong and seven weak moves -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Clusters
namespace ArrayChowla.CentralLift.Scheme.Ready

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

end ArrayChowla.CentralLift.Scheme.Ready
end
end

-- Chowla.CentralLift.Reach
/-! # Transport through the four strong and six weak graph steps -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Clusters ArrayChowla.Lift
namespace ArrayChowla.CentralLift.Scheme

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

end ArrayChowla.CentralLift.Scheme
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
open Finset ArrayChowla.Clusters ArrayChowla.Lift
namespace ArrayChowla.CentralLift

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
end ArrayChowla.CentralLift
end
end

-- Chowla.CentralLift.Solve
/-! # Solving the simultaneous congruences on the regular unions -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Clusters ArrayChowla.Lift
namespace ArrayChowla.CentralLift.Marked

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

end ArrayChowla.CentralLift.Marked
end
end

-- Chowla.CentralLift.Advance
/-! # A single central lift on the surviving vertices

Each vertex receives one integer polynomial. The conclusion holds on
every retained arc with the original comparison constants.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Clusters ArrayChowla.Lift
namespace ArrayChowla.CentralLift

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
end ArrayChowla.CentralLift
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
open Finset ArrayChowla.Clusters ArrayChowla.Lift
namespace ArrayChowla.CentralLift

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
end ArrayChowla.CentralLift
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
open Finset ArrayChowla.Clusters ArrayChowla.Lift
namespace ArrayChowla.CentralLift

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
end ArrayChowla.CentralLift
end
end

-- Chowla.CentralLift.Transport
/-! # Uniformity of path uniqueness in the level and the correction -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Clusters ArrayChowla.Lift
namespace ArrayChowla.CentralLift

variable {α ι : Type*} {F : Geometry α ι}

def Geometry.system (F : Geometry α ι) (m : ℕ) (τ : α → Coeff) : Scheme α ι where
  pos := F.pos
  base := F.base
  limit := F.limit
  grow := F.grow
  base_ge := F.base_ge
  grows := F.grows
  monotone := F.monotone
  Comp := F.At m τ
  degree := fun {_ _ _ _ _} h => h.choose_spec.2.1
  location := fun {_ _ _ _ _} h => F.location h.choose_spec.1
  extend := by
    rintro _ _ _ _ _ _ ⟨D,hD,h⟩ hle
    exact ⟨D,F.extend hD hle,h⟩
  reverse := fun {_ _ _ _ _} h => h.reverse
  Branch := F.Via m τ
  palette := F.palette
  J := F.J
  J₀ := F.J₀
  colors := fun {_ _ _ _ _} hC h => F.colors hC h.choose_spec.1
  color_cap := F.color_cap
  initial_cap := F.initial_cap
  two := fun {_ _ _ _ _ _ _ _} hC hu hv hw h k => Geometry.At.two hC hu hv hw h k
  three := fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _} hC hp hq hr hs h k l => Geometry.At.three hC hp hq hr hs h k l
  descend := fun {_ _ _ _ _ _} hC ha hb hne h k => Geometry.Via.descend hC ha hb hne h k

namespace Separation
variable (S : Separation F) {m : ℕ} {τ : α → Coeff}

/-- The physical coordinates are recovered by adding the two endpoint
corrections. At internal vertices these cancel exactly. -/
def Route (m : ℕ) (τ : α → Coeff) (n : ℕ) (x y : α) (a b : ℕ) (B : Coeff) : Prop :=
  ∃ A, S.Path n x y a b A ∧ ∀ i, 0 < i → i ≤ F.pos.d →
    (A + shift a (τ x) - shift b (τ y)) i = (m:ℤ)^i * B i

lemma one_route {x y : α} {p q r : ℕ} {c : Hor ι} {B : Coeff}
    (hp : p ∈ F.pos.P) (hq : q ∈ F.pos.P) (hr : r ∈ F.pos.P)
    (h : F.At m τ F.limit (x,p) (y,q) c B) :
    S.Route m τ 1 x y (q*r) (p*r) (shift r B) := by
  obtain ⟨A,hA,hB⟩ := h
  refine ⟨_,S.one hp hq hr hA,?_⟩
  intro i hi hd
  have he := hB.2 i hi hd
  simp only [Pi.sub_apply,Pi.add_apply,shift,Nat.cast_mul,mul_pow] at he ⊢
  linear_combination (r:ℤ)^i * he

lemma append_route {n a b d : ℕ} {x y z : α} {A B : Coeff} (hn : n ≤ 2)
    (h : S.Route m τ n x y a b A) (k : S.Route m τ 1 y z b d B) :
    S.Route m τ (n+1) x z a d (A+B) := by
  obtain ⟨D,hD,hA⟩ := h
  obtain ⟨L,hL,hB⟩ := k
  refine ⟨_,S.append hn hD hL,?_⟩
  intro i hi hd
  have h₁ := hA i hi hd
  have h₂ := hB i hi hd
  simp only [Pi.sub_apply,Pi.add_apply] at h₁ h₂ ⊢
  linear_combination h₁ + h₂

lemma unique_route {n p q b : ℕ} {x y : α} {A B : Coeff}
    (hm : 0 < m) (hn : n ≤ 3) (hp : p ∈ F.pos.P) (hq : q ∈ F.pos.P)
    (hxp : p ∉ S.bad x) (hxq : q ∉ S.bad x)
    (h : S.Route m τ 1 x y (p*q) b A) (k : S.Route m τ n x y (p*q) b B) :
    ∀ i, 0 < i → i ≤ F.pos.d → A i = B i := by
  obtain ⟨D,hD,hA⟩ := h
  obtain ⟨L,hL,hB⟩ := k
  intro i hi hd
  have h₁ := hA i hi hd
  have h₂ := hB i hi hd
  simp only [Pi.sub_apply,Pi.add_apply,S.unique hn hp hq hxp hxq hD hL i hi hd] at h₁
  exact mul_left_cancel₀ (show (m:ℤ)^i ≠ 0 by positivity) (h₁.symm.trans h₂)

/-- The same forbidden sets serve at all levels. -/
def marks (m : ℕ) (hm : 0 < m) (τ : α → Coeff) : Marked (F.system m τ) where
  bad := S.bad
  Path := S.Route m τ
  one := fun {_ _ _ _ _ _ _} hp hq hr h => S.one_route hp hq hr h
  append := fun {_ _ _ _ _ _ _ _ _} hn h k => S.append_route hn h k
  unique := fun {_ _ _ _ _ _ _ _} hn hp hq hxp hxq h k => S.unique_route hm hn hp hq hxp hxq h k

end Separation
end ArrayChowla.CentralLift
end
end
