import Mathlib
import Conjectures.Erdos.P436.C00Law
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C005Clusters
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C012Entropy
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C018PrimeTwist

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

-- Chowla.Clusters.Propagate
/-! # Radii and size thresholds for one lifting round

The size at stage (i,j) allows i strong moves and j weak moves.
The seventh weak move checks an edge between reached vertices.
-/

noncomputable section
noncomputable section
open Finset Chowla.Lift
open scoped Classical
namespace Chowla.Clusters.Frame

variable {α : Type*} (F : Frame α)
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

lemma grow_mono {R : ℝ} (h : C ≤ R) : F.grow C ≤ F.grow R :=
  mul_le_mul_of_nonneg_left h (by positivity)

lemma outer_mono {R : ℝ} (h : C ≤ R) : F.outer C ≤ F.outer R :=
  F.grow_mono (F.grow_mono h)

def weak : ℝ := F.N ^ ((-1 : ℝ)/10000)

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
  hC : 1/10 ≤ C
  hN : 1 ≤ F.N
  hbig : 2 ≤ F.N ^ ((3 : ℝ)/10000)
  hsmall : F.Small (F.grow (F.outer (F.radii C 11)))
  hwidth : (2 : ℝ) * width (F.outer (F.radii C 11)) < F.N^((989 : ℝ)/1000)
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

end Chowla.Clusters.Frame
end
end

-- Chowla.Clusters.Loss
/-! # The numerical losses in four strong and seven weak moves -/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Clusters.Frame.Ready

variable {α : Type*} {F : Frame α} {C σ θ : ℝ} {i j : ℕ}

lemma pos (h : F.Ready C σ θ) : 0 < F.N := zero_lt_one.trans_le h.hN

lemma weak_pos (h : F.Ready C σ θ) : 0 < F.weak := Real.rpow_pos_of_pos h.pos _

lemma weak_one (h : F.Ready C σ θ) : F.weak ≤ 1 := h.hθ.trans h.upper

lemma theta_pos (h : F.Ready C σ θ) : 0 < θ := h.weak_pos.trans_le h.hθ

lemma nonneg (h : F.Ready C σ θ) : 0 ≤ C := (by norm_num : (0:ℝ) ≤ 1/10).trans h.hC

lemma radius (h : F.Ready C σ θ) (i : ℕ) : 1/10 ≤ F.radii C i :=
  h.hC.trans (F.radii_ge h.nonneg i)

lemma small (h : F.Ready C σ θ) (hi : i ≤ 11) :
    F.Small (F.grow (F.outer (F.radii C i))) :=
  F.small_mono (F.grow_mono (F.outer_mono (F.radii_mono h.nonneg hi))) h.hsmall

lemma width_lt (h : F.Ready C σ θ) (hi : i ≤ 11) :
    (2 : ℝ) * width (F.outer (F.radii C i)) < F.N^((989 : ℝ)/1000) :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (width_mono (F.outer_mono (F.radii_mono h.nonneg hi)))) (by norm_num))
    h.hwidth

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
      unfold weak z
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

lemma width_threshold (h : F.Ready C σ θ) : 2 * width (F.radii C 11) ≤ F.threshold := by
  have hc := h.nonneg.trans (F.radii_ge h.nonneg 11)
  have ht := Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num : (989:ℝ)/1000 ≤ 99/100)
  have hk : (2 : ℝ) * width (F.radii C 11) ≤ F.threshold :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (width_mono (F.le_outer hc))) (by norm_num)).trans
      (h.hwidth.le.trans (ht.trans (Nat.le_ceil _)))
  exact_mod_cast hk

end Chowla.Clusters.Frame.Ready
end
end

-- Chowla.Clusters.Reach
/-! # Transport through the four strong and six weak graph steps -/

noncomputable section
noncomputable section
open Finset Chowla.Lift
namespace Chowla.Clusters.Frame

variable {α : Type*} [Fintype α] [DecidableEq α] (F : Frame α)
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
  exact F.step he (h.radius i) (h.small hij) h.big (h.width_lt hij) hxy'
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

/-- Simultaneous root estimate against every terminal cluster. -/
theorem root_last (h : F.Ready C σ θ)
    (hreg : F.Regular (F.radii C 11) F.threshold (x,r))
    (hr : F.reached r (F.radii C 10) (F.size σ θ 4 6) x) :
    ∃ β : ℝ, Near ((r : ℝ)^F.d * β - F.φ x) 0 ∧
      ∀ T : Finset (Pt α), F.Cluster (F.radii C 11) T →
        F.size σ θ 4 7 ≤ (T.card : ℝ) → (x,r) ∈ T →
        ∀ v ∈ T, Near ((v.2 : ℝ)^F.d * β - F.φ v.1)
          (F.grow (F.outer (F.radii C 11)) / (F.H * F.Q^F.d)) := by
  obtain ⟨S,hS,hs,hsize⟩ := hr
  have hS' := F.cluster_relax hS (F.radii_mono h.nonneg (by decide : 10 ≤ 11))
  have hm := F.threshold_le.mpr ((h.large le_rfl (by decide : 6 ≤ 7)).trans hsize)
  obtain ⟨β,hβ,ha⟩ := F.regular_root hreg h.hsmall h.width_threshold hS' hm hs
  refine ⟨β,hβ,?_⟩
  intro T hT ht hz
  exact ha T hT (F.threshold_le.mpr ((h.large le_rfl le_rfl).trans ht)) hz

end Chowla.Clusters.Frame
end
end

-- Chowla.Clusters.Frequency
/-! # Exact compatibility of the lifted frequencies

A matched pair of clusters supplies a second label for each edge.
Coprimality then preserves the sharp original coefficient 1/10 while
raising the scale by the d-th power of the marked prime.
-/

noncomputable section
noncomputable section
open Finset Chowla.Lift
namespace Chowla.Clusters.Frame

variable {α : Type*} (F : Frame α) {C σ θ : ℝ}
variable {p q r s : ℕ} {E Ew : Edges α} {x y : α}

/-- Lifted frame, with unchanged positions, labels and degree. -/
def lifted (r : ℕ) (hr : r ∈ F.P) (β : α → ℝ) : Frame α :=
  { F with H := (r : ℝ)^F.d * F.H, φ := β, hH := mul_pos (pow_pos (F.label_pos hr) _) F.hH }

lemma edge_zoom {b c ε : ℝ} (h : F.D (1/10) (x,p) (y,q))
    (hx : Near ((s : ℝ)^F.d * b - F.φ x) ε)
    (hy : Near ((s : ℝ)^F.d * c - F.φ y) ε) :
    Near ((s : ℝ)^F.d * ((q : ℝ)^F.d * b - (p : ℝ)^F.d * c))
      ((q : ℝ)^F.d * ε + (p : ℝ)^F.d * ε + (1/10)/F.H) := by
  have he := ((hx.pow_mul q F.d).sub (hy.pow_mul p F.d)).add h.2
  convert he using 1
  dsimp only
  ring

/-- Use an exact root at the marked label and an approximate root at a
second label, with no loss in the marked error after division. -/
lemma edge_compat {x' y' : α} {b c : ℝ} (he : F.Respects E)
    (hC : 1/10 ≤ C) (hs : F.Small C) (hr : r ∈ F.P) (hs' : s ∈ F.P) (hne : r ≠ s)
    (hxy : (p,q) ∈ E x y) (hxy' : (p,q) ∈ E x' y')
    (hx : Near ((r : ℝ)^F.d * b - F.φ x) 0)
    (hy : Near ((r : ℝ)^F.d * c - F.φ y) 0)
    (hx' : Near ((s : ℝ)^F.d * b - F.φ x') (C / (F.H * F.Q^F.d)))
    (hy' : Near ((s : ℝ)^F.d * c - F.φ y') (C / (F.H * F.Q^F.d))) :
    Near ((q : ℝ)^F.d * b - (p : ℝ)^F.d * c) (1 / (10 * ((r : ℝ)^F.d * F.H))) := by
  have hbase := F.edge_zoom (he hxy).2.2 hx hy
  rw [mul_zero,mul_zero,zero_add,zero_add] at hbase
  have hother := F.edge_zoom (he hxy').2.2 hx' hy'
  have h₁ : (1/10)/F.H ≤ F.scale * (C/F.H) :=
    (div_le_div_of_nonneg_right hC F.hH.le).trans
      (le_mul_of_one_le_left (div_nonneg (by linarith) F.hH.le) F.scale_ge)
  have h₂ (t : ℕ) (ht : t ∈ F.P) :
      (t : ℝ)^F.d * (C / (F.H * F.Q^F.d)) ≤ F.scale * (C/F.H) := by
    have hε : 0 ≤ C/F.H := div_nonneg (by linarith) F.hH.le
    rw [div_mul_eq_div_div]
    apply mul_le_mul (F.power_le ht) (div_le_self hε (one_le_pow₀ F.hQ))
      (div_nonneg hε (pow_pos F.Qpos _).le) (zero_le_one.trans F.scale_ge)
  have h₃ : 0 ≤ F.scale * (C/F.H) := hbase.nonneg.trans h₁
  have h₄ : (1/10)/F.H ≤ F.err C := by unfold err; linarith
  have h₅ := add_le_add (add_le_add (h₂ q (he hxy).2.1) (h₂ p (he hxy).1)) h₁
  have h₆ := F.unzoom hr hs' hne hs h₄
    (h₅.trans (le_of_eq (by unfold err; ring))) hbase hother
  convert h₆ using 1
  rw [mul_comm ((r : ℝ)^F.d) F.H, div_mul_eq_div_div, div_mul_eq_div_div]

/-- The chosen lift serves all final clusters through the point. -/
def Serves (C σ θ : ℝ) (r : ℕ) (x : α) (b : ℝ) : Prop :=
  ∀ T : Finset (Pt α), F.Cluster (F.radii C 11) T →
    F.size σ θ 4 7 ≤ (T.card : ℝ) → (x,r) ∈ T →
    ∀ v ∈ T, Near ((v.2 : ℝ)^F.d * b - F.φ v.1)
      (F.grow (F.outer (F.radii C 11)) / (F.H * F.Q^F.d))

lemma matched_other (h : F.Ready C σ θ)
    (hm : F.Matched E r p q x y (F.radii C 11) (F.size σ θ 4 7))
    {b c : ℝ} (hb : F.Serves C σ θ r x b) (hc : F.Serves C σ θ r y c) :
    ∃ s ∈ F.P, r ≠ s ∧ ∃ x' y', (p,q) ∈ E x' y' ∧
      Near ((s : ℝ)^F.d * b - F.φ x') (F.grow (F.outer (F.radii C 11)) / (F.H * F.Q^F.d)) ∧
      Near ((s : ℝ)^F.d * c - F.φ y') (F.grow (F.outer (F.radii C 11)) / (F.H * F.Q^F.d)) := by
  obtain ⟨A,B,hA,hB,hx,hy,ha,hb',hpre⟩ := hm
  have hsize := F.threshold_le.mpr ((h.large le_rfl le_rfl).trans hb')
  obtain ⟨u,hu,-,v,hv,-,hne⟩ := strong_iff.mp (F.strong_self hB h.width_threshold hsize)
  have hother : ∃ w ∈ B, r ≠ w.2 := by
    by_cases he : r = u.2
    · exact ⟨v,hv,he ▸ hne⟩
    exact ⟨u,hu,he⟩
  obtain ⟨w,hw,hr⟩ := hother
  obtain ⟨x',hx',he⟩ := hpre w hw
  exact ⟨w.2,hB.1 w hw,hr,x',w.1,he,hb A hA ha hx _ hx',hc B hB hb' hy w hw⟩

variable [Fintype α] [DecidableEq α] {V W : Finset α}

/-- Frequency comparison on the reached subgraph. Outside W we may choose
any exact root, so the first identity holds at every vertex. -/
theorem frequency_lift (h : F.Ready C σ θ) (he : F.Respects E)
    (hr : r ∈ F.P) (hg : F.Gate E Ew V r F.weak (F.radii C 10)) (hw : W ⊆ V)
    (hreg : ∀ x ∈ W, F.Regular (F.radii C 11) F.threshold (x,r))
    (hreach : ∀ x ∈ W, F.reached r (F.radii C 10) (F.size σ θ 4 6) x) :
    ∃ β : α → ℝ, (∀ x, Near ((r : ℝ)^F.d * β x - F.φ x) 0) ∧
      ∀ ⦃x y p q⦄, x ∈ W → y ∈ W → (p,q) ∈ Ew x y →
        Near ((q : ℝ)^F.d * β x - (p : ℝ)^F.d * β y) (1 / (10 * ((r : ℝ)^F.d * F.H))) := by
  have hchoose (x : α) : ∃ b : ℝ, Near ((r : ℝ)^F.d * b - F.φ x) 0 ∧
      (x ∈ W → F.Serves C σ θ r x b) := by
    by_cases hx : x ∈ W
    · obtain ⟨b,hb,ht⟩ := F.root_last h (hreg _ hx) (hreach _ hx)
      exact ⟨b,hb,fun _ => ht⟩
    · refine ⟨F.φ x / (r : ℝ)^F.d, Near.of_eq 0 ?_, fun h' => (hx h').elim⟩
      rw [mul_div_cancel₀ _ (pow_pos (F.label_pos hr) _).ne', sub_self, Int.cast_zero]
  let β x := Classical.choose (hchoose x)
  have hβ (x) : Near ((r : ℝ)^F.d * β x - F.φ x) 0 ∧ (x ∈ W → F.Serves C σ θ r x (β x)) :=
    Classical.choose_spec (hchoose x)
  refine ⟨β,fun x => (hβ x).1,?_⟩
  intro x y p q hx hy hxy
  have hm := F.matched_last h he hg (hw hx) (hw hy) hxy (hreach x hx)
  obtain ⟨s,hs,hne,x',y',hxy',hx',hy'⟩ :=
    F.matched_other h hm ((hβ x).2 hx) ((hβ y).2 hy)
  have h₁ := h.radius 11
  have h₂ := h₁.trans (F.le_outer (by linarith))
  have h₃ := h₂.trans (F.le_grow (by linarith))
  have hxy₀ := (hg.choose_spec.2 (hw hx) (hw hy) hxy).1
  exact F.edge_compat he h₃ h.hsmall hr hs hne hxy₀ hxy' (hβ x).1 (hβ y).1 hx' hy'

/-- Any subgraph of the weak graph supported on the reached set admits
the next frame with its original positions and sharp edge bound. -/
theorem respects_lift {E' : Edges α} (h : F.Ready C σ θ) (he : F.Respects E)
    (hr : r ∈ F.P) (hg : F.Gate E Ew V r F.weak (F.radii C 10)) (hw : W ⊆ V)
    (hreg : ∀ x ∈ W, F.Regular (F.radii C 11) F.threshold (x,r))
    (hreach : ∀ x ∈ W, F.reached r (F.radii C 10) (F.size σ θ 4 6) x)
    (hsub : ∀ ⦃x y p q⦄, (p,q) ∈ E' x y → x ∈ W ∧ y ∈ W ∧ (p,q) ∈ Ew x y) :
    ∃ β : α → ℝ, (∀ x, Near ((r : ℝ)^F.d * β x - F.φ x) 0) ∧
      (F.lifted r hr β).Respects E' := by
  obtain ⟨β,hβ,hphase⟩ := F.frequency_lift h he hr hg hw hreg hreach
  refine ⟨β,hβ,?_⟩
  intro x y p q hxy
  obtain ⟨hx,hy,hxy'⟩ := hsub hxy
  obtain ⟨hp,hq,hpos,-⟩ := he (hg.choose_spec.2 (hw hx) (hw hy) hxy').1
  refine ⟨hp,hq,hpos,?_⟩
  have ha := hphase hx hy hxy'
  rw [div_mul_eq_div_div] at ha
  exact ha

end Chowla.Clusters.Frame
end
end

-- Chowla.Clusters.Uniform
/-! # Uniform constants over the bounded family of radii and repeated lifts -/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Clusters.Frame

variable {α : Type*} (F : Frame α) {C R σ θ : ℝ} {i r : ℕ}

lemma packConst_mono (h : C ≤ R) : F.packConst C ≤ F.packConst R := by
  unfold packConst
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (width_mono h))
      (Nat.pow_le_pow_left (width_mono (mul_le_mul_of_nonneg_left (F.outer_mono h)
        (by norm_num))) _)) (width_mono (F.outer_mono h))

lemma moveConst_mono (h : C ≤ R) : moveConst C ≤ moveConst R := by
  unfold moveConst
  exact Nat.mul_le_mul (width_mono (mul_le_mul_of_nonneg_left h (by norm_num)))
    (Nat.add_le_add (Nat.pow_le_pow_left (width_mono h) _) (Nat.pow_le_pow_left (width_mono h) _))

lemma width_lt_pack : 2 * width (F.outer C) < F.packConst C := by
  have he : 1 ≤ width C := width_pos C
  have ha : 1 ≤ width (2*F.outer C) := width_pos _
  have h₁ : 4 ≤ 4 * width C := by omega
  have h₂ : 1 ≤ (width (2*F.outer C))^2 := one_le_pow₀ ha
  have h₃ : 4 ≤ 4 * width C * (width (2*F.outer C))^2 :=
    h₁.trans (Nat.le_mul_of_pos_right _ h₂)
  exact Nat.mul_lt_mul_of_pos_right (by omega) (width_pos _)

/-- Width is automatic once the terminal packing bound fits the
available N^0.96 power. -/
theorem ready_of_height (hC : 1/10 ≤ C) (hN : 1 ≤ F.N)
    (hbig : 2 ≤ F.N ^ ((3 : ℝ)/10000))
    (hH : F.Q^(3*F.d) ≤ F.H)
    (hQ : 6 * ((2 : ℝ)^F.d)^2 * F.grow (F.outer (F.radii C 11)) < F.Q^F.d)
    (hk : (F.packConst (F.radii C 11) : ℝ) ≤ F.N^((96 : ℝ)/100))
    (hσ : F.weak ≤ σ) (hθ : F.weak ≤ θ) (hu : θ ≤ 1) : F.Ready C σ θ := by
  refine ⟨hC,hN,hbig,F.small_of_height hH hQ,?_,hσ,hθ,hu⟩
  have ht : (2:ℝ) * width (F.outer (F.radii C 11)) < F.packConst (F.radii C 11) := by
    exact_mod_cast F.width_lt_pack
  exact ht.trans_le (hk.trans (Real.rpow_le_rpow_of_exponent_le hN (by norm_num)))

lemma lifted_radii (hr : r ∈ F.P) (β : α → ℝ) (C : ℝ) (i : ℕ) :
    (F.lifted r hr β).radii C i = F.radii C i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [radii_succ,radii_succ,ih]
    rfl

lemma lifted_height (hr : r ∈ F.P) (β : α → ℝ) :
    F.H ≤ (F.lifted r hr β).H :=
  le_mul_of_one_le_left F.hH.le (one_le_pow₀ (F.hQ.trans (F.band r hr).1))

lemma small_lifted (hr : r ∈ F.P) (β : α → ℝ) (hC : 0 ≤ C) (h : F.Small C) :
    (F.lifted r hr β).Small C := by
  have hq := F.Qpos
  change 2*(2*F.Q)^F.d * (3*(2*F.Q)^F.d * (C / (F.lifted r hr β).H)) < 1
  apply lt_of_le_of_lt _ h
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hC F.hH (F.lifted_height hr β)) (by positivity)) (by positivity)

variable {F}

lemma Ready.lift (h : F.Ready C σ θ) (hr : r ∈ F.P) (β : α → ℝ) :
    (F.lifted r hr β).Ready C σ θ := by
  refine ⟨h.hC,h.hN,h.hbig,?_,?_,h.hσ,h.hθ,h.upper⟩
  · rw [lifted_radii]
    have hC := h.nonneg.trans (F.radii_ge h.nonneg 11)
    exact F.small_lifted hr β (F.grow_nonneg (hC.trans (F.le_outer hC))) h.hsmall
  · rw [lifted_radii]
    exact h.hwidth

variable [Fintype α] [DecidableEq α]

/-- One cover at each required radius, with an exceptional-point constant
independent of the round and of the index of that radius. -/
theorem Ready.cover (h : F.Ready C σ θ)
    (hk : (F.packConst (F.radii C 11) : ℝ) ≤ F.N^((96 : ℝ)/100)) (hi : i ≤ 11) :
    ∃ K bad, F.Covers (F.radii C i) F.threshold K ∧ bad ⊆ F.pool ∧
      (∀ z ∉ bad, F.Regular (F.radii C i) F.threshold z) ∧
      (∑ T ∈ K, T.card) ≤ 3 * Fintype.card α * F.P.card ∧
      (bad.card : ℝ) ≤ (F.packConst (F.radii C 11) : ℝ) * Fintype.card α * F.N^((4 : ℝ)/100) := by
  have hc := h.nonneg.trans (F.radii_ge h.nonneg i)
  have hs := F.small_mono (F.le_grow (hc.trans (F.le_outer hc))) (h.small hi)
  have hl : (F.packConst (F.radii C i) : ℝ) ≤ (F.packConst (F.radii C 11) : ℝ) :=
    Nat.cast_le.mpr (F.packConst_mono (F.radii_mono h.nonneg hi))
  have hw : (2 : ℝ) * width (F.radii C i) ≤ F.N^((99 : ℝ)/100) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (width_mono (F.le_outer hc))) (by norm_num)).trans
      ((h.width_lt hi).le.trans (Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num)))
  obtain ⟨K,bad,hK,hb,hr,hsize,he⟩ := F.covering_power hc hs h.hN (hl.trans hk) hw
  exact ⟨K,bad,hK,hb,hr,hsize,he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) (Real.rpow_nonneg h.pos.le _))⟩

/-- A single movement-exception constant is sufficient at all cover radii. -/
theorem Ready.exceptions (h : F.Ready C σ θ) (hr : r ∈ F.P) (hi : i ≤ 11) :
    ((F.exceptional (F.outer (F.radii C i)) r F.cutoff).card : ℝ) ≤
      2 * (moveConst (F.outer (F.radii C 11)) : ℝ) * Fintype.card α * F.N^((105 : ℝ)/100) := by
  have hc := h.nonneg.trans (F.radii_ge h.nonneg i)
  have hd := hc.trans (F.le_outer hc)
  have hs := F.small_mono (F.le_grow hd) (h.small hi)
  apply (F.exceptional_power hr hs hd).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg h.pos.le _)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (moveConst_mono (F.outer_mono (F.radii_mono h.nonneg hi)))) (by norm_num)

end Chowla.Clusters.Frame
end
end

-- Chowla.Erase.CRT
/-! # Independent residues of a complete period

The explicit map from a complete interval to the product of residue spaces
lets us use the ordinary counting measure on both sides.
-/

noncomputable section
open Finset
namespace Chowla.Erase

/-- Product of the primes in the given set. -/
def modulus (S : Finset ℕ) := ∏ p ∈ S, p

variable {S : Finset ℕ}

lemma modulus_pos (hp : ∀ p ∈ S, Nat.Prime p) : 0 < modulus S :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero))

lemma dvd_modulus {p : ℕ} (h : p ∈ S) : p ∣ modulus S :=
  Finset.dvd_prod_of_mem (fun n => n) h

/-- The residue vector, indexed by membership in the prime set. -/
def residues (hp : ∀ p ∈ S, Nat.Prime p) (x : Fin (modulus S)) (p : S) : Fin p.val :=
  ⟨x.val % p.val, Nat.mod_lt _ (hp _ p.property).pos⟩

theorem residues_bijective (hp : ∀ p ∈ S, Nat.Prime p) :
    Function.Bijective (residues hp) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  constructor
  · intro y
    let a : ℕ → ℕ := fun p => if h : p ∈ S then (y ⟨p,h⟩).val else 0
    have hn : ∀ p ∈ S, p ≠ 0 := fun p h => (hp p h).ne_zero
    have hc : Set.Pairwise (S : Set ℕ) (Function.onFun Nat.Coprime id) :=
      fun p h q k hne => (Nat.coprime_primes (hp p h) (hp q k)).mpr hne
    let z := Nat.chineseRemainderOfFinset a id S hn hc
    refine ⟨⟨z.val, Nat.chineseRemainderOfFinset_lt_prod a id hn hc⟩, ?_⟩
    funext p
    apply Fin.ext
    have he : z.val % p.val = a p.val % p.val := z.property p.val p.property
    change z.val % p.val = (y p).val
    rw [he]
    simp only [a, dite_eq_left p.property, Nat.mod_eq_of_lt (y p).isLt]
  · rw [Fintype.card_pi, Fintype.card_fin]
    simp only [Fintype.card_fin]
    exact (prod_coe_sort S (fun n => n)).symm

/-- The complete-period sum of a product factors exactly. -/
theorem sum_prod_residues {R : Type*} [CommSemiring R]
    (hp : ∀ p ∈ S, Nat.Prime p) (f : ℕ → ℕ → R) :
    (∑ z ∈ range (modulus S), ∏ p ∈ S, f p (z % p)) =
      ∏ p ∈ S, ∑ r ∈ range p, f p r := by
  let g (p : S) (r : Fin p.val) := f p.val r.val
  calc
    _ = ∑ z : Fin (modulus S), ∏ p ∈ S, f p (z.val % p) :=
      (Fin.sum_univ_eq_sum_range (fun z => ∏ p ∈ S, f p (z % p)) _).symm
    _ = ∑ y : ((p : S) → Fin p.val), ∏ p : S, g p (y p) := by
      refine Fintype.sum_bijective _ (residues_bijective hp) _ _ ?_
      exact fun z => (prod_coe_sort S (fun p => f p (z.val % p))).symm
    _ = ∏ p : S, ∑ r : Fin p.val, g p r := (Fintype.prod_sum g).symm
    _ = ∏ p : S, ∑ r ∈ range p.val, f p.val r :=
      prod_congr rfl fun p _ => Fin.sum_univ_eq_sum_range (f p.val) p.val
    _ = _ := prod_coe_sort S (fun p => ∑ r ∈ range p, f p r)

end Chowla.Erase
end

-- Chowla.Erase.Concentration
/-! # A finite maximal inequality on a product of prime residue spaces

We use exponential moments at a small real parameter. Independence follows
from the explicit residue bijection. The only cost for choosing an array
after seeing all the residues is logarithmic in the dictionary size.
-/

noncomputable section
noncomputable section
open Finset
open Real (exp log)
namespace Chowla.Erase

variable {S : Finset ℕ} {t : ℝ}

lemma exp_le_quadratic (ht : |t| ≤ 1 / 3) {x : ℝ} (hx : |x| ≤ 3) :
    exp (t * x) ≤ 1 + t * x + 9 * t ^ 2 := by
  have h : |t * x| ≤ 3 * |t| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg t)
  have hs : |t * x| ^ 2 ≤ (3 * |t|) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h _
  rw [sq_abs, mul_pow (3 : ℝ), sq_abs] at hs
  have hh := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (show |t * x| ≤ 1 by linarith))).2
  linarith

lemma sum_exp_centered {p : ℕ} {f : ℕ → ℝ} (ht : |t| ≤ 1 / 3)
    (h0 : ∑ r ∈ range p, f r = 0) (hb : ∀ r ∈ range p, |f r| ≤ 3) :
    ∑ r ∈ range p, exp (t * f r) ≤ p * exp (9 * t ^ 2) := by
  calc
    _ ≤ ∑ r ∈ range p, (1 + t * f r + 9 * t ^ 2) :=
      sum_le_sum fun r hr => exp_le_quadratic ht (hb r hr)
    _ = p * (9 * t ^ 2 + 1) := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, h0]
      simp only [sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Nat.cast_nonneg _)

/-- The real moment estimate for independent, centered, bounded tests. -/
lemma sum_exp_le (hp : ∀ p ∈ S, Nat.Prime p) (ht : |t| ≤ 1 / 3)
    (f : ℕ → ℕ → ℝ)
    (hr : ∀ p ∈ S, ∀ z, f p (z % p) = f p z)
    (h0 : ∀ p ∈ S, ∑ r ∈ range p, f p r = 0)
    (hb : ∀ p ∈ S, ∀ z, |f p z| ≤ 3) :
    (∑ z ∈ range (modulus S), exp (t * ∑ p ∈ S, f p z)) ≤
      (modulus S : ℝ) * exp (S.card * (9 * t ^ 2)) := by
  calc
    _ = ∑ z ∈ range (modulus S), ∏ p ∈ S, exp (t * f p (z % p)) := by
      refine sum_congr rfl fun z _ => ?_
      rw [mul_sum, Real.exp_sum]
      exact prod_congr rfl fun p h => by rw [hr p h z]
    _ = ∏ p ∈ S, ∑ r ∈ range p, exp (t * f p r) :=
      sum_prod_residues hp (fun p r => exp (t * f p r))
    _ ≤ ∏ p ∈ S, (p : ℝ) * exp (9 * t ^ 2) :=
      prod_le_prod₀ (fun p _ => sum_nonneg fun r _ => (Real.exp_pos _).le)
        (fun p h => sum_exp_centered ht (h0 p h) fun r _ => hb p h r)
    _ = _ := by
      rw [prod_mul_distrib, prod_const, ← Real.exp_nat_mul, modulus, Nat.cast_prod]

/-- A two-sided exponential moment. -/
def twoSided (t x : ℝ) := exp (t*x) + exp (-t*x)

lemma twoSided_nonneg (t x : ℝ) : 0 ≤ twoSided t x :=
  (add_nonneg) (Real.exp_pos _).le (Real.exp_pos _).le

lemma exp_abs_le (t x : ℝ) : exp (t * |x|) ≤ twoSided t x := by
  unfold twoSided
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h, mul_neg, neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

lemma exp_half_norm_le (ht : 0 ≤ t) (w : ℂ) :
    exp (t / 2 * ‖w‖) ≤ twoSided t w.re + twoSided t w.im := by
  have hn := Complex.norm_le_abs_re_add_abs_im w
  rcases le_total |w.re| |w.im| with h|h
  · apply le_trans _ (le_add_of_nonneg_left (twoSided_nonneg t w.re))
    apply le_trans _ (exp_abs_le t w.im)
    rw [Real.exp_le_exp, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) ht
  · apply le_trans _ (le_add_of_nonneg_right (twoSided_nonneg t w.im))
    apply le_trans _ (exp_abs_le t w.re)
    rw [Real.exp_le_exp, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) ht

lemma sum_twoSided_le (hp : ∀ p ∈ S, Nat.Prime p) (ht : |t| ≤ 1 / 3)
    (f : ℕ → ℕ → ℝ)
    (hr : ∀ p ∈ S, ∀ z, f p (z % p) = f p z)
    (h0 : ∀ p ∈ S, ∑ r ∈ range p, f p r = 0)
    (hb : ∀ p ∈ S, ∀ z, |f p z| ≤ 3) :
    (∑ z ∈ range (modulus S), twoSided t (∑ p ∈ S, f p z)) ≤
      2 * (modulus S : ℝ) * exp (S.card * (9 * t ^ 2)) := by
  unfold twoSided
  rw [sum_add_distrib]
  have hn := sum_exp_le hp (show |-t| ≤ 1 / 3 by rwa [abs_neg]) f hr h0 hb
  rw [neg_sq] at hn
  linarith only [hn, sum_exp_le hp ht f hr h0 hb]

lemma sum_exp_norm_le (hp : ∀ p ∈ S, Nat.Prime p) (ht : 0 ≤ t) (ht' : t ≤ 1 / 3)
    (f : ℕ → ℕ → ℂ)
    (hr : ∀ p ∈ S, ∀ z, f p (z % p) = f p z)
    (h0 : ∀ p ∈ S, ∑ r ∈ range p, f p r = 0)
    (hb : ∀ p ∈ S, ∀ z, ‖f p z‖ ≤ 3) :
    (∑ z ∈ range (modulus S), exp (t / 2 * ‖∑ p ∈ S, f p z‖)) ≤
      4 * (modulus S : ℝ) * exp (S.card * (9 * t ^ 2)) := by
  have hta : |t| ≤ 1 / 3 := by rwa [abs_of_nonneg ht]
  have hre := sum_twoSided_le hp hta (fun p z => (f p z).re)
    (fun p h z => congrArg Complex.re (hr p h z))
    (fun p h => by rw [← Complex.re_sum, h0 p h, Complex.zero_re])
    (fun p h z => (Complex.abs_re_le_norm _).trans (hb p h z))
  have him := sum_twoSided_le hp hta (fun p z => (f p z).im)
    (fun p h z => congrArg Complex.im (hr p h z))
    (fun p h => by rw [← Complex.im_sum, h0 p h, Complex.zero_im])
    (fun p h z => (Complex.abs_im_le_norm _).trans (hb p h z))
  refine le_trans (sum_le_sum fun z _ => exp_half_norm_le ht (∑ p ∈ S, f p z)) ?_
  simp only [sum_add_distrib, Complex.re_sum, Complex.im_sum]
  linarith only [hre, him]

variable {D : Type*} [Fintype D] [Nonempty D]

/-- Maximum over the test dictionary. -/
def maximum (x : D → ℂ) := univ.sup' univ_nonempty (fun d => ‖x d‖)

lemma norm_le_maximum (x : D → ℂ) (d : D) : ‖x d‖ ≤ maximum x :=
  Finset.le_sup' (fun i => ‖x i‖) (mem_univ d)

lemma maximum_nonneg (x : D → ℂ) : 0 ≤ maximum x := by
  obtain ⟨d⟩ := ‹Nonempty D›
  exact (norm_nonneg _).trans (norm_le_maximum x d)

lemma exp_maximum_le (t : ℝ) (x : D → ℂ) :
    exp (t * maximum x) ≤ ∑ d, exp (t * ‖x d‖) := by
  obtain ⟨d, hd, he⟩ := exists_mem_eq_sup' univ_nonempty (fun d => ‖x d‖)
  rw [maximum, he]
  exact single_le_sum (f := fun i => exp (t * ‖x i‖)) (fun _ _ => (Real.exp_pos _).le) hd

lemma maximum_div_nat (x : D → ℂ) (m : ℕ) :
    maximum (fun d => x d / (m : ℂ)) = maximum x / m := by
  obtain ⟨d, _, hd⟩ := exists_mem_eq_sup' univ_nonempty (fun d => ‖x d‖)
  have hd' : maximum x = ‖x d‖ := hd
  obtain ⟨e, _, he⟩ := exists_mem_eq_sup' univ_nonempty (fun d => ‖x d / (m : ℂ)‖)
  apply le_antisymm
  · rw [maximum, he, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_le_maximum x e) (Nat.cast_nonneg _)
  · have hh := norm_le_maximum (fun i => x i / (m : ℂ)) d
    rw [norm_div, Complex.norm_natCast] at hh
    rwa [hd']

lemma sum_le_of_exp_sum_le {n : ℕ} {f : ℕ → ℝ} {a : ℝ}
    (h : ∑ z ∈ range n, exp (f z) ≤ n * exp a) :
    ∑ z ∈ range n, f z ≤ n * a := by
  have he : (∑ z ∈ range n, (f z - a + 1)) ≤ n := by
    calc
      _ ≤ ∑ z ∈ range n, exp (f z - a) := sum_le_sum fun z _ => Real.add_one_le_exp _
      _ = (∑ z ∈ range n, exp (f z)) / exp a := by simp only [Real.exp_sub, sum_div]
      _ ≤ _ := (div_le_iff₀ (Real.exp_pos _)).mpr h
  rw [sum_add_distrib, sum_sub_distrib] at he
  simp only [sum_const, card_range, nsmul_eq_mul] at he
  linarith

/-- An explicit bound at fixed prime set and dictionary size. -/
def price (m d : ℕ) (t : ℝ) := 18 * t + 2 * (log (4 * (d : ℝ)) / m) / t

/-- Complete-period maximal inequality with arbitrary centered single-prime terms. -/
theorem max_bound (hp : ∀ p ∈ S, Nat.Prime p) (hs : S.Nonempty)
    (ht : 0 < t) (ht' : t ≤ 1 / 3)
    (f : D → ℕ → ℕ → ℂ)
    (hr : ∀ d p, p ∈ S → ∀ z, f d p (z % p) = f d p z)
    (h0 : ∀ d p, p ∈ S → ∑ r ∈ range p, f d p r = 0)
    (hb : ∀ d p, p ∈ S → ∀ z, ‖f d p z‖ ≤ 3) :
    (∑ z ∈ range (modulus S),
      maximum (fun d => (∑ p ∈ S, f d p z) / (S.card : ℂ))) / (modulus S : ℝ) ≤
      price S.card (Fintype.card D) t := by
  let X (z : ℕ) (d : D) := ∑ p ∈ S, f d p z
  have hD : 0 < (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos
  have hE :
      (∑ z ∈ range (modulus S), exp (t / 2 * maximum (X z))) ≤
        (modulus S : ℝ) * exp (log (4 * Fintype.card D) + S.card * (9 * t ^ 2)) := by
    refine le_trans (sum_le_sum (fun z _ => exp_maximum_le (t / 2) (X z))) ?_
    rw [sum_comm]
    refine le_trans (sum_le_sum (fun d _ =>
      sum_exp_norm_le hp ht.le ht' (f d) (hr d) (h0 d) (hb d))) ?_
    rw [sum_const, card_univ, nsmul_eq_mul, Real.exp_add, Real.exp_log (by positivity)]
    exact le_of_eq (by ring)
  have h := sum_le_of_exp_sum_le hE
  rw [← mul_sum] at h
  have hm : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have hq : 0 < (modulus S : ℝ) := by exact_mod_cast modulus_pos hp
  change (∑ z ∈ range (modulus S), maximum (fun d => X z d / (S.card : ℂ))) /
    (modulus S : ℝ) ≤ _
  simp_rw [maximum_div_nat]
  rw [← sum_div, price]
  field_simp
  linarith only [h]

end Chowla.Erase
end
end

-- Chowla.Erase.Prime
/-! # Removing a divisibility condition

For each possible array evaluate the discrepancy between the weighted
and unweighted prime averages, sliding over the positions of one word.
The complete-period estimate is uniform over all entries of the dictionary.
-/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Erase

/-- Prime divisor weight at the integer `z`. -/
def mark (p z : ℕ) : ℝ := if p ∣ z then (p : ℝ) else 0

lemma mark_nonneg (p z : ℕ) : 0 ≤ mark p z := by
  unfold mark
  split <;> positivity

lemma mark_mod (p z v : ℕ) : mark p (z % p + v) = mark p (z + v) := by
  simp only [mark, Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod]

/-- Exactly one residue is hit. -/
lemma sum_mark {p : ℕ} (hp : 0 < p) (v : ℕ) :
    ∑ z ∈ range p, mark p (z + v) = p := by
  let r := (p - v % p) % p
  have hr : r < p := Nat.mod_lt _ hp
  have hd : p ∣ r + v := by
    rw [Nat.dvd_iff_mod_eq_zero, show r = (p - v % p) % p from rfl,
      Nat.mod_add_mod, ← Nat.add_mod_mod (p - v % p) v p,
      Nat.sub_add_cancel (Nat.mod_lt v hp).le, Nat.mod_self]
  rw [sum_eq_single_of_mem r (mem_range.mpr hr)]
  · simp [mark, hd]
  · intro z hz hne
    have hnd : ¬ p ∣ z + v := by
      intro hh
      have he : z + v ≡ r + v [MOD p] :=
        (Nat.modEq_zero_iff_dvd.mpr hh).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm
      exact hne ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl v) he).eq_of_lt_of_lt
        (mem_range.mp hz) hr)
    simp [mark, hnd]

lemma sum_mark_comm {p : ℕ} (hp : 0 < p) (z : ℕ) :
    ∑ v ∈ range p, mark p (z + v) = p := by
  simpa only [Nat.add_comm z] using sum_mark hp z

/-- The contribution of one prime and a single row. -/
def row (P p : ℕ) (a : ℕ → ℂ) (z : ℕ) : ℂ :=
  (∑ v ∈ range P, ((mark p (z + v) : ℂ) - 1) * a v) / (P : ℂ)

lemma row_mod (P p : ℕ) (a : ℕ → ℂ) (z : ℕ) :
    row P p a (z % p) = row P p a z := by simp only [row, mark_mod]

lemma row_sum (P : ℕ) {p : ℕ} (hp : 0 < p) (a : ℕ → ℂ) :
    ∑ z ∈ range p, row P p a z = 0 := by
  unfold row
  rw [← sum_div, sum_comm]
  suffices h : ∀ v : ℕ, (∑ z ∈ range p, ((mark p (z + v) : ℂ) - 1) * a v) = 0 by
    simp only [h, sum_const_zero, zero_div]
  intro v
  rw [← sum_mul, sum_sub_distrib, ← Complex.ofReal_sum, sum_mark hp]
  simp

lemma norm_row_le {P p : ℕ} (hP : 0 < P) (hl : P ≤ p) (hu : p ≤ 2 * P)
    {a : ℕ → ℂ} (ha : ∀ v ∈ range P, ‖a v‖ ≤ 1) (z : ℕ) :
    ‖row P p a z‖ ≤ 3 := by
  have hp : 0 < p := hP.trans_le hl
  have hpos : 0 < (P : ℝ) := by exact_mod_cast hP
  rw [row, norm_div, Complex.norm_natCast, div_le_iff₀ hpos]
  have hh : (∑ v ∈ range P, mark p (z + v)) ≤ (p : ℝ) := by
    rw [← sum_mark_comm hp z]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hl) fun _ _ _ => mark_nonneg _ _
  calc
    _ ≤ ∑ v ∈ range P, ‖((mark p (z+v) : ℂ) - 1) * a v‖ :=
      norm_sum_le _ _
    _ ≤ ∑ v ∈ range P, (mark p (z+v) + 1) := by
      refine sum_le_sum fun v hv => ?_
      rw [norm_mul]
      apply le_trans (mul_le_of_le_one_right (norm_nonneg _) (ha v hv))
      apply le_trans (norm_sub_le _ _)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mark_nonneg _ _), norm_one]
    _ ≤ _ := by
      have hu' : (p : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast hu
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      linarith

variable {D : Type*} [Fintype D] [Nonempty D] {S : Finset ℕ} {P : ℕ}

/-- A deterministic dictionary, with rows indexed by primes and columns by positions. -/
def Bounded (P : ℕ) (S : Finset ℕ) (A : D → ℕ → ℕ → ℂ) : Prop :=
  ∀ d p, p ∈ S → ∀ v ∈ range P, ‖A d p v‖ ≤ 1

/-- The difference of the two normalized pairings. -/
def discrepancy (P : ℕ) (S : Finset ℕ) (A : ℕ → ℕ → ℂ) (z : ℕ) : ℂ :=
  (∑ p ∈ S, row P p (A p) z) / (S.card : ℂ)

/-- The largest absolute discrepancy after `z` has been revealed. -/
def worst (P : ℕ) (S : Finset ℕ) (A : D → ℕ → ℕ → ℂ) (z : ℕ) : ℝ :=
  maximum fun d => discrepancy P S (A d) z

lemma norm_discrepancy_le (A : D → ℕ → ℕ → ℂ) (d : D) (z : ℕ) :
    ‖discrepancy P S (A d) z‖ ≤ worst P S A z :=
  norm_le_maximum (fun i => discrepancy P S (A i) z) d

lemma worst_nonneg (A : D → ℕ → ℕ → ℂ) (z : ℕ) :
    0 ≤ worst P S A z := maximum_nonneg _

/-- The exact complete-period form of the prime deletion bound. -/
theorem period_bound (hP : 0 < P) (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : S.Nonempty) (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} (hA : Bounded P S A) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    (∑ z ∈ range (modulus S), worst P S A z) / (modulus S : ℝ) ≤
      price S.card (Fintype.card D) t :=
  max_bound hp hs ht ht' (fun d p => row P p (A d p))
    (fun d p _ z => row_mod P p (A d p) z)
    (fun d p h => row_sum P (hp p h).pos (A d p))
    (fun d p h => norm_row_le hP (hb p h).1 (hb p h).2 (hA d p h))

lemma discrepancy_eq_sub (A : ℕ → ℕ → ℂ) (z : ℕ) :
    discrepancy P S A z =
      (∑ p ∈ S, (∑ v ∈ range P, (mark p (z+v) : ℂ) * A p v) / (P : ℂ)) /
        (S.card : ℂ) -
      (∑ p ∈ S, (∑ v ∈ range P, A p v) / (P : ℂ)) / (S.card : ℂ) := by
  simp only [discrepancy, row, sub_mul, one_mul, sum_sub_distrib, sub_div]

lemma discrepancy_periodic (A : ℕ → ℕ → ℂ) :
    Function.Periodic (discrepancy P S A) (modulus S) := by
  intro z
  unfold discrepancy
  refine congrArg (fun w : ℂ => w / (S.card : ℂ)) (sum_congr rfl fun p hp => ?_)
  rw [← row_mod P p (A p) (z + modulus S), Nat.add_mod,
    Nat.mod_eq_zero_of_dvd (dvd_modulus hp), Nat.add_zero, Nat.mod_mod, row_mod]

lemma worst_periodic (A : D → ℕ → ℕ → ℂ) :
    Function.Periodic (worst P S A) (modulus S) := by
  intro z
  exact congrArg maximum (funext fun d => discrepancy_periodic (P := P) (S := S) (A d) z)

/-- Exact bound for a test selected separately at each residue. -/
theorem adaptive_period_bound (hP : 0 < P) (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : S.Nonempty) (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} (hA : Bounded P S A) (which : ℕ → D)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    (∑ z ∈ range (modulus S), ‖discrepancy P S (A (which z)) z‖) / (modulus S : ℝ) ≤
      price S.card (Fintype.card D) t :=
  (div_le_div_of_nonneg_right (sum_le_sum (fun z _ => norm_discrepancy_le A (which z) z))
    (Nat.cast_nonneg _)).trans (period_bound hP hp hs hb hA ht ht')

end Chowla.Erase
end
end

-- Chowla.Erase.Ordinary
/-! # Ordinary means of maximal prime discrepancies

Use exact periodicity of the maximum, even when the chosen dictionary entry
is allowed to change with the starting position. The complete period is held
fixed as the ordinary cutoff goes to infinity.
-/

noncomputable section
noncomputable section
open Finset Filter
open scoped Topology
namespace Chowla.Erase

variable {Q : ℕ} {f : ℕ → ℝ}

/-- One complete period, beginning at zero. -/
def periodMean (Q : ℕ) (f : ℕ → ℝ) : ℝ := (∑ z ∈ range Q, f z) / (Q : ℝ)

lemma period_sum_shift (h : Function.Periodic f Q) :
    ∑ z ∈ range Q, f (z+1) = ∑ z ∈ range Q, f z := by
  have he := sum_range_succ' f Q
  rw [sum_range_succ, show f Q = f 0 by simpa using h 0] at he
  exact (add_right_cancel he).symm

/-- The discrepancy of an initial segment from its expected sum is itself periodic. -/
lemma centered_periodic (hQ : 0 < Q) (h : Function.Periodic f Q) :
    Function.Periodic
      (fun N : ℕ => (∑ z ∈ range N, f (z+1)) - N * periodMean Q f) Q := by
  intro N
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hf : ∀ i, f (Q + i + 1) = f (i + 1) := fun i =>
    (congrArg f (show Q + i + 1 = i + 1 + Q by omega)).trans (h (i+1))
  dsimp only
  rw [Nat.add_comm N Q, sum_range_add, period_sum_shift h, Nat.cast_add, periodMean]
  simp_rw [hf]
  field_simp
  ring

lemma prefix_error (hQ : 0 < Q) (h : Function.Periodic f Q) (hf : ∀ n, 0 ≤ f n)
    {N : ℕ} (hN : 0 < N) :
    |mean N f - periodMean Q f| ≤ (∑ z ∈ range Q, f z) / (N : ℝ) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hq : 0 < (Q : ℝ) := by exact_mod_cast hQ
  let r := N % Q
  have hr : r ≤ Q := (Nat.mod_lt N hQ).le
  have he :
      mean N f - periodMean Q f =
        ((∑ z ∈ range r, f (z+1)) - r * periodMean Q f) / (N : ℝ) := by
    have he' := (centered_periodic hQ h).map_mod_nat N
    unfold mean
    rw [he']
    field_simp
  rw [he, abs_div, abs_of_pos hn]
  apply div_le_div_of_nonneg_right _ hn.le
  have hmean : 0 ≤ periodMean Q f :=
    div_nonneg (sum_nonneg fun _ _ => hf _) hq.le
  have hsum : (∑ z ∈ range r, f (z+1)) ≤ ∑ z ∈ range Q, f z := by
    rw [← period_sum_shift h]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hr) fun _ _ _ => hf _
  have hrm : (r : ℝ) * periodMean Q f ≤ ∑ z ∈ range Q, f z := by
    refine (mul_le_mul_of_nonneg_right (show (r : ℝ) ≤ Q by exact_mod_cast hr) hmean).trans ?_
    rw [periodMean, mul_div_cancel₀ _ hq.ne']
  have h₁ := sum_nonneg (s := range r) (fun i _ => hf (i+1))
  have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hmean
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem tendsto_periodic_mean (hQ : 0 < Q) (h : Function.Periodic f Q) (hf : ∀ n, 0 ≤ f n) :
    Tendsto (fun N => mean N f) atTop (𝓝 (periodMean Q f)) := by
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  have ht := tendsto_const_div_atTop_nhds_zero_nat (∑ z ∈ range Q, f z)
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds he)] with N hN hE
  rw [Real.dist_eq]
  exact (prefix_error hQ h hf hN).trans_lt hE

variable {D : Type*} [Fintype D] [Nonempty D] {P : ℕ} {S : Finset ℕ}

/-- Limiting error over a full period. -/
def cost (P : ℕ) (S : Finset ℕ) (A : D → ℕ → ℕ → ℂ) : ℝ :=
  periodMean (modulus S) (worst P S A)

lemma cost_nonneg (A : D → ℕ → ℕ → ℂ) : 0 ≤ cost P S A :=
  div_nonneg (sum_nonneg fun z _ => worst_nonneg A z) (Nat.cast_nonneg _)

/-- Holding the prime set and dictionary fixed, the maximum averaged over
`n = 1, …, X` converges to its complete-period value. -/
theorem tendsto_worst (hp : ∀ p ∈ S, Nat.Prime p) (A : D → ℕ → ℕ → ℂ) :
    Tendsto (fun X => mean X (worst P S A)) atTop (𝓝 (cost P S A)) :=
  tendsto_periodic_mean (modulus_pos hp) (worst_periodic A) (worst_nonneg A)

/-- A finite cutoff bound for the maximum over all tests. -/
theorem ordinary_bound (hP : 0 < P) (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : S.Nonempty) (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} (hA : Bounded P S A)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) {X : ℕ} (hX : 0 < X) :
    mean X (worst P S A) ≤
      (1 + (modulus S : ℝ) / X) * price S.card (Fintype.card D) t := by
  have hh := (le_abs_self _).trans
    (prefix_error (modulus_pos hp) (worst_periodic (P := P) A) (worst_nonneg A) hX)
  have hq : 0 < (modulus S : ℝ) := by exact_mod_cast modulus_pos hp
  calc
    _ ≤ (1 + (modulus S : ℝ) / X) * periodMean (modulus S) (worst P S A) := by
      rw [add_mul, one_mul, div_mul_eq_mul_div, show (modulus S : ℝ) *
        periodMean (modulus S) (worst P S A) = ∑ z ∈ range (modulus S), worst P S A z by
          rw [periodMean, mul_div_cancel₀ _ hq.ne']]
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (period_bound hP hp hs hb hA ht ht') (by positivity)

/-- A finite cutoff bound for arbitrary, possibly nonperiodic choices. -/
theorem adaptive_ordinary_bound (hP : 0 < P) (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : S.Nonempty) (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} (hA : Bounded P S A) (which : ℕ → D)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) {X : ℕ} (hX : 0 < X) :
    mean X (fun n => ‖discrepancy P S (A (which n)) n‖) ≤
      (1 + (modulus S : ℝ) / X) * price S.card (Fintype.card D) t := by
  apply le_trans _ (ordinary_bound hP hp hs hb hA ht ht' hX)
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => norm_discrepancy_le A (which (i+1)) (i+1)) (Nat.cast_nonneg _)

end Chowla.Erase
end
end

-- Chowla.Erase.Limit
/-! # Limits for prime deletion

The period estimate becomes small when the log of the number of arrays
is little-o of the number of primes. No growth assumption on the product
of the primes relative to the band index is needed in the iterated limit.
-/

noncomputable section
noncomputable section
open Finset Filter
open scoped Topology
namespace Chowla.Erase

variable {ι : Type*} {l : Filter ι}
variable {P : ι → ℕ} {S : ι → Finset ℕ}
variable {D : ι → Type*} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]

/-- A fixed parameter can be used at every sufficiently late band. -/
lemma price_small (hm : Tendsto (fun i => (S i).card) l atTop)
    (hd : Tendsto (fun i => Real.log (Fintype.card (D i)) / (S i).card) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1/3 ∧
      ∀ᶠ i in l, price (S i).card (Fintype.card (D i)) t < ε := by
  have h4 := (tendsto_const_div_atTop_nhds_zero_nat (Real.log 4)).comp hm
  have hR : Tendsto
      (fun i => Real.log (4 * Fintype.card (D i)) / (S i).card) l (𝓝 0) := by
    refine (show Tendsto (fun i => Real.log 4 / (S i).card +
      Real.log (Fintype.card (D i)) / (S i).card) l (𝓝 0) from
        by simpa using h4.add hd).congr' ?_
    filter_upwards with i
    have hD : 0 < (Fintype.card (D i) : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [Real.log_mul (by norm_num) hD.ne', add_div]
  let t := min (ε / 40) (1/3)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  refine ⟨t, ht, min_le_right _ _, ?_⟩
  have hT : Tendsto (fun i => price (S i).card (Fintype.card (D i)) t) l
      (𝓝 (18 * t)) := by
    simpa only [price, mul_zero, zero_div, add_zero] using
      (tendsto_const_nhds (x := 18 * t)).add ((hR.const_mul 2).div_const t)
  exact hT.eventually (gt_mem_nhds (by linarith [show t ≤ ε/40 from min_le_left _ _]))

/-- Main complete-period limit for a growing dictionary, uniform in its entries. -/
theorem cost_tendsto (hm : Tendsto (fun i => (S i).card) l atTop)
    (hd : Tendsto (fun i => Real.log (Fintype.card (D i)) / (S i).card) l (𝓝 0))
    (hP : ∀ᶠ i in l, 0 < P i)
    (hp : ∀ᶠ i in l, ∀ p ∈ S i, Nat.Prime p)
    (hb : ∀ᶠ i in l, ∀ p ∈ S i, P i ≤ p ∧ p ≤ 2 * P i)
    {A : ∀ i, D i → ℕ → ℕ → ℂ} (hA : ∀ᶠ i in l, Bounded (P i) (S i) (A i)) :
    Tendsto (fun i => cost (P i) (S i) (A i)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨t,ht,ht',hu⟩ := price_small hm hd he
  filter_upwards [hP, hp, hb, hA, hu, hm.eventually (eventually_gt_atTop 0)]
    with i hPi hpi hbi hAi hui hmi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (cost_nonneg _)]
  exact (period_bound hPi hpi (card_pos.mp hmi) hbi hAi ht ht').trans_lt hui

/-- First let the ordinary cutoff tend to infinity, then let the band grow.
The dictionary itself can be chosen after both parameters have been fixed. -/
theorem ordinary_small (hm : Tendsto (fun i => (S i).card) l atTop)
    (hd : Tendsto (fun i => Real.log (Fintype.card (D i)) / (S i).card) l (𝓝 0))
    (hP : ∀ᶠ i in l, 0 < P i)
    (hp : ∀ᶠ i in l, ∀ p ∈ S i, Nat.Prime p)
    (hb : ∀ᶠ i in l, ∀ p ∈ S i, P i ≤ p ∧ p ≤ 2 * P i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ᶠ X : ℕ in atTop,
      ∀ A : D i → ℕ → ℕ → ℂ, Bounded (P i) (S i) A →
        mean X (worst (P i) (S i) A) < ε := by
  obtain ⟨t,ht,ht',hu⟩ := price_small hm hd hε
  filter_upwards [hP, hp, hb, hu, hm.eventually (eventually_gt_atTop 0)]
    with i hPi hpi hbi hui hmi
  let c := price (S i).card (Fintype.card (D i)) t
  have hT : Tendsto (fun X : ℕ => (1 + (modulus (S i) : ℝ) / X) * c) atTop (𝓝 c) := by
    simpa only [add_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_div_atTop_nhds_zero_nat (modulus (S i) : ℝ))).mul_const c
  filter_upwards [eventually_gt_atTop 0, hT.eventually (gt_mem_nhds hui)] with X hX hU
  exact fun _ hA => (ordinary_bound hPi hpi (card_pos.mp hmi) hbi hA ht ht' hX).trans_lt hU

end Chowla.Erase
end
end

-- Chowla.Gram.Exponential
/-! # A maximal inequality with individual first moments

The first moments are used together with a common bound to control
quadratic terms. This remains effective when a single prime usually
does not put a point in the block at all.
-/

noncomputable section
noncomputable section
open Finset
open Real (exp log)

namespace Chowla.Gram
open Erase

variable {S : Finset ℕ} {t A : ℝ} {b : ℕ → ℝ}

private lemma exp_le (ht : |t| * A ≤ 1) {x : ℝ} (hx : |x| ≤ A) :
    exp (t*x) ≤ 1 + t*x + t^2*A*|x| := by
  have htx : |t*x| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans ht
  have hh := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le htx)).2
  have hs : |t*x|^2 ≤ t^2*A*|x| := by
    rw [abs_mul,mul_pow,sq_abs, mul_assoc (t^2)]
    exact mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)) (sq_nonneg t)
  rw [sq_abs] at hs
  linarith only [hh,hs]

private lemma exp_single {p : ℕ} {f : ℕ → ℝ} {B : ℝ} (ht : |t| * A ≤ 1) (ha : 0 ≤ A)
    (h0 : ∑ r ∈ range p, f r = 0) (hb : ∀ r ∈ range p, |f r| ≤ A)
    (hm : ∑ r ∈ range p, |f r| ≤ p*B) :
    ∑ r ∈ range p, exp (t*f r) ≤ p * exp (t^2*A*B) := by
  calc
    _ ≤ ∑ r ∈ range p, (1 + t*f r + t^2*A*|f r|) :=
      sum_le_sum fun r hr => exp_le ht (hb r hr)
    _ ≤ p * (t^2*A*B + 1) := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, h0]
      simp only [sum_const, card_range, nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ t^2*A by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Nat.cast_nonneg _)

private lemma exp_real (hp : ∀ p ∈ S, Nat.Prime p) (ha : 0 ≤ A) (ht : |t| * A ≤ 1)
    (f : ℕ → ℕ → ℝ)
    (hr : ∀ p ∈ S, ∀ z, f p (z % p) = f p z)
    (h0 : ∀ p ∈ S, ∑ r ∈ range p, f p r = 0)
    (hb : ∀ p ∈ S, ∀ z, |f p z| ≤ A)
    (hm : ∀ p ∈ S, ∑ z ∈ range p, |f p z| ≤ p*b p) :
    (∑ z ∈ range (modulus S), exp (t * ∑ p ∈ S, f p z)) ≤
      (modulus S : ℝ) * exp (t^2*A*∑ p ∈ S, b p) := by
  calc
    _ = ∑ z ∈ range (modulus S), ∏ p ∈ S, exp (t * f p (z % p)) := by
      refine sum_congr rfl fun z _ => ?_
      rw [mul_sum, Real.exp_sum]
      exact prod_congr rfl fun p h => by rw [hr p h z]
    _ = ∏ p ∈ S, ∑ r ∈ range p, exp (t * f p r) :=
      sum_prod_residues hp (fun p r => exp (t * f p r))
    _ ≤ ∏ p ∈ S, (p : ℝ) * exp (t^2*A*b p) :=
      prod_le_prod₀ (fun p _ => sum_nonneg fun r _ => (Real.exp_pos _).le)
        (fun p h => exp_single ht ha (h0 p h) (fun r _ => hb p h r) (hm p h))
    _ = _ := by
      rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, modulus, Nat.cast_prod]

private lemma exp_two (hp : ∀ p ∈ S, Nat.Prime p) (ha : 0 ≤ A) (ht : |t| * A ≤ 1)
    (f : ℕ → ℕ → ℝ)
    (hr : ∀ p ∈ S, ∀ z, f p (z % p) = f p z)
    (h0 : ∀ p ∈ S, ∑ r ∈ range p, f p r = 0)
    (hb : ∀ p ∈ S, ∀ z, |f p z| ≤ A)
    (hm : ∀ p ∈ S, ∑ z ∈ range p, |f p z| ≤ p*b p) :
    (∑ z ∈ range (modulus S), twoSided t (∑ p ∈ S, f p z)) ≤
      2 * (modulus S : ℝ) * exp (t^2*A*∑ p ∈ S, b p) := by
  unfold twoSided
  rw [sum_add_distrib]
  have hn := exp_real hp ha (show |-t| * A ≤ 1 by rwa [abs_neg]) f hr h0 hb hm
  rw [neg_sq] at hn
  linarith only [hn, exp_real hp ha ht f hr h0 hb hm]

private lemma exp_norm (hp : ∀ p ∈ S, Nat.Prime p) (ha : 0 ≤ A)
    (ht : 0 ≤ t) (ht' : t*A ≤ 1)
    (f : ℕ → ℕ → ℂ)
    (hr : ∀ p ∈ S, ∀ z, f p (z % p) = f p z)
    (h0 : ∀ p ∈ S, ∑ r ∈ range p, f p r = 0)
    (hb : ∀ p ∈ S, ∀ z, ‖f p z‖ ≤ A)
    (hm : ∀ p ∈ S, ∑ z ∈ range p, ‖f p z‖ ≤ p*b p) :
    (∑ z ∈ range (modulus S), exp (t/2 * ‖∑ p ∈ S, f p z‖)) ≤
      4 * (modulus S : ℝ) * exp (t^2*A*∑ p ∈ S, b p) := by
  have hta : |t| * A ≤ 1 := by rwa [abs_of_nonneg ht]
  have hre := exp_two hp ha hta (fun p z => (f p z).re)
    (fun p h z => congrArg Complex.re (hr p h z))
    (fun p h => by rw [← Complex.re_sum, h0 p h, Complex.zero_re])
    (fun p h z => (Complex.abs_re_le_norm _).trans (hb p h z))
    (fun p h => (sum_le_sum fun z _ => Complex.abs_re_le_norm (f p z)).trans (hm p h))
  have him := exp_two hp ha hta (fun p z => (f p z).im)
    (fun p h z => congrArg Complex.im (hr p h z))
    (fun p h => by rw [← Complex.im_sum, h0 p h, Complex.zero_im])
    (fun p h z => (Complex.abs_im_le_norm _).trans (hb p h z))
    (fun p h => (sum_le_sum fun z _ => Complex.abs_im_le_norm (f p z)).trans (hm p h))
  refine le_trans (sum_le_sum fun z _ => exp_half_norm_le ht (∑ p ∈ S, f p z)) ?_
  simp only [sum_add_distrib, Complex.re_sum, Complex.im_sum]
  linarith only [hre, him]

variable {D : Type*} [Fintype D] [Nonempty D]

/-- A logarithmic maximal bound for complete periods of centered prime sums.
Here A is a pointwise bound for each prime, b p its mean absolute bound. -/
theorem maximal (hp : ∀ p ∈ S, Nat.Prime p) (ha : 0 ≤ A)
    (ht : 0 < t) (ht' : t*A ≤ 1)
    (f : D → ℕ → ℕ → ℂ)
    (hr : ∀ d p, p ∈ S → ∀ z, f d p (z % p) = f d p z)
    (h0 : ∀ d p, p ∈ S → ∑ r ∈ range p, f d p r = 0)
    (hb : ∀ d p, p ∈ S → ∀ z, ‖f d p z‖ ≤ A)
    (hm : ∀ d p, p ∈ S → ∑ z ∈ range p, ‖f d p z‖ ≤ p*b p) :
    (∑ z ∈ range (modulus S), maximum (fun d => ∑ p ∈ S, f d p z)) / (modulus S : ℝ) ≤
      2*log (4*(Fintype.card D:ℝ))/t + 2*t*A*∑ p ∈ S, b p := by
  let X (z : ℕ) (d : D) := ∑ p ∈ S, f d p z
  have hD : 0 < (Fintype.card D : ℝ) := by exact_mod_cast Fintype.card_pos
  have hE : (∑ z ∈ range (modulus S), exp (t/2 * maximum (X z))) ≤
      (modulus S : ℝ) * exp (log (4 * Fintype.card D) + t^2*A*∑ p ∈ S, b p) := by
    refine le_trans (sum_le_sum (fun z _ => exp_maximum_le (t/2) (X z))) ?_
    rw [sum_comm]
    refine le_trans (sum_le_sum (fun d _ =>
      exp_norm hp ha ht.le ht' (f d) (hr d) (h0 d) (hb d) (hm d))) ?_
    rw [sum_const, card_univ, nsmul_eq_mul, Real.exp_add, Real.exp_log (by positivity)]
    exact le_of_eq (by ring)
  have h := sum_le_of_exp_sum_le hE
  rw [← mul_sum] at h
  have hq : 0 < (modulus S : ℝ) := by exact_mod_cast modulus_pos hp
  change (∑ z ∈ range (modulus S), maximum (X z)) / (modulus S : ℝ) ≤ _
  field_simp
  linarith only [h]

end Chowla.Gram
end
end

-- Chowla.Entropy.Incidence
/-! # The actual divisor row incidences

A tuple of prime choices gives one step. Its weight reads the old weight,
the divisibility mark of the step, and the product of the extra marks.
-/

noncomputable section
noncomputable section
open Finset Chowla.Erase
namespace Chowla.Entropy

/-- Normalized exclusion of a prime. -/
def exclusion (p z : ℕ) : ℝ := if p ∣ z then 0 else (1 - (p : ℝ)⁻¹)⁻¹

theorem exclusion_nonneg {p : ℕ} (hp : p.Prime) (z : ℕ) : 0 ≤ exclusion p z := by
  unfold exclusion
  split
  · exact le_rfl
  · have h : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
    exact inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ h.le))

theorem mark_le (p z : ℕ) : mark p z ≤ p := by
  unfold mark
  split
  · exact le_rfl
  · exact Nat.cast_nonneg _

theorem mark_mul_of_coprime {p q : ℕ} (hpq : p.Coprime q) (z : ℕ) :
    mark (p*q) z = mark p z * mark q z := by
  by_cases hp : p ∣ z
  · by_cases hq : q ∣ z
    · simp [mark, hp, hq, hpq.mul_dvd_of_dvd_of_dvd hp hq]
    · have h : ¬ p*q ∣ z := fun h => hq (dvd_of_mul_left_dvd h)
      simp [mark, h, hq]
  · have h : ¬ p*q ∣ z := fun h => hp (dvd_of_mul_right_dvd h)
    simp [mark, h, hp]

theorem mark_prod_of_coprime {ι : Type*} {p : ι → ℕ}
    (hp : Pairwise (fun i j => (p i).Coprime (p j))) (z : ℕ) (S : Finset ι) :
    mark (∏ i ∈ S, p i) z = ∏ i ∈ S, mark (p i) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mark]
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, mark_mul_of_coprime, ih]
    exact Nat.Coprime.prod_right fun j hj => hp (fun he => hi (he ▸ hj))

section Bin

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- Extra mark in a prime bin. -/
def extra (r : T → ℕ) (z : ℕ) (t : T) : ℝ :=
  extraMark (fun s => mark (r s) z) (fun s => exclusion (r s) z) t

/-- The weight contributed by one complete bin. -/
def binWeight (r : T → ℕ) (z : ℕ) : ℝ :=
  (Fintype.card T : ℝ)⁻¹ * ∑ t, mark (r t) z * extra r z t

theorem extra_nonneg {r : T → ℕ} (hp : ∀ t, (r t).Prime) (z : ℕ) (t : T) :
    0 ≤ extra r z t :=
  extraMark_nonneg (fun s => mark_nonneg (r s) z) (fun s => exclusion_nonneg (hp s) z) t

theorem binWeight_nonneg {r : T → ℕ} (hp : ∀ t, (r t).Prime) (z : ℕ) :
    0 ≤ binWeight r z :=
  mul_nonneg (by positivity) (sum_nonneg fun t _ => mul_nonneg
    (mark_nonneg _ _) (extra_nonneg hp z t))

end Bin

section Rows

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → Type*} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
  {B : Type*} {N : ℕ}
  (r : ∀ i, T i → ℕ) (z : B → ℕ) (a : B → Fin N → ℝ)

/-- Product of the selected primes. -/
def step (r : ∀ i, T i → ℕ) (d : ∀ i, T i) : ℕ := ∏ i, r i (d i)

/-- Incidence of a step at a position of the new word. -/
def incidence (b : B) (v : Fin N) (d : ∀ i, T i) : ℝ :=
  (Fintype.card (∀ i, T i) : ℝ)⁻¹ / N * a b v *
    mark (step r d) (z b + v) * ∏ i, extra (r i) (z b + v) (d i)

variable (hp : ∀ i t, (r i t).Prime)
  (hsep : ∀ i j t u, r i t = r j u → i = j)

include hp hsep in
omit [DecidableEq ι] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] in
theorem mark_step (d : ∀ i, T i) (y : ℕ) :
    mark (step r d) y = ∏ i, mark (r i (d i)) y := by
  refine mark_prod_of_coprime (fun i j hij => ?_) y univ
  exact (Nat.coprime_primes (hp i (d i)) (hp j (d j))).mpr
    (fun he => hij (hsep _ _ _ _ he))

include hp hsep in
theorem incidence_factor (b : B) (v : Fin N) (d : ∀ i, T i) :
    incidence r z a b v d =
      (Fintype.card (∀ i, T i) : ℝ)⁻¹ / N * a b v *
      ∏ i, (mark (r i (d i)) (z b + v) * extra (r i) (z b + v) (d i)) := by
  rw [incidence, mark_step r hp hsep, prod_mul_distrib, ← mul_assoc]

include hp in
theorem incidence_nonneg (ha : ∀ b v, 0 ≤ a b v) (b : B) (v : Fin N) (d : ∀ i, T i) :
    0 ≤ incidence r z a b v d :=
  mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (ha b v))
    (mark_nonneg _ _)) (prod_nonneg fun i _ => extra_nonneg (hp i) _ _)

include hp hsep in
theorem incidence_post (ha : ∀ b v, 0 ≤ a b v) (b : B) (v : Fin N) (d : ∀ i, T i) :
    post (incidence r z a b v) d ≤ ((2 : ℝ)^Fintype.card ι)⁻¹ :=
  paired_posterior (K := fun i t => mark (r i t) (z b + v))
    (E := fun i t => exclusion (r i t) (z b + v))
    (mul_nonneg (by positivity) (ha b v)) (fun _ _ => mark_nonneg _ _)
    (fun i t => exclusion_nonneg (hp i t) _) (incidence_factor r z a hp hsep b v) d

include hp hsep in
theorem incidence_mass (b : B) (v : Fin N) :
    rowMass (incidence r z a b v) =
      (a b v * ∏ i, binWeight (r i) (z b + v)) / N := by
  simp only [rowMass, incidence_factor r z a hp hsep, ← mul_sum, Fintype.prod_sum,
    binWeight, prod_mul_distrib, Fintype.card_pi, Nat.cast_prod, prod_inv_distrib]
  ring

include hp in
theorem incidence_cap {B₀ : ℝ} {R : ι → ℝ}
    (ha : ∀ b v, 0 ≤ a b v) (hA : ∀ b v, a b v ≤ B₀)
    (hR : ∀ i t y, extra (r i) y t ≤ R i)
    (b : B) (v : Fin N) (d : ∀ i, T i) :
    incidence r z a b v d ≤
      (Fintype.card (∀ i, T i) : ℝ)⁻¹ * step r d / N * B₀ * ∏ i, R i := by
  have hB := (ha b v).trans (hA b v)
  have hE := prod_le_prod₀ (s := univ)
    (fun i _ => extra_nonneg (hp i) (z b + v) (d i))
    (fun i _ => hR i (d i) (z b + v))
  unfold incidence
  apply le_trans (mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left (hA b v) (by positivity))
      (mark_le (step r d) (z b + v)) (mark_nonneg _ _) (by positivity))
    hE (prod_nonneg fun i _ => extra_nonneg (hp i) _ _) (by positivity))
  exact le_of_eq (by ring)

include hp hsep in
theorem incidence_sparse {H : ℕ} (hH : ∀ i t, H ≤ r i t)
    (hinj : ∀ i, Function.Injective (r i))
    (hsize : ∀ d, N ≤ step r d * H) : SingleIntersections (incidence r z a) := by
  let start (b : B) (d : ∀ i, T i) := step r d - z b % step r d
  refine singleIntersections_of_steps (step r) start hsize
    (prime_slot_separation r hp hH hinj hsep) (fun b v d hw => ?_)
  have hd : step r d ∣ z b + (v : ℕ) := by
    by_contra hn
    exact hw (by simp [incidence, mark, hn])
  have hstep : 0 < step r d := prod_pos fun i _ => (hp i _).pos
  have hs : step r d ∣ z b + start b d := by
    rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod (z b) (step r d) (start b d)]
    simp only [start, Nat.add_sub_of_le (Nat.mod_lt (z b) hstep).le, Nat.mod_self]
  exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl (z b))
    ((Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr hs).symm)

end Rows
end Chowla.Entropy
end
end
