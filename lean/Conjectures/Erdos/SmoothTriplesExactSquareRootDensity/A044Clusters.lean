import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A019Clusters
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A023Paths

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Clusters.Reach
/-! # Transport through the four strong and six weak graph steps -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Lift
namespace ArrayChowla.Clusters.Frame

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

end ArrayChowla.Clusters.Frame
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
open Finset ArrayChowla.Lift
namespace ArrayChowla.Clusters.Frame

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

end ArrayChowla.Clusters.Frame
end
end

-- Chowla.Clusters.Uniform
/-! # Uniform constants over the bounded family of radii and repeated lifts -/

noncomputable section
noncomputable section
open Finset
namespace ArrayChowla.Clusters.Frame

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

end ArrayChowla.Clusters.Frame
end
end

-- Chowla.CentralLift.Basic
/-! # Local comparison data for a central lift

The scalar frame supplies positions and the prime band. The additional
relation records an integral horizontal constant and central coefficients
in the variable Mt. A branch is a composed path with one extra dilation.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Clusters ArrayChowla.Lift
namespace ArrayChowla.CentralLift

abbrev Hor (ι : Type*) := ι → ℤ

structure Scheme (α ι : Type*) where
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
  Branch : ℝ → Pt α → Pt α → ℕ → Hor ι → Prop
  palette : ℝ → Pt α → Pt α → Finset (Hor ι)
  J : ℕ
  J₀ : ℕ
  colors : ∀ ⦃C u v a c⦄, C ≤ limit → Branch C u v a c → c ∈ palette C u v
  color_cap : ∀ ⦃C⦄, C ≤ limit → ∀ u v, (palette C u v).card ≤ J
  initial_cap : ∀ u v, (palette base u v).card ≤ J₀
  two : ∀ ⦃C⦄ ⦃u v a : Pt α⦄ ⦃c e D B⦄, C ≤ limit →
    u.2 ∈ pos.P → v.2 ∈ pos.P → a.2 ∈ pos.P →
    Comp C u a c D → Comp C v a e B → Branch C u v a.2 (c-e)
  three : ∀ ⦃C x x' y y' p q r s c e f D B A⦄, C ≤ limit →
    p ∈ pos.P → q ∈ pos.P → r ∈ pos.P → s ∈ pos.P →
    Comp C (x,p) (y,q) c D → Comp C (x',p) (y',q) e B →
    Comp C (x,r) (x',s) f A → Branch C (y,r) (y',s) p (f-c+e)
  descend : ∀ ⦃C u v a b c⦄, C ≤ limit → a ∈ pos.P → b ∈ pos.P → a ≠ b →
    Branch C u v a c → Branch C u v b c → ∃ e D, Comp (grow C) u v e D

namespace Scheme

variable {α ι : Type*} (G : Scheme α ι) {C R : ℝ} {u v : Pt α}

abbrev P := G.pos.P
abbrev Q := G.pos.Q
abbrev X := G.pos.X
abbrev N := G.pos.N
abbrev loc := G.pos.loc
abbrev weak := G.pos.weak
abbrev cutoff := G.pos.cutoff
abbrev threshold := G.pos.threshold
abbrev Small (C : ℝ) := C ≤ G.limit
abbrev outer (C : ℝ) := G.grow (G.grow C)
abbrev initial := G.grow G.base
abbrev occupancy := G.J * width G.limit

def D (C : ℝ) (u v : Pt α) : Prop := ∃ c A, G.Comp C u v c A

def Cluster (C : ℝ) (S : Finset (Pt α)) : Prop :=
  (∀ z ∈ S, z.2 ∈ G.P) ∧ ∀ u ∈ S, ∀ v ∈ S, G.D C u v

def Respects (E : Edges α) : Prop :=
  G.pos.Respects E ∧ ∀ ⦃x y p q⦄, (p,q) ∈ E x y → G.D G.base (x,p) (y,q)

lemma labelling {E : Edges α} (h : G.Respects E) : Labelling E G.P := G.pos.labelling h.1

lemma D_loc (h : G.D C u v) : |G.loc u - G.loc v| ≤ C*G.Q := by
  obtain ⟨_,_,h⟩ := h
  exact G.location h

lemma symm (h : G.D C u v) : G.D C v u := by
  obtain ⟨_,_,h⟩ := h
  exact ⟨_,_,G.reverse h⟩

lemma D_mono (h : G.D C u v) (hle : C ≤ R) : G.D R u v := by
  obtain ⟨_,_,h⟩ := h
  exact ⟨_,_,G.extend h hle⟩

lemma cluster_mono {S T : Finset (Pt α)} (h : G.Cluster C S) (ht : T ⊆ S) :
    G.Cluster C T := ⟨fun z hz => h.1 z (ht hz),fun _ hu _ hv => h.2 _ (ht hu) _ (ht hv)⟩

lemma thin_cluster {S : Finset (Pt α)} (hc : G.Cluster C S) : Thin S (width C) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨z,hz⟩
  · intro p
    simp
  exact G.pos.thin_loc S (G.loc z) hc.1 fun u hu => G.D_loc (hc.2 u hu z hz)

lemma le_grow (hC : 0 ≤ C) : C ≤ G.grow C := G.grows hC
lemma grow_nonneg (hC : 0 ≤ C) : 0 ≤ G.grow C := hC.trans (G.grows hC)
lemma le_outer (hC : 0 ≤ C) : C ≤ G.outer C := (G.grows hC).trans (G.grows (G.grow_nonneg hC))
lemma outer_mono (h : C ≤ R) : G.outer C ≤ G.outer R := G.monotone (G.monotone h)
lemma small_mono (h : C ≤ R) (hs : G.Small R) : G.Small C := h.trans hs

variable [Fintype α]
abbrev pool := G.pos.pool
abbrev window := G.pos.window

end Scheme
end ArrayChowla.CentralLift
end
end

-- Chowla.CentralLift.Comparison
/-! # Many common neighbours and the exceptional-label bound -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Clusters ArrayChowla.Lift
open scoped Classical
namespace ArrayChowla.CentralLift.Scheme

variable {α ι : Type*} (F : Scheme α ι) {C : ℝ} {u v : Pt α} {p : ℕ}

def branches (C : ℝ) (u v : Pt α) := F.P.filter fun a => ∃ c, F.Branch C u v a c

/-- If descent fails, distinct dilations have disjoint sets of colours. -/
theorem branch_cap (hs : F.Small C) (h : ¬F.D (F.grow C) u v) :
    (F.branches C u v).card ≤ F.J := by
  let f (a : ℕ) := if h : ∃ c, F.Branch C u v a c then h.choose else (0 : Hor ι)
  have hf (a) (ha : a ∈ F.branches C u v) : F.Branch C u v a (f a) := by
    have hh := (mem_filter.mp ha).2
    unfold f
    rw [dite_eq_left hh]
    exact hh.choose_spec
  apply le_trans _ (F.color_cap hs u v)
  refine card_le_card_of_injOn f (fun a ha => F.colors hs (hf a ha)) ?_
  intro a ha b hb he
  by_contra hne
  have he' := hf a ha
  rw [he] at he'
  exact h (F.descend hs (mem_filter.mp ha).1 (mem_filter.mp hb).1 hne he' (hf b hb))

/-- More than J times the local occupancy gives a descended comparison. -/
theorem common (hs : F.Small C) (hu : u.2 ∈ F.P) (hv : v.2 ∈ F.P)
    {S : Finset (Pt α)} (hsize : F.occupancy < S.card)
    (hp : ∀ a ∈ S, a.2 ∈ F.P) (ha : ∀ a ∈ S, F.D C u a) (hb : ∀ a ∈ S, F.D C v a) :
    F.D (F.grow C) u v := by
  by_contra hbad
  have hmap (a : Pt α) (h : a ∈ S) : a.2 ∈ F.branches C u v := by
    obtain ⟨c,A,hA⟩ := ha a h
    obtain ⟨e,B,hB⟩ := hb a h
    exact mem_filter.mpr ⟨hp _ h,_,F.two hs hu hv (hp _ h) hA hB⟩
  have hl := F.pos.thin_loc S (F.loc u) hp (fun a h => F.D_loc (F.symm (ha a h)))
  apply hsize.not_ge
  apply (card_le_mul_card_image_of_maps_to (f := Prod.snd) hmap (width C)
    (fun r _ => hl r)).trans
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul (F.branch_cap hs hbad) (width_mono hs)

theorem between [DecidableEq α] {S T : Finset (Pt α)} (hs : F.Small C)
    (hS : F.Cluster C S) (hT : F.Cluster C T) (h : F.occupancy < (S ∩ T).card)
    (hu : u ∈ S) (hv : v ∈ T) : F.D (F.grow C) u v :=
  F.common hs (hS.1 _ hu) (hT.1 _ hv) h
    (fun a ha => hS.1 a (mem_inter.mp ha).1)
    (fun a ha => hS.2 _ hu a (mem_inter.mp ha).1)
    (fun a ha => hT.2 _ hv a (mem_inter.mp ha).2)

/-- A square with input coordinates x,x', output positions u,v, and
three controlled sides. The transport labels are p,q on each row. -/
def Corner (C : ℝ) (p : ℕ) (u v : Pt α) : Prop :=
  p ∈ F.P ∧ u.2 ∈ F.P ∧ v.2 ∈ F.P ∧
    ∃ q ∈ F.P, ∃ x x' : α, F.D C (x,p) (u.1,q) ∧
      F.D C (x',p) (v.1,q) ∧ F.D C (x,u.2) (x',v.2)

lemma corner_loc (h : F.Corner C p u v) :
    |F.loc u - F.loc v| ≤ (6*C)*F.Q := by
  obtain ⟨hp, hu, hv, q, hq, x, y, hxu, hyv, hxy⟩ := h
  let a := F.loc (x,u.2) - F.loc (y,v.2)
  let b := F.loc (x,p) - F.loc (u.1,q)
  let c := F.loc (y,p) - F.loc (v.1,q)
  have hC : 0 ≤ C*F.Q := (abs_nonneg _).trans (F.D_loc hxu)
  have hscaled (d : ℕ) (hd : d ∈ F.P) (z : ℝ) (hz : |z| ≤ C*F.Q) :
      |d * z| ≤ 2*F.Q * (C*F.Q) := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (F.pos.band d hd).2 hz (abs_nonneg _) (by have := F.pos.Qpos; positivity)
  have hid : (q : ℝ) * (F.loc u - F.loc v) = p*a - u.2*b + v.2*c := by
    unfold a b c loc Frame.loc
    dsimp only
    ring
  apply le_of_mul_le_mul_left _ F.pos.Qpos
  calc
    _ ≤ (q : ℝ) * |F.loc u - F.loc v| :=
      mul_le_mul_of_nonneg_right (F.pos.band q hq).1 (abs_nonneg _)
    _ = |(p : ℝ)*a - u.2*b + v.2*c| := by rw [← hid, abs_mul, Nat.abs_cast]
    _ ≤ |(p : ℝ)*a| + |(u.2 : ℝ)*b| + |(v.2 : ℝ)*c| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 2*F.Q * (C*F.Q) + 2*F.Q * (C*F.Q) + 2*F.Q * (C*F.Q) :=
      (add_le_add) (add_le_add (hscaled p hp a (F.D_loc hxy)) (hscaled _ hu b (F.D_loc hxu)))
        (hscaled _ hv c (F.D_loc hyv))
    _ = _ := by ring

lemma corner_branch (hs : F.Small C) (h : F.Corner C p u v) :
    p ∈ F.branches C u v := by
  obtain ⟨hp,hu,hv,q,hq,x,y,⟨c,D,hD⟩,⟨e,A,hA⟩,⟨f,B,hB⟩⟩ := h
  exact mem_filter.mpr ⟨hp,_,F.three hs hp hq hu hv hD hA hB⟩

end ArrayChowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Packing
/-! # Packing with bounded intersections

Small pairwise intersections imply a stronger local estimate than the
second-moment bound. Add sets one at a time. The preceding cardinality
bound ensures that at most half the points of each new set are covered.
-/

noncomputable section
open Finset ArrayChowla.Clusters
namespace ArrayChowla.CentralLift
variable {α : Type*} [DecidableEq α]

def Meets (m : ℕ) (S T : Finset (Pt α)) := m < (S ∩ T).card

def Packed (m : ℕ) (G : Finset (Finset (Pt α))) : Prop :=
  ∀ ⦃S⦄, S ∈ G → ∀ ⦃T⦄, T ∈ G → S ≠ T → (S ∩ T).card ≤ m

/-- A maximal packing built in decreasing size order. -/
theorem greedy (m : ℕ) (C : Finset (Finset (Pt α))) (hC : ∀ S ∈ C, Meets m S S) :
    ∃ F ⊆ C, Packed m F ∧
      ∀ S ∈ C, ∃ T ∈ F, Meets m S T ∧ S.card ≤ T.card := by
  classical
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    rcases C.eq_empty_or_nonempty with rfl | h
    · exact ⟨∅, by simp, by simp [Packed], by simp⟩
    obtain ⟨T, hT, hmax⟩ := C.exists_max_image card h
    let R := C.filter fun S => ¬Meets m S T
    have hR : R ⊆ C := filter_subset _ _
    have hTR : T ∉ R := fun ht => (mem_filter.mp ht).2 (hC T hT)
    have hs : R ⊂ C := ⟨hR, fun h' => hTR (h' hT)⟩
    obtain ⟨G, hG, hpair, hdom⟩ := ih R hs (fun S hS => hC S (hR hS))
    refine ⟨insert T G, insert_subset hT (hG.trans hR), ?_, ?_⟩
    · intro S hS U hU hne
      rcases mem_insert.mp hS with rfl | hS' <;> rcases mem_insert.mp hU with rfl | hU'
      · exact (hne rfl).elim
      · rw [inter_comm]
        exact le_of_not_gt (mem_filter.mp (hG hU')).2
      · exact le_of_not_gt (mem_filter.mp (hG hS')).2
      · exact hpair hS' hU' hne
    · intro S hS
      by_cases hst : Meets m S T
      · exact ⟨T, mem_insert_self _ _, hst, hmax S hS⟩
      obtain ⟨U, hU, hu⟩ := hdom S (mem_filter.mpr ⟨hS, hst⟩)
      exact ⟨U, mem_insert_of_mem hU, hu⟩

variable {G : Finset (Finset (Pt α))} {m t : ℕ}

/-- Direct occupancy estimate for any one window U. -/
theorem local_pack (U : Finset (Pt α)) (ht : 0 < t) (hu : 4*m*U.card ≤ t^2)
    (hG : Packed m G) (hsub : ∀ S ∈ G, S ⊆ U) (hsize : ∀ S ∈ G, t ≤ S.card) :
    G.card*t ≤ 2*(G.biUnion id).card := by
  induction G using Finset.induction_on with
  | empty => simp
  | @insert S G hS ih =>
    have hinc : G ⊆ insert S G := subset_insert _ _
    have hpair : Packed m G :=
      fun _ ha _ hb hne => hG (hinc ha) (hinc hb) hne
    have him := ih hpair (fun A ha => hsub A (hinc ha)) (fun A ha => hsize A (hinc ha))
    have hU : G.biUnion id ⊆ U := by
      intro x hx
      obtain ⟨A,ha,hx⟩ := mem_biUnion.mp hx
      exact hsub A (hinc ha) hx
    have hcnt : G.card*t ≤ 2*U.card := him.trans (Nat.mul_le_mul_left _ (card_le_card hU))
    have hbound : 2*(G.card*m) ≤ t := by
      apply le_of_mul_le_mul_right _ ht
      calc
        _ = 2*m*(G.card*t) := by ring
        _ ≤ 2*m*(2*U.card) := Nat.mul_le_mul_left _ hcnt
        _ = 4*m*U.card := by ring
        _ ≤ t*t := by simpa only [sq] using hu
    have hov : (S ∩ G.biUnion id).card ≤ G.card*m := by
      rw [inter_biUnion]
      apply card_biUnion_le_card_mul
      intro T hT
      exact hG (mem_insert_self _ _) (hinc hT) (by rintro rfl; exact hS hT)
    have hcard := card_union_add_card_inter S (G.biUnion id)
    have hs := hsize S (mem_insert_self _ _)
    rw [biUnion_insert,card_insert_of_notMem hS,Nat.add_mul,one_mul,id]
    omega

end ArrayChowla.CentralLift
end

-- Chowla.CentralLift.Witness
/-! # Witnesses to failure of movement along an edge

Rows are (input vertex, output vertex, carried prime label). The two
counts are defined on the larger set of all geometrically allowed
arcs, independently of the chosen subgraph.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Clusters ArrayChowla.Lift
open scoped Classical
namespace ArrayChowla.CentralLift

namespace Scheme

variable {α ι : Type*} (F : Scheme α ι) {C : ℝ}
variable {p q r s : ℕ} {x y x' y' : α}

def Failed (C : ℝ) (p q : ℕ) (a b : Row α) : Prop :=
  F.D C (a.1,p) (a.2.1,q) ∧ F.D C (b.1,p) (b.2.1,q) ∧
  F.D C (a.1,a.2.2) (b.1,b.2.2) ∧ ¬F.D (F.grow C) (a.2.1,a.2.2) (b.2.1,b.2.2)

lemma failed_corner (hp : p ∈ F.P) (hq : q ∈ F.P) (hr : r ∈ F.P) (hs : s ∈ F.P)
    (h : F.Failed C p q (x,y,r) (x',y',s)) : F.Corner C p (y,r) (y',s) :=
  ⟨hp,hr,hs,q,hq,x,x',h.1,h.2.1,h.2.2.1⟩

variable [Fintype α]

def rows := (univ : Finset α) ×ˢ (univ : Finset α) ×ˢ F.P

def allowed (C : ℝ) :=
  ((univ : Finset α) ×ˢ (univ : Finset α) ×ˢ F.P ×ˢ F.P).filter
    fun e => F.D C (e.1,e.2.2.1) (e.2.1,e.2.2.2)

@[simp] theorem mem_rows : (x,y,r) ∈ F.rows ↔ r ∈ F.P := by simp [rows]

@[simp] theorem mem_allowed : (x,y,p,q) ∈ F.allowed C ↔
    p ∈ F.P ∧ q ∈ F.P ∧ F.D C (x,p) (y,q) := by simp [allowed, and_assoc]

def first (C : ℝ) (r : ℕ) (e : Arc α) : Finset (Row α) :=
  F.rows.filter fun a => F.Failed C e.2.2.1 e.2.2.2 (e.1,e.2.1,r) a

def second (C : ℝ) (r : ℕ) (e : Arc α) : Finset (Row α × Row α) :=
  (F.rows ×ˢ F.rows).filter fun z =>
    F.D C (e.1,r) (z.1.1,z.1.2.2) ∧ F.Failed C e.2.2.1 e.2.2.2 z.1 z.2

@[simp] theorem mem_first : (x',y',s) ∈ F.first C r (x,y,p,q) ↔
    s ∈ F.P ∧ F.Failed C p q (x,y,r) (x',y',s) := by simp [first]

@[simp] theorem mem_second {x₁ y₁ x₂ y₂ : α} {s₁ s₂ : ℕ} :
    ((x₁,y₁,s₁),(x₂,y₂,s₂)) ∈ F.second C r (x,y,p,q) ↔
    s₁ ∈ F.P ∧ s₂ ∈ F.P ∧ F.D C (x,r) (x₁,s₁) ∧
      F.Failed C p q (x₁,y₁,s₁) (x₂,y₂,s₂) := by simp [second, and_assoc]

variable [DecidableEq α]

/-- Total count of incident witnesses is a sum over the first coordinate. -/
def incidence {ι : Type*} [DecidableEq ι] (C : ℝ) (W : Arc α → Finset ι) :=
  (F.allowed C).biUnion fun e => {e} ×ˢ W e

@[simp] lemma mem_incidence {ι : Type*} [DecidableEq ι] {W : Arc α → Finset ι}
    {e : Arc α} {a : ι} : (e,a) ∈ F.incidence C W ↔ e ∈ F.allowed C ∧ a ∈ W e := by
  simp [incidence]

lemma card_incidence {ι : Type*} [DecidableEq ι] (C : ℝ) (W : Arc α → Finset ι) :
    (F.incidence C W).card = ∑ e ∈ F.allowed C, (W e).card := by
  rw [incidence, card_biUnion]
  · simp
  · intro e _ e' _ hne
    refine disjoint_left.mpr ?_
    intro z hz hz'
    exact hne ((mem_singleton.mp (mem_product.mp hz).1).symm.trans
      (mem_singleton.mp (mem_product.mp hz').1))

end Scheme
end ArrayChowla.CentralLift
end
end

-- Chowla.CentralLift.Enlarge
/-! # Greedy clusters and their enlargements -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Clusters
open scoped Classical
namespace ArrayChowla.CentralLift.Scheme

variable {α ι : Type*} (F : Scheme α ι) {C : ℝ} {t : ℕ}

variable [Fintype α]

def candidates (C : ℝ) (t : ℕ) : Finset (Finset (Pt α)) :=
  F.pool.powerset.filter fun S => F.Cluster C S ∧ t ≤ S.card

lemma mem_candidates {S : Finset (Pt α)} :
    S ∈ F.candidates C t ↔ F.Cluster C S ∧ t ≤ S.card := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr (fun z hz => F.pos.mem_pool.mpr (h.1.1 z hz)), h⟩

variable [DecidableEq α]

def enlarge (C : ℝ) (t : ℕ) (R : Finset (Pt α)) : Finset (Pt α) :=
  ((F.candidates C t).filter fun S => Meets F.occupancy S R).biUnion id

lemma mem_enlarge {R : Finset (Pt α)} {z : Pt α} :
    z ∈ F.enlarge C t R ↔ ∃ S ∈ F.candidates C t, Meets F.occupancy S R ∧ z ∈ S := by
  simp only [enlarge, mem_biUnion, mem_filter, id, and_assoc]

lemma subset_enlarge {R : Finset (Pt α)} (ht : F.occupancy < t)
    (hR : R ∈ F.candidates C t) : R ⊆ F.enlarge C t R := by
  obtain ⟨hc,hm⟩ := F.mem_candidates.mp hR
  exact fun _ h => F.mem_enlarge.mpr ⟨R, hR, (by simpa [Meets] using ht.trans_le hm), h⟩

/-- Every large candidate meeting a seed strongly can be adjoined at once. -/
theorem enlarge_cluster {R : Finset (Pt α)} (hC : 0 ≤ C) (hs : F.Small (F.outer C))
    (ht : F.occupancy < t) (hR : R ∈ F.candidates C t) :
    F.Cluster (F.outer C) (F.enlarge C t R) := by
  obtain ⟨hr, hm⟩ := F.mem_candidates.mp hR
  have h₁ := F.small_mono (F.le_grow (F.grow_nonneg hC)) hs
  have h₀ := F.small_mono (F.le_grow hC) h₁
  constructor
  · intro z hz
    obtain ⟨S, hS, -, hz⟩ := F.mem_enlarge.mp hz
    exact (F.mem_candidates.mp hS).1.1 z hz
  · intro x hx y hy
    obtain ⟨S, hS, hSR, hx⟩ := F.mem_enlarge.mp hx
    obtain ⟨T, hT, hTR, hy⟩ := F.mem_enlarge.mp hy
    have hcS := (F.mem_candidates.mp hS).1
    have hcT := (F.mem_candidates.mp hT).1
    exact F.common h₁ (hcS.1 _ hx) (hcT.1 _ hy) (ht.trans_le hm)
      hr.1 (fun _ ha => F.between h₀ hcS hr hSR hx ha)
      (fun _ hb => F.between h₀ hcT hr hTR hy hb)

/-- A packing together with its domination property. -/
structure Seeds (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α))) : Prop where
  sub : G ⊆ F.candidates C t
  pair : Packed F.occupancy G
  dominates : ∀ S ∈ F.candidates C t, ∃ T ∈ G, Meets F.occupancy S T ∧ S.card ≤ T.card

lemma exists_seeds (ht : F.occupancy < t) : ∃ G, F.Seeds C t G := by
  have he : ∀ S ∈ F.candidates C t, Meets F.occupancy S S := by
    intro S hS
    obtain ⟨hc, hm⟩ := F.mem_candidates.mp hS
    exact (by simpa [Meets] using ht.trans_le hm)
  obtain ⟨G, hG, hp, hd⟩ := greedy F.occupancy _ he
  exact ⟨G, hG, hp, hd⟩

end ArrayChowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Density
/-! # Keeping track of overlap counts

A local packing bound controls the total cost of weak intersections.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Clusters
open scoped Classical
namespace ArrayChowla.CentralLift.Scheme

variable {α ι : Type*} [Fintype α] [DecidableEq α] (F : Scheme α ι)
variable {C : ℝ} {t : ℕ} {G : Finset (Finset (Pt α))}

/-- Seeds whose enlargements meet a given enlargement. -/
def touching (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α))) (S : Finset (Pt α)) :=
  G.filter fun T => (F.enlarge C t S ∩ F.enlarge C t T).Nonempty

def packConst (C : ℝ) := 4 * F.occupancy * width (2 * F.outer C)

def cost (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α))) :=
  ∑ S ∈ G, (F.touching C t G S).card * F.occupancy

lemma pack_local (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : F.occupancy < t)
    (hwin : F.packConst C * F.P.card ≤ t^2)
    (hG : F.Seeds C t G) {S : Finset (Pt α)} (hS : S ∈ G) :
    (F.touching C t G S).card*t ≤ 2*(width (2*F.outer C) * F.P.card) := by
  let H := F.touching C t G S
  have hHG : H ⊆ G := filter_subset _ _
  have hd : Packed F.occupancy H :=
    fun _ hu _ hv he => hG.pair (hHG hu) (hHG hv) he
  have hcard := (F.mem_candidates.mp (hG.sub hS)).2
  have ht' : 0 < t := (Nat.zero_le _).trans_lt ht
  obtain ⟨a, ha⟩ := card_pos.mp (ht'.trans_le hcard)
  let W := F.window (2*F.outer C) (F.loc a)
  have hsub (T) (hT : T ∈ H) : T ⊆ W := by
    obtain ⟨hTG, z, hz⟩ := mem_filter.mp hT
    obtain ⟨hzS,hzT⟩ := mem_inter.mp hz
    have h₁ := F.enlarge_cluster hC hs ht (hG.sub hS)
    have h₂ := F.enlarge_cluster hC hs ht (hG.sub hTG)
    have ha' := F.subset_enlarge ht (hG.sub hS) ha
    intro v hv
    have hv' := F.subset_enlarge ht (hG.sub hTG) hv
    refine F.pos.mem_window.mpr ⟨h₂.1 _ hv', ?_⟩
    apply (abs_sub_le _ (F.loc z) _).trans
    apply (add_le_add (F.D_loc (h₂.2 _ hv' _ hzT)) (F.D_loc (h₁.2 _ hzS _ ha'))).trans
    exact le_of_eq (by ring)
  have hbound : W.card ≤ width (2*F.outer C) * F.P.card := F.pos.card_window _ _
  have hw : 4 * F.occupancy * W.card ≤ t^2 := by
    apply (Nat.mul_le_mul_left _ hbound).trans
    rw [← Nat.mul_assoc]
    exact hwin
  apply (local_pack W ht' hw hd hsub
    (fun T hT => (F.mem_candidates.mp (hG.sub (hHG hT))).2)).trans
  apply Nat.mul_le_mul_left
  apply le_trans _ hbound
  apply card_le_card
  intro v hv
  obtain ⟨T,hT,hv⟩ := mem_biUnion.mp hv
  exact hsub T hT hv

lemma cost_local (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : F.occupancy < t)
    (hwin : F.packConst C * F.P.card ≤ t^2)
    (hG : F.Seeds C t G) :
    2 * F.cost C t G * t ≤ G.card * (F.packConst C * F.P.card) := by
  unfold cost
  rw [mul_sum, sum_mul, ← sum_const_nat (s := G)
    (f := fun _ => F.packConst C * F.P.card) (fun _ _ => rfl)]
  refine sum_le_sum fun S hS => ?_
  calc
    _ = 2 * F.occupancy * ((F.touching C t G S).card*t) := by ring
    _ ≤ _ := by
      apply (Nat.mul_le_mul_left _ (F.pack_local hC hs ht hwin hG hS)).trans
      exact le_of_eq (by unfold packConst; ring)

end ArrayChowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Overlap
/-! # Regular points and the total size of the seeds -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Clusters
open scoped Classical
namespace ArrayChowla.CentralLift.Scheme

variable {α ι : Type*} [Fintype α] [DecidableEq α] (F : Scheme α ι)
variable {C : ℝ} {t : ℕ} {G : Finset (Finset (Pt α))}

/-- Points shared with a touching set but without two common labels. -/
def overlap (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α)))
    (J : Finset (Pt α) → Finset (Pt α)) (S : Finset (Pt α)) :=
  ((F.touching C t G S).filter fun T => ¬Meets F.occupancy (J S) (J T)).biUnion
    (fun T => J S ∩ J T)

lemma mem_overlap {S T : Finset (Pt α)} {z : Pt α}
    {J : Finset (Pt α) → Finset (Pt α)}
    (ht : T ∈ G) (hs : z ∈ F.enlarge C t S) (ht' : z ∈ F.enlarge C t T)
    (hw : ¬Meets F.occupancy (J S) (J T)) (hz : z ∈ J S) (hz' : z ∈ J T) :
    z ∈ F.overlap C t G J S :=
  mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_filter.mpr
    ⟨ht, ⟨z, mem_inter.mpr ⟨hs, ht'⟩⟩⟩, hw⟩, mem_inter.mpr ⟨hz, hz'⟩⟩

lemma overlap_le {J : Finset (Pt α) → Finset (Pt α)} :
    (∑ S ∈ G, (F.overlap C t G J S).card) ≤ F.cost C t G := by
  refine sum_le_sum fun S hS => ?_
  unfold overlap
  let H := (F.touching C t G S).filter fun T => ¬Meets F.occupancy (J S) (J T)
  refine le_trans (card_biUnion_le_card_mul H (fun T => J S ∩ J T) F.occupancy ?_)
    (Nat.mul_le_mul_right _ (card_filter_le _ _))
  intro T hT
  exact le_of_not_gt (mem_filter.mp hT).2

/-- Count every point of the seeds once, plus the weak intersections. -/
theorem seed_size (ht : F.occupancy < t) (hG : F.Seeds C t G) :
    (∑ S ∈ G, S.card) ≤ F.pool.card + F.cost C t G := by
  let O := F.overlap C t G id
  let J (S : Finset (Pt α)) := S \ O S
  have hj : (G : Set (Finset (Pt α))).PairwiseDisjoint J := by
    intro S hS T hT hne
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hz
    have h₃ := (mem_sdiff.mp hz').1
    exact h₂ (F.mem_overlap (J := id) hT (F.subset_enlarge ht (hG.sub hS) h₁)
      (F.subset_enlarge ht (hG.sub hT) h₃) (not_lt.mpr (hG.pair hS hT hne)) h₁ h₃)
  have hu : G.biUnion J ⊆ F.pool := by
    intro z hz
    obtain ⟨S,hS,hz⟩ := mem_biUnion.mp hz
    exact F.pos.mem_pool.mpr ((F.mem_candidates.mp (hG.sub hS)).1.1 z (mem_sdiff.mp hz).1)
  have ho : (∑ S ∈ G, (O S).card) ≤ F.cost C t G := F.overlap_le
  calc
    _ ≤ ∑ S ∈ G, ((J S).card + (O S).card) := by
      refine sum_le_sum fun S _ => ?_
      have hsub : S ⊆ J S ∪ O S := by
        intro z hz
        by_cases h : z ∈ O S
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ _ := by
      rw [sum_add_distrib, ← card_biUnion hj]
      exact add_le_add (card_le_card hu) ho

/-- All large candidates through z are mutually compatible. -/
def Regular (C : ℝ) (t : ℕ) (z : Pt α) : Prop :=
  ∀ S T : Finset (Pt α), F.Cluster C S → t ≤ S.card → z ∈ S →
    F.Cluster C T → t ≤ T.card → z ∈ T →
    ∀ u ∈ S, ∀ v ∈ T, F.D (F.grow (F.outer C)) u v

theorem regular_except (hC : 0 ≤ C) (hs : F.Small (F.outer C))
    (ht : F.occupancy < t) (hG : F.Seeds C t G) :
    ∃ bad ⊆ F.pool, bad.card ≤ F.cost C t G ∧ ∀ z ∉ bad, F.Regular C t z := by
  let E := F.enlarge C t
  let O := F.overlap C t G E
  have hE (S) (hS : S ∈ G) : F.Cluster (F.outer C) (E S) :=
    F.enlarge_cluster hC hs ht (hG.sub hS)
  refine ⟨G.biUnion O, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨S, hS, hz⟩ := mem_biUnion.mp hz
    obtain ⟨T, _, hz⟩ := mem_biUnion.mp hz
    exact F.pos.mem_pool.mpr ((hE S hS).1 _ (mem_inter.mp hz).1)
  · exact card_biUnion_le.trans F.overlap_le
  · intro z hz S T hS hsm hzs hT htm hzt u hu v hv
    have hs' := F.mem_candidates.mpr ⟨hS, hsm⟩
    have ht' := F.mem_candidates.mpr ⟨hT, htm⟩
    obtain ⟨A,ha,hsa,-⟩ := hG.dominates S hs'
    obtain ⟨B,hb,htb,-⟩ := hG.dominates T ht'
    have hA : S ⊆ E A := fun _ hx => F.mem_enlarge.mpr ⟨S, hs', hsa, hx⟩
    have hB : T ⊆ E B := fun _ hx => F.mem_enlarge.mpr ⟨T, ht', htb, hx⟩
    have hstr : Meets F.occupancy (E A) (E B) := by
      by_contra hn
      exact hz (mem_biUnion.mpr ⟨A,ha,
        F.mem_overlap hb (hA hzs) (hB hzt) hn (hA hzs) (hB hzt)⟩)
    exact F.between hs (hE _ ha) (hE _ hb)
      hstr (hA hu) (hB hv)

end ArrayChowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Counts
/-! # First and second movement counts

We charge the first failure to its two output positions and its second
transport label. Only J first transport labels can then occur. A second
failure is charged to the first failure of its two subsidiary rows.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Clusters
open scoped Classical
namespace ArrayChowla.CentralLift.Scheme

variable {α ι : Type*} [Fintype α] [DecidableEq α] (F : Scheme α ι)
variable {C : ℝ} {r : ℕ}

private def key₁ (z : Arc α × Row α) : α × Pt α × ℕ :=
  (z.1.2.1,(z.2.2.1,z.2.2.2),z.1.2.2.2)

private def keys₁ (C : ℝ) (r : ℕ) :=
  (univ : Finset α).biUnion fun y =>
    {y} ×ˢ F.window (6*C) (F.loc (y,r)) ×ˢ F.P

private lemma card_keys₁ (C : ℝ) (r : ℕ) :
    (F.keys₁ C r).card ≤ Fintype.card α * (width (6*C) * F.P.card * F.P.card) := by
  rw [← card_univ]
  apply card_biUnion_le_card_mul
  intro y _
  rw [card_product, card_singleton, one_mul, card_product]
  exact Nat.mul_le_mul_right _ (F.pos.card_window _ _)

private lemma key₁_mem (hr : r ∈ F.P) (z : Arc α × Row α)
    (hz : z ∈ F.incidence C (F.first C r)) : key₁ z ∈ F.keys₁ C r := by
  rcases z with ⟨⟨x,y,p,q⟩,x',y',s⟩
  rw [mem_incidence, mem_allowed, mem_first] at hz
  obtain ⟨⟨hp,hq,-⟩, hS, hbad⟩ := hz
  have hloc := F.corner_loc (F.failed_corner hp hq hr hS hbad)
  rw [abs_sub_comm] at hloc
  exact mem_biUnion.mpr ⟨y, mem_univ _, mem_product.mpr
    ⟨mem_singleton_self _, mem_product.mpr ⟨F.pos.mem_window.mpr ⟨hS,hloc⟩,hq⟩⟩⟩

private lemma fibre₁ (hr : r ∈ F.P) (hs : F.Small C) (k : α × Pt α × ℕ) :
    ((F.incidence C (F.first C r)).filter fun z => key₁ z = k).card ≤ (width C)^2 * F.J := by
  rcases k with ⟨y,⟨y',s⟩,q⟩
  let S := (F.incidence C (F.first C r)).filter fun z => key₁ z = (y,(y',s),q)
  rcases S.eq_empty_or_nonempty with he | ⟨⟨⟨x₀,y₀,p,q₀⟩,x₀',y₀',s₀⟩, hw⟩
  · change S.card ≤ _
    simp [he]
  simp only [S,mem_filter,mem_incidence,mem_allowed,mem_first,key₁,Prod.mk.injEq] at hw
  obtain ⟨⟨⟨hp,hq,-⟩, hS, hbad⟩, ey, ⟨ey',es⟩, eq⟩ := hw
  subst y₀ y₀' s₀ q₀
  have hbadD : ¬F.D (F.grow C) (y,r) (y',s) := hbad.2.2.2
  have hpmap (z : Arc α × Row α) (hz : z ∈ S) : z.1.2.2.1 ∈ F.branches C (y,r) (y',s) := by
    rcases z with ⟨⟨x₁,y₁,p₁,q₁⟩,x₂,y₂,s₂⟩
    simp only [S,mem_filter,mem_incidence,mem_allowed,mem_first,key₁,Prod.mk.injEq] at hz
    obtain ⟨⟨⟨hp₁,_,_⟩, _, hbad'⟩, ey, ⟨ey',es⟩, eq⟩ := hz
    subst y₁ y₂ s₂ q₁
    exact F.corner_branch hs (F.failed_corner hp₁ hq hr hS hbad')
  apply le_trans _ (Nat.mul_le_mul_left _ (F.branch_cap hs hbadD))
  apply card_le_mul_card_image_of_maps_to (f := fun z => z.1.2.2.1) hpmap
  intro a ha
  have ha' := (mem_filter.mp ha).1
  let T := S.filter fun z => z.1.2.2.1 = a
  have hfix (z) (hz : z ∈ T) :
      z = ((z.1.1,y,a,q),(z.2.1,y',s)) ∧ F.D C (z.1.1,a) (y,q) ∧
      F.D C (z.2.1,a) (y',q) := by
    obtain ⟨hz,ep⟩ := mem_filter.mp hz
    rcases z with ⟨⟨x₁,y₁,p₁,q₁⟩,x₂,y₂,s₂⟩
    simp only [S,mem_filter,mem_incidence,mem_allowed,mem_first,key₁,Prod.mk.injEq] at hz
    obtain ⟨⟨⟨hp₁,_,hxy⟩, _, hbad'⟩, ey, ⟨ey',es⟩, eq⟩ := hz
    subst y₁ y₂ s₂ q₁
    change p₁ = a at ep
    subst p₁
    exact ⟨rfl,hxy,hbad'.2.1⟩
  apply F.pos.fibre_pair T (fun z => z.1.1) (fun z => z.2.1) (F.loc (y,q))
    (fun _ => F.loc (y',q)) ha' ha'
  · intro z hz
    have h := F.D_loc (hfix z hz).2.1
    exact h
  · intro z hz
    have h := F.D_loc (hfix z hz).2.2
    exact h
  · intro z hz w hw he he'
    apply (hfix z hz).1.trans
    rw [he, he']
    exact (hfix w hw).1.symm

/-- First failure count, summed over all geometrically allowed arcs. -/
theorem count_first (hr : r ∈ F.P) (hs : F.Small C) :
    (∑ e ∈ F.allowed C, (F.first C r e).card) ≤
      F.J * width (6*C) * (width C)^2 * Fintype.card α * F.P.card^2 := by
  rw [← card_incidence]
  apply (card_le_mul_card_image_of_maps_to (f := key₁) (F.key₁_mem hr)
    ((width C)^2 * F.J) (fun k _ => F.fibre₁ hr hs k)).trans
  apply (Nat.mul_le_mul_left _ (F.card_keys₁ C r)).trans
  exact le_of_eq (by ring)

private def key₂ (z : Arc α × Row α × Row α) : ℕ × Arc α × Row α :=
  (z.2.1.2.2,(z.2.1.1,z.2.1.2.1,z.1.2.2),z.2.2)

private def keys₂ (C : ℝ) :=
  F.P.biUnion fun s => {s} ×ˢ F.incidence C (F.first C s)

private lemma card_keys₂ (hs : F.Small C) :
    (F.keys₂ C).card ≤ F.P.card *
      (F.J * width (6*C) * (width C)^2 * Fintype.card α * F.P.card^2) := by
  apply card_biUnion_le_card_mul
  intro s hS
  rw [card_product, card_singleton, one_mul, card_incidence]
  exact F.count_first hS hs

private lemma key₂_mem (z : Arc α × Row α × Row α)
    (hz : z ∈ F.incidence C (F.second C r)) : key₂ z ∈ F.keys₂ C := by
  rcases z with ⟨⟨x,y,p,q⟩,⟨x₁,y₁,s₁⟩,x₂,y₂,s₂⟩
  rw [mem_incidence, mem_allowed, mem_second] at hz
  obtain ⟨⟨hp,hq,-⟩, hs₁, hs₂, -, hbad⟩ := hz
  refine mem_biUnion.mpr ⟨s₁,hs₁,mem_product.mpr ⟨mem_singleton_self _,?_⟩⟩
  exact F.mem_incidence.mpr ⟨F.mem_allowed.mpr ⟨hp,hq,hbad.1⟩, F.mem_first.mpr ⟨hs₂,hbad⟩⟩

private lemma fibre₂ (hr : r ∈ F.P) (k : ℕ × Arc α × Row α) (hk : k ∈ F.keys₂ C) :
    ((F.incidence C (F.second C r)).filter fun z => key₂ z = k).card ≤ (width C)^2 := by
  rcases k with ⟨s₁,⟨x₁,y₁,p,q⟩,x₂,y₂,s₂⟩
  obtain ⟨s, _, hk⟩ := mem_biUnion.mp hk
  have hq := (F.mem_allowed.mp (F.mem_incidence.mp (mem_product.mp hk).2).1).2.1
  let S := (F.incidence C (F.second C r)).filter fun z =>
    key₂ z = (s₁,(x₁,y₁,p,q),(x₂,y₂,s₂))
  have hfix (z) (hz : z ∈ S) :
      z = ((z.1.1,z.1.2.1,p,q),(x₁,y₁,s₁),(x₂,y₂,s₂)) ∧
      F.D C (z.1.1,r) (x₁,s₁) ∧ F.D C (z.1.1,p) (z.1.2.1,q) := by
    rcases z with ⟨⟨x,y,p',q'⟩,⟨a,b,s⟩,c,d,t⟩
    simp only [S,mem_filter,mem_incidence,mem_allowed,mem_second,key₂,Prod.mk.injEq] at hz
    obtain ⟨⟨⟨_,_,hxy⟩,_,_,ha,-⟩,es,⟨ea,eb,ep,eq⟩,ec,ed,et⟩ := hz
    subst s a b p' q' c d t
    exact ⟨rfl,ha,hxy⟩
  apply F.pos.fibre_pair S (fun z => z.1.1) (fun z => z.1.2.1) (F.loc (x₁,s₁))
    (fun x => F.loc (x,p)) hr hq
  · intro z hz
    have h := F.D_loc (hfix z hz).2.1
    exact h
  · intro z hz
    have h := F.D_loc (F.symm (hfix z hz).2.2)
    exact h
  · intro z hz w hw he he'
    apply (hfix z hz).1.trans
    rw [he, he']
    exact (hfix w hw).1.symm

/-- Second failure count, summed over all geometrically allowed arcs. -/
theorem count_second (hr : r ∈ F.P) (hs : F.Small C) :
    (∑ e ∈ F.allowed C, (F.second C r e).card) ≤
      F.J * width (6*C) * (width C)^4 * Fintype.card α * F.P.card^3 := by
  rw [← card_incidence]
  apply (card_le_mul_card_image_of_maps_to (f := key₂) (F.key₂_mem (r := r))
    ((width C)^2) (F.fibre₂ hr)).trans
  apply (Nat.mul_le_mul_left _ (F.card_keys₂ hs)).trans
  exact le_of_eq (by ring)

def moveConst (C : ℝ) := F.J * width (6*C) * ((width C)^2 + (width C)^4)

/-- An arc meets the two movement thresholds k and Nk. -/
def Good (C : ℝ) (r k : ℕ) (e : Arc α) : Prop :=
  (F.first C r e).card ≤ k ∧ (F.second C r e).card ≤ F.P.card * k

def exceptional (C : ℝ) (r k : ℕ) :=
  (F.allowed C).filter fun e => ¬ F.Good C r k e

/-- For positive k the union of the exceptional sets has size at most
moveConst(C)|A|N²/k. -/
theorem exceptional_le (hr : r ∈ F.P) (hs : F.Small C) (k : ℕ) :
    (F.exceptional C r k).card * k ≤ F.moveConst C * Fintype.card α * F.P.card^2 := by
  have hN : 0 < F.P.card := card_pos.mpr ⟨r,hr⟩
  apply le_of_mul_le_mul_right _ hN
  let w (e : Arc α) := (F.first C r e).card * F.P.card + (F.second C r e).card
  calc
    _ = ∑ _ ∈ F.exceptional C r k, k * F.P.card := by rw [sum_const_nat (fun _ _ => rfl), mul_assoc]
    _ ≤ ∑ e ∈ F.exceptional C r k, w e := by
      apply sum_le_sum
      intro e he
      have hbad := (mem_filter.mp he).2
      by_cases h : (F.first C r e).card ≤ k
      · have h' : F.P.card * k ≤ (F.second C r e).card :=
          (lt_of_not_ge (fun h' => hbad ⟨h,h'⟩)).le
        rw [Nat.mul_comm]
        exact h'.trans (Nat.le_add_left _ _)
      exact (Nat.mul_le_mul_right _ (le_of_not_ge h)).trans (Nat.le_add_right _ _)
    _ ≤ ∑ e ∈ F.allowed C, w e :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = (∑ e ∈ F.allowed C, (F.first C r e).card) * F.P.card +
        (∑ e ∈ F.allowed C, (F.second C r e).card) := by
      simp only [w,sum_add_distrib,sum_mul]
    _ ≤ _ := by
      apply (Nat.add_le_add (Nat.mul_le_mul_right _ (F.count_first hr hs))
        (F.count_second hr hs)).trans
      exact le_of_eq (by unfold moveConst; ring)

end ArrayChowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Retain
/-! # Movement when a bounded number of common neighbours is required -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Clusters
open scoped Classical
namespace ArrayChowla.CentralLift

variable {α ι : Type*} [DecidableEq α]

private lemma many_common {S : Finset (Pt α)} {R : Pt α → Pt α → Prop}
    {u v : Pt α} {m : ℕ} (hL : 2*m < S.card)
    (hu : u ∈ retained S R) (hv : v ∈ retained S R) :
    ∃ T ⊆ S, m < T.card ∧ (∀ a ∈ T, R u a) ∧ (∀ a ∈ T, R v a) := by
  let T := S \ (missing S R u ∪ missing S R v)
  have ht : T ⊆ S := sdiff_subset
  have hlarge : m < T.card := by
    have h₁ := (mem_filter.mp hu).2
    have h₂ := (mem_filter.mp hv).2
    have h₃ := card_union_le (missing S R u) (missing S R v)
    have hsub : missing S R u ∪ missing S R v ⊆ S :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have h₄ : T.card + (missing S R u ∪ missing S R v).card = S.card :=
      card_sdiff_add_card_eq_card hsub
    omega
  refine ⟨T,ht,hlarge,?_,?_⟩
  · intro a ha
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp ha
    exact by_contra fun h => h₂ (mem_union_left _ (mem_filter.mpr ⟨h₁,h⟩))
  · intro a ha
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp ha
    exact by_contra fun h => h₂ (mem_union_right _ (mem_filter.mpr ⟨h₁,h⟩))

theorem Scheme.retain_image (F : Scheme α ι) {C : ℝ} {S : Finset (Pt α)} {z : Pt α}
    (hs : F.Small (F.grow C)) (hc : F.Cluster C S) (hz : z ∈ S)
    (hL : 2 * F.occupancy < S.card) (g : Pt α → Pt α)
    (hl : ∀ a ∈ S, (g a).2 = a.2) (hi : Set.InjOn g (S : Set (Pt α)))
    (h₁ : 4 * (missing S (fun a b => F.D (F.grow C) (g a) (g b)) z).card ≤ S.card)
    (h₂ : 8 * (missingPairs S (fun a b => F.D (F.grow C) (g a) (g b))).card ≤ S.card^2) :
    ∃ T, F.Cluster (F.outer C) T ∧ g z ∈ T ∧ S.card ≤ 2 * T.card ∧
      ∀ v ∈ T, ∃ a ∈ S, g a = v := by
  let R (a b : Pt α) := F.D (F.grow C) (g a) (g b)
  let U := retained S R
  have hsub : U ⊆ S := filter_subset _ _
  have hp (v) (hv : v ∈ S) : (g v).2 ∈ F.P := (hl v hv).symm ▸ hc.1 _ hv
  have hz' : z ∈ U := mem_filter.mpr ⟨hz,h₁⟩
  refine ⟨U.image g,⟨?_,?_⟩,mem_image_of_mem _ hz',?_,?_⟩
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact hp _ (hsub ha)
  · intro u hu v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    obtain ⟨T,ht,hlarge,ha',hb'⟩ := many_common hL ha hb
    have hmany : F.occupancy < (T.image g).card := by
      rw [card_image_of_injOn (hi.mono ht)]
      exact hlarge
    apply F.common hs (hp _ (hsub ha)) (hp _ (hsub hb)) hmany
    · intro v hv
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      exact hp z (ht hz)
    · intro v hv
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      exact ha' z hz
    · intro v hv
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      exact hb' z hz
  · rw [card_image_of_injOn (hi.mono hsub)]
    exact retain_half (card_pos.mpr ⟨z,hz⟩) h₂
  · intro v hv
    obtain ⟨a,ha,he⟩ := mem_image.mp hv
    exact ⟨a,hsub ha,he⟩

end ArrayChowla.CentralLift
end
end

-- Chowla.CentralLift.Cover
/-! # Covering all sufficiently large clusters and regularity

The size threshold t may be taken to be the ceiling of η times the
number of prime labels. The covering and the exceptional set have
a common excess bounded by an explicit constant times |A|N²/t².
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Clusters
open scoped Classical
namespace ArrayChowla.CentralLift.Scheme

variable {α ι : Type*} [Fintype α] [DecidableEq α] (F : Scheme α ι)
variable {C : ℝ} {t : ℕ} {G : Finset (Finset (Pt α))}

/-- Each covered point has a covering cluster at least as large as any
candidate through that point. -/
def Covers (C : ℝ) (t : ℕ) (K : Finset (Finset (Pt α))) : Prop :=
  (∀ T ∈ K, F.Cluster (F.outer C) T) ∧
  ∀ S, F.Cluster C S → t ≤ S.card → ∀ z ∈ S, ∃ T ∈ K, z ∈ T ∧ S.card ≤ T.card

lemma cover_seeds (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : F.occupancy < t)
    (hG : F.Seeds C t G) :
    ∃ K, F.Covers C t K ∧
      (∑ T ∈ K, T.card) ≤ 2 * F.pool.card + F.cost C t G := by
  let E := F.enlarge C t
  have chooseSeed (z : Pt α) : ∃ T : Finset (Pt α),
      ∀ S ∈ G, z ∈ E S → T ∈ G ∧ z ∈ E T ∧ S.card ≤ T.card := by
    let L := G.filter fun S => z ∈ E S
    by_cases h : L.Nonempty
    · obtain ⟨T,hT,hmax⟩ := L.exists_max_image card h
      exact ⟨T, fun S hS hz => ⟨(mem_filter.mp hT).1, (mem_filter.mp hT).2,
        hmax S (mem_filter.mpr ⟨hS,hz⟩)⟩⟩
    · exact ⟨∅, fun S hS hz => (h ⟨S,mem_filter.mpr ⟨hS,hz⟩⟩).elim⟩
  let A (z : Pt α) := Classical.choose (chooseSeed z)
  let J (S : Finset (Pt α)) := F.pool.filter fun z => A z = S ∧ z ∈ E S
  let L (S : Finset (Pt α)) := S ∪ J S
  have hj : (∑ S ∈ G, (J S).card) ≤ F.pool.card := by
    have hd : (G : Set (Finset (Pt α))).PairwiseDisjoint J := by
      intro S _ T _ hne
      exact disjoint_left.mpr fun _ hz hz' =>
        hne ((mem_filter.mp hz).2.1.symm.trans (mem_filter.mp hz').2.1)
    rw [← card_biUnion hd]
    apply card_le_card
    intro z hz
    obtain ⟨_, _, hz'⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp hz').1
  refine ⟨G.image L, ⟨?_, ?_⟩, ?_⟩
  · intro T hT
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
    apply F.cluster_mono (F.enlarge_cluster hC hs ht (hG.sub hS))
    exact union_subset (F.subset_enlarge ht (hG.sub hS)) (fun _ hz => (mem_filter.mp hz).2.2)
  · intro S hS hm z hz
    have hc := F.mem_candidates.mpr ⟨hS, hm⟩
    obtain ⟨T,hT,hst,hsize⟩ := hG.dominates S hc
    have hzT := F.mem_enlarge.mpr ⟨S,hc,hst,hz⟩
    obtain ⟨ha,hza,hle⟩ := Classical.choose_spec (chooseSeed z) T hT hzT
    have hj' : z ∈ J (A z) :=
      mem_filter.mpr ⟨F.pos.mem_pool.mpr (hS.1 z hz), rfl, hza⟩
    exact ⟨L (A z), mem_image_of_mem _ ha, mem_union_right _ hj',
      hsize.trans (hle.trans (card_le_card subset_union_left))⟩
  · calc
      _ ≤ ∑ S ∈ G, (L S).card := sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
      _ ≤ ∑ S ∈ G, (S.card + (J S).card) := sum_le_sum (fun S _ => card_union_le _ _)
      _ ≤ _ := by rw [sum_add_distrib]; have := F.seed_size ht hG; omega

/-- Sum the local estimates and absorb the weak intersection cost. -/
theorem cost_bounds (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : F.occupancy < t)
    (hwin : F.packConst C * F.P.card ≤ t^2)
    (hG : F.Seeds C t G) :
    F.cost C t G ≤ F.pool.card ∧
    F.cost C t G * t^2 ≤ F.packConst C * Fintype.card α * F.P.card^2 := by
  have hloc := F.cost_local hC hs ht hwin hG
  have h₁ : 2 * F.cost C t G ≤ G.card*t := by
    apply le_of_mul_le_mul_right _ ((Nat.zero_le _).trans_lt ht)
    rw [mul_assoc G.card, ← sq]
    exact hloc.trans (Nat.mul_le_mul_left _ hwin)
  have h₂ : G.card*t ≤ F.pool.card + F.cost C t G := by
    apply le_trans _ (F.seed_size ht hG)
    rw [← sum_const_nat (s := G) (f := fun _ => t) (fun _ _ => rfl)]
    exact sum_le_sum fun S hS => (F.mem_candidates.mp (hG.sub hS)).2
  have h₃ : G.card*t ≤ 2 * F.pool.card := by omega
  refine ⟨by omega,?_⟩
  apply le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ = 2 * F.cost C t G * t * t := by ring
    _ ≤ G.card * (F.packConst C * F.P.card) * t := Nat.mul_le_mul_right _ hloc
    _ = G.card*t * (F.packConst C * F.P.card) := by ring
    _ ≤ 2 * F.pool.card * (F.packConst C * F.P.card) := Nat.mul_le_mul_right _ h₃
    _ = _ := by rw [pool,F.pos.card_pool]; unfold P; ring

/-- Covering and regularity with explicit constants. -/
theorem covering (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : F.occupancy < t)
    (hwin : F.packConst C * F.P.card ≤ t^2) :
    ∃ K bad, F.Covers C t K ∧ bad ⊆ F.pool ∧ (∀ z ∉ bad, F.Regular C t z) ∧
      (∑ T ∈ K, T.card) ≤ 3 * Fintype.card α * F.P.card ∧
      bad.card * t^2 ≤ F.packConst C * Fintype.card α * F.P.card^2 := by
  obtain ⟨G,hG⟩ := F.exists_seeds ht
  obtain ⟨K,hK,hsize⟩ := F.cover_seeds hC hs ht hG
  obtain ⟨bad,hpool,hbad,hreg⟩ := F.regular_except hC hs ht hG
  obtain ⟨hc,he⟩ := F.cost_bounds hC hs ht hwin hG
  refine ⟨K,bad,hK,hpool,hreg,?_,(Nat.mul_le_mul_right _ hbad).trans he⟩
  rw [pool,F.pos.card_pool] at hc hsize
  rw [mul_assoc, P]
  omega

/-- Union of the candidates through a marked point. -/
def through (C : ℝ) (t : ℕ) (z : Pt α) :=
  ((F.candidates C t).filter fun S => z ∈ S).biUnion id

lemma subset_through {S : Finset (Pt α)} {z : Pt α}
    (hc : F.Cluster C S) (hm : t ≤ S.card) (hz : z ∈ S) :
    S ⊆ F.through C t z :=
  fun _ h => mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨F.mem_candidates.mpr ⟨hc,hm⟩,hz⟩,h⟩

theorem through_cluster {z : Pt α} (hr : F.Regular C t z) :
    F.Cluster (F.grow (F.outer C)) (F.through C t z) := by
  constructor
  · intro u hu
    obtain ⟨S,hS,hu⟩ := mem_biUnion.mp hu
    exact (F.mem_candidates.mp (mem_filter.mp hS).1).1.1 _ hu
  · intro u hu v hv
    obtain ⟨S,hS,hu⟩ := mem_biUnion.mp hu
    obtain ⟨T,hT,hv⟩ := mem_biUnion.mp hv
    obtain ⟨hS,hzs⟩ := mem_filter.mp hS
    obtain ⟨hT,hzt⟩ := mem_filter.mp hT
    obtain ⟨hc,hm⟩ := F.mem_candidates.mp hS
    obtain ⟨hc',hm'⟩ := F.mem_candidates.mp hT
    exact hr S T hc hm hzs hc' hm' hzt u hu v hv

end ArrayChowla.CentralLift.Scheme
end
end

-- Chowla.CentralLift.Move
/-! # Moving a cluster along a good edge

The movement conclusion retains the marked point, at least half the
input cardinality, and a genuine edge preimage for every retained point.
All geometric exceptions are determined before choosing the subgraph.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Clusters ArrayChowla.Lift
open scoped Classical
namespace ArrayChowla.CentralLift.Scheme
variable {α ι : Type*} (F : Scheme α ι) {E : Edges α} {p q r : ℕ} {C : ℝ}
variable {x y : α} {S : Finset (Pt α)}

variable [Fintype α]

lemma allowed_of_edge (he : F.Respects E) (hC : F.base ≤ C) (h : (p,q) ∈ E x y) :
    (x,y,p,q) ∈ F.allowed C :=
  F.mem_allowed.mpr ⟨(he.1 h).1,(he.1 h).2.1,F.D_mono (he.2 h) hC⟩

private def target (f : Pt α → α) (a : Pt α) : Pt α := (f a,a.2)
private def leg (f : Pt α → α) (a : Pt α) : Row α := (a.1,f a,a.2)

omit [Fintype α] in
private theorem leg_inj (f : Pt α → α) : Function.Injective (leg f) := by
  intro a b h
  exact Prod.ext (congrArg (fun z : Row α => z.1) h) (congrArg (fun z : Row α => z.2.2) h)

variable {f : Pt α → α}

omit [Fintype α] in
private theorem failed_of_missing (he : F.Respects E) (hC : F.base ≤ C)
    (hc : F.Cluster C S) (hf : ∀ a ∈ S, (p,q) ∈ E a.1 (f a))
    {a b : Pt α} (ha : a ∈ S) (hb : b ∈ S)
    (hbad : ¬F.D (F.grow C) (target f a) (target f b)) :
    F.Failed C p q (leg f a) (leg f b) :=
  ⟨F.D_mono (he.2 (hf a ha)) hC,F.D_mono (he.2 (hf b hb)) hC,
    hc.2 _ ha _ hb,hbad⟩

private theorem missing_first (he : F.Respects E) (hC : F.base ≤ C)
    (hc : F.Cluster C S) (hz : (x,r) ∈ S) (hxy : (p,q) ∈ E x y)
    (hf : ∀ a ∈ S, (p,q) ∈ E a.1 (f a)) :
    (missing S (fun a b => F.D (F.grow C) (target f a) (target f b)) (x,r)).card ≤
      (F.first C r (x,y,p,q)).card := by
  have heq : f (x,r) = y := (F.labelling he).target (hf _ hz) hxy
  apply card_le_card_of_injOn (leg f) _ (leg_inj f).injOn
  rintro ⟨u,s⟩ hu
  obtain ⟨hu,hbad⟩ := mem_filter.mp hu
  have hfail := F.failed_of_missing he hC hc hf hz hu hbad
  change F.Failed C p q (x,f (x,r),r) (u,f (u,s),s) at hfail
  rw [heq] at hfail
  exact F.mem_first.mpr ⟨hc.1 _ hu,hfail⟩

private theorem missing_second (he : F.Respects E) (hC : F.base ≤ C)
    (hc : F.Cluster C S) (hz : (x,r) ∈ S)
    (hf : ∀ a ∈ S, (p,q) ∈ E a.1 (f a)) (y : α) :
    (missingPairs S (fun a b => F.D (F.grow C) (target f a) (target f b))).card ≤
      (F.second C r (x,y,p,q)).card := by
  apply card_le_card_of_injOn (fun z => (leg f z.1,leg f z.2))
  · rintro ⟨⟨a,s⟩,b,t⟩ h
    obtain ⟨h,hbad⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    exact F.mem_second.mpr ⟨hc.1 _ ha, hc.1 _ hb, hc.2 _ hz _ ha,
      F.failed_of_missing he hC hc hf ha hb hbad⟩
  · intro a _ b _ h
    exact Prod.ext (leg_inj f (congrArg Prod.fst h)) (leg_inj f (congrArg Prod.snd h))

variable [DecidableEq α]

/-- The hypotheses on the source size give explicit finite versions of the
two negligible failure fractions and of the two-label requirement. -/
theorem move {k : ℕ} (he : F.Respects E) (hC : F.base ≤ C) (hs : F.Small (F.grow C))
    (hxy : (p,q) ∈ E x y) (hg : F.Good C r k (x,y,p,q))
    (hc : F.Cluster C S) (hz : (x,r) ∈ S)
    (hL : 2 * F.occupancy < S.card) (h₁ : 4*k ≤ S.card) (h₂ : 8*(F.P.card*k) ≤ S.card^2)
    (hmatch : ∀ a ∈ S, ∃ b, (p,q) ∈ E a.1 b) :
    ∃ T, F.Cluster (F.outer C) T ∧ (y,r) ∈ T ∧ S.card ≤ 2*T.card ∧
      ∀ v ∈ T, ∃ a, (a,v.2) ∈ S ∧ (p,q) ∈ E a v.1 := by
  have htotal (a : Pt α) : ∃ b, a ∈ S → (p,q) ∈ E a.1 b := by
    by_cases ha : a ∈ S
    · obtain ⟨b,hb⟩ := hmatch a ha
      exact ⟨b, fun _ => hb⟩
    exact ⟨y, fun h => (ha h).elim⟩
  let f := fun a => Classical.choose (htotal a)
  have hf (a) : a ∈ S → (p,q) ∈ E a.1 (f a) := Classical.choose_spec (htotal a)
  have hi : Set.InjOn (target f) (S : Set (Pt α)) := by
    intro a ha b hb hab
    have hfb : f a = f b := congrArg Prod.fst hab
    have he' := hf a ha
    rw [hfb] at he'
    have hlabel := congrArg Prod.snd hab
    exact Prod.ext ((F.labelling he).source he' (hf b hb)) hlabel
  have h₁' := (Nat.mul_le_mul_left 4
    ((F.missing_first he hC hc hz hxy hf).trans hg.1)).trans h₁
  have h₂' := (Nat.mul_le_mul_left 8
    ((F.missing_second he hC hc hz hf y).trans hg.2)).trans h₂
  obtain ⟨T,hT,hy,hsize,hpre⟩ := F.retain_image hs hc hz hL
    (target f) (fun _ _ => rfl) hi h₁' h₂'
  have hfix : target f (x,r) = (y,r) :=
    Prod.ext ((F.labelling he).target (hf _ hz) hxy) rfl
  rw [hfix] at hy
  refine ⟨T,hT,hy,hsize,?_⟩
  intro v hv
  obtain ⟨a,ha,rfl⟩ := hpre v hv
  exact ⟨a.1,ha,hf a ha⟩

/-- The exceptional set is uniform in the subgraph and in all choices of a
source cluster or of the target witnesses. -/
theorem move_except {k : ℕ} (he : F.Respects E) (hC : F.base ≤ C)
    (hs : F.Small (F.grow C)) (hxy : (p,q) ∈ E x y)
    (hg : (x,y,p,q) ∉ F.exceptional C r k)
    (hc : F.Cluster C S) (hz : (x,r) ∈ S)
    (hL : 2 * F.occupancy < S.card) (h₁ : 4*k ≤ S.card) (h₂ : 8*(F.P.card*k) ≤ S.card^2)
    (hmatch : ∀ a ∈ S, ∃ b, (p,q) ∈ E a.1 b) :
    ∃ T, F.Cluster (F.outer C) T ∧ (y,r) ∈ T ∧ S.card ≤ 2*T.card ∧
      ∀ v ∈ T, ∃ a, (a,v.2) ∈ S ∧ (p,q) ∈ E a v.1 := by
  have hgood : F.Good C r k (x,y,p,q) := by
    by_contra h
    exact hg (mem_filter.mpr ⟨F.allowed_of_edge he hC hxy,h⟩)
  exact F.move he hC hs hxy hgood hc hz hL h₁ h₂ hmatch

end ArrayChowla.CentralLift.Scheme
end
end
