import Conjectures.ArxivProblems.TriangularMinusOne.LocalAngle
import Conjectures.ArxivProblems.TriangularMinusOne.Oler

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 3 (Lemma 3.1 `weights`: `(eq:W2)`, `(eq:W3)`, plus subcomplex / failing-edge variants
for Lemma 4.1 `binary` and Section 9 exterior-patch summations) for the Erdős–Oler conjecture
proof, following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1).
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real Classical

/-! ### Face-edge incidence primitives and angle / weight functionals -/

/-- The 3 undirected edges of a triangle `f : Finset Pt`. -/
noncomputable def faceEdges (f : Finset Pt) : Finset (Sym2 Pt) :=
  f.offDiag.image (fun p => s(p.1, p.2))

lemma mem_faceEdges_iff {f : Finset Pt} {e : Sym2 Pt} :
    e ∈ faceEdges f ↔ ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ f := by
  induction e using Sym2.ind with
  | _ u v =>
    unfold faceEdges
    rw [Finset.mem_image]
    constructor
    · rintro ⟨⟨a, b⟩, hab, heq⟩
      rw [Finset.mem_offDiag] at hab
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨fun h => hab.2.2 h, fun w hw => by rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact hab.1; exact hab.2.1⟩
      · refine ⟨fun h => hab.2.2 h.symm, fun w hw => by rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl; exact hab.2.1; exact hab.1⟩
    · rintro ⟨hnd, hall⟩
      have huv : u ≠ v := fun h => hnd (by subst h; rfl)
      exact ⟨(u, v), Finset.mem_offDiag.mpr ⟨hall u (Sym2.mem_mk_left u v), hall v (Sym2.mem_mk_right u v), huv⟩, rfl⟩

lemma faceEdges_triple {a b c : Pt} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    faceEdges ({a, b, c} : Finset Pt) = {s(b, c), s(c, a), s(a, b)} := by
  ext e
  rw [mem_faceEdges_iff]
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hnd, hall⟩
      have huv : u ≠ v := fun h => hnd (by subst h; rfl)
      have hu := hall u (Sym2.mem_mk_left u v)
      have hv := hall v (Sym2.mem_mk_right u v)
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl huv
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr Sym2.eq_swap)
      · exact absurd rfl huv
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl Sym2.eq_swap
      · exact absurd rfl huv
    · rintro (h | h | h)
      · rw [h]; exact ⟨fun he => hbc he, fun w hw => by rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp⟩
      · rw [h]; exact ⟨fun he => hac he.symm, fun w hw => by rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp⟩
      · rw [h]; exact ⟨fun he => hab he, fun w hw => by rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> simp⟩

/-- Unique vertex of a 3-vertex face `f` opposite to an edge `e ∈ faceEdges f` (default `0`). -/
noncomputable def oppVertex (f : Finset Pt) (e : Sym2 Pt) : Pt :=
  if h : ∃ w : Pt, w ∈ f ∧ w ∉ e then h.choose else 0

lemma oppVertex_triple {a b c : Pt} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    oppVertex ({a, b, c} : Finset Pt) s(b, c) = a ∧
    oppVertex ({a, b, c} : Finset Pt) s(c, a) = b ∧
    oppVertex ({a, b, c} : Finset Pt) s(a, b) = c := by
  have haux : ∀ x y z : Pt, x ≠ y → x ≠ z → y ≠ z →
      oppVertex ({x, y, z} : Finset Pt) s(y, z) = x := by
    intro x y z hxy hxz _
    have hex : ∃ w : Pt, w ∈ ({x, y, z} : Finset Pt) ∧ w ∉ s(y, z) :=
      ⟨x, by simp, fun hm => by rw [Sym2.mem_iff] at hm; rcases hm with rfl | rfl <;> [exact hxy rfl; exact hxz rfl]⟩
    unfold oppVertex
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    set w := hex.choose
    have hmem : w ∈ ({x, y, z} : Finset Pt) := hex.choose_spec.1
    have hnot : w ∉ s(y, z) := hex.choose_spec.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2 | h3
    · exact h1
    · exfalso; exact hnot (h2 ▸ Sym2.mem_mk_left y z)
    · exfalso; exact hnot (h3 ▸ Sym2.mem_mk_right y z)
  have heq1 : ({a, b, c} : Finset Pt) = {b, c, a} := by ext w; simp; tauto
  have heq2 : ({a, b, c} : Finset Pt) = {c, a, b} := by ext w; simp; tauto
  exact ⟨haux a b c hab hac hbc,
         by rw [heq1]; exact haux b c a hbc hab.symm hac.symm,
         by rw [heq2]; exact haux c a b hac.symm hbc.symm hab⟩

/-- Interior angle (in degrees) of a triangle `f` opposite to edge `e = s(u, v)`. -/
noncomputable def oppAngle (f : Finset Pt) (e : Sym2 Pt) : ℝ :=
  e.lift ⟨fun u v => angleDeg u (oppVertex f s(u, v)) v,
    fun u v => by dsimp only; conv_lhs => rw [Sym2.eq_swap]; exact angleDeg_symm u _ v⟩

lemma oppAngle_triple {a b c : Pt} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    oppAngle ({a, b, c} : Finset Pt) s(b, c) = angleDeg b a c ∧
    oppAngle ({a, b, c} : Finset Pt) s(c, a) = angleDeg a b c ∧
    oppAngle ({a, b, c} : Finset Pt) s(a, b) = angleDeg a c b := by
  have ⟨h1, h2, h3⟩ := oppVertex_triple hab hac hbc
  refine ⟨?_, ?_, ?_⟩
  · unfold oppAngle; change angleDeg b (oppVertex {a, b, c} s(b, c)) c = _; rw [h1]
  · unfold oppAngle; change angleDeg c (oppVertex {a, b, c} s(c, a)) a = _; rw [h2, angleDeg_symm]
  · unfold oppAngle; change angleDeg a (oppVertex {a, b, c} s(a, b)) b = _; rw [h3]

/-- Interior angle (in degrees) of triangle `f` at vertex `v ∈ f`. -/
noncomputable def faceAngle (f : Finset Pt) (v : Pt) : ℝ :=
  if h : ∃ u w : Pt, u ≠ w ∧ f.erase v = {u, w} then
    angleDeg h.choose v h.choose_spec.choose
  else 0

lemma faceAngle_triple {a b c : Pt} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    faceAngle ({a, b, c} : Finset Pt) a = angleDeg b a c ∧
    faceAngle ({a, b, c} : Finset Pt) b = angleDeg a b c ∧
    faceAngle ({a, b, c} : Finset Pt) c = angleDeg a c b := by
  have haux : ∀ x y z : Pt, x ≠ y → x ≠ z → y ≠ z →
      faceAngle ({x, y, z} : Finset Pt) x = angleDeg y x z := by
    intro x y z hxy hxz hyz
    have her : ({x, y, z} : Finset Pt).erase x = {y, z} := by
      ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl⟩
        · exact absurd rfl hne
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨hxy.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨hxz.symm, Or.inr (Or.inr rfl)⟩
    have hex : ∃ u w : Pt, u ≠ w ∧ ({x, y, z} : Finset Pt).erase x = {u, w} := ⟨y, z, hyz, her⟩
    unfold faceAngle
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    set u := hex.choose
    set w := hex.choose_spec.choose
    have hne : u ≠ w := hex.choose_spec.choose_spec.1
    have heq : ({u, w} : Finset Pt) = {y, z} := hex.choose_spec.choose_spec.2.symm.trans her
    have h1 : u ∈ ({y, z} : Finset Pt) := by rw [← heq]; simp
    have h2 : w ∈ ({y, z} : Finset Pt) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    change angleDeg u x w = angleDeg y x z
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, h2]
    · rw [h1, h2, angleDeg_symm]
    · exact absurd (h1.trans h2.symm) hne
  have heq1 : ({a, b, c} : Finset Pt) = {b, a, c} := by ext w; simp; tauto
  have heq2 : ({a, b, c} : Finset Pt) = {c, a, b} := by ext w; simp; tauto
  exact ⟨haux a b c hab hac hbc,
         by rw [heq1]; exact haux b a c hab.symm hbc hac,
         by rw [heq2]; exact haux c a b hac.symm hbc.symm hab⟩

/-- Weighted angle deficit `Q_f = ∑_{v ∈ f} wt(v) * (60 - θ_v)` on a triangle `f`. -/
noncomputable def faceQ (wt : Pt → ℝ) (f : Finset Pt) : ℝ :=
  ∑ v ∈ f, wt v * (60 - faceAngle f v)

/-- Edge-weight discrepancy `q_{f, e} = a_i + a_j - 2 a_k = (∑_{v ∈ f} a_v) - 3 a_k`. -/
noncomputable def faceEdgeQ (wt : Pt → ℝ) (f : Finset Pt) (e : Sym2 Pt) : ℝ :=
  (∑ v ∈ f, wt v) - 3 * wt (oppVertex f e)

/-- The H-correction `(1 - (q_{f, e})_+) * H(|e|^2)` on edge `e` of face `f`. -/
noncomputable def faceEdgeH (wt : Pt → ℝ) (f : Finset Pt) (e : Sym2 Pt) : ℝ :=
  (1 - max 0 (faceEdgeQ wt f e)) * Hfun ((edgeLen e) ^ 2)

/-- The p-correction `p(|e|^2, θ_{f, e})` on edge `e` of face `f`. -/
noncomputable def faceEdgeP (f : Finset Pt) (e : Sym2 Pt) : ℝ :=
  pFun ((edgeLen e) ^ 2) (oppAngle f e)

lemma faceEdgeQ_triple (wt : Pt → ℝ) {a b c : Pt} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    faceEdgeQ wt ({a, b, c} : Finset Pt) s(b, c) = wt b + wt c - 2 * wt a ∧
    faceEdgeQ wt ({a, b, c} : Finset Pt) s(c, a) = wt c + wt a - 2 * wt b ∧
    faceEdgeQ wt ({a, b, c} : Finset Pt) s(a, b) = wt a + wt b - 2 * wt c := by
  have ⟨h1, h2, h3⟩ := oppVertex_triple hab hac hbc
  have hsum : ∑ v ∈ ({a, b, c} : Finset Pt), wt v = wt a + wt b + wt c := by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]; ring
  unfold faceEdgeQ; rw [hsum, h1, h2, h3]
  exact ⟨by ring, by ring, by ring⟩

lemma faceQ_triple (wt : Pt → ℝ) {a b c : Pt} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    faceQ wt ({a, b, c} : Finset Pt) =
      wt a * (60 - angleDeg b a c) + wt b * (60 - angleDeg a b c) + wt c * (60 - angleDeg a c b) := by
  have ⟨h1, h2, h3⟩ := faceAngle_triple hab hac hbc
  unfold faceQ
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]), Finset.sum_singleton, h1, h2, h3]
  ring

/-- Helper: distinctness of the 3 edges of a triangle. -/
lemma tri_edges_ne {a b c : Pt} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    s(b, c) ≠ s(c, a) ∧ s(b, c) ≠ s(a, b) ∧ s(c, a) ≠ s(a, b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hbc h; exact hab h.symm]
  · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hab h.symm; exact hac h.symm]
  · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hac h.symm; exact hbc h.symm]

/-- Helper: angle bounds and obtuse cosine-rule lower bound for any triangle with sides `≥ 1` and `R < 1`. -/
lemma tri_angles_of_circumradius_lt_one {a b c : Pt} (harea : cross2 a b c ≠ 0)
    (hbc : 1 ≤ dist b c) (hca : 1 ≤ dist c a) (hab : 1 ≤ dist a b)
    (hR : circumradius a b c < 1) :
    (30 < angleDeg b a c ∧ angleDeg b a c < 120) ∧
    (30 < angleDeg a b c ∧ angleDeg a b c < 120) ∧
    (30 < angleDeg a c b ∧ angleDeg a c b < 120) ∧
    (90 < angleDeg b a c → 2 + 2 * sind (angleDeg b a c - 90) ≤ (dist b c) ^ 2) ∧
    (90 < angleDeg a b c → 2 + 2 * sind (angleDeg a b c - 90) ≤ (dist c a) ^ 2) ∧
    (90 < angleDeg a c b → 2 + 2 * sind (angleDeg a c b - 90) ≤ (dist a b) ^ 2) := by
  have hR_pos : 0 < circumradius a b c := by
    unfold circumradius triArea
    have h1 : 0 < dist a b := by linarith
    have h2 : 0 < dist b c := by linarith
    have h3 : 0 < dist c a := by linarith
    have h4 : 0 < |cross2 a b c| := abs_pos.mpr harea
    positivity
  have hsum := angleDeg_sum_eq_180 harea
  have hgt30 : ∀ x y z : Pt, cross2 x y z ≠ 0 → 1 ≤ dist x z → circumradius x y z < 1 →
      30 < angleDeg x y z := by
    intro x y z hcr hxz hR'
    have hls := law_of_sines hcr
    have hsin_gt : 1 / 2 < sind (angleDeg x y z) := by
      have hpos : 0 < sind (angleDeg x y z) := by
        have hR'p : 0 < circumradius x y z := by
          unfold circumradius triArea
          have hxy : x ≠ y := fun h => hcr (by subst h; unfold cross2; ring)
          have hyz : y ≠ z := fun h => hcr (by subst h; unfold cross2; ring)
          have h1 := dist_pos.mpr hxy; have h2 := dist_pos.mpr hyz
          have h3 : 0 < dist z x := by rw [dist_comm]; linarith
          have h4 : 0 < |cross2 x y z| := abs_pos.mpr hcr
          positivity
        nlinarith [hls, hxz, hR'p]
      nlinarith [hls, hxz, hR']
    by_contra hle; push Not at hle
    have h0 : 0 ≤ angleDeg x y z := by
      unfold angleDeg; exact div_nonneg (mul_nonneg (Real.arccos_nonneg _) (by norm_num)) (le_of_lt Real.pi_pos)
    have hsm : sind (angleDeg x y z) ≤ sind 30 := by
      unfold sind; exact sin_monotone_Icc (by linarith [deg_nonneg h0, Real.pi_pos])
        (deg_le_pi_div_two (by norm_num)) (by unfold deg; nlinarith [Real.pi_pos])
    have h30 : sind 30 = 1 / 2 := by
      unfold sind deg; rw [show (30 : ℝ) * Real.pi / 180 = Real.pi / 6 by ring, Real.sin_pi_div_six]
    linarith
  have hcr_bac : cross2 b a c ≠ 0 := fun h => harea (by unfold cross2 at h ⊢; linarith)
  have hcr_acb : cross2 a c b ≠ 0 := fun h => harea (by unfold cross2 at h ⊢; linarith)
  have hR_bac : circumradius b a c = circumradius a b c := by
    unfold circumradius triArea
    have h1 : |cross2 b a c| = |cross2 a b c| := by rw [show cross2 b a c = -cross2 a b c by unfold cross2; ring, abs_neg]
    rw [h1, dist_comm b a, dist_comm a c, dist_comm c b]; ring
  have hR_acb : circumradius a c b = circumradius a b c := by
    unfold circumradius triArea
    have h1 : |cross2 a c b| = |cross2 a b c| := by rw [show cross2 a c b = -cross2 a b c by unfold cross2; ring, abs_neg]
    rw [h1, dist_comm a c, dist_comm c b, dist_comm b a]; ring
  have hα30 : 30 < angleDeg b a c := hgt30 b a c hcr_bac hbc (hR_bac ▸ hR)
  have hβ30 : 30 < angleDeg a b c := hgt30 a b c harea (by rw [dist_comm]; exact hca) hR
  have hγ30 : 30 < angleDeg a c b := hgt30 a c b hcr_acb hab (hR_acb ▸ hR)
  have hobt : ∀ x y z : Pt, 1 ≤ dist y x → 1 ≤ dist y z → 90 < angleDeg x y z → angleDeg x y z ≤ 180 →
      2 + 2 * sind (angleDeg x y z - 90) ≤ (dist x z) ^ 2 := by
    intro x y z hyx hyz h90 h180
    have hdot := two_dotAt_eq x y z
    have hcos : dotAt x y z = dist y x * dist y z * cosd (angleDeg x y z) := by
      have hxy : x ≠ y := fun h => by subst h; rw [dist_self] at hyx; linarith
      have hzy : z ≠ y := fun h => by subst h; rw [dist_self] at hyz; linarith
      have hne : dist y x * dist y z ≠ 0 := by nlinarith
      rw [cosd_angleDeg hxy hzy]
      field_simp [hne]
    have hcs_neg : cosd (angleDeg x y z) = -sind (angleDeg x y z - 90) := by
      unfold cosd sind deg
      rw [show angleDeg x y z * Real.pi / 180 = (angleDeg x y z - 90) * Real.pi / 180 + Real.pi / 2 by ring,
          Real.cos_add_pi_div_two]
    have hs_nn : 0 ≤ sind (angleDeg x y z - 90) := by
      unfold sind deg
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by have := Real.pi_pos; nlinarith) (by have := Real.pi_pos; nlinarith)
    have hsq_xz : distSq x z = (dist x z) ^ 2 := distSq_eq_dist_sq x z
    have hsq_yx : distSq y x = (dist y x) ^ 2 := distSq_eq_dist_sq y x
    have hsq_yz : distSq y z = (dist y z) ^ 2 := distSq_eq_dist_sq y z
    have hprod1 : 1 ≤ dist y x * dist y z := by nlinarith
    have hsum2 : 2 ≤ (dist y x) ^ 2 + (dist y z) ^ 2 := by nlinarith
    rw [← hsq_xz]; nlinarith [hdot, hcos, hcs_neg, hsq_yx, hsq_yz, hs_nn, hprod1, hsum2]
  refine ⟨⟨hα30, by linarith⟩, ⟨hβ30, by linarith⟩, ⟨hγ30, by linarith⟩,
    fun h => hobt b a c hab (by rw [dist_comm]; exact hca) h (by linarith),
    fun h => hobt a b c (by rw [dist_comm]; exact hab) hbc h (by linarith) |> fun r => by rwa [dist_comm a c] at r,
    fun h => hobt a c b hca (by rw [dist_comm]; exact hbc) h (by linarith)⟩

/-- Finset-indexed form of Lemma 3.2 (`facebound`): for any face `f = {a, b, c}` with all sides `≥ 1`,
`circumradius < 1`, and `∀ e ∈ faceEdges f, faceEdgeQ wt f e ≤ 2`:
`faceQ wt f + ∑ e ∈ faceEdges f, (faceEdgeH wt f e + faceEdgeP f e) ≤ 100 * (faceNormArea f - 1)`. -/
lemma facebound_finset {wt : Pt → ℝ} {a b c : Pt} (harea : cross2 a b c ≠ 0)
    (hbc : 1 ≤ dist b c) (hca : 1 ≤ dist c a) (hab : 1 ≤ dist a b)
    (hR : circumradius a b c < 1)
    (hq : ∀ e ∈ faceEdges ({a, b, c} : Finset Pt), faceEdgeQ wt ({a, b, c} : Finset Pt) e ≤ 2) :
    faceQ wt ({a, b, c} : Finset Pt) +
      ∑ e ∈ faceEdges ({a, b, c} : Finset Pt),
        (faceEdgeH wt ({a, b, c} : Finset Pt) e + faceEdgeP ({a, b, c} : Finset Pt) e) ≤
      100 * (faceNormArea ({a, b, c} : Finset Pt) - 1) := by
  have hab_ne : a ≠ b := fun h => harea (by subst h; unfold cross2; ring)
  have hac_ne : a ≠ c := fun h => harea (by subst h; unfold cross2; ring)
  have hbc_ne : b ≠ c := fun h => harea (by subst h; unfold cross2; ring)
  have hfe := faceEdges_triple hab_ne hac_ne hbc_ne
  have ⟨hq1, hq2, hq3⟩ := faceEdgeQ_triple wt hab_ne hac_ne hbc_ne
  have ⟨ha1, ha2, ha3⟩ := oppAngle_triple hab_ne hac_ne hbc_ne
  have ⟨hne1, hne2, hne3⟩ := tri_edges_ne hab_ne hac_ne hbc_ne
  have hq0' : wt b + wt c - 2 * wt a ≤ 2 := by
    rw [← hq1]; exact hq s(b, c) (by rw [hfe]; simp)
  have hq1' : wt c + wt a - 2 * wt b ≤ 2 := by
    rw [← hq2]; exact hq s(c, a) (by rw [hfe]; simp)
  have hq2' : wt a + wt b - 2 * wt c ≤ 2 := by
    rw [← hq3]; exact hq s(a, b) (by rw [hfe]; simp)
  have hfb := facebound_geom harea hbc hca hab hR hq0' hq1' hq2'
  dsimp only at hfb
  rw [distSq_eq_dist_sq b c, distSq_eq_dist_sq c a, distSq_eq_dist_sq a b] at hfb
  rw [faceQ_triple wt hab_ne hac_ne hbc_ne, faceNormArea_triple hab_ne hac_ne hbc_ne, hfe,
      Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]), Finset.sum_singleton]
  unfold faceEdgeH faceEdgeP
  rw [hq1, hq2, hq3, ha1, ha2, ha3, edgeLen_mk, edgeLen_mk, edgeLen_mk]
  linarith

/-! ### Master subcomplex summation (covers Lemma 3.1, Lemma 4.1, and Section 9 patches!) -/

private lemma incFace_third_vertex {V : Finset Pt} (K : PlanarComplex V) {u v : Pt} (huv : u ≠ v)
    {f : Finset Pt} (hf : f ∈ incFaces K s(u, v)) :
    ∃ c : Pt, u ≠ c ∧ v ≠ c ∧ f = {u, v, c} ∧ cross2 u v c ≠ 0 := by
  rw [incFaces, Finset.mem_filter] at hf
  have hu : u ∈ f := hf.2 u (Sym2.mem_mk_left u v)
  have hv : v ∈ f := hf.2 v (Sym2.mem_mk_right u v)
  have hc3 := K.faces_card f hf.1
  have hrem : (f \ ({u, v} : Finset Pt)).card = 1 := by
    have hsub : ({u, v} : Finset Pt) ⊆ f := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair huv]; omega
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrem
  have hc_mem : c ∈ f \ ({u, v} : Finset Pt) := by rw [hc_eq]; simp
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc_mem
  have hfeq : f = {u, v, c} := by
    ext x; constructor
    · intro hx
      by_cases hxu : x = u
      · subst hxu; simp
      · by_cases hxv : x = v
        · subst hxv; simp
        · have : x ∈ f \ ({u, v} : Finset Pt) := Finset.mem_sdiff.mpr ⟨hx, by simp [hxu, hxv]⟩
          rw [hc_eq, Finset.mem_singleton] at this; subst this; simp
    · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hu
      · exact hv
      · exact hc_mem.1
  have hcr := K.faces_nondeg u v c (hfeq ▸ hf.1) huv (Ne.symm hc_mem.2.1) (Ne.symm hc_mem.2.2)
  exact ⟨c, Ne.symm hc_mem.2.1, Ne.symm hc_mem.2.2, hfeq, hcr⟩

/-- Master subcomplex edge-reindexing inequality: for any `PlanarComplex V` and face subset
`F₀ ⊆ K.faces` where every face in `F₀` has sides `≥ 1` and `circumradius < 1`, every interior
edge shared by two faces of `F₀` has opposite angles summing to `≤ 180`, and `wt` satisfies the
face test `faceEdgeQ wt f e ≤ 2` on `F₀`:
`∑ f ∈ F₀, faceQ wt f + ∑_{e ∈ E_int(F₀)} (2 - (q₁)_+ - (q₂)_+) H(|e|^2) + ∑_{e ∈ E_cut(F₀)} (H_e + p_e) ≤ 100 * (∑ f ∈ F₀, (B_f - 1) + ∑_{e ∈ E_bdry(F₀)} (|e| - 1))`. -/
theorem weighted_angle_subcomplex {V : Finset Pt} (K : PlanarComplex V) (F₀ : Finset (Finset Pt))
    (hF₀ : F₀ ⊆ K.faces)
    (hsep : Set.Pairwise (V : Set Pt) (fun x y => 1 ≤ dist x y))
    (hR : ∀ a b c : Pt, ({a, b, c} : Finset Pt) ∈ F₀ → a ≠ b → a ≠ c → b ≠ c →
      circumradius a b c < 1)
    (hdel : ∀ a b c d : Pt, ({a, b, c} : Finset Pt) ∈ F₀ → ({a, b, d} : Finset Pt) ∈ F₀ →
      ({a, b, c} : Finset Pt) ≠ {a, b, d} → a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d →
      angleDeg a c b + angleDeg a d b ≤ 180)
    (wt : Pt → ℝ)
    (hq_face : ∀ f ∈ F₀, ∀ e ∈ faceEdges f, faceEdgeQ wt f e ≤ 2)
    (B_bdry : Finset (Sym2 Pt))
    (hB_sub : ∀ e ∈ B_bdry, (F₀.filter (fun f => e ∈ faceEdges f)).card = 1) :
    let E_F₀ := K.edges.filter (fun e => 0 < (F₀.filter (fun f => e ∈ faceEdges f)).card)
    let E_int := E_F₀.filter (fun e => (F₀.filter (fun f => e ∈ faceEdges f)).card = 2)
    let E_cut := (E_F₀.filter (fun e => (F₀.filter (fun f => e ∈ faceEdges f)).card = 1)) \ B_bdry
    (∑ f ∈ F₀, faceQ wt f) +
      (∑ e ∈ E_int, ∑ f ∈ F₀.filter (fun f => e ∈ faceEdges f), faceEdgeH wt f e) +
      (∑ e ∈ E_cut, ∑ f ∈ F₀.filter (fun f => e ∈ faceEdges f), (faceEdgeH wt f e + faceEdgeP f e)) ≤
      100 * ((∑ f ∈ F₀, (faceNormArea f - 1)) + ∑ e ∈ E_F₀ ∩ B_bdry, (edgeLen e - 1)) := by
  dsimp only
  set inc₀ : Sym2 Pt → Finset (Finset Pt) := fun e => F₀.filter (fun f => e ∈ faceEdges f)
  set E_F₀ := K.edges.filter (fun e => 0 < (inc₀ e).card)
  set E_int := E_F₀.filter (fun e => (inc₀ e).card = 2)
  set E_one := E_F₀.filter (fun e => (inc₀ e).card = 1)
  set E_cut := E_one \ B_bdry
  -- Step 1: Sum `facebound_finset` over all `f ∈ F₀`:
  have hsum_faces : (∑ f ∈ F₀, faceQ wt f) +
      ∑ f ∈ F₀, ∑ e ∈ faceEdges f, (faceEdgeH wt f e + faceEdgeP f e) ≤
      100 * ∑ f ∈ F₀, (faceNormArea f - 1) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun f hf => ?_
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (K.faces_card f (hF₀ hf))
    have harea := K.faces_nondeg a b c (hF₀ hf) hab hac hbc
    have haV : a ∈ V := K.faces_sub _ (hF₀ hf) (by simp)
    have hbV : b ∈ V := K.faces_sub _ (hF₀ hf) (by simp)
    have hcV : c ∈ V := K.faces_sub _ (hF₀ hf) (by simp)
    exact facebound_finset harea (hsep hbV hcV hbc) (hsep hcV haV hac.symm) (hsep haV hbV hab)
      (hR a b c hf hab hac hbc) (hq_face _ hf)
  -- Step 2: Reindex `∑ f ∈ F₀, ∑ e ∈ faceEdges f, G f e = ∑ e ∈ E_F₀, ∑ f ∈ inc₀ e, G f e`!
  have hface_sub_E : ∀ f ∈ F₀, faceEdges f ⊆ E_F₀ := by
    intro f hf e he
    have ⟨hnd, hall⟩ := mem_faceEdges_iff.mp he
    have heK : e ∈ K.edges := by
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := fun h => hnd (by subst h; rfl)
        exact K.faces_edges f (hF₀ hf) u (hall u (Sym2.mem_mk_left u v)) v (hall v (Sym2.mem_mk_right u v)) huv
    exact Finset.mem_filter.mpr ⟨heK, Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, he⟩⟩⟩
  have hreindex : ∑ f ∈ F₀, ∑ e ∈ faceEdges f, (faceEdgeH wt f e + faceEdgeP f e) =
      ∑ e ∈ E_F₀, ∑ f ∈ inc₀ e, (faceEdgeH wt f e + faceEdgeP f e) := by
    calc ∑ f ∈ F₀, ∑ e ∈ faceEdges f, (faceEdgeH wt f e + faceEdgeP f e)
        = ∑ f ∈ F₀, ∑ e ∈ E_F₀, (if e ∈ faceEdges f then faceEdgeH wt f e + faceEdgeP f e else 0) := by
          refine Finset.sum_congr rfl fun f hf => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hface_sub_E f hf)]
      _ = ∑ e ∈ E_F₀, ∑ f ∈ F₀, (if e ∈ faceEdges f then faceEdgeH wt f e + faceEdgeP f e else 0) :=
          Finset.sum_comm
      _ = ∑ e ∈ E_F₀, ∑ f ∈ inc₀ e, (faceEdgeH wt f e + faceEdgeP f e) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← Finset.sum_filter]
  -- Step 3: Partition `E_F₀ = E_int ∪ E_cut ∪ (E_F₀ ∩ B_bdry)`!
  have hinc_le2 : ∀ e ∈ E_F₀, (inc₀ e).card = 1 ∨ (inc₀ e).card = 2 := by
    intro e he
    have hpos : 0 < (inc₀ e).card := (Finset.mem_filter.mp he).2
    have hsub_inc : inc₀ e ⊆ incFaces K e := by
      intro f hf
      rw [Finset.mem_filter] at hf
      exact Finset.mem_filter.mpr ⟨hF₀ hf.1, (mem_faceEdges_iff.mp hf.2).2⟩
    have hle2 : (inc₀ e).card ≤ 2 := le_trans (Finset.card_le_card hsub_inc) (edgeInc_le_two K (Finset.mem_filter.mp he).1)
    omega
  have hE_part : ∑ e ∈ E_F₀, ∑ f ∈ inc₀ e, (faceEdgeH wt f e + faceEdgeP f e) =
      (∑ e ∈ E_int, ∑ f ∈ inc₀ e, (faceEdgeH wt f e + faceEdgeP f e)) +
      (∑ e ∈ E_cut, ∑ f ∈ inc₀ e, (faceEdgeH wt f e + faceEdgeP f e)) +
      (∑ e ∈ E_F₀ ∩ B_bdry, ∑ f ∈ inc₀ e, (faceEdgeH wt f e + faceEdgeP f e)) := by
    have hdisj1 : Disjoint E_int E_one :=
      Finset.disjoint_filter.mpr fun _ _ h2 h1 => by omega
    have hunion1 : E_int ∪ E_one = E_F₀ := by
      ext e; simp only [E_int, E_one, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases hinc_le2 e h with h1 | h2
        · exact Or.inr ⟨h, h1⟩
        · exact Or.inl ⟨h, h2⟩
    have hsub_B : E_F₀ ∩ B_bdry ⊆ E_one := by
      intro e he
      rw [Finset.mem_inter] at he
      exact Finset.mem_filter.mpr ⟨he.1, hB_sub e he.2⟩
    have hdisj2 : Disjoint E_cut (E_F₀ ∩ B_bdry) :=
      Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    have hunion2 : E_cut ∪ (E_F₀ ∩ B_bdry) = E_one := by
      ext e; simp only [E_cut, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
        · exact h1
        · exact Finset.mem_filter.mpr ⟨h1, hB_sub e h2⟩
      · intro he
        by_cases hB : e ∈ B_bdry
        · exact Or.inr ⟨(Finset.mem_filter.mp he).1, hB⟩
        · exact Or.inl ⟨he, hB⟩
    conv_lhs => rw [← hunion1, Finset.sum_union hdisj1, ← hunion2, Finset.sum_union hdisj2]
    ring
  -- Step 4: On every interior edge `e ∈ E_int`, `∑_{f ∈ inc₀ e} faceEdgeP f e ≥ 0`!
  have hint_P_nn : 0 ≤ ∑ e ∈ E_int, ∑ f ∈ inc₀ e, faceEdgeP f e := by
    apply Finset.sum_nonneg; intro e he
    have heK : e ∈ K.edges := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
    have h2 : (inc₀ e).card = 2 := (Finset.mem_filter.mp he).2
    obtain ⟨f₁, f₂, hf12, hpair⟩ := Finset.card_eq_two.mp h2
    rw [hpair, Finset.sum_pair hf12]
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := fun h => K.edges_nodiag s(u, v) heK (by subst h; rfl)
      have extract_third : ∀ f : Finset Pt, f ∈ inc₀ s(u, v) →
          ∃ w : Pt, f = {u, v, w} ∧ u ≠ w ∧ v ≠ w ∧ f ∈ F₀ := by
        intro f hf
        have hf0 := (Finset.mem_filter.mp hf).1
        have hfe := (Finset.mem_filter.mp hf).2
        have hfin : f ∈ incFaces K s(u, v) := Finset.mem_filter.mpr ⟨hF₀ hf0, (mem_faceEdges_iff.mp hfe).2⟩
        obtain ⟨w, huw, hvw, hfeq, _⟩ := incFace_third_vertex K huv hfin
        exact ⟨w, hfeq, huw, hvw, hf0⟩
      obtain ⟨c, rfl, huc, hvc, hcF⟩ := extract_third f₁ (by rw [hpair]; simp)
      obtain ⟨d, rfl, hud, hvd, hdF⟩ := extract_third f₂ (by rw [hpair]; simp)
      have hcr1 := K.faces_nondeg u v c (hF₀ hcF) huv huc hvc
      have hcr2 := K.faces_nondeg u v d (hF₀ hdF) huv hud hvd
      have huV : u ∈ V := K.faces_sub _ (hF₀ hcF) (by simp)
      have hvV : v ∈ V := K.faces_sub _ (hF₀ hcF) (by simp)
      have hcV : c ∈ V := K.faces_sub _ (hF₀ hcF) (by simp)
      have hdV : d ∈ V := K.faces_sub _ (hF₀ hdF) (by simp)
      have ht1 := tri_angles_of_circumradius_lt_one hcr1 (hsep hvV hcV hvc) (hsep hcV huV huc.symm) (hsep huV hvV huv)
        (hR u v c hcF huv huc hvc)
      have ht2 := tri_angles_of_circumradius_lt_one hcr2 (hsep hvV hdV hvd) (hsep hdV huV hud.symm) (hsep huV hvV huv)
        (hR u v d hdF huv hud hvd)
      have hsum_del := hdel u v c d hcF hdF hf12 huv huc hvc hud hvd
      unfold faceEdgeP
      rw [(oppAngle_triple huv huc hvc).2.2, (oppAngle_triple huv hud hvd).2.2, edgeLen_mk]
      exact pFun_pair_nonneg hsum_del (le_of_lt ht1.2.2.1.1) (le_of_lt ht2.2.2.1.1)
        (le_of_lt ht1.2.2.1.2) (le_of_lt ht2.2.2.1.2) ht1.2.2.2.2.2 ht2.2.2.2.2.2
  -- Step 5: On every boundary edge `e ∈ E_F₀ ∩ B_bdry`, `∑_{f ∈ inc₀ e} (H_e + p_e) ≥ -100 * (|e| - 1)`!
  have hbdry_ge : -(100 * ∑ e ∈ E_F₀ ∩ B_bdry, (edgeLen e - 1)) ≤
      ∑ e ∈ E_F₀ ∩ B_bdry, ∑ f ∈ inc₀ e, (faceEdgeH wt f e + faceEdgeP f e) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun e he => ?_
    have heK : e ∈ K.edges := (Finset.mem_filter.mp (Finset.mem_inter.mp he).1).1
    have h1 : (inc₀ e).card = 1 := hB_sub e (Finset.mem_inter.mp he).2
    obtain ⟨f, hf_eq⟩ := Finset.card_eq_one.mp h1
    rw [hf_eq, Finset.sum_singleton]
    have hf_in : f ∈ inc₀ e := by rw [hf_eq]; simp
    have hf0 : f ∈ F₀ := (Finset.mem_filter.mp hf_in).1
    have hfe : e ∈ faceEdges f := (Finset.mem_filter.mp hf_in).2
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := fun h => K.edges_nodiag s(u, v) heK (by subst h; rfl)
      have hfin : f ∈ incFaces K s(u, v) := Finset.mem_filter.mpr ⟨hF₀ hf0, (mem_faceEdges_iff.mp hfe).2⟩
      obtain ⟨c, huc, hvc, rfl, hcr⟩ := incFace_third_vertex K huv hfin
      have huV : u ∈ V := K.faces_sub _ (hF₀ hf0) (by simp)
      have hvV : v ∈ V := K.faces_sub _ (hF₀ hf0) (by simp)
      have hcV : c ∈ V := K.faces_sub _ (hF₀ hf0) (by simp)
      have huv1 : 1 ≤ dist u v := hsep huV hvV huv
      have hsq1 : 1 ≤ (dist u v) ^ 2 := by nlinarith
      have ht := tri_angles_of_circumradius_lt_one hcr (hsep hvV hcV hvc) (hsep hcV huV huc.symm) huv1
        (hR u v c hf0 huv huc hvc)
      have hq_le2 : faceEdgeQ wt ({u, v, c} : Finset Pt) s(u, v) ≤ 2 := hq_face _ hf0 s(u, v) hfe
      have hH_nn : 0 ≤ Hfun ((dist u v) ^ 2) := Hfun_nonneg hsq1
      have hH_ge : -Hfun ((dist u v) ^ 2) ≤ faceEdgeH wt ({u, v, c} : Finset Pt) s(u, v) := by
        unfold faceEdgeH; rw [edgeLen_mk]
        have hm : max 0 (faceEdgeQ wt ({u, v, c} : Finset Pt) s(u, v)) ≤ 2 := max_le (by norm_num) hq_le2
        nlinarith
      have hP_ge : -(45 * min 1 (max 0 ((dist u v) ^ 2 - 2))) ≤ faceEdgeP ({u, v, c} : Finset Pt) s(u, v) := by
        unfold faceEdgeP; rw [(oppAngle_triple huv huc hvc).2.2, edgeLen_mk]
        have habs := abs_pFun_le (le_of_lt ht.2.2.1.1) (le_of_lt ht.2.2.1.2) ht.2.2.2.2.2
        linarith [(abs_le.mp habs).1]
      have hbl := boundary_loss_le hsq1
      rw [Real.sqrt_sq (by linarith : 0 ≤ dist u v)] at hbl
      rw [edgeLen_mk]; linarith
  -- Combine Steps 1–5:
  have hint_split : ∑ e ∈ E_int, ∑ f ∈ inc₀ e, (faceEdgeH wt f e + faceEdgeP f e) =
      (∑ e ∈ E_int, ∑ f ∈ inc₀ e, faceEdgeH wt f e) + ∑ e ∈ E_int, ∑ f ∈ inc₀ e, faceEdgeP f e := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_add_distrib
  linarith

/-- Helper: on an interior edge `e = s(u, v)` with two faces `{u, v, c}` and `{u, v, d}`,
if `wt u + wt v - wt c - wt d ≤ 1`, then the sum of the two `faceEdgeH` terms is `≥ 0`! -/
lemma pair_faceEdgeH_nonneg {wt : Pt → ℝ} {u v c d : Pt}
    (huv : u ≠ v) (huc : u ≠ c) (hvc : v ≠ c) (hud : u ≠ d) (hvd : v ≠ d)
    (huv1 : 1 ≤ dist u v)
    (hqc : wt u + wt v - 2 * wt c ≤ 2) (hqd : wt u + wt v - 2 * wt d ≤ 2)
    (hedge : wt u + wt v - wt c - wt d ≤ 1) :
    0 ≤ faceEdgeH wt ({u, v, c} : Finset Pt) s(u, v) +
        faceEdgeH wt ({u, v, d} : Finset Pt) s(u, v) := by
  unfold faceEdgeH
  rw [(faceEdgeQ_triple wt huv huc hvc).2.2, (faceEdgeQ_triple wt huv hud hvd).2.2, edgeLen_mk]
  have hH := Hfun_nonneg (show 1 ≤ (dist u v) ^ 2 by nlinarith)
  have hsum : max 0 (wt u + wt v - 2 * wt c) + max 0 (wt u + wt v - 2 * wt d) ≤ 2 := by
    rcases le_total 0 (wt u + wt v - 2 * wt c) with h1 | h1 <;>
      rcases le_total 0 (wt u + wt v - 2 * wt d) with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2]; linarith
    · rw [max_eq_right h1, max_eq_left h2]; linarith
    · rw [max_eq_left h1, max_eq_right h2]; linarith
    · rw [max_eq_left h1, max_eq_left h2]; norm_num
  nlinarith

/-- Helper: on ANY interior edge `e = s(u, v)` whose faces satisfy the face test `q₁, q₂ ≤ 2`,
even if the edge test fails, the sum of the two `faceEdgeH` terms is at least `-30`! -/
lemma pair_faceEdgeH_ge_neg30 {wt : Pt → ℝ} {u v c d : Pt}
    (huv : u ≠ v) (huc : u ≠ c) (hvc : v ≠ c) (hud : u ≠ d) (hvd : v ≠ d)
    (huv1 : 1 ≤ dist u v)
    (hqc : wt u + wt v - 2 * wt c ≤ 2) (hqd : wt u + wt v - 2 * wt d ≤ 2) :
    -(30 : ℝ) ≤ faceEdgeH wt ({u, v, c} : Finset Pt) s(u, v) +
        faceEdgeH wt ({u, v, d} : Finset Pt) s(u, v) := by
  unfold faceEdgeH
  rw [(faceEdgeQ_triple wt huv huc hvc).2.2, (faceEdgeQ_triple wt huv hud hvd).2.2, edgeLen_mk]
  have hH0 := Hfun_nonneg (show 1 ≤ (dist u v) ^ 2 by nlinarith)
  have hH15 := Hfun_le_15 ((dist u v) ^ 2)
  have h1 : max 0 (wt u + wt v - 2 * wt c) ≤ 2 := max_le (by norm_num) hqc
  have h2 : max 0 (wt u + wt v - 2 * wt d) ≤ 2 := max_le (by norm_num) hqd
  nlinarith

/-- Full-disk Lemma 3.1 `(eq:W2)` (with optional set `F_bad` of interior edges failing the edge test,
each costing at most `30`, needed for Lemma 4.1 `binary`; setting `F_bad = ∅` gives exact `(eq:W2)`!). -/
theorem weighted_angle_eq_W2_general {V : Finset Pt} (K : PlanarComplex V)
    (_hinc : ∀ e ∈ K.edges, edgeInc K e = 1 ∨ edgeInc K e = 2)
    (hsep : Set.Pairwise (V : Set Pt) (fun x y => 1 ≤ dist x y))
    (hR : ∀ a b c : Pt, ({a, b, c} : Finset Pt) ∈ K.faces → a ≠ b → a ≠ c → b ≠ c →
      circumradius a b c < 1)
    (hdel : ∀ a b c d : Pt, ({a, b, c} : Finset Pt) ∈ K.faces → ({a, b, d} : Finset Pt) ∈ K.faces →
      ({a, b, c} : Finset Pt) ≠ {a, b, d} → a ≠ b → a ≠ c → b ≠ c → a ≠ d → b ≠ d →
      angleDeg a c b + angleDeg a d b ≤ 180)
    (wt : Pt → ℝ)
    (hq_face : ∀ f ∈ K.faces, ∀ e ∈ faceEdges f, faceEdgeQ wt f e ≤ 2)
    (F_bad : Finset (Sym2 Pt))
    (hq_edge : ∀ u v c d : Pt, s(u, v) ∈ K.edges → s(u, v) ∉ F_bad →
      ({u, v, c} : Finset Pt) ∈ K.faces → ({u, v, d} : Finset Pt) ∈ K.faces →
      ({u, v, c} : Finset Pt) ≠ {u, v, d} → u ≠ v → u ≠ c → v ≠ c → u ≠ d → v ≠ d →
      wt u + wt v - wt c - wt d ≤ 1) :
    ∑ f ∈ K.faces, faceQ wt f ≤
      100 * ((∑ f ∈ K.faces, (faceNormArea f - 1)) +
        ∑ e ∈ K.edges.filter (fun e => edgeInc K e = 1), (edgeLen e - 1)) +
      30 * (F_bad.card : ℝ) := by
  set B := K.edges.filter (fun e => edgeInc K e = 1)
  have hinc_eq : ∀ e ∈ K.edges, K.faces.filter (fun f => e ∈ faceEdges f) = incFaces K e := by
    intro e he
    have hnd := K.edges_nodiag e he
    ext f; simp only [incFaces, Finset.mem_filter, mem_faceEdges_iff, hnd, not_false_eq_true, true_and]
  have hB_sub : ∀ e ∈ B, (K.faces.filter (fun f => e ∈ faceEdges f)).card = 1 := by
    intro e he
    rw [hinc_eq e (Finset.mem_filter.mp he).1]
    exact (Finset.mem_filter.mp he).2
  have hsub := weighted_angle_subcomplex K K.faces Finset.Subset.rfl hsep hR hdel wt hq_face B hB_sub
  dsimp only at hsub
  set E_all := K.edges.filter (fun e => 0 < (K.faces.filter (fun f => e ∈ faceEdges f)).card)
  set E_int := E_all.filter (fun e => (K.faces.filter (fun f => e ∈ faceEdges f)).card = 2)
  set E_cut := (E_all.filter (fun e => (K.faces.filter (fun f => e ∈ faceEdges f)).card = 1)) \ B
  have hcut_empty : E_cut = ∅ := by
    ext e; simp only [E_cut, E_all, B, Finset.mem_sdiff, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro ⟨⟨heK, _⟩, h1⟩ hnot
    exact hnot heK (by unfold edgeInc; rw [← hinc_eq e heK]; exact h1)
  have hEB_eq : E_all ∩ B = B := by
    ext e; simp only [E_all, B, Finset.mem_inter, Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · intro ⟨heK, h1⟩
      refine ⟨⟨heK, ?_⟩, heK, h1⟩
      rw [hinc_eq e heK]; unfold edgeInc at h1; omega
  rw [hcut_empty, Finset.sum_empty, add_zero, hEB_eq] at hsub
  -- Bound the interior-edge H-sum from below by `-30 * F_bad.card`:
  have hH_lower : -(30 * (F_bad.card : ℝ)) ≤
      ∑ e ∈ E_int, ∑ f ∈ K.faces.filter (fun f => e ∈ faceEdges f), faceEdgeH wt f e := by
    have hterm : ∀ e ∈ E_int,
        -(if e ∈ F_bad then (30 : ℝ) else 0) ≤
          ∑ f ∈ K.faces.filter (fun f => e ∈ faceEdges f), faceEdgeH wt f e := by
      intro e he
      have heK : e ∈ K.edges := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
      have h2 : (K.faces.filter (fun f => e ∈ faceEdges f)).card = 2 := (Finset.mem_filter.mp he).2
      rw [hinc_eq e heK] at h2 ⊢
      obtain ⟨f₁, f₂, hf12, hpair⟩ := Finset.card_eq_two.mp h2
      rw [hpair, Finset.sum_pair hf12]
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := fun h => K.edges_nodiag s(u, v) heK (by subst h; rfl)
        obtain ⟨c, huc, hvc, rfl, _⟩ := incFace_third_vertex K huv (show f₁ ∈ incFaces K s(u, v) by rw [hpair]; simp)
        obtain ⟨d, hud, hvd, rfl, _⟩ := incFace_third_vertex K huv (show f₂ ∈ incFaces K s(u, v) by rw [hpair]; simp)
        have hf1 : ({u, v, c} : Finset Pt) ∈ K.faces := (Finset.mem_filter.mp (by rw [hpair]; simp : ({u, v, c} : Finset Pt) ∈ incFaces K s(u, v))).1
        have hf2 : ({u, v, d} : Finset Pt) ∈ K.faces := (Finset.mem_filter.mp (by rw [hpair]; simp : ({u, v, d} : Finset Pt) ∈ incFaces K s(u, v))).1
        have huv1 : 1 ≤ dist u v := hsep (K.edges_sub _ heK u (Sym2.mem_mk_left u v))
          (K.edges_sub _ heK v (Sym2.mem_mk_right u v)) huv
        have hqc : wt u + wt v - 2 * wt c ≤ 2 := by
          rw [← (faceEdgeQ_triple wt huv huc hvc).2.2]
          exact hq_face _ hf1 s(u, v) (by rw [faceEdges_triple huv huc hvc]; simp)
        have hqd : wt u + wt v - 2 * wt d ≤ 2 := by
          rw [← (faceEdgeQ_triple wt huv hud hvd).2.2]
          exact hq_face _ hf2 s(u, v) (by rw [faceEdges_triple huv hud hvd]; simp)
        by_cases hbad : s(u, v) ∈ F_bad
        · simp only [hbad, ↓reduceIte]
          exact pair_faceEdgeH_ge_neg30 huv huc hvc hud hvd huv1 hqc hqd
        · simp only [hbad, ↓reduceIte, neg_zero]
          exact pair_faceEdgeH_nonneg huv huc hvc hud hvd huv1 hqc hqd
            (hq_edge u v c d heK hbad hf1 hf2 hf12 huv huc hvc hud hvd)
    have h1 := Finset.sum_le_sum hterm
    rw [Finset.sum_neg_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h1
    have hcard_le : (E_int.filter (fun e => e ∈ F_bad)).card ≤ F_bad.card :=
      Finset.card_le_card (fun e he => (Finset.mem_filter.mp he).2)
    have hcard_r : ((E_int.filter (fun e => e ∈ F_bad)).card : ℝ) ≤ (F_bad.card : ℝ) := by exact_mod_cast hcard_le
    linarith
  linarith

/-! ### Wall-correction estimate for Lemma 3.1 `(eq:W3)` -/

/-- Convexity of `arcsind` on `[0, 1/2]`: for `0 ≤ z ≤ 1/2`, `arcsind z ≤ 60 * z`. -/
lemma arcsind_le_60_mul {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1 / 2) :
    arcsind z ≤ 60 * z := by
  have h1 : 0 ≤ 2 * z := by linarith
  have h2 : 2 * z ≤ 1 := by linarith
  have hcvx := arcsind_half_convex_Icc.2 (x := (0 : ℝ)) (y := (1 : ℝ))
    ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by linarith : 0 ≤ 1 - 2 * z) h1 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hcvx
  have hcomb : (2 * z) / 2 = z := by ring
  rw [hcomb, show (0 : ℝ) / 2 = 0 by norm_num, arcsind_zero, arcsind_half] at hcvx
  linarith

/-- Generalized wall-correction inequality with arbitrary noncorner positive weight-drop bound `D`:
`∑ i, (wt (nextW i) - wt i) * ψ i ≤ 60 * D * ∑ i, u i`. -/
lemma wall_correction_le_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (wt u : ι → ℝ) (nextW prevW : ι → ι) (hprev : ∀ i, prevW (nextW i) = i)
    (hnext : ∀ i, nextW (prevW i) = i)
    (ψ : ι → ℝ) (D : ℝ) (hu_nn : ∀ i, 0 ≤ u i)
    (hψ_sign : ∀ i, 0 ≤ (u (nextW i) - u i) * ψ i)
    (hψ_bound : ∀ i, |ψ i| ≤ 60 * |u (nextW i) - u i|)
    (hdrop : ∀ i, u i ≠ 0 →
      max 0 (wt i - wt (nextW i)) + max 0 (wt i - wt (prevW i)) ≤ D) :
    ∑ i : ι, (wt (nextW i) - wt i) * ψ i ≤ 60 * D * ∑ i : ι, u i := by
  have hlink : ∀ i : ι, (wt (nextW i) - wt i) * ψ i ≤
      60 * u (nextW i) * max 0 (wt (nextW i) - wt i) +
      60 * u i * max 0 (wt i - wt (nextW i)) := by
    intro i
    have hu1 := hu_nn i; have hu2 := hu_nn (nextW i)
    have hsg := hψ_sign i; have hbd := hψ_bound i
    have hnn1 : 0 ≤ 60 * u (nextW i) * max 0 (wt (nextW i) - wt i) := by
      have := le_max_left (0 : ℝ) (wt (nextW i) - wt i); positivity
    have hnn2 : 0 ≤ 60 * u i * max 0 (wt i - wt (nextW i)) := by
      have := le_max_left (0 : ℝ) (wt i - wt (nextW i)); positivity
    rcases le_total (u i) (u (nextW i)) with hle | hge
    · -- `u i ≤ u (nextW i)`, so `ψ i ≥ 0` (or `u i = u (nextW i)` ⇒ `ψ i = 0`):
      have hψ0 : 0 ≤ ψ i := by
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq, sub_self, abs_zero, mul_zero] at hbd
          have : ψ i = 0 := abs_eq_zero.mp (le_antisymm hbd (abs_nonneg _))
          linarith
        · nlinarith only [hsg, hlt]
      have hψ_le : ψ i ≤ 60 * u (nextW i) := by
        rw [abs_of_nonneg hψ0, abs_of_nonneg (by linarith)] at hbd; linarith
      have hm : wt (nextW i) - wt i ≤ max 0 (wt (nextW i) - wt i) := le_max_right _ _
      by_cases hw : 0 ≤ wt (nextW i) - wt i
      · nlinarith only [hψ0, hψ_le, hm, hw, hnn2]
      · have hneg : (wt (nextW i) - wt i) * ψ i ≤ 0 := by nlinarith only [hψ0, hw]
        linarith
    · -- `u (nextW i) ≤ u i`, so `ψ i ≤ 0`:
      have hψ0 : ψ i ≤ 0 := by
        rcases eq_or_lt_of_le hge with heq | hlt
        · rw [heq, sub_self, abs_zero, mul_zero] at hbd
          have : ψ i = 0 := abs_eq_zero.mp (le_antisymm hbd (abs_nonneg _))
          linarith
        · nlinarith only [hsg, hlt]
      have hψ_ge : -ψ i ≤ 60 * u i := by
        rw [abs_of_nonpos hψ0, abs_of_nonpos (by linarith)] at hbd; linarith
      have hm : wt i - wt (nextW i) ≤ max 0 (wt i - wt (nextW i)) := le_max_right _ _
      by_cases hw : 0 ≤ wt i - wt (nextW i)
      · nlinarith only [hψ0, hψ_ge, hm, hw, hnn1]
      · have hneg : (wt (nextW i) - wt i) * ψ i ≤ 0 := by nlinarith only [hψ0, hw]
        linarith
  have hsum1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hlink i
  rw [Finset.sum_add_distrib] at hsum1
  -- Reindex the first sum by `j = nextW i` (bijection with inverse `prevW`):
  let e : ι ≃ ι := ⟨nextW, prevW, hprev, hnext⟩
  have hshift : ∑ i : ι, 60 * u (nextW i) * max 0 (wt (nextW i) - wt i) =
      ∑ j : ι, 60 * u j * max 0 (wt j - wt (prevW j)) := by
    refine Fintype.sum_equiv e _ _ fun i => ?_
    change 60 * u (nextW i) * max 0 (wt (nextW i) - wt i) =
      60 * u (nextW i) * max 0 (wt (nextW i) - wt (prevW (nextW i)))
    rw [hprev i]
  rw [hshift, ← Finset.sum_add_distrib] at hsum1
  have hsum2 : ∑ j : ι, (60 * u j * max 0 (wt j - wt (prevW j)) +
      60 * u j * max 0 (wt j - wt (nextW j))) ≤ ∑ j : ι, (60 * D) * u j := by
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases huj : u j = 0
    · rw [huj]; norm_num
    · have hd := hdrop j huj
      have huj_nn := hu_nn j
      nlinarith only [hd, huj_nn]
  rw [← Finset.mul_sum] at hsum2
  linarith

/-- Wall-correction inequality of Lemma 3.1 `(eq:W3)` for drop bound `12 / 5`:
`∑ i, (wt (nextW i) - wt i) * ψ i ≤ 144 * ∑ i, u i`. -/
lemma wall_correction_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (wt u : ι → ℝ) (nextW prevW : ι → ι) (hprev : ∀ i, prevW (nextW i) = i)
    (hnext : ∀ i, nextW (prevW i) = i)
    (ψ : ι → ℝ) (hu_nn : ∀ i, 0 ≤ u i)
    (hψ_sign : ∀ i, 0 ≤ (u (nextW i) - u i) * ψ i)
    (hψ_bound : ∀ i, |ψ i| ≤ 60 * |u (nextW i) - u i|)
    (hdrop : ∀ i, u i ≠ 0 →
      max 0 (wt i - wt (nextW i)) + max 0 (wt i - wt (prevW i)) ≤ 12 / 5) :
    ∑ i : ι, (wt (nextW i) - wt i) * ψ i ≤ 144 * ∑ i : ι, u i := by
  have h := wall_correction_le_gen wt u nextW prevW hprev hnext ψ (12 / 5) hu_nn hψ_sign hψ_bound hdrop
  linarith

/-- Numerical bridge `144 * ∑ u_i ≤ 100 * E_b` whenever `2 * (√3 - 1) * ∑ u_i ≤ E_b`. -/
lemma wall_144_le_100_Eb {Hsum Eb : ℝ} (hH : 0 ≤ Hsum)
    (hEb : 2 * (Real.sqrt 3 - 1) * Hsum ≤ Eb) :
    144 * Hsum ≤ 100 * Eb := by
  have h3 := sqrt3_gt
  nlinarith only [hH, hEb, h3]

/-- Fan numerical bridge (`140 * ∑ u_i + 10 * J_mix ≤ 100 * E_b`, Proposition 9.3 lines 2845–2848):
uses `J_mix ≤ 2 * (2 - √3) * Hsum` and `2 * (√3 - 1) * Hsum ≤ E_b`. -/
lemma wall_140_plus_10_Jmix_le_100_Eb {Hsum Jmix Eb : ℝ} (hH : 0 ≤ Hsum)
    (hJ : Jmix ≤ 2 * (2 - Real.sqrt 3) * Hsum)
    (hEb : 2 * (Real.sqrt 3 - 1) * Hsum ≤ Eb) :
    140 * Hsum + 10 * Jmix ≤ 100 * Eb := by
  have h3 := sqrt3_gt
  nlinarith only [hH, hJ, hEb, h3]

end Conjectures.ArxivProblems.TriangularMinusOneAux
