import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Conjectures.ArxivProblems.TriangularMinusOne.PlaneGeom

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Oler's polygonal packing inequality (Theorem 2.1, Folkman–Graham 1969 simplicial-complex proof)
for the Erdős–Oler conjecture proof:
For any planar embedded simplicial 2-complex `K = (V, E, F)` whose vertices are unit-separated
in `ℝ²`, the defect `∑_{f ∈ F} (B_f - 1) + ∑_{e ∈ E} (2 - inc(e)) * (|e| - 1)` is nonnegative.
For a triangulated polygon `Q` with vertices in `V`, this yields `|V| ≤ (2/√3) area(Q) + (1/2) per(Q) + 1`.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Real Classical

/-! ### Core triangle and convex-quadrilateral inequalities for Folkman–Graham -/

/-- For any triangle with sides `a, b, d` satisfying `1 ≤ a, b ≤ d`,
`a + b ≤ d + (2 / √3) * h` where `h = 2 area / d`, and hence `B_f + d ≥ a + b`! -/
lemma tri_longest_edge_removal {a b d A : ℝ}
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (had : a ≤ d) (hbd : b ≤ d) (htri : d ≤ a + b)
    (hA0 : 0 ≤ A)
    (hheron : 16 * A ^ 2 = (a + b + d) * (a + b - d) * (d + a - b) * (d - a + b)) :
    a + b ≤ 4 * A / Real.sqrt 3 + d := by
  have hd1 : 1 ≤ d := le_trans ha1 had
  -- Suffices to show 3 * (a + b - d)^2 ≤ 16 * A^2 (since 4 A / √3 ≥ a + b - d ⇔ 16 A^2 ≥ 3 (a + b - d)^2)!
  -- Even better: scale by d! We show 3 * d^2 * (a + b - d)^2 ≤ 16 * A^2!
  -- Wait: since d ≥ 1, 3 * (a + b - d)^2 ≤ 3 * d^2 * (a + b - d)^2!
  -- Check: 16 A^2 - 3 d^2 (a + b - d)^2
  --   = (a + b - d) * [(a + b + d)(d^2 - (a - b)^2) - 3 d^2 (a + b - d)].
  -- Let s = a + b ∈ [d, 2 d]. Since a, b ≤ d, |a - b| ≤ 2 d - s, so d^2 - (a - b)^2 ≥ d^2 - (2 d - s)^2!
  -- Then (s + d)(d^2 - (2 d - s)^2) - 3 d^2 (s - d)
  --   = (s + d)(4 d s - 3 d^2 - s^2) - 3 d^2 (s - d)
  --   = (s - d) * s * (2 d - s) ≥ 0!!
  have hsq_le : 3 * (a + b - d) ^ 2 ≤ 16 * A ^ 2 := by
    rw [hheron]
    set s := a + b
    have hs_ge : d ≤ s := htri
    have hs_le : s ≤ 2 * d := by dsimp only [s]; linarith
    have hab_le : (a - b) ^ 2 ≤ (2 * d - s) ^ 2 := by
      have h1 : -(2 * d - s) ≤ a - b := by dsimp only [s]; linarith
      have h2 : a - b ≤ 2 * d - s := by dsimp only [s]; linarith
      nlinarith
    have hfac1 : (d + a - b) * (d - a + b) = d ^ 2 - (a - b) ^ 2 := by ring
    have hfac2 : (s + d) * (d ^ 2 - (2 * d - s) ^ 2) - 3 * d ^ 2 * (s - d) =
        (s - d) * s * (2 * d - s) := by ring
    have hstep1 : (s + d) * (d ^ 2 - (2 * d - s) ^ 2) ≤ (s + d) * (d ^ 2 - (a - b) ^ 2) := by
      nlinarith
    have hstep2 : 3 * d ^ 2 * (s - d) ≤ (s + d) * (d ^ 2 - (2 * d - s) ^ 2) := by
      have hnn : 0 ≤ (s - d) * s * (2 * d - s) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    have hstep3 : 3 * d ^ 2 * (s - d) ^ 2 ≤ (s + d) * (s - d) * ((d + a - b) * (d - a + b)) := by
      rw [hfac1]
      have h1 : 3 * d ^ 2 * (s - d) ≤ (s + d) * (d ^ 2 - (a - b) ^ 2) := le_trans hstep2 hstep1
      have h2 : 0 ≤ s - d := by linarith
      have h3 : (s + d) * (s - d) * (d ^ 2 - (a - b) ^ 2) = (s - d) * ((s + d) * (d ^ 2 - (a - b) ^ 2)) := by ring
      rw [h3]; nlinarith
    have h3le : 3 * (s - d) ^ 2 ≤ 3 * d ^ 2 * (s - d) ^ 2 := by
      have hd2 : 1 ≤ d ^ 2 := by nlinarith
      nlinarith [sq_nonneg (s - d)]
    linarith
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlin : (a + b - d) * Real.sqrt 3 ≤ 4 * A := by
    have h1 : ((a + b - d) * Real.sqrt 3) ^ 2 ≤ (4 * A) ^ 2 := by
      rw [mul_pow, hsq3]; linarith
    have hnn1 : 0 ≤ (a + b - d) * Real.sqrt 3 := mul_nonneg (by linarith) (le_of_lt h3pos)
    nlinarith
  have hdiv : a + b - d ≤ 4 * A / Real.sqrt 3 := (le_div_iff₀ h3pos).mpr hlin
  linarith

/-- Geometric form of `tri_longest_edge_removal` for points `A, B, C : Pt`. -/
lemma tri_longest_edge_removal_pt {A B C : Pt}
    (hac1 : 1 ≤ dist A C) (hbc1 : 1 ≤ dist B C)
    (hac : dist A C ≤ dist A B) (hbc : dist B C ≤ dist A B) :
    dist A C + dist B C ≤ normArea A B C + dist A B := by
  unfold normArea
  apply tri_longest_edge_removal hac1 hbc1 hac hbc
  · exact le_trans (dist_triangle A C B) (by rw [dist_comm C B])
  · unfold triArea; positivity
  · have hh := heron_sq A B C
    rw [distSq_eq_dist_sq, distSq_eq_dist_sq, distSq_eq_dist_sq, dist_comm B A, dist_comm B C] at hh
    -- Wait: heron_sq gives 16 A^2 = 4 |BA|^2 |BC|^2 - (|BA|^2 + |BC|^2 - |AC|^2)^2!
    have hfac : 4 * (dist A B) ^ 2 * (dist C B) ^ 2 - ((dist A B) ^ 2 + (dist C B) ^ 2 - (dist A C) ^ 2) ^ 2 =
        (dist A C + dist B C + dist A B) * (dist A C + dist B C - dist A B) *
        (dist A B + dist A C - dist B C) * (dist A B - dist A C + dist B C) := by
      rw [dist_comm C B]; ring
    linarith

set_option maxHeartbeats 800000 in
/-- Key four-angle lemma for a convex quadrilateral `A-C-B-D` with diagonal `|CD| ≥ |AB| ≥ max(sides) ≥ 1`:
`normArea A B C + normArea A B D + 2 ≥ dist A C + dist B C + dist A D + dist B D`! -/
lemma quad_longest_edge_removal_pt {A B C D : Pt}
    (hac1 : 1 ≤ dist A C) (hbc1 : 1 ≤ dist B C) (had1 : 1 ≤ dist A D) (hbd1 : 1 ≤ dist B D)
    (hac : dist A C ≤ dist A B) (hbc : dist B C ≤ dist A B)
    (had : dist A D ≤ dist A B) (hbd : dist B D ≤ dist A B)
    (hcd : dist A B ≤ dist C D)
    (hoppAB : cross2 A B C * cross2 A B D < 0)
    (hoppCD : cross2 C D A * cross2 C D B < 0) :
    dist A C + dist B C + dist A D + dist B D ≤ normArea A B C + normArea A B D + 2 := by
  have hcrABC : cross2 A B C ≠ 0 := fun h => by rw [h, zero_mul] at hoppAB; exact lt_irrefl 0 hoppAB
  have hcrABD : cross2 A B D ≠ 0 := fun h => by rw [h, mul_zero] at hoppAB; exact lt_irrefl 0 hoppAB
  have hcrCDA : cross2 C D A ≠ 0 := fun h => by rw [h, zero_mul] at hoppCD; exact lt_irrefl 0 hoppCD
  have hcrCDB : cross2 C D B ≠ 0 := fun h => by rw [h, mul_zero] at hoppCD; exact lt_irrefl 0 hoppCD
  -- Step 1: area(ABC) + area(ABD) = area(ACD) + area(BCD)!
  have harea_eq : normArea A B C + normArea A B D = normArea C D A + normArea C D B := by
    -- Algebraic identity: cross2 A B C - cross2 A B D = cross2 C D B - cross2 C D A!
    have hid : cross2 A B C - cross2 A B D = cross2 C D B - cross2 C D A := by unfold cross2; ring
    have hsum_abs : |cross2 A B C| + |cross2 A B D| = |cross2 C D A| + |cross2 C D B| := by
      have h1 : |cross2 A B C - cross2 A B D| = |cross2 A B C| + |cross2 A B D| := by
        rcases lt_or_gt_of_ne hcrABC with hA | hA
        · have hB : 0 < cross2 A B D := by nlinarith
          rw [abs_of_neg hA, abs_of_pos hB, abs_of_neg (by linarith)]; ring
        · have hB : cross2 A B D < 0 := by nlinarith
          rw [abs_of_pos hA, abs_of_neg hB, abs_of_pos (by linarith)]; ring
      have h2 : |cross2 C D B - cross2 C D A| = |cross2 C D A| + |cross2 C D B| := by
        rcases lt_or_gt_of_ne hcrCDA with hA | hA
        · have hB : 0 < cross2 C D B := by nlinarith
          rw [abs_of_neg hA, abs_of_pos hB, abs_of_pos (by linarith)]; ring
        · have hB : cross2 C D B < 0 := by nlinarith
          rw [abs_of_pos hA, abs_of_neg hB, abs_of_neg (by linarith)]; ring
      rw [← h1, hid, h2]
    unfold normArea triArea
    rw [show 4 * (|cross2 A B C| / 2) / Real.sqrt 3 + 4 * (|cross2 A B D| / 2) / Real.sqrt 3 =
      2 * (|cross2 A B C| + |cross2 A B D|) / Real.sqrt 3 by ring,
      show 4 * (|cross2 C D A| / 2) / Real.sqrt 3 + 4 * (|cross2 C D B| / 2) / Real.sqrt 3 =
      2 * (|cross2 C D A| + |cross2 C D B|) / Real.sqrt 3 by ring, hsum_abs]
  -- Step 2: Helper: if |XY| ≥ |XZ|, |YZ|, then angle ∠XZY ≥ 60°!
  have hang_ge60 : ∀ {X Y Z : Pt}, cross2 X Y Z ≠ 0 →
      dist X Z ≤ dist X Y → dist Y Z ≤ dist X Y → 60 ≤ angleDeg X Z Y := by
    intro X Y Z hcr hxz hyz
    have hzx : X ≠ Z := fun h => hcr (by subst h; unfold cross2; ring)
    have hzy : Y ≠ Z := fun h => hcr (by subst h; unfold cross2; ring)
    have hcos := law_of_cosines hzx hzy
    have hcos_le : cosd (angleDeg X Z Y) ≤ 1 / 2 := by
      have hpos : 0 < dist Z X * dist Z Y := mul_pos (dist_pos.mpr hzx.symm) (dist_pos.mpr hzy.symm)
      rw [distSq_eq_dist_sq, distSq_eq_dist_sq, distSq_eq_dist_sq, dist_comm Z X, dist_comm Z Y] at hcos
      have hle : (dist X Z) ^ 2 + (dist Y Z) ^ 2 - (dist X Y) ^ 2 ≤ dist X Z * dist Y Z := by
        have h1 : 0 ≤ (dist X Y - dist X Z) * (dist X Y + dist X Z) := by nlinarith [dist_nonneg (x := X) (y := Z)]
        have h2 : 0 ≤ (dist X Z - dist Y Z) ^ 2 := sq_nonneg _
        nlinarith [dist_nonneg (x := X) (y := Z), dist_nonneg (x := Y) (y := Z)]
      rw [dist_comm Z X, dist_comm Z Y] at hpos
      nlinarith
    have hc60 : cosd 60 = 1 / 2 := by
      unfold cosd deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.cos_pi_div_three]
    by_contra hlt; push Not at hlt
    have hstrict := Real.strictAntiOn_cos (a := deg (angleDeg X Z Y)) (b := deg 60)
      ⟨deg_nonneg (angleDeg_bounds X Z Y).1, by unfold deg; nlinarith only [Real.pi_pos, hlt]⟩
      ⟨deg_nonneg (by norm_num), by unfold deg; nlinarith only [Real.pi_pos]⟩
      (by unfold deg; nlinarith only [Real.pi_pos, hlt])
    unfold cosd at hcos_le hc60; linarith
  have hC60 : 60 ≤ angleDeg A C B := hang_ge60 hcrABC hac hbc
  have hD60 : 60 ≤ angleDeg A D B := hang_ge60 hcrABD had hbd
  have hA60 : 60 ≤ angleDeg C A D := hang_ge60 hcrCDA (by rw [dist_comm]; exact le_trans hac hcd) (by rw [dist_comm]; exact le_trans had hcd)
  have hB60 : 60 ≤ angleDeg C B D := hang_ge60 hcrCDB (by rw [dist_comm]; exact le_trans hbc hcd) (by rw [dist_comm]; exact le_trans hbd hcd)
  -- Step 3: Sum of the 4 interior angles = 360°!
  -- Wait: for ANY convex quad A-C-B-D, ∠CAD ≤ ∠CAB + ∠DAB and ∠CBD ≤ ∠CBA + ∠DBA (in fact EQUAL because C and D are on opposite sides of AB!)
  -- Even simpler! We ONLY need ∠ACB + ∠ADB + ∠CAD + ∠CBD ≤ 360? NO, we need ≥ 360 (so not two > 120 and two ≥ 60)!
  -- Check: ∠CAD + ∠CBD ≥ ... wait: by angle-sum in △ABC and △ABD:
  --   ∠ACB + ∠CAB + ∠CBA = 180 and ∠ADB + ∠DAB + ∠DBA = 180, so
  --   ∠ACB + ∠ADB + (∠CAB + ∠DAB) + (∠CBA + ∠DBA) = 360!
  -- And since C and D are on OPPOSITE sides of AB, and A and B are on OPPOSITE sides of CD,
  -- ray AB lies strictly between ray AC and ray AD, so ∠CAD = ∠CAB + ∠DAB (and ∠CBD = ∠CBA + ∠DBA)!
  -- Even faster to prove directly: prove ∠CAD = ∠CAB + ∠DAB when cross2 A B C * cross2 A B D < 0 and cross2 C D A * cross2 C D B < 0!
  have hang_add : ∀ {O P Q R : Pt}, cross2 O P Q ≠ 0 → cross2 O P R ≠ 0 → cross2 Q R O ≠ 0 →
      cross2 O P Q * cross2 O P R < 0 → cross2 Q R O * cross2 Q R P < 0 →
      angleDeg Q O R = angleDeg Q O P + angleDeg P O R := by
    intro O P Q R hcr1 hcr2 hcr3 hop1 hop2
    -- Use α = ∠QOP, β = ∠POR, γ = ∠QOR; all in (0, 180). Show α + β < 180 and cos(α + β) = cos γ!
    have hOQ : Q ≠ O := fun h => hcr1 (by subst h; unfold cross2; ring)
    have hOP : P ≠ O := fun h => hcr1 (by subst h; unfold cross2; ring)
    have hOR : R ≠ O := fun h => hcr2 (by subst h; unfold cross2; ring)
    set α := deg (angleDeg Q O P)
    set β := deg (angleDeg P O R)
    set γ := deg (angleDeg Q O R)
    have hca : Real.cos α = dotAt Q O P / (dist O Q * dist O P) := by simpa [α, cosd] using cosd_angleDeg hOQ hOP
    have hcb : Real.cos β = dotAt P O R / (dist O P * dist O R) := by simpa [β, cosd] using cosd_angleDeg hOP hOR
    have hcc : Real.cos γ = dotAt Q O R / (dist O Q * dist O R) := by simpa [γ, cosd] using cosd_angleDeg hOQ hOR
    have hsa : Real.sin α = |cross2 O Q P| / (dist O Q * dist O P) := by simpa [α, sind] using sind_angleDeg hOQ hOP
    have hsb : Real.sin β = |cross2 O P R| / (dist O P * dist O R) := by simpa [β, sind] using sind_angleDeg hOP hOR
    have hsc : Real.sin γ = |cross2 O Q R| / (dist O Q * dist O R) := by simpa [γ, sind] using sind_angleDeg hOQ hOR
    -- Note cross2 O Q P = -cross2 O P Q, so cross2 O Q P and cross2 O P R have the SAME sign (since cross2 O P Q * cross2 O P R < 0)!
    have hsame : 0 < cross2 O Q P * cross2 O P R := by
      have : cross2 O Q P = -cross2 O P Q := by unfold cross2; ring
      rw [this]; linarith
    have habs_prod : |cross2 O Q P| * |cross2 O P R| = cross2 O Q P * cross2 O P R := by
      rw [← abs_mul, abs_of_pos hsame]
    -- Algebraic identity: dotAt Q O P * dotAt P O R - cross2 O Q P * cross2 O P R = distSq O P * dotAt Q O R!
    have hcos_id : dotAt Q O P * dotAt P O R - cross2 O Q P * cross2 O P R = distSq O P * dotAt Q O R := by
      unfold dotAt cross2 distSq; ring
    have hsin_id : cross2 O Q P * dotAt P O R + dotAt Q O P * cross2 O P R = distSq O P * cross2 O Q R := by
      unfold dotAt cross2 distSq; ring
    have h1 : dist O Q ≠ 0 := ne_of_gt (dist_pos.mpr hOQ.symm)
    have h2 : dist O P ≠ 0 := ne_of_gt (dist_pos.mpr hOP.symm)
    have h3 : dist O R ≠ 0 := ne_of_gt (dist_pos.mpr hOR.symm)
    have hsq := distSq_eq_dist_sq O P
    have hcos_eq : Real.cos (α + β) = Real.cos γ := by
      rw [Real.cos_add, hca, hcb, hsa, hsb, hcc]
      field_simp [h1, h2, h3]
      rw [habs_prod, ← hsq]; linarith [hcos_id]
    -- Also show α + β < π by showing sin(α + β) > 0!
    -- Notice: cross2 O Q R = cross2 Q R O! And cross2 Q R O - cross2 Q R P = cross2 O P R - cross2 O P Q = cross2 O P R + cross2 O Q P!
    -- Wait: if cross2 O Q P > 0 and cross2 O P R > 0, what is the sign of cross2 O Q R?!
    -- Write P - O = t (Q - O) + s (R - O): wait, if cross2 Q R O * cross2 Q R P < 0, then O and P are on opposite sides of QR,
    -- which means t + s > 1 and t, s > 0, so cross2 O Q R has the SAME sign as cross2 O Q P (and cross2 O P R)!!
    have hsame_QOR : 0 < cross2 O Q P * cross2 O Q R := by
      -- Identity: cross2 O Q R - cross2 Q R P = cross2 O Q P + cross2 O P R!
      have hid2 : cross2 O Q R - cross2 Q R P = cross2 O Q P + cross2 O P R := by unfold cross2; ring
      have hcr_eq : cross2 O Q R = cross2 Q R O := by unfold cross2; ring
      rw [hcr_eq] at hid2 ⊢
      rcases lt_or_gt_of_ne (show cross2 O Q P ≠ 0 by intro h; rw [h, zero_mul] at hsame; exact lt_irrefl 0 hsame) with hneg | hpos
      · have hR_neg : cross2 O P R < 0 := by nlinarith only [hneg, hsame]
        have : cross2 Q R O < 0 := by by_contra hge; push Not at hge; nlinarith only [hge, hop2, hid2, hneg, hR_neg]
        nlinarith only [hneg, this]
      · have hR_pos : 0 < cross2 O P R := by nlinarith only [hpos, hsame]
        have : 0 < cross2 Q R O := by by_contra hle; push Not at hle; nlinarith only [hle, hop2, hid2, hpos, hR_pos]
        nlinarith only [hpos, this]
    have hsin_pos : 0 < Real.sin (α + β) := by
      rw [Real.sin_add, hca, hcb, hsa, hsb]
      have hnum_pos : 0 < |cross2 O Q P| * dotAt P O R + dotAt Q O P * |cross2 O P R| := by
        rcases lt_or_gt_of_ne (show cross2 O Q P ≠ 0 by intro h; rw [h, zero_mul] at hsame; exact lt_irrefl 0 hsame) with hneg | hpos
        · have hR_neg : cross2 O P R < 0 := by nlinarith only [hneg, hsame]
          have hQR_neg : cross2 O Q R < 0 := by nlinarith only [hneg, hsame_QOR]
          rw [abs_of_neg hneg, abs_of_neg hR_neg]
          have hdp : 0 < distSq O P := by rw [hsq]; positivity
          nlinarith only [hsin_id, hdp, hQR_neg]
        · have hR_pos : 0 < cross2 O P R := by nlinarith only [hpos, hsame]
          have hQR_pos : 0 < cross2 O Q R := by nlinarith only [hpos, hsame_QOR]
          rw [abs_of_pos hpos, abs_of_pos hR_pos]
          have hdp : 0 < distSq O P := by rw [hsq]; positivity
          nlinarith only [hsin_id, hdp, hQR_pos]
      have hden_pos : 0 < dist O Q * dist O P * (dist O P * dist O R) := by positivity
      have hrew : |cross2 O Q P| / (dist O Q * dist O P) * (dotAt P O R / (dist O P * dist O R)) +
          dotAt Q O P / (dist O Q * dist O P) * (|cross2 O P R| / (dist O P * dist O R)) =
          (|cross2 O Q P| * dotAt P O R + dotAt Q O P * |cross2 O P R|) /
            (dist O Q * dist O P * (dist O P * dist O R)) := by field_simp [h1, h2, h3]
      rw [hrew]; exact div_pos hnum_pos hden_pos
    have hdeg_b : ∀ t, 0 ≤ t ∧ t ≤ 180 → 0 ≤ deg t ∧ deg t ≤ Real.pi := fun t ⟨ht0, ht180⟩ =>
      ⟨deg_nonneg ht0, by unfold deg; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 180)]; nlinarith [Real.pi_pos]⟩
    have ⟨hα0, hαπ⟩ := hdeg_b _ (angleDeg_bounds Q O P)
    have ⟨hβ0, hβπ⟩ := hdeg_b _ (angleDeg_bounds P O R)
    have ⟨hγ0, hγπ⟩ := hdeg_b _ (angleDeg_bounds Q O R)
    have hαβ_le : α + β ≤ Real.pi := by
      by_contra hgt; push Not at hgt
      have h0 : 0 ≤ Real.sin (α + β - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at h0; linarith
    have heq_rad : α + β = γ := Real.injOn_cos ⟨by linarith, hαβ_le⟩ ⟨hγ0, hγπ⟩ hcos_eq
    dsimp only [α, β, γ, deg] at heq_rad
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have : (angleDeg Q O P + angleDeg P O R) * Real.pi / 180 = angleDeg Q O R * Real.pi / 180 := by linarith
    field_simp [hpi_ne] at this; linarith
  have hA_sum : angleDeg C A D = angleDeg C A B + angleDeg B A D :=
    hang_add hcrABC hcrABD hcrCDA hoppAB hoppCD
  have hB_sum : angleDeg C B D = angleDeg C B A + angleDeg A B D := by
    have h1 : cross2 B A C = -cross2 A B C := by unfold cross2; ring
    have h2 : cross2 B A D = -cross2 A B D := by unfold cross2; ring
    have h3 : cross2 C D B * cross2 C D A < 0 := by linarith
    exact hang_add (by rw [h1]; exact neg_ne_zero.mpr hcrABC) (by rw [h2]; exact neg_ne_zero.mpr hcrABD)
      hcrCDB (by rw [h1, h2]; linarith) h3
  have htri1 := angleDeg_sum_eq_180 hcrABC
  have htri2 := angleDeg_sum_eq_180 hcrABD
  have hquad_360 : angleDeg A C B + angleDeg A D B + angleDeg C A D + angleDeg C B D = 360 := by
    linarith [hA_sum, hB_sum, htri1, htri2,
      angleDeg_symm C A B, angleDeg_symm B A D, angleDeg_symm C B A, angleDeg_symm A B D,
      angleDeg_symm A B C, angleDeg_symm B A C]
  -- Step 4: Either (∠ACB, ∠ADB ≤ 120) OR (∠CAD, ∠CBD ≤ 120)!
  have hsin_tri : ∀ {X Y Z : Pt}, cross2 X Y Z ≠ 0 → 1 ≤ dist X Z → 1 ≤ dist Y Z →
      60 ≤ angleDeg X Z Y → angleDeg X Z Y ≤ 120 →
      dist X Z * dist Y Z ≤ normArea X Y Z := by
    intro X Y Z hcr hxz hyz h60 h120
    have hzx : X ≠ Z := fun h => hcr (by subst h; unfold cross2; ring)
    have hzy : Y ≠ Z := fun h => hcr (by subst h; unfold cross2; ring)
    have htri := triArea_eq_half_mul_sind hzx hzy
    have hta : triArea X Y Z = triArea X Z Y := by
      unfold triArea
      have : cross2 X Y Z = -cross2 X Z Y := by unfold cross2; ring
      rw [this, abs_neg]
    have hsin_ge : Real.sqrt 3 / 2 ≤ sind (angleDeg X Z Y) := by
      have h60s : sind 60 = Real.sqrt 3 / 2 := by
        unfold sind deg; rw [show (60 : ℝ) * Real.pi / 180 = Real.pi / 3 by ring, Real.sin_pi_div_three]
      by_cases h90 : angleDeg X Z Y ≤ 90
      · rw [← h60s]; unfold sind
        exact sin_monotone_Icc (by linarith [deg_nonneg (t := 60) (by norm_num), Real.pi_pos])
          (deg_le_pi_div_two h90) (by unfold deg; nlinarith [Real.pi_pos])
      · push Not at h90; rw [← sind_180_sub (angleDeg X Z Y), ← h60s]; unfold sind
        exact sin_monotone_Icc (by linarith [deg_nonneg (t := 60) (by norm_num), Real.pi_pos])
          (deg_le_pi_div_two (by linarith)) (by unfold deg; nlinarith [Real.pi_pos])
    unfold normArea; rw [hta, show 4 * triArea X Z Y = 2 * (2 * triArea X Z Y) by ring, htri,
      dist_comm Z X, dist_comm Z Y]
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hnn : 0 ≤ dist X Z * dist Y Z := by positivity
    nlinarith
  by_cases hCD120 : angleDeg A C B ≤ 120 ∧ angleDeg A D B ≤ 120
  · have h1 := hsin_tri hcrABC hac1 hbc1 hC60 hCD120.1
    have h2 := hsin_tri hcrABD had1 hbd1 hD60 hCD120.2
    nlinarith [mul_nonneg (by linarith : 0 ≤ dist A C - 1) (by linarith : 0 ≤ dist B C - 1),
      mul_nonneg (by linarith : 0 ≤ dist A D - 1) (by linarith : 0 ≤ dist B D - 1)]
  · -- At least one of ∠ACB, ∠ADB is > 120, so BOTH ∠CAD ≤ 120 and ∠CBD ≤ 120!
    have hAB120 : angleDeg C A D ≤ 120 ∧ angleDeg C B D ≤ 120 := by
      have hgt : 120 < angleDeg A C B ∨ 120 < angleDeg A D B := by
        by_contra h; push Not at h; exact hCD120 h
      rcases hgt with h | h <;> constructor <;> linarith
    have h1 := hsin_tri hcrCDA (by rw [dist_comm]; exact hac1) (by rw [dist_comm]; exact had1) hA60 hAB120.1
    have h2 := hsin_tri hcrCDB (by rw [dist_comm]; exact hbc1) (by rw [dist_comm]; exact hbd1) hB60 hAB120.2
    rw [dist_comm C A, dist_comm D A] at h1
    rw [dist_comm C B, dist_comm D B] at h2
    rw [harea_eq]
    nlinarith [mul_nonneg (by linarith : 0 ≤ dist A C - 1) (by linarith : 0 ≤ dist A D - 1),
      mul_nonneg (by linarith : 0 ≤ dist B C - 1) (by linarith : 0 ≤ dist B D - 1)]

/-! ### Embedded planar simplicial 2-complexes and Folkman–Graham induction -/

/-- Open segment strictly between `a` and `b`. -/
def openSeg (a b : Pt) : Set Pt :=
  {p | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p = (1 - t) • a + t • b}

lemma openSeg_symm (a b : Pt) : openSeg a b = openSeg b a := by
  ext p; constructor
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨1 - t, by linarith, by linarith, ?_⟩
    rw [sub_sub_cancel]; abel
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨1 - t, by linarith, by linarith, ?_⟩
    rw [sub_sub_cancel]; abel

/-- Open interior of an unordered edge `e : Sym2 Pt`. -/
def edgeInt (e : Sym2 Pt) : Set Pt :=
  Sym2.lift ⟨openSeg, openSeg_symm⟩ e

@[simp] lemma edgeInt_mk (a b : Pt) : edgeInt s(a, b) = openSeg a b := rfl

/-- Length of an unordered edge `e : Sym2 Pt`. -/
noncomputable def edgeLen (e : Sym2 Pt) : ℝ :=
  Sym2.lift ⟨dist, dist_comm⟩ e

@[simp] lemma edgeLen_mk (a b : Pt) : edgeLen s(a, b) = dist a b := rfl

/-- Open interior of a 3-vertex face `f : Finset Pt` (strictly positive barycentric combinations). -/
def faceInt (f : Finset Pt) : Set Pt :=
  {p | ∃ w : Pt → ℝ, (∀ v ∈ f, 0 < w v) ∧ (∑ v ∈ f, w v = 1) ∧ p = ∑ v ∈ f, w v • v}

/-- Normalized area `B_f = 4 area(f) / √3` of a 3-vertex face `f : Finset Pt`. -/
noncomputable def faceNormArea (f : Finset Pt) : ℝ :=
  if h : f.card = 3 then
    let a := (Finset.card_eq_three.mp h).choose
    let b := (Finset.card_eq_three.mp h).choose_spec.choose
    let c := (Finset.card_eq_three.mp h).choose_spec.choose_spec.choose
    normArea a b c
  else 0

lemma normArea_perm_eq {a b c a' b' c' : Pt}
    (h : ({a, b, c} : Finset Pt) = {a', b', c'})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha'b' : a' ≠ b') (ha'c' : a' ≠ c') (hb'c' : b' ≠ c') :
    normArea a b c = normArea a' b' c' := by
  have hperm : ∀ x y z : Pt, normArea x y z = normArea y z x ∧ normArea x y z = normArea y x z := by
    intro x y z; unfold normArea triArea
    have h1 : cross2 x y z = cross2 y z x := by unfold cross2; ring
    have h2 : cross2 x y z = -cross2 y x z := by unfold cross2; ring
    exact ⟨by rw [h1], by rw [h2, abs_neg]⟩
  have ha' : a' ∈ ({a, b, c} : Finset Pt) := by rw [h]; simp
  have hb' : b' ∈ ({a, b, c} : Finset Pt) := by rw [h]; simp
  have hc' : c' ∈ ({a, b, c} : Finset Pt) := by rw [h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb' hc'
  rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl <;>
    first
    | exact absurd rfl ha'b'
    | exact absurd rfl ha'c'
    | exact absurd rfl hb'c'
    | rfl
    | exact (hperm _ _ _).1
    | exact (hperm _ _ _).2
    | exact ((hperm _ _ _).1).trans (hperm _ _ _).1
    | exact ((hperm _ _ _).1).trans (hperm _ _ _).2
    | exact ((hperm _ _ _).2).trans (hperm _ _ _).1

lemma faceNormArea_triple {a b c : Pt} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    faceNormArea {a, b, c} = normArea a b c := by
  have hcard : ({a, b, c} : Finset Pt).card = 3 := Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
  unfold faceNormArea; simp only [hcard, ↓reduceDIte]
  have hspec := (Finset.card_eq_three.mp hcard).choose_spec.choose_spec.choose_spec
  exact normArea_perm_eq hspec.2.2.2.symm hspec.1 hspec.2.1 hspec.2.2.1 hab hac hbc

/-- An embedded planar simplicial 2-complex on a fixed finite vertex set `V : Finset Pt`. -/
structure PlanarComplex (V : Finset Pt) where
  edges : Finset (Sym2 Pt)
  faces : Finset (Finset Pt)
  edges_sub : ∀ e ∈ edges, ∀ v ∈ e, v ∈ V
  edges_nodiag : ∀ e ∈ edges, ¬ e.IsDiag
  faces_card : ∀ f ∈ faces, f.card = 3
  faces_sub : ∀ f ∈ faces, f ⊆ V
  faces_edges : ∀ f ∈ faces, ∀ u ∈ f, ∀ v ∈ f, u ≠ v → s(u, v) ∈ edges
  faces_nondeg : ∀ a b c : Pt, ({a, b, c} : Finset Pt) ∈ faces → a ≠ b → a ≠ c → b ≠ c → cross2 a b c ≠ 0
  -- Disjoint open cells:
  disj_v_e : ∀ v ∈ V, ∀ e ∈ edges, v ∉ edgeInt e
  disj_v_f : ∀ v ∈ V, ∀ f ∈ faces, v ∉ faceInt f
  disj_e_e : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁ ≠ e₂ → Disjoint (edgeInt e₁) (edgeInt e₂)
  disj_e_f : ∀ e ∈ edges, ∀ f ∈ faces, Disjoint (edgeInt e) (faceInt f)
  disj_f_f : ∀ f₁ ∈ faces, ∀ f₂ ∈ faces, f₁ ≠ f₂ → Disjoint (faceInt f₁) (faceInt f₂)

/-- Faces of `K` incident to edge `e = s(a, b)` (meaning both endpoints lie in `f`). -/
noncomputable def incFaces {V : Finset Pt} (K : PlanarComplex V) (e : Sym2 Pt) : Finset (Finset Pt) :=
  K.faces.filter (fun f => ∀ v ∈ e, v ∈ f)

/-- Incidence count of edge `e` in `K`. -/
noncomputable def edgeInc {V : Finset Pt} (K : PlanarComplex V) (e : Sym2 Pt) : ℕ :=
  (incFaces K e).card

/-- Folkman–Graham defect functional `D(K) = ∑_{f ∈ F} (B_f - 1) + ∑_{e ∈ E} (2 - inc(e)) * (|e| - 1)`. -/
noncomputable def fgDefect {V : Finset Pt} (K : PlanarComplex V) : ℝ :=
  (∑ f ∈ K.faces, (faceNormArea f - 1)) +
  ∑ e ∈ K.edges, ((2 : ℝ) - (edgeInc K e : ℝ)) * (edgeLen e - 1)

/-- Barycentric characterization of `faceInt {a, b, c}`. -/
lemma mem_faceInt_triple {a b c p : Pt} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    p ∈ faceInt {a, b, c} ↔
      ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u + v + w = 1 ∧ p = u • a + v • b + w • c := by
  have ha_not : a ∉ ({b, c} : Finset Pt) := by simp [hab, hac]
  have hb_not : b ∉ ({c} : Finset Pt) := by simp [hbc]
  constructor
  · rintro ⟨fn, hpos, hsum, rfl⟩
    refine ⟨fn a, fn b, fn c, hpos a (by simp), hpos b (by simp), hpos c (by simp), ?_, ?_⟩
    · rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_singleton] at hsum; linarith
    · rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_singleton]; abel
  · rintro ⟨u, v, w, hu, hv, hw, hsum, rfl⟩
    refine ⟨fun x => if x = a then u else if x = b then v else w, ?_, ?_, ?_⟩
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · simp [hu]
      · simp [hab.symm, hv]
      · simp [hac.symm, hbc.symm, hw]
    · rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_singleton]
      simp only [ite_true, hab.symm, hac.symm, hbc.symm, ite_false]; linarith
    · rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_singleton]
      simp only [ite_true, hab.symm, hac.symm, hbc.symm, ite_false]; abel

/-- Two distinct faces `{a, b, c₁}` and `{a, b, c₂}` sharing edge `s(a, b)` with disjoint open
interiors must lie strictly on opposite sides of line `ab`: `cross2 a b c₁ * cross2 a b c₂ < 0`! -/
lemma disjoint_faceInt_opp_sides {a b c₁ c₂ : Pt}
    (hab : a ≠ b) (hac1 : a ≠ c₁) (hbc1 : b ≠ c₁) (hac2 : a ≠ c₂) (hbc2 : b ≠ c₂)
    (hcr1 : cross2 a b c₁ ≠ 0) (hcr2 : cross2 a b c₂ ≠ 0)
    (hdisj : Disjoint (faceInt {a, b, c₁}) (faceInt {a, b, c₂})) :
    cross2 a b c₁ * cross2 a b c₂ < 0 := by
  by_contra hnn; push Not at hnn
  have hpos : 0 < cross2 a b c₁ * cross2 a b c₂ :=
    lt_of_le_of_ne hnn (Ne.symm (mul_ne_zero hcr1 hcr2))
  -- Express c₁ - a = α (b - a) + β (c₂ - a) where β = cross2 a b c₁ / cross2 a b c₂ > 0!
  set D := cross2 a b c₂
  set β := cross2 a b c₁ / D
  set α := -cross2 a c₂ c₁ / D
  have hβ_pos : 0 < β := by
    dsimp only [β, D]; rw [div_pos_iff]
    rcases lt_or_gt_of_ne hcr2 with h2 | h2
    · exact Or.inr ⟨by nlinarith, h2⟩
    · exact Or.inl ⟨by nlinarith, h2⟩
  have hlin : c₁ - a = α • (b - a) + β • (c₂ - a) := by
    have hDne : cross2 a b c₂ ≠ 0 := hcr2
    apply pt_ext
    · change c₁ 0 - a 0 = α * (b 0 - a 0) + β * (c₂ 0 - a 0)
      dsimp only [α, β, D]; field_simp [hDne]; unfold cross2; ring
    · change c₁ 1 - a 1 = α * (b 1 - a 1) + β * (c₂ 1 - a 1)
      dsimp only [α, β, D]; field_simp [hDne]; unfold cross2; ring
  -- Choose ε > 0 small enough that p = (1/2 - ε) a + (1/2 - ε) b + 2 ε c₁ lies in BOTH open triangles!
  set M := 1 + |α| + β
  have hM_pos : 0 < M := by dsimp only [M]; linarith [abs_nonneg α]
  set ε := 1 / (8 * M)
  have hε_pos : 0 < ε := by positivity
  have hε_half : ε < 1 / 4 := by dsimp only [ε, M]; rw [div_lt_iff₀ (by linarith [abs_nonneg α])]; linarith [abs_nonneg α]
  set p := (1 / 2 - ε) • a + (1 / 2 - ε) • b + (2 * ε) • c₁
  have hp1 : p ∈ faceInt {a, b, c₁} :=
    (mem_faceInt_triple hab hac1 hbc1).mpr ⟨1 / 2 - ε, 1 / 2 - ε, 2 * ε, by linarith, by linarith, by linarith, by ring, rfl⟩
  have hp2 : p ∈ faceInt {a, b, c₂} := by
    apply (mem_faceInt_triple hab hac2 hbc2).mpr
    set u2 := 1 / 2 + ε - 2 * ε * α - 2 * ε * β
    set v2 := 1 / 2 - ε + 2 * ε * α
    set w2 := 2 * ε * β
    have hε_bound : 2 * ε * (|α| + β) ≤ 1 / 4 := by
      dsimp only [ε, M]
      have h1 : |α| + β ≤ M := by linarith
      have h2 : 2 * (1 / (8 * M)) * (|α| + β) = (|α| + β) / (4 * M) := by ring
      rw [h2, div_le_iff₀ (by linarith)]; linarith
    have hα_le : |2 * ε * α| ≤ 1 / 4 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hε_pos]
      nlinarith
    refine ⟨u2, v2, w2, ?_, ?_, by positivity, by dsimp only [u2, v2, w2]; ring, ?_⟩
    · dsimp only [u2]; linarith [(abs_le.mp hα_le).2, hε_bound, mul_nonneg (by linarith : 0 ≤ 2 * ε) (abs_nonneg α)]
    · dsimp only [v2]; linarith [(abs_le.mp hα_le).1, hε_half, hε_bound]
    · apply pt_ext
      · have h0 : c₁ 0 - a 0 = α * (b 0 - a 0) + β * (c₂ 0 - a 0) := congrArg (fun q : Pt => q 0) hlin
        change (1 / 2 - ε) * a 0 + (1 / 2 - ε) * b 0 + (2 * ε) * c₁ 0 =
          u2 * a 0 + v2 * b 0 + w2 * c₂ 0
        dsimp only [u2, v2, w2]; linear_combination (2 * ε) * h0
      · have h1 : c₁ 1 - a 1 = α * (b 1 - a 1) + β * (c₂ 1 - a 1) := congrArg (fun q : Pt => q 1) hlin
        change (1 / 2 - ε) * a 1 + (1 / 2 - ε) * b 1 + (2 * ε) * c₁ 1 =
          u2 * a 1 + v2 * b 1 + w2 * c₂ 1
        dsimp only [u2, v2, w2]; linear_combination (2 * ε) * h1
  exact Set.disjoint_left.mp hdisj hp1 hp2

/-- Every edge of a `PlanarComplex` is incident to at most 2 faces. -/
lemma edgeInc_le_two {V : Finset Pt} (K : PlanarComplex V) {e : Sym2 Pt} (he : e ∈ K.edges) :
    edgeInc K e ≤ 2 := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by
      have hnd := K.edges_nodiag s(a, b) he
      intro h; subst h; exact hnd rfl
    by_contra hgt; push Not at hgt
    have h3 : 2 < (incFaces K s(a, b)).card := hgt
    obtain ⟨f₁, hf1, f₂, hf2, f₃, hf3, h12, h13, h23⟩ :
        ∃ f₁ ∈ incFaces K s(a, b), ∃ f₂ ∈ incFaces K s(a, b), ∃ f₃ ∈ incFaces K s(a, b),
          f₁ ≠ f₂ ∧ f₁ ≠ f₃ ∧ f₂ ≠ f₃ := by
      obtain ⟨f₁, hf1⟩ := Finset.card_pos.mp (by omega : 0 < (incFaces K s(a, b)).card)
      have hpos2 : 1 < ((incFaces K s(a, b)).erase f₁).card := by rw [Finset.card_erase_of_mem hf1]; omega
      obtain ⟨f₂, hf2, f₃, hf3, h23⟩ := Finset.one_lt_card.mp hpos2
      exact ⟨f₁, hf1, f₂, Finset.mem_of_mem_erase hf2, f₃, Finset.mem_of_mem_erase hf3,
        (Finset.ne_of_mem_erase hf2).symm, (Finset.ne_of_mem_erase hf3).symm, h23⟩
    have extract_c : ∀ f ∈ incFaces K s(a, b),
        ∃ c : Pt, a ≠ c ∧ b ≠ c ∧ f = {a, b, c} ∧ cross2 a b c ≠ 0 := by
      intro f hf
      rw [incFaces, Finset.mem_filter] at hf
      have ha : a ∈ f := hf.2 a (Sym2.mem_mk_left a b)
      have hb : b ∈ f := hf.2 b (Sym2.mem_mk_right a b)
      have hc3 := K.faces_card f hf.1
      have hrem : (f \ ({a, b} : Finset Pt)).card = 1 := by
        have hsub : ({a, b} : Finset Pt) ⊆ f := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hab]; omega
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrem
      have hc_mem : c ∈ f \ ({a, b} : Finset Pt) := by rw [hc_eq]; simp
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc_mem
      have hfeq : f = {a, b, c} := by
        ext x; constructor
        · intro hx
          by_cases hxa : x = a
          · subst hxa; simp
          · by_cases hxb : x = b
            · subst hxb; simp
            · have : x ∈ f \ ({a, b} : Finset Pt) := Finset.mem_sdiff.mpr ⟨hx, by simp [hxa, hxb]⟩
              rw [hc_eq, Finset.mem_singleton] at this; subst this; simp
        · intro hx; simp at hx; rcases hx with rfl | rfl | rfl <;> first | exact ha | exact hb | exact hc_mem.1
      have hcr := K.faces_nondeg a b c (hfeq ▸ hf.1) hab (Ne.symm hc_mem.2.1) (Ne.symm hc_mem.2.2)
      exact ⟨c, Ne.symm hc_mem.2.1, Ne.symm hc_mem.2.2, hfeq, hcr⟩
    obtain ⟨c₁, ha1, hb1, rfl, hcr1⟩ := extract_c f₁ hf1
    obtain ⟨c₂, ha2, hb2, rfl, hcr2⟩ := extract_c f₂ hf2
    obtain ⟨c₃, ha3, hb3, rfl, hcr3⟩ := extract_c f₃ hf3
    have hd12 := disjoint_faceInt_opp_sides hab ha1 hb1 ha2 hb2 hcr1 hcr2
      (K.disj_f_f _ (Finset.mem_filter.mp hf1).1 _ (Finset.mem_filter.mp hf2).1 h12)
    have hd13 := disjoint_faceInt_opp_sides hab ha1 hb1 ha3 hb3 hcr1 hcr3
      (K.disj_f_f _ (Finset.mem_filter.mp hf1).1 _ (Finset.mem_filter.mp hf3).1 h13)
    have hd23 := disjoint_faceInt_opp_sides hab ha2 hb2 ha3 hb3 hcr2 hcr3
      (K.disj_f_f _ (Finset.mem_filter.mp hf2).1 _ (Finset.mem_filter.mp hf3).1 h23)
    -- Three nonzero reals cannot all have pairwise negative products!
    have hprod : (cross2 a b c₁ * cross2 a b c₂) * (cross2 a b c₁ * cross2 a b c₃) *
        (cross2 a b c₂ * cross2 a b c₃) = (cross2 a b c₁ * cross2 a b c₂ * cross2 a b c₃) ^ 2 := by ring
    have hneg : (cross2 a b c₁ * cross2 a b c₂) * (cross2 a b c₁ * cross2 a b c₃) *
        (cross2 a b c₂ * cross2 a b c₃) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hd12 hd13) hd23
    linarith [sq_nonneg (cross2 a b c₁ * cross2 a b c₂ * cross2 a b c₃)]

/-- Convex quadrilateral cell partition identity for edge flips:
if `cross2 A B C * cross2 A B D < 0` and `cross2 C D A * cross2 C D B < 0`, then
`faceInt {A, C, D} ∪ faceInt {B, C, D} ∪ openSeg C D = faceInt {A, B, C} ∪ faceInt {A, B, D} ∪ openSeg A B`,
and the three pieces on the left are pairwise disjoint! -/
lemma convex_quad_partition {A B C D : Pt}
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D)
    (hoppAB : cross2 A B C * cross2 A B D < 0)
    (hoppCD : cross2 C D A * cross2 C D B < 0) :
    (faceInt {A, C, D} ∪ faceInt {B, C, D} ∪ openSeg C D =
     faceInt {A, B, C} ∪ faceInt {A, B, D} ∪ openSeg A B) ∧
    Disjoint (faceInt {A, C, D}) (faceInt {B, C, D}) ∧
    Disjoint (openSeg C D) (faceInt {A, C, D}) ∧
    Disjoint (openSeg C D) (faceInt {B, C, D}) := by
  -- Characterize any p in the open convex quad via strict signs of cross2 along the 4 boundary edges!
  -- Wait: even simpler! Direct barycentric re-expansion using the diagonal intersection O!
  -- First prove one inclusion `faceInt {A, C, D} ∪ faceInt {B, C, D} ∪ openSeg C D ⊆ ...`, then apply symmetrically!
  have hcrABC : cross2 A B C ≠ 0 := fun h => by rw [h, zero_mul] at hoppAB; exact lt_irrefl 0 hoppAB
  have hcrABD : cross2 A B D ≠ 0 := fun h => by rw [h, mul_zero] at hoppAB; exact lt_irrefl 0 hoppAB
  have hcrCDA : cross2 C D A ≠ 0 := fun h => by rw [h, zero_mul] at hoppCD; exact lt_irrefl 0 hoppCD
  have hcrCDB : cross2 C D B ≠ 0 := fun h => by rw [h, mul_zero] at hoppCD; exact lt_irrefl 0 hoppCD
  have hone_dir : ∀ {X Y Z W : Pt},
      X ≠ Y → X ≠ Z → X ≠ W → Y ≠ Z → Y ≠ W → Z ≠ W →
      cross2 X Y Z * cross2 X Y W < 0 → cross2 Z W X * cross2 Z W Y < 0 →
      faceInt {X, Z, W} ∪ faceInt {Y, Z, W} ∪ openSeg Z W ⊆
      faceInt {X, Y, Z} ∪ faceInt {X, Y, W} ∪ openSeg X Y := by
    intro X Y Z W hXY hXZ hXW hYZ hYW hZW h1 h2
    -- Express the intersection of segments XY and ZW:
    -- Let s = cross2 X Y Z / (cross2 X Y Z - cross2 X Y W) ∈ (0, 1)
    -- and t = cross2 Z W X / (cross2 Z W X - cross2 Z W Y) ∈ (0, 1).
    -- Check: (1 - t) X + t Y = (1 - s) Z + s W!
    have hd1 : cross2 X Y Z - cross2 X Y W ≠ 0 := by
      intro h; have : cross2 X Y Z = cross2 X Y W := sub_eq_zero.mp h
      rw [this] at h1; linarith [sq_nonneg (cross2 X Y W)]
    have hd2 : cross2 Z W X - cross2 Z W Y ≠ 0 := by
      intro h; have : cross2 Z W X = cross2 Z W Y := sub_eq_zero.mp h
      rw [this] at h2; linarith [sq_nonneg (cross2 Z W Y)]
    -- Note cross2 X Y Z - cross2 X Y W = cross2 Z W Y - cross2 Z W X!
    have hdiag_eq : cross2 X Y Z - cross2 X Y W = -(cross2 Z W X - cross2 Z W Y) := by unfold cross2; ring
    set s := cross2 X Y Z / (cross2 X Y Z - cross2 X Y W)
    set t := cross2 Z W X / (cross2 Z W X - cross2 Z W Y)
    have hs0 : 0 < s := by
      dsimp only [s]; rw [div_pos_iff]
      rcases lt_or_gt_of_ne (show cross2 X Y Z ≠ 0 by intro h; rw [h, zero_mul] at h1; exact lt_irrefl 0 h1) with hz | hz
      · have hw : 0 < cross2 X Y W := by nlinarith
        exact Or.inr ⟨hz, by linarith⟩
      · have hw : cross2 X Y W < 0 := by nlinarith
        exact Or.inl ⟨hz, by linarith⟩
    have hs1 : s < 1 := by
      have : 1 - s = -cross2 X Y W / (cross2 X Y Z - cross2 X Y W) := by dsimp only [s]; field_simp [hd1]; ring
      have hpos : 0 < 1 - s := by
        rw [this, div_pos_iff]
        rcases lt_or_gt_of_ne (show cross2 X Y Z ≠ 0 by intro h; rw [h, zero_mul] at h1; exact lt_irrefl 0 h1) with hz | hz
        · have hw : 0 < cross2 X Y W := by nlinarith
          exact Or.inr ⟨by linarith, by linarith⟩
        · have hw : cross2 X Y W < 0 := by nlinarith
          exact Or.inl ⟨by linarith, by linarith⟩
      linarith
    have ht0 : 0 < t := by
      dsimp only [t]; rw [div_pos_iff]
      rcases lt_or_gt_of_ne (show cross2 Z W X ≠ 0 by intro h; rw [h, zero_mul] at h2; exact lt_irrefl 0 h2) with hx | hx
      · have hy : 0 < cross2 Z W Y := by nlinarith
        exact Or.inr ⟨hx, by linarith⟩
      · have hy : cross2 Z W Y < 0 := by nlinarith
        exact Or.inl ⟨hx, by linarith⟩
    have ht1 : t < 1 := by
      have : 1 - t = -cross2 Z W Y / (cross2 Z W X - cross2 Z W Y) := by dsimp only [t]; field_simp [hd2]; ring
      have hpos : 0 < 1 - t := by
        rw [this, div_pos_iff]
        rcases lt_or_gt_of_ne (show cross2 Z W X ≠ 0 by intro h; rw [h, zero_mul] at h2; exact lt_irrefl 0 h2) with hx | hx
        · have hy : 0 < cross2 Z W Y := by nlinarith
          exact Or.inr ⟨by linarith, by linarith⟩
        · have hy : cross2 Z W Y < 0 := by nlinarith
          exact Or.inl ⟨by linarith, by linarith⟩
      linarith
    -- Affine relation: (1 - t) • X + t • Y = (1 - s) • Z + s • W!
    have hO : (1 - t) • X + t • Y = (1 - s) • Z + s • W := by
      apply pt_ext
      · change (1 - t) * X 0 + t * Y 0 = (1 - s) * Z 0 + s * W 0
        dsimp only [s, t]; rw [hdiag_eq]; field_simp [hd2]; unfold cross2; ring
      · change (1 - t) * X 1 + t * Y 1 = (1 - s) * Z 1 + s * W 1
        dsimp only [s, t]; rw [hdiag_eq]; field_simp [hd2]; unfold cross2; ring
    -- Any convex combination p = a X + b Y + c Z + d W with a,b,c,d ≥ 0, a+b+c+d=1,
    -- and (a + b > 0, c + d > 0) or (a = b = 0, c, d > 0) can eliminate either c or d using hO!
    have hcomb : ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → a + b + c + d = 1 →
        (0 < c ∧ 0 < d) →
        a • X + b • Y + c • Z + d • W ∈ faceInt {X, Y, Z} ∪ faceInt {X, Y, W} ∪ openSeg X Y := by
      intro a b c d ha hb hc hd hsum ⟨hc0, hd0⟩
      -- Compare c / (1 - s) and d / s:
      by_cases hcmp : c * s < d * (1 - s)
      · -- Eliminate c using Z = ((1 - t) X + t Y - s W) / (1 - s):
        set lam := c / (1 - s)
        have hlam0 : 0 < lam := div_pos hc0 (by linarith)
        have hW : 0 < d - lam * s := by
          dsimp only [lam]; rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; exact hcmp
        have hp_eq : a • X + b • Y + c • Z + d • W =
            (a + lam * (1 - t)) • X + (b + lam * t) • Y + (d - lam * s) • W := by
          apply pt_ext
          · have h0 : (1 - t) * X 0 + t * Y 0 = (1 - s) * Z 0 + s * W 0 := congrArg (fun q : Pt => q 0) hO
            change a * X 0 + b * Y 0 + c * Z 0 + d * W 0 =
              (a + lam * (1 - t)) * X 0 + (b + lam * t) * Y 0 + (d - lam * s) * W 0
            have hZ : c * Z 0 = lam * ((1 - t) * X 0 + t * Y 0 - s * W 0) := by
              dsimp only [lam]; field_simp [show (1 - s : ℝ) ≠ 0 by linarith]; linarith
            linarith
          · have h1' : (1 - t) * X 1 + t * Y 1 = (1 - s) * Z 1 + s * W 1 := congrArg (fun q : Pt => q 1) hO
            change a * X 1 + b * Y 1 + c * Z 1 + d * W 1 =
              (a + lam * (1 - t)) * X 1 + (b + lam * t) * Y 1 + (d - lam * s) * W 1
            have hZ : c * Z 1 = lam * ((1 - t) * X 1 + t * Y 1 - s * W 1) := by
              dsimp only [lam]; field_simp [show (1 - s : ℝ) ≠ 0 by linarith]; linarith
            linarith
        left; right; rw [hp_eq]
        refine (mem_faceInt_triple hXY hXW hYW).mpr ⟨a + lam * (1 - t), b + lam * t, d - lam * s,
          by nlinarith, by nlinarith, hW, ?_, rfl⟩
        have : lam * (1 - s) = c := div_mul_cancel₀ c (by linarith)
        linarith
      · push Not at hcmp
        by_cases hgt : d * (1 - s) < c * s
        · -- Eliminate d using W = ((1 - t) X + t Y - (1 - s) Z) / s:
          set lam := d / s
          have hlam0 : 0 < lam := div_pos hd0 hs0
          have hZ : 0 < c - lam * (1 - s) := by
            dsimp only [lam]; rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ hs0]; exact hgt
          have hp_eq : a • X + b • Y + c • Z + d • W =
              (a + lam * (1 - t)) • X + (b + lam * t) • Y + (c - lam * (1 - s)) • Z := by
            apply pt_ext
            · have h0 : (1 - t) * X 0 + t * Y 0 = (1 - s) * Z 0 + s * W 0 := congrArg (fun q : Pt => q 0) hO
              change a * X 0 + b * Y 0 + c * Z 0 + d * W 0 =
                (a + lam * (1 - t)) * X 0 + (b + lam * t) * Y 0 + (c - lam * (1 - s)) * Z 0
              have hW : d * W 0 = lam * ((1 - t) * X 0 + t * Y 0 - (1 - s) * Z 0) := by
                dsimp only [lam]; field_simp [ne_of_gt hs0]; linarith
              linarith
            · have h1' : (1 - t) * X 1 + t * Y 1 = (1 - s) * Z 1 + s * W 1 := congrArg (fun q : Pt => q 1) hO
              change a * X 1 + b * Y 1 + c * Z 1 + d * W 1 =
                (a + lam * (1 - t)) * X 1 + (b + lam * t) * Y 1 + (c - lam * (1 - s)) * Z 1
              have hW : d * W 1 = lam * ((1 - t) * X 1 + t * Y 1 - (1 - s) * Z 1) := by
                dsimp only [lam]; field_simp [ne_of_gt hs0]; linarith
              linarith
          left; left; rw [hp_eq]
          refine (mem_faceInt_triple hXY hXZ hYZ).mpr ⟨a + lam * (1 - t), b + lam * t, c - lam * (1 - s),
            by nlinarith, by nlinarith, hZ, ?_, rfl⟩
          have : lam * s = d := div_mul_cancel₀ d (ne_of_gt hs0)
          linarith
        · -- Equality c * s = d * (1 - s): lands on openSeg X Y!
          have heq : c * s = d * (1 - s) := le_antisymm (not_lt.mp hgt) hcmp
          set lam := c + d
          have hlam0 : 0 < lam := by linarith
          have hc_eq : c = lam * (1 - s) := by dsimp only [lam]; linarith
          have hd_eq : d = lam * s := by dsimp only [lam]; linarith
          have hp_eq : a • X + b • Y + c • Z + d • W = (a + lam * (1 - t)) • X + (b + lam * t) • Y := by
            apply pt_ext
            · have h0 : (1 - t) * X 0 + t * Y 0 = (1 - s) * Z 0 + s * W 0 := congrArg (fun q : Pt => q 0) hO
              change a * X 0 + b * Y 0 + c * Z 0 + d * W 0 = (a + lam * (1 - t)) * X 0 + (b + lam * t) * Y 0
              rw [hc_eq, hd_eq]; linear_combination -lam * h0
            · have h1' : (1 - t) * X 1 + t * Y 1 = (1 - s) * Z 1 + s * W 1 := congrArg (fun q : Pt => q 1) hO
              change a * X 1 + b * Y 1 + c * Z 1 + d * W 1 = (a + lam * (1 - t)) * X 1 + (b + lam * t) * Y 1
              rw [hc_eq, hd_eq]; linear_combination -lam * h1'
          right; rw [hp_eq]
          refine ⟨b + lam * t, by nlinarith, by nlinarith, ?_⟩
          have : 1 - (b + lam * t) = a + lam * (1 - t) := by dsimp only [lam]; linarith
          rw [this]
    intro p hp
    rcases hp with (hp | hp) | hp
    · obtain ⟨u, v, w, hu, hv, hw, hsum, rfl⟩ := (mem_faceInt_triple hXZ hXW hZW).mp hp
      simpa [zero_smul, add_zero] using hcomb u 0 v w (le_of_lt hu) le_rfl (le_of_lt hv) (le_of_lt hw) (by linarith) ⟨hv, hw⟩
    · obtain ⟨u, v, w, hu, hv, hw, hsum, rfl⟩ := (mem_faceInt_triple hYZ hYW hZW).mp hp
      simpa [zero_smul, zero_add] using hcomb 0 u v w le_rfl (le_of_lt hu) (le_of_lt hv) (le_of_lt hw) (by linarith) ⟨hv, hw⟩
    · obtain ⟨u, hu0, hu1, rfl⟩ := hp
      simpa [zero_smul, zero_add] using hcomb 0 0 (1 - u) u le_rfl le_rfl (by linarith) (le_of_lt hu0) (by ring) ⟨by linarith, hu0⟩
  have hsub1 := hone_dir hAB hAC hAD hBC hBD hCD hoppAB hoppCD
  have hsub2 : faceInt {A, B, C} ∪ faceInt {A, B, D} ∪ openSeg A B ⊆
      faceInt {A, C, D} ∪ faceInt {B, C, D} ∪ openSeg C D := by
    have h := hone_dir hCD hAC.symm hBC.symm hAD.symm hBD.symm hAB hoppCD hoppAB
    have he1 : ({C, A, B} : Finset Pt) = {A, B, C} := by ext x; simp; tauto
    have he2 : ({D, A, B} : Finset Pt) = {A, B, D} := by ext x; simp; tauto
    have he3 : ({C, D, A} : Finset Pt) = {A, C, D} := by ext x; simp; tauto
    have he4 : ({C, D, B} : Finset Pt) = {B, C, D} := by ext x; simp; tauto
    rw [he1, he2, he3, he4] at h; exact h
  -- Pairwise disjointness via sign of cross2 C D p:
  have hcross_seg : ∀ {p : Pt}, p ∈ openSeg C D → cross2 C D p = 0 := by
    rintro p ⟨t, _, _, rfl⟩
    unfold cross2
    change (D 0 - C 0) * (((1 - t) * C 1 + t * D 1) - C 1) - (D 1 - C 1) * (((1 - t) * C 0 + t * D 0) - C 0) = 0
    ring
  refine ⟨Set.Subset.antisymm hsub1 hsub2, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; intro p hp1 hp2
    have h1 : 0 < cross2 C D A * cross2 C D p := by
      obtain ⟨u, v, w, hu, _, _, hsum, rfl⟩ := (mem_faceInt_triple hAC hAD hCD).mp hp1
      have hcr : cross2 C D (u • A + v • C + w • D) = u * cross2 C D A := by
        unfold cross2; change (D 0 - C 0) * ((u * A 1 + v * C 1 + w * D 1) - C 1) -
          (D 1 - C 1) * ((u * A 0 + v * C 0 + w * D 0) - C 0) = _
        have hC0 : C 0 = (u + v + w) * C 0 := by rw [hsum, one_mul]
        have hC1 : C 1 = (u + v + w) * C 1 := by rw [hsum, one_mul]
        calc (D 0 - C 0) * ((u * A 1 + v * C 1 + w * D 1) - C 1) -
              (D 1 - C 1) * ((u * A 0 + v * C 0 + w * D 0) - C 0)
            = (D 0 - C 0) * ((u * A 1 + v * C 1 + w * D 1) - (u + v + w) * C 1) -
              (D 1 - C 1) * ((u * A 0 + v * C 0 + w * D 0) - (u + v + w) * C 0) := by rw [← hC0, ← hC1]
          _ = u * ((D 0 - C 0) * (A 1 - C 1) - (D 1 - C 1) * (A 0 - C 0)) := by ring
      rw [hcr]; nlinarith [sq_pos_of_ne_zero hcrCDA]
    have h2 : 0 < cross2 C D B * cross2 C D p := by
      obtain ⟨u, v, w, hu, _, _, hsum, rfl⟩ := (mem_faceInt_triple hBC hBD hCD).mp hp2
      have hcr : cross2 C D (u • B + v • C + w • D) = u * cross2 C D B := by
        unfold cross2; change (D 0 - C 0) * ((u * B 1 + v * C 1 + w * D 1) - C 1) -
          (D 1 - C 1) * ((u * B 0 + v * C 0 + w * D 0) - C 0) = _
        have hC0 : C 0 = (u + v + w) * C 0 := by rw [hsum, one_mul]
        have hC1 : C 1 = (u + v + w) * C 1 := by rw [hsum, one_mul]
        calc (D 0 - C 0) * ((u * B 1 + v * C 1 + w * D 1) - C 1) -
              (D 1 - C 1) * ((u * B 0 + v * C 0 + w * D 0) - C 0)
            = (D 0 - C 0) * ((u * B 1 + v * C 1 + w * D 1) - (u + v + w) * C 1) -
              (D 1 - C 1) * ((u * B 0 + v * C 0 + w * D 0) - (u + v + w) * C 0) := by rw [← hC0, ← hC1]
          _ = u * ((D 0 - C 0) * (B 1 - C 1) - (D 1 - C 1) * (B 0 - C 0)) := by ring
      rw [hcr]; nlinarith [sq_pos_of_ne_zero hcrCDB]
    have hprod : (cross2 C D A * cross2 C D p) * (cross2 C D B * cross2 C D p) =
        (cross2 C D A * cross2 C D B) * (cross2 C D p) ^ 2 := by ring
    have hpos : 0 < (cross2 C D A * cross2 C D p) * (cross2 C D B * cross2 C D p) := mul_pos h1 h2
    have hnonpos : (cross2 C D A * cross2 C D B) * (cross2 C D p) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt hoppCD) (sq_nonneg _)
    linarith
  · rw [Set.disjoint_left]; intro p hp1 hp2
    have h0 := hcross_seg hp1
    obtain ⟨u, v, w, hu, _, _, hsum, rfl⟩ := (mem_faceInt_triple hAC hAD hCD).mp hp2
    have hcr : cross2 C D (u • A + v • C + w • D) = u * cross2 C D A := by
      unfold cross2; change (D 0 - C 0) * ((u * A 1 + v * C 1 + w * D 1) - C 1) -
        (D 1 - C 1) * ((u * A 0 + v * C 0 + w * D 0) - C 0) = _
      have hC0 : C 0 = (u + v + w) * C 0 := by rw [hsum, one_mul]
      have hC1 : C 1 = (u + v + w) * C 1 := by rw [hsum, one_mul]
      calc (D 0 - C 0) * ((u * A 1 + v * C 1 + w * D 1) - C 1) -
            (D 1 - C 1) * ((u * A 0 + v * C 0 + w * D 0) - C 0)
          = (D 0 - C 0) * ((u * A 1 + v * C 1 + w * D 1) - (u + v + w) * C 1) -
            (D 1 - C 1) * ((u * A 0 + v * C 0 + w * D 0) - (u + v + w) * C 0) := by rw [← hC0, ← hC1]
        _ = u * ((D 0 - C 0) * (A 1 - C 1) - (D 1 - C 1) * (A 0 - C 0)) := by ring
    rw [hcr] at h0; exact mul_ne_zero (ne_of_gt hu) hcrCDA h0
  · rw [Set.disjoint_left]; intro p hp1 hp2
    have h0 := hcross_seg hp1
    obtain ⟨u, v, w, hu, _, _, hsum, rfl⟩ := (mem_faceInt_triple hBC hBD hCD).mp hp2
    have hcr : cross2 C D (u • B + v • C + w • D) = u * cross2 C D B := by
      unfold cross2; change (D 0 - C 0) * ((u * B 1 + v * C 1 + w * D 1) - C 1) -
        (D 1 - C 1) * ((u * B 0 + v * C 0 + w * D 0) - C 0) = _
      have hC0 : C 0 = (u + v + w) * C 0 := by rw [hsum, one_mul]
      have hC1 : C 1 = (u + v + w) * C 1 := by rw [hsum, one_mul]
      calc (D 0 - C 0) * ((u * B 1 + v * C 1 + w * D 1) - C 1) -
            (D 1 - C 1) * ((u * B 0 + v * C 0 + w * D 0) - C 0)
          = (D 0 - C 0) * ((u * B 1 + v * C 1 + w * D 1) - (u + v + w) * C 1) -
            (D 1 - C 1) * ((u * B 0 + v * C 0 + w * D 0) - (u + v + w) * C 0) := by rw [← hC0, ← hC1]
        _ = u * ((D 0 - C 0) * (B 1 - C 1) - (D 1 - C 1) * (B 0 - C 0)) := by ring
    rw [hcr] at h0; exact mul_ne_zero (ne_of_gt hu) hcrCDB h0

/-- Strict convexity of a quad `A-C-B-D` when `AB` is longest (`|AB| ≥ |AC|, |BC|, |AD|, |BD| > 0`)
and `C, D` lie on opposite sides of `AB`: automatically `A, B` lie on opposite sides of `CD`! -/
lemma longest_diag_implies_convex {A B C D : Pt}
    (hac0 : 0 < dist A C) (hbc0 : 0 < dist B C) (had0 : 0 < dist A D) (hbd0 : 0 < dist B D)
    (hac : dist A C ≤ dist A B) (hbc : dist B C ≤ dist A B)
    (had : dist A D ≤ dist A B) (hbd : dist B D ≤ dist A B)
    (hoppAB : cross2 A B C * cross2 A B D < 0) :
    cross2 C D A * cross2 C D B < 0 := by
  -- Algebraic identity using orthogonal projection onto AB:
  -- dotAt B A C = (|AB|^2 + |AC|^2 - |BC|^2) / 2 > 0 (since |AB| ≥ |BC| and |AC| > 0)!
  -- dotAt A B C = (|AB|^2 + |BC|^2 - |AC|^2) / 2 > 0!
  -- Similarly dotAt B A D > 0 and dotAt A B D > 0!
  -- Now check the EXACT polynomial identities (pure `ring`!):
  --   distSq A B * cross2 C D A = -(dotAt B A D * cross2 A B C - dotAt B A C * cross2 A B D)
  --   distSq A B * cross2 C D B = (dotAt A B D * cross2 A B C - dotAt A B C * cross2 A B D)!!
  -- Since cross2 A B C and cross2 A B D have OPPOSITE signs, the two terms in each bracket have the SAME sign!
  -- So distSq A B * cross2 C D A and distSq A B * cross2 C D B have OPPOSITE signs!
  have hd_pos : 0 < distSq A B := by rw [distSq_eq_dist_sq]; nlinarith
  have h1 : 0 < dotAt B A C := by
    have h := two_dotAt_eq B A C
    rw [distSq_eq_dist_sq, distSq_eq_dist_sq, distSq_eq_dist_sq] at h
    nlinarith [dist_nonneg (x := A) (y := B)]
  have h2 : 0 < dotAt A B C := by
    have h := two_dotAt_eq A B C
    rw [distSq_eq_dist_sq, distSq_eq_dist_sq, distSq_eq_dist_sq, dist_comm B A] at h
    nlinarith [dist_nonneg (x := A) (y := B)]
  have h3 : 0 < dotAt B A D := by
    have h := two_dotAt_eq B A D
    rw [distSq_eq_dist_sq, distSq_eq_dist_sq, distSq_eq_dist_sq] at h
    nlinarith [dist_nonneg (x := A) (y := B)]
  have h4 : 0 < dotAt A B D := by
    have h := two_dotAt_eq A B D
    rw [distSq_eq_dist_sq, distSq_eq_dist_sq, distSq_eq_dist_sq, dist_comm B A] at h
    nlinarith [dist_nonneg (x := A) (y := B)]
  have hidA : distSq A B * cross2 C D A = -(dotAt B A D * cross2 A B C - dotAt B A C * cross2 A B D) := by
    unfold distSq cross2 dotAt; ring
  have hidB : distSq A B * cross2 C D B = dotAt A B D * cross2 A B C - dotAt A B C * cross2 A B D := by
    unfold distSq cross2 dotAt; ring
  have hcrC : cross2 A B C ≠ 0 := fun h => by rw [h, zero_mul] at hoppAB; exact lt_irrefl 0 hoppAB
  have hprod : (distSq A B) ^ 2 * (cross2 C D A * cross2 C D B) =
      (distSq A B * cross2 C D A) * (distSq A B * cross2 C D B) := by ring
  have hneg : (distSq A B * cross2 C D A) * (distSq A B * cross2 C D B) < 0 := by
    rw [hidA, hidB]
    rcases lt_or_gt_of_ne hcrC with hC | hC
    · have hD : 0 < cross2 A B D := by nlinarith
      have hbr1 : dotAt B A D * cross2 A B C - dotAt B A C * cross2 A B D < 0 := by nlinarith
      have hbr2 : dotAt A B D * cross2 A B C - dotAt A B C * cross2 A B D < 0 := by nlinarith
      nlinarith
    · have hD : cross2 A B D < 0 := by nlinarith
      have hbr1 : 0 < dotAt B A D * cross2 A B C - dotAt B A C * cross2 A B D := by nlinarith
      have hbr2 : 0 < dotAt A B D * cross2 A B C - dotAt A B C * cross2 A B D := by nlinarith
      nlinarith
  nlinarith [sq_pos_of_pos hd_pos]

/-- Area preservation under diagonal flip of a strictly convex quadrilateral `A-C-B-D`. -/
lemma quad_normArea_flip_eq {A B C D : Pt}
    (hoppAB : cross2 A B C * cross2 A B D < 0)
    (hoppCD : cross2 C D A * cross2 C D B < 0) :
    normArea A C D + normArea B C D = normArea A B C + normArea A B D := by
  have hcrABC : cross2 A B C ≠ 0 := fun h => by rw [h, zero_mul] at hoppAB; exact lt_irrefl 0 hoppAB
  have hcrCDA : cross2 C D A ≠ 0 := fun h => by rw [h, zero_mul] at hoppCD; exact lt_irrefl 0 hoppCD
  have hid : cross2 A B C - cross2 A B D = cross2 C D B - cross2 C D A := by unfold cross2; ring
  have hsum_abs : |cross2 A B C| + |cross2 A B D| = |cross2 C D A| + |cross2 C D B| := by
    have h1 : |cross2 A B C - cross2 A B D| = |cross2 A B C| + |cross2 A B D| := by
      rcases lt_or_gt_of_ne hcrABC with hA | hA
      · have hB : 0 < cross2 A B D := by nlinarith
        rw [abs_of_neg hA, abs_of_pos hB, abs_of_neg (by linarith)]; ring
      · have hB : cross2 A B D < 0 := by nlinarith
        rw [abs_of_pos hA, abs_of_neg hB, abs_of_pos (by linarith)]; ring
    have h2 : |cross2 C D B - cross2 C D A| = |cross2 C D A| + |cross2 C D B| := by
      rcases lt_or_gt_of_ne hcrCDA with hA | hA
      · have hB : 0 < cross2 C D B := by nlinarith
        rw [abs_of_neg hA, abs_of_pos hB, abs_of_pos (by linarith)]; ring
      · have hB : cross2 C D B < 0 := by nlinarith
        rw [abs_of_pos hA, abs_of_neg hB, abs_of_neg (by linarith)]; ring
    rw [← h1, hid, h2]
  have hca : |cross2 A C D| = |cross2 C D A| := by
    have : cross2 A C D = cross2 C D A := by unfold cross2; ring
    rw [this]
  have hcb : |cross2 B C D| = |cross2 C D B| := by
    have : cross2 B C D = cross2 C D B := by unfold cross2; ring
    rw [this]
  unfold normArea triArea
  rw [hca, hcb]
  have h1 : 4 * (|cross2 C D A| / 2) / Real.sqrt 3 + 4 * (|cross2 C D B| / 2) / Real.sqrt 3 =
      2 * (|cross2 C D A| + |cross2 C D B|) / Real.sqrt 3 := by ring
  have h2 : 4 * (|cross2 A B C| / 2) / Real.sqrt 3 + 4 * (|cross2 A B D| / 2) / Real.sqrt 3 =
      2 * (|cross2 A B C| + |cross2 A B D|) / Real.sqrt 3 := by ring
  rw [h1, h2, hsum_abs]

/-- All possible unordered edges on `V`. -/
noncomputable def allEdges (V : Finset Pt) : Finset (Sym2 Pt) :=
  (V ×ˢ V).image (fun p => s(p.1, p.2))

lemma edges_subset_allEdges {V : Finset Pt} (K : PlanarComplex V) : K.edges ⊆ allEdges V := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
      ⟨K.edges_sub s(a, b) he a (Sym2.mem_mk_left a b),
       K.edges_sub s(a, b) he b (Sym2.mem_mk_right a b)⟩, rfl⟩

/-- Finite rank of an edge set `E ⊆ allEdges V` ordered by total Euclidean edge length. -/
noncomputable def edgeRank (V : Finset Pt) (E : Finset (Sym2 Pt)) : ℕ :=
  ((allEdges V).powerset.filter (fun E' => ∑ e ∈ E', edgeLen e < ∑ e ∈ E, edgeLen e)).card

lemma edgeRank_lt {V : Finset Pt} {E₁ E₂ : Finset (Sym2 Pt)}
    (h1 : E₁ ⊆ allEdges V) (hlt : ∑ e ∈ E₁, edgeLen e < ∑ e ∈ E₂, edgeLen e) :
    edgeRank V E₁ < edgeRank V E₂ := by
  unfold edgeRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨E₁, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h1, hlt⟩,
      fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
  · intro E' hE'
    rcases Finset.mem_filter.mp hE' with ⟨hp, hlt'⟩
    exact Finset.mem_filter.mpr ⟨hp, lt_trans hlt' hlt⟩

/-- Helper: extract the third vertex of a face incident to edge `s(a, b)`. -/
private lemma incFace_third_vertex {V : Finset Pt} (K : PlanarComplex V)
    {a b : Pt} (hab : a ≠ b) {f : Finset Pt} (hf : f ∈ incFaces K s(a, b)) :
    ∃ c : Pt, a ≠ c ∧ b ≠ c ∧ f = {a, b, c} ∧ cross2 a b c ≠ 0 := by
  rw [incFaces, Finset.mem_filter] at hf
  have ha : a ∈ f := hf.2 a (Sym2.mem_mk_left a b)
  have hb : b ∈ f := hf.2 b (Sym2.mem_mk_right a b)
  have hc3 := K.faces_card f hf.1
  have hsub : ({a, b} : Finset Pt) ⊆ f := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hrem : (f \ ({a, b} : Finset Pt)).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hab]; omega
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrem
  have hc_mem : c ∈ f \ ({a, b} : Finset Pt) := by rw [hc_eq]; simp
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc_mem
  have hfeq : f = {a, b, c} := by
    ext x; constructor
    · intro hx
      by_cases hxa : x = a
      · subst hxa; simp
      · by_cases hxb : x = b
        · subst hxb; simp
        · have : x ∈ f \ ({a, b} : Finset Pt) := Finset.mem_sdiff.mpr ⟨hx, by simp [hxa, hxb]⟩
          rw [hc_eq, Finset.mem_singleton] at this; subst this; simp
    · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> first | exact ha | exact hb | exact hc_mem.1
  have hcr := K.faces_nondeg a b c (hfeq ▸ hf.1) hab (Ne.symm hc_mem.2.1) (Ne.symm hc_mem.2.2)
  exact ⟨c, Ne.symm hc_mem.2.1, Ne.symm hc_mem.2.2, hfeq, hcr⟩

/-- Helper: `e` is an edge of `{a, b, c}` iff `∀ v ∈ e, v ∈ {a, b, c}` (for non-diagonal `e`). -/
private lemma edge_in_triple_iff {a b c : Pt} {e : Sym2 Pt} (hnd : ¬ e.IsDiag) :
    (∀ v ∈ e, v ∈ ({a, b, c} : Finset Pt)) ↔ e = s(a, b) ∨ e = s(a, c) ∨ e = s(b, c) := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := fun h => hnd (by subst h; rfl)
    constructor
    · intro h
      have hu := h u (Sym2.mem_mk_left u v)
      have hv := h v (Sym2.mem_mk_right u v)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl huv
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Sym2.eq_swap)
      · exact absurd rfl huv
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inr (Or.inr Sym2.eq_swap)
      · exact absurd rfl huv
    · rintro (h | h | h) <;> (rw [h]; intro x hx; rw [Sym2.mem_iff] at hx; rcases hx with rfl | rfl <;> simp)

set_option maxHeartbeats 800000 in
/-- Flip step (Subcase 2b of Folkman–Graham): flipping diagonal `s(A, B) ↦ s(C, D)` when
`|CD| < |AB|` preserves face count and `fgDefect`, while strictly decreasing `edgeRank`. -/
private lemma oler_step_inc2_flip {V : Finset Pt} (K : PlanarComplex V) {A B C D : Pt}
    (hemax_e : s(A, B) ∈ K.edges) (hinc2 : edgeInc K s(A, B) = 2)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (hAD : A ≠ D) (hBD : B ≠ D) (hCD : C ≠ D)
    (hA_V : A ∈ V) (hB_V : B ∈ V) (hC_V : C ∈ V) (hD_V : D ∈ V)
    (hf1_F : ({A, B, C} : Finset Pt) ∈ K.faces) (hf2_F : ({A, B, D} : Finset Pt) ∈ K.faces)
    (hf12 : ({A, B, C} : Finset Pt) ≠ {A, B, D})
    (hf_pair : incFaces K s(A, B) = {{A, B, C}, {A, B, D}})
    (hoppAB : cross2 A B C * cross2 A B D < 0) (hoppCD : cross2 C D A * cross2 C D B < 0)
    (hAC_e : s(A, C) ∈ K.edges) (hBC_e : s(B, C) ∈ K.edges)
    (hAD_e : s(A, D) ∈ K.edges) (hBD_e : s(B, D) ∈ K.edges)
    (hne_AB_AC : s(A, B) ≠ s(A, C)) (hne_AB_BC : s(A, B) ≠ s(B, C))
    (hne_AB_AD : s(A, B) ≠ s(A, D)) (hne_AB_BD : s(A, B) ≠ s(B, D))
    (hne_AB_CD : s(A, B) ≠ s(C, D)) (hne_AC_BC : s(A, C) ≠ s(B, C))
    (hne_AC_AD : s(A, C) ≠ s(A, D)) (hne_AC_BD : s(A, C) ≠ s(B, D))
    (hne_BC_AD : s(B, C) ≠ s(A, D)) (hne_BC_BD : s(B, C) ≠ s(B, D))
    (hne_AD_BD : s(A, D) ≠ s(B, D)) (hne_CD_AC : s(C, D) ≠ s(A, C))
    (hne_CD_BC : s(C, D) ≠ s(B, C)) (hne_CD_AD : s(C, D) ≠ s(A, D))
    (hne_CD_BD : s(C, D) ≠ s(B, D))
    (hcd_ge : dist C D < dist A B) :
    ∃ K' : PlanarComplex V, K'.faces.card = K.faces.card ∧
      edgeRank V K'.edges < edgeRank V K.edges ∧ fgDefect K' = fgDefect K := by
  have ⟨hpart, hdisj_ACD_BCD, hdisj_CD_ACD, hdisj_CD_BCD⟩ :=
    convex_quad_partition hAB hAC hAD hBC hBD hCD hoppAB hoppCD
  have hCD_not_e : s(C, D) ∉ K.edges := by
    intro hmem
    set mid := (1 / 2 : ℝ) • C + (1 / 2 : ℝ) • D
    have hmid_CD : mid ∈ openSeg C D := ⟨1 / 2, by norm_num, by norm_num, by dsimp only [mid]; rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]⟩
    have hmid_old : mid ∈ faceInt {A, B, C} ∪ faceInt {A, B, D} ∪ openSeg A B := by
      rw [← hpart]; right; exact hmid_CD
    rcases hmid_old with (h1 | h2) | h3
    · exact Set.disjoint_left.mp (K.disj_e_f s(C, D) hmem _ hf1_F) hmid_CD h1
    · exact Set.disjoint_left.mp (K.disj_e_f s(C, D) hmem _ hf2_F) hmid_CD h2
    · exact Set.disjoint_left.mp (K.disj_e_e s(C, D) hmem s(A, B) hemax_e hne_AB_CD.symm) hmid_CD h3
  have hACD_not_F : ({A, C, D} : Finset Pt) ∉ K.faces := by
    intro hmem
    set cen := (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • C + (1 / 3 : ℝ) • D
    have hcen_in : cen ∈ faceInt {A, C, D} :=
      (mem_faceInt_triple hAC hAD hCD).mpr ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
    have hcen_old : cen ∈ faceInt {A, B, C} ∪ faceInt {A, B, D} ∪ openSeg A B := by
      rw [← hpart]; left; left; exact hcen_in
    have hne1 : ({A, C, D} : Finset Pt) ≠ {A, B, C} := fun h => by
      have hD : D ∈ ({A, B, C} : Finset Pt) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with h1 | h2 | h3 <;> [exact hAD h1.symm; exact hBD h2.symm; exact hCD h3.symm]
    have hne2 : ({A, C, D} : Finset Pt) ≠ {A, B, D} := fun h => by
      have hC : C ∈ ({A, B, D} : Finset Pt) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with h1 | h2 | h3 <;> [exact hAC h1.symm; exact hBC h2.symm; exact hCD h3]
    rcases hcen_old with (h1 | h2) | h3
    · exact Set.disjoint_left.mp (K.disj_f_f _ hmem _ hf1_F hne1) hcen_in h1
    · exact Set.disjoint_left.mp (K.disj_f_f _ hmem _ hf2_F hne2) hcen_in h2
    · exact Set.disjoint_left.mp (K.disj_e_f s(A, B) hemax_e _ hmem) h3 hcen_in
  have hBCD_not_F : ({B, C, D} : Finset Pt) ∉ K.faces := by
    intro hmem
    set cen := (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C + (1 / 3 : ℝ) • D
    have hcen_in : cen ∈ faceInt {B, C, D} :=
      (mem_faceInt_triple hBC hBD hCD).mpr ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
    have hcen_old : cen ∈ faceInt {A, B, C} ∪ faceInt {A, B, D} ∪ openSeg A B := by
      rw [← hpart]; left; right; exact hcen_in
    have hne1 : ({B, C, D} : Finset Pt) ≠ {A, B, C} := fun h => by
      have hD : D ∈ ({A, B, C} : Finset Pt) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hD
      rcases hD with h1 | h2 | h3 <;> [exact hAD h1.symm; exact hBD h2.symm; exact hCD h3.symm]
    have hne2 : ({B, C, D} : Finset Pt) ≠ {A, B, D} := fun h => by
      have hC : C ∈ ({A, B, D} : Finset Pt) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with h1 | h2 | h3 <;> [exact hAC h1.symm; exact hBC h2.symm; exact hCD h3]
    rcases hcen_old with (h1 | h2) | h3
    · exact Set.disjoint_left.mp (K.disj_f_f _ hmem _ hf1_F hne1) hcen_in h1
    · exact Set.disjoint_left.mp (K.disj_f_f _ hmem _ hf2_F hne2) hcen_in h2
    · exact Set.disjoint_left.mp (K.disj_e_f s(A, B) hemax_e _ hmem) h3 hcen_in
  have hne_ACD_BCD : ({A, C, D} : Finset Pt) ≠ {B, C, D} := fun h => by
    have hA : A ∈ ({B, C, D} : Finset Pt) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with h1 | h2 | h3 <;> [exact hAB h1; exact hAC h2; exact hAD h3]
  have hcrCDA : cross2 C D A ≠ 0 := fun h => by rw [h, zero_mul] at hoppCD; exact lt_irrefl 0 hoppCD
  have hcrCDB : cross2 C D B ≠ 0 := fun h => by rw [h, mul_zero] at hoppCD; exact lt_irrefl 0 hoppCD
  have hcr_perm : ∀ {x y z u v w : Pt}, ({x, y, z} : Finset Pt) = {u, v, w} →
      x ≠ y → x ≠ z → y ≠ z → u ≠ v → u ≠ w → v ≠ w → cross2 u v w ≠ 0 → cross2 x y z ≠ 0 := by
    intro x y z u v w heq h1 h2 h3 h4 h5 h6 hnz h0
    have hna := normArea_perm_eq heq h1 h2 h3 h4 h5 h6
    unfold normArea triArea at hna
    rw [h0, abs_zero, zero_div, mul_zero, zero_div] at hna
    have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have habs : |cross2 u v w| = 0 := by
      have h4 : 4 * (|cross2 u v w| / 2) = 0 := (div_eq_zero_iff.mp hna.symm).resolve_right (ne_of_gt h3p)
      linarith
    exact hnz (abs_eq_zero.mp habs)
  -- Helper: any old cell outside {f₁, f₂, s(A,B)} is disjoint from the open quad union!
  have hdisj_quad : ∀ {S : Set Pt},
      Disjoint S (faceInt {A, B, C}) → Disjoint S (faceInt {A, B, D}) → Disjoint S (openSeg A B) →
      Disjoint S (faceInt {A, C, D}) ∧ Disjoint S (faceInt {B, C, D}) ∧ Disjoint S (openSeg C D) := by
    intro S h1 h2 h3
    have hunion : Disjoint S (faceInt {A, B, C} ∪ faceInt {A, B, D} ∪ openSeg A B) :=
      (h1.union_right h2).union_right h3
    rw [← hpart] at hunion
    refine ⟨hunion.mono_right (fun _ hp => Or.inl (Or.inl hp)),
            hunion.mono_right (fun _ hp => Or.inl (Or.inr hp)),
            hunion.mono_right (fun _ hp => Or.inr hp)⟩
  let F_rem := (K.faces.erase {A, B, C}).erase {A, B, D}
  let E_rem := K.edges.erase s(A, B)
  let K' : PlanarComplex V := {
    edges := insert s(C, D) E_rem
    faces := insert {A, C, D} (insert {B, C, D} F_rem)
    edges_sub := fun e he v hv => by
      rcases Finset.mem_insert.mp he with rfl | he'
      · rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> assumption
      · exact K.edges_sub e (Finset.mem_of_mem_erase he') v hv
    edges_nodiag := fun e he => by
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact fun h => hCD h
      · exact K.edges_nodiag e (Finset.mem_of_mem_erase he')
    faces_card := fun g hg => by
      rcases Finset.mem_insert.mp hg with rfl | hg1
      · exact Finset.card_eq_three.mpr ⟨A, C, D, hAC, hAD, hCD, rfl⟩
      · rcases Finset.mem_insert.mp hg1 with rfl | hg2
        · exact Finset.card_eq_three.mpr ⟨B, C, D, hBC, hBD, hCD, rfl⟩
        · exact K.faces_card g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg2))
    faces_sub := fun g hg => by
      rcases Finset.mem_insert.mp hg with rfl | hg1
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rcases Finset.mem_insert.mp hg1 with rfl | hg2
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        · exact K.faces_sub g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg2))
    faces_edges := fun g hg u hu v hv huv => by
      rcases Finset.mem_insert.mp hg with rfl | hg1
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact absurd rfl huv
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_AB_AC.symm, hAC_e⟩)
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_AB_AD.symm, hAD_e⟩)
        · rw [Sym2.eq_swap (a := u) (b := v)]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_AB_AC.symm, hAC_e⟩)
        · exact absurd rfl huv
        · exact Finset.mem_insert_self _ _
        · rw [Sym2.eq_swap (a := u) (b := v)]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_AB_AD.symm, hAD_e⟩)
        · rw [Sym2.eq_swap (a := u) (b := v)]; exact Finset.mem_insert_self _ _
        · exact absurd rfl huv
      · rcases Finset.mem_insert.mp hg1 with rfl | hg2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact absurd rfl huv
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_AB_BC.symm, hBC_e⟩)
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_AB_BD.symm, hBD_e⟩)
          · rw [Sym2.eq_swap (a := u) (b := v)]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_AB_BC.symm, hBC_e⟩)
          · exact absurd rfl huv
          · exact Finset.mem_insert_self _ _
          · rw [Sym2.eq_swap (a := u) (b := v)]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_AB_BD.symm, hBD_e⟩)
          · rw [Sym2.eq_swap (a := u) (b := v)]; exact Finset.mem_insert_self _ _
          · exact absurd rfl huv
        · have hgK : g ∈ K.faces := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg2)
          refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, K.faces_edges g hgK u hu v hv huv⟩)
          intro heq
          have hg_inc : g ∈ incFaces K s(A, B) := Finset.mem_filter.mpr
            ⟨hgK, fun w hw => by rw [← heq, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption⟩
          rw [hf_pair, Finset.mem_insert, Finset.mem_singleton] at hg_inc
          rcases hg_inc with rfl | rfl
          · exact (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hg2)) rfl
          · exact (Finset.ne_of_mem_erase hg2) rfl
    faces_nondeg := fun x y z hg hxy hxz hyz => by
      rcases Finset.mem_insert.mp hg with heq | hg1
      · exact hcr_perm (by rw [heq]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hxy hxz hyz hCD hAC.symm hAD.symm hcrCDA
      · rcases Finset.mem_insert.mp hg1 with heq | hg2
        · exact hcr_perm (by rw [heq]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hxy hxz hyz hCD hBC.symm hBD.symm hcrCDB
        · exact K.faces_nondeg x y z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg2)) hxy hxz hyz
    disj_v_e := fun v hv e he => by
      rcases Finset.mem_insert.mp he with rfl | he'
      · intro hmem
        have hold : v ∈ faceInt {A, B, C} ∪ faceInt {A, B, D} ∪ openSeg A B := by
          rw [← hpart]; right; exact hmem
        rcases hold with (h1 | h2) | h3
        · exact K.disj_v_f v hv _ hf1_F h1
        · exact K.disj_v_f v hv _ hf2_F h2
        · exact K.disj_v_e v hv s(A, B) hemax_e h3
      · exact K.disj_v_e v hv e (Finset.mem_of_mem_erase he')
    disj_v_f := fun v hv g hg => by
      rcases Finset.mem_insert.mp hg with rfl | hg1
      · intro hmem
        have hold : v ∈ faceInt {A, B, C} ∪ faceInt {A, B, D} ∪ openSeg A B := by
          rw [← hpart]; left; left; exact hmem
        rcases hold with (h1 | h2) | h3
        · exact K.disj_v_f v hv _ hf1_F h1
        · exact K.disj_v_f v hv _ hf2_F h2
        · exact K.disj_v_e v hv s(A, B) hemax_e h3
      · rcases Finset.mem_insert.mp hg1 with rfl | hg2
        · intro hmem
          have hold : v ∈ faceInt {A, B, C} ∪ faceInt {A, B, D} ∪ openSeg A B := by
            rw [← hpart]; left; right; exact hmem
          rcases hold with (h1 | h2) | h3
          · exact K.disj_v_f v hv _ hf1_F h1
          · exact K.disj_v_f v hv _ hf2_F h2
          · exact K.disj_v_e v hv s(A, B) hemax_e h3
        · exact K.disj_v_f v hv g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg2))
    disj_e_e := fun e₁ h1 e₂ h2 hne => by
      rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
      · exact absurd rfl hne
      · exact (hdisj_quad (K.disj_e_f e₂ (Finset.mem_of_mem_erase h2') _ hf1_F)
          (K.disj_e_f e₂ (Finset.mem_of_mem_erase h2') _ hf2_F)
          (K.disj_e_e e₂ (Finset.mem_of_mem_erase h2') s(A, B) hemax_e (Finset.ne_of_mem_erase h2'))).2.2.symm
      · exact (hdisj_quad (K.disj_e_f e₁ (Finset.mem_of_mem_erase h1') _ hf1_F)
          (K.disj_e_f e₁ (Finset.mem_of_mem_erase h1') _ hf2_F)
          (K.disj_e_e e₁ (Finset.mem_of_mem_erase h1') s(A, B) hemax_e (Finset.ne_of_mem_erase h1'))).2.2
      · exact K.disj_e_e e₁ (Finset.mem_of_mem_erase h1') e₂ (Finset.mem_of_mem_erase h2') hne
    disj_e_f := fun e he g hg => by
      rcases Finset.mem_insert.mp he with rfl | he'
      · rcases Finset.mem_insert.mp hg with rfl | hg1
        · exact hdisj_CD_ACD
        · rcases Finset.mem_insert.mp hg1 with rfl | hg2
          · exact hdisj_CD_BCD
          · exact (hdisj_quad
              (K.disj_f_f g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg2)) _ hf1_F
                (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hg2)))
              (K.disj_f_f g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg2)) _ hf2_F
                (Finset.ne_of_mem_erase hg2))
              (K.disj_e_f s(A, B) hemax_e g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg2))).symm).2.2.symm
      · rcases Finset.mem_insert.mp hg with rfl | hg1
        · exact (hdisj_quad (K.disj_e_f e (Finset.mem_of_mem_erase he') _ hf1_F)
            (K.disj_e_f e (Finset.mem_of_mem_erase he') _ hf2_F)
            (K.disj_e_e e (Finset.mem_of_mem_erase he') s(A, B) hemax_e (Finset.ne_of_mem_erase he'))).1
        · rcases Finset.mem_insert.mp hg1 with rfl | hg2
          · exact (hdisj_quad (K.disj_e_f e (Finset.mem_of_mem_erase he') _ hf1_F)
              (K.disj_e_f e (Finset.mem_of_mem_erase he') _ hf2_F)
              (K.disj_e_e e (Finset.mem_of_mem_erase he') s(A, B) hemax_e (Finset.ne_of_mem_erase he'))).2.1
          · exact K.disj_e_f e (Finset.mem_of_mem_erase he') g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg2))
    disj_f_f := fun g₁ h1 g₂ h2 hne => by
      rcases Finset.mem_insert.mp h1 with rfl | h1a <;> rcases Finset.mem_insert.mp h2 with rfl | h2a
      · exact absurd rfl hne
      · rcases Finset.mem_insert.mp h2a with rfl | h2b
        · exact hdisj_ACD_BCD
        · exact (hdisj_quad
            (K.disj_f_f g₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2b)) _ hf1_F
              (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h2b)))
            (K.disj_f_f g₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2b)) _ hf2_F
              (Finset.ne_of_mem_erase h2b))
            (K.disj_e_f s(A, B) hemax_e g₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2b))).symm).1.symm
      · rcases Finset.mem_insert.mp h1a with rfl | h1b
        · exact hdisj_ACD_BCD.symm
        · exact (hdisj_quad
            (K.disj_f_f g₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1b)) _ hf1_F
              (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h1b)))
            (K.disj_f_f g₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1b)) _ hf2_F
              (Finset.ne_of_mem_erase h1b))
            (K.disj_e_f s(A, B) hemax_e g₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1b))).symm).1
      · rcases Finset.mem_insert.mp h1a with rfl | h1b <;> rcases Finset.mem_insert.mp h2a with rfl | h2b
        · exact absurd rfl hne
        · exact (hdisj_quad
            (K.disj_f_f g₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2b)) _ hf1_F
              (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h2b)))
            (K.disj_f_f g₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2b)) _ hf2_F
              (Finset.ne_of_mem_erase h2b))
            (K.disj_e_f s(A, B) hemax_e g₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2b))).symm).2.1.symm
        · exact (hdisj_quad
            (K.disj_f_f g₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1b)) _ hf1_F
              (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h1b)))
            (K.disj_f_f g₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1b)) _ hf2_F
              (Finset.ne_of_mem_erase h1b))
            (K.disj_e_f s(A, B) hemax_e g₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1b))).symm).2.1
        · exact K.disj_f_f g₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1b))
            g₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2b)) hne
  }
  have hf2_in1 : ({A, B, D} : Finset Pt) ∈ K.faces.erase {A, B, C} :=
    Finset.mem_erase.mpr ⟨hf12.symm, hf2_F⟩
  have hACD_not_rem : ({A, C, D} : Finset Pt) ∉ F_rem :=
    fun h => hACD_not_F (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hBCD_not_rem : ({B, C, D} : Finset Pt) ∉ F_rem :=
    fun h => hBCD_not_F (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hm' : K'.faces.card = K.faces.card := by
    change (insert {A, C, D} (insert {B, C, D} F_rem)).card = K.faces.card
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, not_or]; exact ⟨hne_ACD_BCD, hACD_not_rem⟩),
      Finset.card_insert_of_notMem hBCD_not_rem]
    dsimp only [F_rem]
    rw [Finset.card_erase_of_mem hf2_in1, Finset.card_erase_of_mem hf1_F]
    have h2 : 2 ≤ K.faces.card := by
      have hsub : ({({A, B, C} : Finset Pt), {A, B, D}} : Finset (Finset Pt)) ⊆ K.faces := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have := Finset.card_le_card hsub; rw [Finset.card_pair hf12] at this; exact this
    omega
  have hr' : edgeRank V K'.edges < edgeRank V K.edges := by
    apply edgeRank_lt (edges_subset_allEdges K')
    have hCD_not_rem : s(C, D) ∉ E_rem := fun h => hCD_not_e (Finset.mem_of_mem_erase h)
    have hsum1 : ∑ e ∈ K'.edges, edgeLen e = dist C D + ∑ e ∈ E_rem, edgeLen e := by
      change ∑ e ∈ insert s(C, D) E_rem, edgeLen e = _
      rw [Finset.sum_insert hCD_not_rem, edgeLen_mk]
    have hsum2 : ∑ e ∈ K.edges, edgeLen e = dist A B + ∑ e ∈ E_rem, edgeLen e := by
      have h := Finset.add_sum_erase K.edges edgeLen hemax_e
      rw [edgeLen_mk] at h; exact h.symm
    linarith
  -- Show fgDefect K' = fgDefect K!
  have hface_eq : ∑ g ∈ K'.faces, (faceNormArea g - 1) = ∑ g ∈ K.faces, (faceNormArea g - 1) := by
    change ∑ g ∈ insert {A, C, D} (insert {B, C, D} F_rem), (faceNormArea g - 1) = _
    rw [Finset.sum_insert (by simp only [Finset.mem_insert, not_or]; exact ⟨hne_ACD_BCD, hACD_not_rem⟩),
      Finset.sum_insert hBCD_not_rem,
      faceNormArea_triple hAC hAD hCD, faceNormArea_triple hBC hBD hCD]
    have h1 := Finset.add_sum_erase K.faces (fun g => faceNormArea g - 1) hf1_F
    have h2 := Finset.add_sum_erase (K.faces.erase {A, B, C}) (fun g => faceNormArea g - 1) hf2_in1
    rw [faceNormArea_triple hAB hAC hBC] at h1
    rw [faceNormArea_triple hAB hAD hBD] at h2
    have ha_eq := quad_normArea_flip_eq hoppAB hoppCD
    dsimp only [F_rem]
    linarith
  have hinc_CD : edgeInc K' s(C, D) = 2 := by
    have hfilt : incFaces K' s(C, D) = {{A, C, D}, {B, C, D}} := by
      ext g; simp only [incFaces, K', Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | hg, hall⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exfalso
          have hC_g : C ∈ g := hall C (Sym2.mem_mk_left C D)
          have hD_g : D ∈ g := hall D (Sym2.mem_mk_right C D)
          exact hCD_not_e (K.faces_edges g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg)) C hC_g D hD_g hCD)
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
        · exact ⟨Or.inr (Or.inl rfl), fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩
    unfold edgeInc; rw [hfilt, Finset.card_pair hne_ACD_BCD]
  have hinc_rem : ∀ e ∈ E_rem, edgeInc K' e = edgeInc K e := by
    intro e he
    have he_K : e ∈ K.edges := Finset.mem_of_mem_erase he
    have he_ne_AB : e ≠ s(A, B) := Finset.ne_of_mem_erase he
    have he_ne_CD : e ≠ s(C, D) := fun h => hCD_not_e (h ▸ he_K)
    have hnd : ¬ e.IsDiag := K.edges_nodiag e he_K
    set S_rem := F_rem.filter (fun g => ∀ v ∈ e, v ∈ g)
    have hK_inc : ∀ g ∈ ({({A, B, C} : Finset Pt), {A, B, D}} : Finset (Finset Pt)), g ∉ S_rem := by
      intro g hg hin; have hmem := (Finset.mem_filter.mp hin).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hmem)) rfl
      · exact (Finset.ne_of_mem_erase hmem) rfl
    have hK'_inc : ∀ g ∈ ({({A, C, D} : Finset Pt), {B, C, D}} : Finset (Finset Pt)), g ∉ S_rem := by
      intro g hg hin; have hmem := (Finset.mem_filter.mp hin).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact hACD_not_rem hmem
      · exact hBCD_not_rem hmem
    have hfilt_K : incFaces K e = S_rem ∪ (({({A, B, C} : Finset Pt), {A, B, D}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e, v ∈ g)) := by
      ext g; simp only [incFaces, S_rem, F_rem, Finset.mem_union, Finset.mem_filter, Finset.mem_erase,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨hgF, hall⟩
        by_cases h1 : g = {A, B, C}
        · exact Or.inr ⟨Or.inl h1, hall⟩
        · by_cases h2 : g = {A, B, D}
          · exact Or.inr ⟨Or.inr h2, hall⟩
          · exact Or.inl ⟨⟨h2, h1, hgF⟩, hall⟩
      · rintro (⟨⟨_, _, hgF⟩, hall⟩ | ⟨rfl | rfl, hall⟩)
        · exact ⟨hgF, hall⟩
        · exact ⟨hf1_F, hall⟩
        · exact ⟨hf2_F, hall⟩
    have hfilt_K' : incFaces K' e = S_rem ∪ (({({A, C, D} : Finset Pt), {B, C, D}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e, v ∈ g)) := by
      ext g; simp only [incFaces, K', S_rem, Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hcard_eq : (({({A, C, D} : Finset Pt), {B, C, D}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e, v ∈ g)).card =
        (({({A, B, C} : Finset Pt), {A, B, D}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e, v ∈ g)).card := by
      have h_in : ∀ x y z : Pt, (∀ v ∈ e, v ∈ ({x, y, z} : Finset Pt)) ↔
          e = s(x, y) ∨ e = s(x, z) ∨ e = s(y, z) := fun x y z => edge_in_triple_iff hnd
      -- Both pairs have exact same count: 1 if e ∈ {AC, BC, AD, BD}, else 0!
      by_cases hAC' : e = s(A, C)
      · subst hAC'
        have hL : (({({A, C, D} : Finset Pt), {B, C, D}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ s(A, C), v ∈ g)) = {{A, C, D}} := by
          ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, h⟩
            · rfl
            · exfalso; rcases (h_in B C D).mp h with h1 | h2 | h3 <;> [exact hne_AC_BC h1; exact hne_AC_BD h2; exact hne_CD_AC.symm h3]
          · rintro rfl; exact ⟨Or.inl rfl, (h_in A C D).mpr (Or.inl rfl)⟩
        have hR : (({({A, B, C} : Finset Pt), {A, B, D}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ s(A, C), v ∈ g)) = {{A, B, C}} := by
          ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, h⟩
            · rfl
            · exfalso; rcases (h_in A B D).mp h with h1 | h2 | h3 <;> [exact hne_AB_AC.symm h1; exact hne_AC_AD h2; exact hne_AC_BD h3]
          · rintro rfl; exact ⟨Or.inl rfl, (h_in A B C).mpr (Or.inr (Or.inl rfl))⟩
        rw [hL, hR, Finset.card_singleton, Finset.card_singleton]
      · by_cases hBC' : e = s(B, C)
        · subst hBC'
          have hL : (({({A, C, D} : Finset Pt), {B, C, D}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ s(B, C), v ∈ g)) = {{B, C, D}} := by
            ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, h⟩
              · exfalso; rcases (h_in A C D).mp h with h1 | h2 | h3 <;> [exact hne_AC_BC.symm h1; exact hne_BC_AD h2; exact hne_CD_BC.symm h3]
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, (h_in B C D).mpr (Or.inl rfl)⟩
          have hR : (({({A, B, C} : Finset Pt), {A, B, D}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ s(B, C), v ∈ g)) = {{A, B, C}} := by
            ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, h⟩
              · rfl
              · exfalso; rcases (h_in A B D).mp h with h1 | h2 | h3 <;> [exact hne_AB_BC.symm h1; exact hne_BC_AD h2; exact hne_BC_BD h3]
            · rintro rfl; exact ⟨Or.inl rfl, (h_in A B C).mpr (Or.inr (Or.inr rfl))⟩
          rw [hL, hR, Finset.card_singleton, Finset.card_singleton]
        · by_cases hAD' : e = s(A, D)
          · subst hAD'
            have hL : (({({A, C, D} : Finset Pt), {B, C, D}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ s(A, D), v ∈ g)) = {{A, C, D}} := by
              ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, h⟩
                · rfl
                · exfalso; rcases (h_in B C D).mp h with h1 | h2 | h3 <;> [exact hne_BC_AD.symm h1; exact hne_AD_BD h2; exact hne_CD_AD.symm h3]
              · rintro rfl; exact ⟨Or.inl rfl, (h_in A C D).mpr (Or.inr (Or.inl rfl))⟩
            have hR : (({({A, B, C} : Finset Pt), {A, B, D}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ s(A, D), v ∈ g)) = {{A, B, D}} := by
              ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, h⟩
                · exfalso; rcases (h_in A B C).mp h with h1 | h2 | h3 <;> [exact hne_AB_AD.symm h1; exact hne_AC_AD.symm h2; exact hne_BC_AD.symm h3]
                · rfl
              · rintro rfl; exact ⟨Or.inr rfl, (h_in A B D).mpr (Or.inr (Or.inl rfl))⟩
            rw [hL, hR, Finset.card_singleton, Finset.card_singleton]
          · by_cases hBD' : e = s(B, D)
            · subst hBD'
              have hL : (({({A, C, D} : Finset Pt), {B, C, D}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ s(B, D), v ∈ g)) = {{B, C, D}} := by
                ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, h⟩
                  · exfalso; rcases (h_in A C D).mp h with h1 | h2 | h3 <;> [exact hne_AC_BD.symm h1; exact hne_AD_BD.symm h2; exact hne_CD_BD.symm h3]
                  · rfl
                · rintro rfl; exact ⟨Or.inr rfl, (h_in B C D).mpr (Or.inr (Or.inl rfl))⟩
              have hR : (({({A, B, C} : Finset Pt), {A, B, D}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ s(B, D), v ∈ g)) = {{A, B, D}} := by
                ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, h⟩
                  · exfalso; rcases (h_in A B C).mp h with h1 | h2 | h3 <;> [exact hne_AB_BD.symm h1; exact hne_AC_BD.symm h2; exact hne_BC_BD.symm h3]
                  · rfl
                · rintro rfl; exact ⟨Or.inr rfl, (h_in A B D).mpr (Or.inr (Or.inr rfl))⟩
              rw [hL, hR, Finset.card_singleton, Finset.card_singleton]
            · have hL : (({({A, C, D} : Finset Pt), {B, C, D}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e, v ∈ g)) = ∅ := by
                ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
                rintro (rfl | rfl) hall
                · rcases (h_in A C D).mp hall with h | h | h <;> first | exact hAC' h | exact hAD' h | exact he_ne_CD h
                · rcases (h_in B C D).mp hall with h | h | h <;> first | exact hBC' h | exact hBD' h | exact he_ne_CD h
              have hR : (({({A, B, C} : Finset Pt), {A, B, D}} : Finset (Finset Pt)).filter (fun g => ∀ v ∈ e, v ∈ g)) = ∅ := by
                ext g; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
                rintro (rfl | rfl) hall
                · rcases (h_in A B C).mp hall with h | h | h <;> first | exact he_ne_AB h | exact hAC' h | exact hBC' h
                · rcases (h_in A B D).mp hall with h | h | h <;> first | exact he_ne_AB h | exact hAD' h | exact hBD' h
              rw [hL, hR]
    unfold edgeInc
    rw [hfilt_K, hfilt_K',
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun g hg h2 => hK_inc g (Finset.mem_filter.mp h2).1 hg),
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun g hg h2 => hK'_inc g (Finset.mem_filter.mp h2).1 hg),
      hcard_eq]
  have hedge_eq : ∑ e ∈ K'.edges, ((2 : ℝ) - (edgeInc K' e : ℝ)) * (edgeLen e - 1) =
      ∑ e ∈ K.edges, ((2 : ℝ) - (edgeInc K e : ℝ)) * (edgeLen e - 1) := by
    have hCD_not_rem : s(C, D) ∉ E_rem := fun h => hCD_not_e (Finset.mem_of_mem_erase h)
    have h1 : ∑ e ∈ K'.edges, ((2 : ℝ) - (edgeInc K' e : ℝ)) * (edgeLen e - 1) =
        ∑ e ∈ E_rem, ((2 : ℝ) - (edgeInc K' e : ℝ)) * (edgeLen e - 1) := by
      change ∑ e ∈ insert s(C, D) E_rem, _ = _
      rw [Finset.sum_insert hCD_not_rem, hinc_CD, Nat.cast_ofNat]; ring
    have h2 : ∑ e ∈ K.edges, ((2 : ℝ) - (edgeInc K e : ℝ)) * (edgeLen e - 1) =
        ∑ e ∈ E_rem, ((2 : ℝ) - (edgeInc K e : ℝ)) * (edgeLen e - 1) := by
      have h := Finset.add_sum_erase K.edges (fun e => ((2 : ℝ) - (edgeInc K e : ℝ)) * (edgeLen e - 1)) hemax_e
      rw [hinc2, Nat.cast_ofNat] at h; linarith
    rw [h1, h2]
    exact Finset.sum_congr rfl fun e he => by rw [hinc_rem e he]
  have hdef_eq : fgDefect K' = fgDefect K := by unfold fgDefect; rw [hface_eq, hedge_eq]
  exact ⟨K', hm', hr', hdef_eq⟩

set_option maxHeartbeats 800000 in
/-- Folkman–Graham Theorem (1969): for ANY embedded planar simplicial 2-complex `K` on a
unit-separated finite point set `V ⊂ ℝ²`, `fgDefect K ≥ 0`. -/
theorem oler_complex_nonneg {V : Finset Pt}
    (hsep : Set.Pairwise (V : Set Pt) (fun x y => 1 ≤ dist x y))
    (K : PlanarComplex V) : 0 ≤ fgDefect K := by
  -- Strong induction on (K.faces.card, edgeRank V K.edges):
  suffices hmain : ∀ m r : ℕ, ∀ K : PlanarComplex V,
      K.faces.card = m → edgeRank V K.edges = r → 0 ≤ fgDefect K by
    exact hmain K.faces.card (edgeRank V K.edges) K rfl rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ihr =>
      intro K hm hr
      -- Active edges: edges incident to at least 1 face.
      set active := K.edges.filter (fun e => 0 < edgeInc K e)
      by_cases hact : active.Nonempty
      · -- Pick a longest active edge e_max ∈ active!
        obtain ⟨emax, hemax_mem, hemax_max⟩ := Finset.exists_max_image active edgeLen hact
        have hemax_e : emax ∈ K.edges := (Finset.mem_filter.mp hemax_mem).1
        have hemax_pos : 0 < edgeInc K emax := (Finset.mem_filter.mp hemax_mem).2
        have hemax_le2 : edgeInc K emax ≤ 2 := edgeInc_le_two K hemax_e
        induction emax using Sym2.ind with
        | _ A B =>
          have hAB : A ≠ B := fun h => K.edges_nodiag s(A, B) hemax_e (by subst h; rfl)
          have hA_V : A ∈ V := K.edges_sub s(A, B) hemax_e A (Sym2.mem_mk_left A B)
          have hB_V : B ∈ V := K.edges_sub s(A, B) hemax_e B (Sym2.mem_mk_right A B)
          have hlen_le : ∀ {u v : Pt} {f : Finset Pt}, f ∈ K.faces → u ∈ f → v ∈ f → u ≠ v →
              dist u v ≤ dist A B := by
            intro u v f hf hu hv huv
            have he : s(u, v) ∈ K.edges := K.faces_edges f hf u hu v hv huv
            have hinc : 0 < edgeInc K s(u, v) := Finset.card_pos.mpr
              ⟨f, Finset.mem_filter.mpr ⟨hf, fun w hw => by rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption⟩⟩
            exact hemax_max s(u, v) (Finset.mem_filter.mpr ⟨he, hinc⟩)
          have hinc_cases : edgeInc K s(A, B) = 1 ∨ edgeInc K s(A, B) = 2 := by omega
          rcases hinc_cases with hinc1 | hinc2
          · -- CASE 1: inc(A, B) = 1; remove edge s(A, B) and its unique face f = {A, B, C}!
            obtain ⟨f, hf_eq⟩ := Finset.card_eq_one.mp hinc1
            have hf_inc : f ∈ incFaces K s(A, B) := by rw [hf_eq]; simp
            have hf_F : f ∈ K.faces := (Finset.mem_filter.mp hf_inc).1
            obtain ⟨C, hAC, hBC, rfl, hcrABC⟩ := incFace_third_vertex K hAB hf_inc
            have hC_V : C ∈ V := K.faces_sub {A, B, C} hf_F (by simp)
            have hAC_e : s(A, C) ∈ K.edges := K.faces_edges _ hf_F A (by simp) C (by simp) hAC
            have hBC_e : s(B, C) ∈ K.edges := K.faces_edges _ hf_F B (by simp) C (by simp) hBC
            have hne_AB_AC : s(A, B) ≠ s(A, C) := by
              intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hBC h; exact hAC h]
            have hne_AB_BC : s(A, B) ≠ s(B, C) := by
              intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hAB h; exact hAC h]
            have hne_AC_BC : s(A, C) ≠ s(B, C) := by
              intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hAB h; exact hAC h]
            -- Construct K' by removing s(A, B) and {A, B, C}:
            let K' : PlanarComplex V := {
              edges := K.edges.erase s(A, B)
              faces := K.faces.erase {A, B, C}
              edges_sub := fun e he => K.edges_sub e (Finset.mem_of_mem_erase he)
              edges_nodiag := fun e he => K.edges_nodiag e (Finset.mem_of_mem_erase he)
              faces_card := fun g hg => K.faces_card g (Finset.mem_of_mem_erase hg)
              faces_sub := fun g hg => K.faces_sub g (Finset.mem_of_mem_erase hg)
              faces_edges := fun g hg u hu v hv huv => by
                refine Finset.mem_erase.mpr ⟨?_, K.faces_edges g (Finset.mem_of_mem_erase hg) u hu v hv huv⟩
                intro heq
                have hg_inc : g ∈ incFaces K s(A, B) := Finset.mem_filter.mpr
                  ⟨Finset.mem_of_mem_erase hg, fun w hw => by
                    rw [← heq, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption⟩
                rw [hf_eq, Finset.mem_singleton] at hg_inc
                exact (Finset.ne_of_mem_erase hg) hg_inc
              faces_nondeg := fun x y z hg => K.faces_nondeg x y z (Finset.mem_of_mem_erase hg)
              disj_v_e := fun v hv e he => K.disj_v_e v hv e (Finset.mem_of_mem_erase he)
              disj_v_f := fun v hv g hg => K.disj_v_f v hv g (Finset.mem_of_mem_erase hg)
              disj_e_e := fun e₁ h1 e₂ h2 => K.disj_e_e e₁ (Finset.mem_of_mem_erase h1) e₂ (Finset.mem_of_mem_erase h2)
              disj_e_f := fun e h1 g h2 => K.disj_e_f e (Finset.mem_of_mem_erase h1) g (Finset.mem_of_mem_erase h2)
              disj_f_f := fun g₁ h1 g₂ h2 => K.disj_f_f g₁ (Finset.mem_of_mem_erase h1) g₂ (Finset.mem_of_mem_erase h2)
            }
            have hm' : K'.faces.card < m := by
              change (K.faces.erase {A, B, C}).card < m
              have hpos : 0 < K.faces.card := Finset.card_pos.mpr ⟨_, hf_F⟩
              rw [Finset.card_erase_of_mem hf_F]; omega
            have hIH : 0 ≤ fgDefect K' := ihm K'.faces.card hm' (edgeRank V K'.edges) K' rfl rfl
            -- Compare edge incidences between K' and K:
            have hinc_K' : ∀ e ∈ K'.edges,
                (edgeInc K' e : ℝ) = (edgeInc K e : ℝ) - (if e = s(A, C) ∨ e = s(B, C) then 1 else 0) := by
              intro e he
              have he_K : e ∈ K.edges := Finset.mem_of_mem_erase he
              have he_ne_AB : e ≠ s(A, B) := Finset.ne_of_mem_erase he
              have hnd : ¬ e.IsDiag := K.edges_nodiag e he_K
              have hfilt : incFaces K' e = (incFaces K e).erase {A, B, C} := by
                ext g; simp only [incFaces, K', Finset.mem_filter, Finset.mem_erase]; tauto
              by_cases hmem : e = s(A, C) ∨ e = s(B, C)
              · simp only [hmem, ↓reduceIte]
                have hf_in : ({A, B, C} : Finset Pt) ∈ incFaces K e := Finset.mem_filter.mpr
                  ⟨hf_F, (edge_in_triple_iff hnd).mpr (Or.inr hmem)⟩
                have hpos : 1 ≤ (incFaces K e).card := Finset.card_pos.mpr ⟨_, hf_in⟩
                unfold edgeInc; rw [hfilt, Finset.card_erase_of_mem hf_in, Nat.cast_sub hpos, Nat.cast_one]
              · simp only [hmem, ↓reduceIte, sub_zero]
                have hf_not : ({A, B, C} : Finset Pt) ∉ incFaces K e := by
                  intro hin
                  have hall := (edge_in_triple_iff hnd).mp (Finset.mem_filter.mp hin).2
                  rcases hall with h1 | h2 | h3
                  · exact he_ne_AB h1
                  · exact hmem (Or.inl h2)
                  · exact hmem (Or.inr h3)
                unfold edgeInc; rw [hfilt, Finset.erase_eq_of_notMem hf_not]
            -- Compute fgDefect K - fgDefect K':
            have hface_diff : ∑ g ∈ K.faces, (faceNormArea g - 1) =
                (∑ g ∈ K'.faces, (faceNormArea g - 1)) + (normArea A B C - 1) := by
              have h1 := Finset.add_sum_erase K.faces (fun g => faceNormArea g - 1) hf_F
              rw [faceNormArea_triple hAB hAC hBC] at h1
              change ∑ g ∈ K.faces, (faceNormArea g - 1) =
                (∑ g ∈ K.faces.erase {A, B, C}, (faceNormArea g - 1)) + (normArea A B C - 1)
              linarith
            have hedge_diff : ∑ e ∈ K.edges, ((2 : ℝ) - (edgeInc K e : ℝ)) * (edgeLen e - 1) =
                (∑ e ∈ K'.edges, ((2 : ℝ) - (edgeInc K' e : ℝ)) * (edgeLen e - 1)) +
                (dist A B - 1) - (dist A C - 1) - (dist B C - 1) := by
              have hsplit := Finset.add_sum_erase K.edges
                (fun e => ((2 : ℝ) - (edgeInc K e : ℝ)) * (edgeLen e - 1)) hemax_e
              rw [hinc1, Nat.cast_one, edgeLen_mk] at hsplit
              have hsum_K' : ∑ e ∈ K'.edges, ((2 : ℝ) - (edgeInc K' e : ℝ)) * (edgeLen e - 1) =
                  (∑ e ∈ K'.edges, ((2 : ℝ) - (edgeInc K e : ℝ)) * (edgeLen e - 1)) +
                  ∑ e ∈ K'.edges, (if e = s(A, C) ∨ e = s(B, C) then edgeLen e - 1 else 0) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun e he => ?_
                rw [hinc_K' e he]; split_ifs <;> ring
              have hAC_K' : s(A, C) ∈ K'.edges := Finset.mem_erase.mpr ⟨hne_AB_AC.symm, hAC_e⟩
              have hBC_K' : s(B, C) ∈ K'.edges := Finset.mem_erase.mpr ⟨hne_AB_BC.symm, hBC_e⟩
              have hsum_two : ∑ e ∈ K'.edges, (if e = s(A, C) ∨ e = s(B, C) then edgeLen e - 1 else 0) =
                  (dist A C - 1) + (dist B C - 1) := by
                rw [← Finset.sum_filter]
                have hfilt_eq : K'.edges.filter (fun e => e = s(A, C) ∨ e = s(B, C)) = {s(A, C), s(B, C)} := by
                  ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · exact fun h => h.2
                  · rintro (rfl | rfl)
                    · exact ⟨hAC_K', Or.inl rfl⟩
                    · exact ⟨hBC_K', Or.inr rfl⟩
                rw [hfilt_eq, Finset.sum_pair hne_AC_BC, edgeLen_mk, edgeLen_mk]
              change ∑ e ∈ K.edges, ((2 : ℝ) - (edgeInc K e : ℝ)) * (edgeLen e - 1) =
                (∑ e ∈ K'.edges, ((2 : ℝ) - (edgeInc K' e : ℝ)) * (edgeLen e - 1)) +
                (dist A B - 1) - (dist A C - 1) - (dist B C - 1)
              have hK'_def : K'.edges = K.edges.erase s(A, B) := rfl
              rw [hsum_K', hsum_two, hK'_def]
              linarith
            have htri := tri_longest_edge_removal_pt
              (hsep hA_V hC_V hAC) (hsep hB_V hC_V hBC)
              (hlen_le hf_F (by simp) (by simp) hAC) (hlen_le hf_F (by simp) (by simp) hBC)
            unfold fgDefect at hIH ⊢
            linarith
          · -- CASE 2: inc(A, B) = 2; two distinct faces f₁ = {A, B, C} and f₂ = {A, B, D}!
            obtain ⟨f₁, f₂, hf12, hf_pair⟩ := Finset.card_eq_two.mp hinc2
            have hf1_inc : f₁ ∈ incFaces K s(A, B) := by rw [hf_pair]; simp
            have hf2_inc : f₂ ∈ incFaces K s(A, B) := by rw [hf_pair]; simp
            have hf1_F : f₁ ∈ K.faces := (Finset.mem_filter.mp hf1_inc).1
            have hf2_F : f₂ ∈ K.faces := (Finset.mem_filter.mp hf2_inc).1
            obtain ⟨C, hAC, hBC, rfl, hcrABC⟩ := incFace_third_vertex K hAB hf1_inc
            obtain ⟨D, hAD, hBD, rfl, hcrABD⟩ := incFace_third_vertex K hAB hf2_inc
            have hCD : C ≠ D := fun h => hf12 (by subst h; rfl)
            have hC_V : C ∈ V := K.faces_sub {A, B, C} hf1_F (by simp)
            have hD_V : D ∈ V := K.faces_sub {A, B, D} hf2_F (by simp)
            have hoppAB : cross2 A B C * cross2 A B D < 0 :=
              disjoint_faceInt_opp_sides hAB hAC hBC hAD hBD hcrABC hcrABD (K.disj_f_f _ hf1_F _ hf2_F hf12)
            have hAC1 : 1 ≤ dist A C := hsep hA_V hC_V hAC
            have hBC1 : 1 ≤ dist B C := hsep hB_V hC_V hBC
            have hAD1 : 1 ≤ dist A D := hsep hA_V hD_V hAD
            have hBD1 : 1 ≤ dist B D := hsep hB_V hD_V hBD
            have hAC_le : dist A C ≤ dist A B := hlen_le hf1_F (by simp) (by simp) hAC
            have hBC_le : dist B C ≤ dist A B := hlen_le hf1_F (by simp) (by simp) hBC
            have hAD_le : dist A D ≤ dist A B := hlen_le hf2_F (by simp) (by simp) hAD
            have hBD_le : dist B D ≤ dist A B := hlen_le hf2_F (by simp) (by simp) hBD
            have hoppCD : cross2 C D A * cross2 C D B < 0 :=
              longest_diag_implies_convex (by linarith) (by linarith) (by linarith) (by linarith)
                hAC_le hBC_le hAD_le hBD_le hoppAB
            have hAC_e : s(A, C) ∈ K.edges := K.faces_edges _ hf1_F A (by simp) C (by simp) hAC
            have hBC_e : s(B, C) ∈ K.edges := K.faces_edges _ hf1_F B (by simp) C (by simp) hBC
            have hAD_e : s(A, D) ∈ K.edges := K.faces_edges _ hf2_F A (by simp) D (by simp) hAD
            have hBD_e : s(B, D) ∈ K.edges := K.faces_edges _ hf2_F B (by simp) D (by simp) hBD
            -- Distinctness of all 6 edges among {A, B, C, D}:
            have hne_AB_AC : s(A, B) ≠ s(A, C) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hBC h; exact hAC h]
            have hne_AB_BC : s(A, B) ≠ s(B, C) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hAB h; exact hAC h]
            have hne_AB_AD : s(A, B) ≠ s(A, D) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hBD h; exact hAD h]
            have hne_AB_BD : s(A, B) ≠ s(B, D) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hAB h; exact hAD h]
            have hne_AB_CD : s(A, B) ≠ s(C, D) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hAC h; exact hAD h]
            have hne_AC_BC : s(A, C) ≠ s(B, C) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hAB h; exact hAC h]
            have hne_AC_AD : s(A, C) ≠ s(A, D) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hCD h; exact hAD h]
            have hne_AC_BD : s(A, C) ≠ s(B, D) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hAB h; exact hAD h]
            have hne_BC_AD : s(B, C) ≠ s(A, D) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hAB.symm h; exact hBD h]
            have hne_BC_BD : s(B, C) ≠ s(B, D) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hCD h; exact hBD h]
            have hne_AD_BD : s(A, D) ≠ s(B, D) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hAB h; exact hAD h]
            have hne_CD_AC : s(C, D) ≠ s(A, C) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hAC.symm h; exact hAD.symm h]
            have hne_CD_BC : s(C, D) ≠ s(B, C) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hBC.symm h; exact hBD.symm h]
            have hne_CD_AD : s(C, D) ≠ s(A, D) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hAC.symm h; exact hCD h]
            have hne_CD_BD : s(C, D) ≠ s(B, D) := by intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hBC.symm h; exact hCD h]
            by_cases hcd_ge : dist A B ≤ dist C D
            · -- SUBCASE 2a: |CD| ≥ |AB|; remove s(A, B), {A, B, C}, and {A, B, D}!
              let K' : PlanarComplex V := {
                edges := K.edges.erase s(A, B)
                faces := (K.faces.erase {A, B, C}).erase {A, B, D}
                edges_sub := fun e he => K.edges_sub e (Finset.mem_of_mem_erase he)
                edges_nodiag := fun e he => K.edges_nodiag e (Finset.mem_of_mem_erase he)
                faces_card := fun g hg => K.faces_card g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg))
                faces_sub := fun g hg => K.faces_sub g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg))
                faces_edges := fun g hg u hu v hv huv => by
                  have hgK : g ∈ K.faces := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg)
                  refine Finset.mem_erase.mpr ⟨?_, K.faces_edges g hgK u hu v hv huv⟩
                  intro heq
                  have hg_inc : g ∈ incFaces K s(A, B) := Finset.mem_filter.mpr
                    ⟨hgK, fun w hw => by rw [← heq, Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption⟩
                  rw [hf_pair, Finset.mem_insert, Finset.mem_singleton] at hg_inc
                  rcases hg_inc with rfl | rfl
                  · exact (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hg)) rfl
                  · exact (Finset.ne_of_mem_erase hg) rfl
                faces_nondeg := fun x y z hg => K.faces_nondeg x y z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg))
                disj_v_e := fun v hv e he => K.disj_v_e v hv e (Finset.mem_of_mem_erase he)
                disj_v_f := fun v hv g hg => K.disj_v_f v hv g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg))
                disj_e_e := fun e₁ h1 e₂ h2 => K.disj_e_e e₁ (Finset.mem_of_mem_erase h1) e₂ (Finset.mem_of_mem_erase h2)
                disj_e_f := fun e h1 g h2 => K.disj_e_f e (Finset.mem_of_mem_erase h1) g (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2))
                disj_f_f := fun g₁ h1 g₂ h2 => K.disj_f_f g₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1))
                  g₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2))
              }
              have hf2_in1 : ({A, B, D} : Finset Pt) ∈ K.faces.erase {A, B, C} :=
                Finset.mem_erase.mpr ⟨hf12.symm, hf2_F⟩
              have hm' : K'.faces.card < m := by
                change ((K.faces.erase {A, B, C}).erase {A, B, D}).card < m
                rw [Finset.card_erase_of_mem hf2_in1, Finset.card_erase_of_mem hf1_F, hm]
                have h2 : 2 ≤ K.faces.card := by
                  have hsub : ({({A, B, C} : Finset Pt), {A, B, D}} : Finset (Finset Pt)) ⊆ K.faces := by
                    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl <;> assumption
                  have := Finset.card_le_card hsub
                  rw [Finset.card_pair hf12] at this; exact this
                omega
              have hIH : 0 ≤ fgDefect K' := ihm K'.faces.card hm' (edgeRank V K'.edges) K' rfl rfl
              have hinc_K' : ∀ e ∈ K'.edges,
                  (edgeInc K' e : ℝ) = (edgeInc K e : ℝ) -
                    (if e = s(A, C) ∨ e = s(B, C) ∨ e = s(A, D) ∨ e = s(B, D) then 1 else 0) := by
                intro e he
                have he_K : e ∈ K.edges := Finset.mem_of_mem_erase he
                have he_ne_AB : e ≠ s(A, B) := Finset.ne_of_mem_erase he
                have hnd : ¬ e.IsDiag := K.edges_nodiag e he_K
                have hfilt : incFaces K' e = ((incFaces K e).erase {A, B, C}).erase {A, B, D} := by
                  ext g; simp only [incFaces, K', Finset.mem_filter, Finset.mem_erase]; tauto
                have hnot1 : e = s(A, D) ∨ e = s(B, D) → ({A, B, C} : Finset Pt) ∉ incFaces K e := by
                  intro h hin
                  have hall := (edge_in_triple_iff hnd).mp (Finset.mem_filter.mp hin).2
                  rcases h with rfl | rfl <;> rcases hall with h1 | h2 | h3
                  · exact hne_AB_AD.symm h1
                  · exact hne_AC_AD.symm h2
                  · exact hne_BC_AD.symm h3
                  · exact hne_AB_BD.symm h1
                  · exact hne_AC_BD.symm h2
                  · exact hne_BC_BD.symm h3
                have hnot2 : e = s(A, C) ∨ e = s(B, C) → ({A, B, D} : Finset Pt) ∉ incFaces K e := by
                  intro h hin
                  have hall := (edge_in_triple_iff hnd).mp (Finset.mem_filter.mp hin).2
                  rcases h with rfl | rfl <;> rcases hall with h1 | h2 | h3
                  · exact hne_AB_AC.symm h1
                  · exact hne_AC_AD h2
                  · exact hne_AC_BD h3
                  · exact hne_AB_BC.symm h1
                  · exact hne_BC_AD h2
                  · exact hne_BC_BD h3
                by_cases h1 : e = s(A, C) ∨ e = s(B, C)
                · have hcond : e = s(A, C) ∨ e = s(B, C) ∨ e = s(A, D) ∨ e = s(B, D) := by tauto
                  simp only [hcond, ↓reduceIte]
                  have hin1 : ({A, B, C} : Finset Pt) ∈ incFaces K e := Finset.mem_filter.mpr
                    ⟨hf1_F, (edge_in_triple_iff hnd).mpr (Or.inr h1)⟩
                  have hnot2' : ({A, B, D} : Finset Pt) ∉ (incFaces K e).erase {A, B, C} :=
                    fun h => hnot2 h1 (Finset.mem_of_mem_erase h)
                  have hpos : 1 ≤ (incFaces K e).card := Finset.card_pos.mpr ⟨_, hin1⟩
                  unfold edgeInc; rw [hfilt, Finset.erase_eq_of_notMem hnot2', Finset.card_erase_of_mem hin1,
                    Nat.cast_sub hpos, Nat.cast_one]
                · by_cases h2 : e = s(A, D) ∨ e = s(B, D)
                  · have hcond : e = s(A, C) ∨ e = s(B, C) ∨ e = s(A, D) ∨ e = s(B, D) := by tauto
                    simp only [hcond, ↓reduceIte]
                    have hin2 : ({A, B, D} : Finset Pt) ∈ incFaces K e := Finset.mem_filter.mpr
                      ⟨hf2_F, (edge_in_triple_iff hnd).mpr (Or.inr h2)⟩
                    have hpos : 1 ≤ (incFaces K e).card := Finset.card_pos.mpr ⟨_, hin2⟩
                    unfold edgeInc; rw [hfilt, Finset.erase_eq_of_notMem (hnot1 h2), Finset.card_erase_of_mem hin2,
                      Nat.cast_sub hpos, Nat.cast_one]
                  · have hcond : ¬ (e = s(A, C) ∨ e = s(B, C) ∨ e = s(A, D) ∨ e = s(B, D)) := by tauto
                    simp only [hcond, ↓reduceIte, sub_zero]
                    have hn1 : ({A, B, C} : Finset Pt) ∉ incFaces K e := fun hin => by
                      rcases (edge_in_triple_iff hnd).mp (Finset.mem_filter.mp hin).2 with h | h | h
                      · exact he_ne_AB h
                      · exact h1 (Or.inl h)
                      · exact h1 (Or.inr h)
                    have hn2 : ({A, B, D} : Finset Pt) ∉ incFaces K e := fun hin => by
                      rcases (edge_in_triple_iff hnd).mp (Finset.mem_filter.mp hin).2 with h | h | h
                      · exact he_ne_AB h
                      · exact h2 (Or.inl h)
                      · exact h2 (Or.inr h)
                    unfold edgeInc; rw [hfilt, Finset.erase_eq_of_notMem hn1, Finset.erase_eq_of_notMem hn2]
              have hface_diff : ∑ g ∈ K.faces, (faceNormArea g - 1) =
                  (∑ g ∈ K'.faces, (faceNormArea g - 1)) + (normArea A B C - 1) + (normArea A B D - 1) := by
                have h1 := Finset.add_sum_erase K.faces (fun g => faceNormArea g - 1) hf1_F
                have h2 := Finset.add_sum_erase (K.faces.erase {A, B, C}) (fun g => faceNormArea g - 1) hf2_in1
                rw [faceNormArea_triple hAB hAC hBC] at h1
                rw [faceNormArea_triple hAB hAD hBD] at h2
                change ∑ g ∈ K.faces, (faceNormArea g - 1) =
                  (∑ g ∈ (K.faces.erase {A, B, C}).erase {A, B, D}, (faceNormArea g - 1)) +
                    (normArea A B C - 1) + (normArea A B D - 1)
                linarith
              have hedge_diff : ∑ e ∈ K.edges, ((2 : ℝ) - (edgeInc K e : ℝ)) * (edgeLen e - 1) =
                  (∑ e ∈ K'.edges, ((2 : ℝ) - (edgeInc K' e : ℝ)) * (edgeLen e - 1)) -
                  (dist A C - 1) - (dist B C - 1) - (dist A D - 1) - (dist B D - 1) := by
                have hsplit := Finset.add_sum_erase K.edges
                  (fun e => ((2 : ℝ) - (edgeInc K e : ℝ)) * (edgeLen e - 1)) hemax_e
                rw [hinc2, Nat.cast_ofNat] at hsplit
                have hsum_K' : ∑ e ∈ K'.edges, ((2 : ℝ) - (edgeInc K' e : ℝ)) * (edgeLen e - 1) =
                    (∑ e ∈ K'.edges, ((2 : ℝ) - (edgeInc K e : ℝ)) * (edgeLen e - 1)) +
                    ∑ e ∈ K'.edges, (if e = s(A, C) ∨ e = s(B, C) ∨ e = s(A, D) ∨ e = s(B, D) then edgeLen e - 1 else 0) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun e he => ?_
                  rw [hinc_K' e he]; split_ifs <;> ring
                have hsum_four : ∑ e ∈ K'.edges,
                    (if e = s(A, C) ∨ e = s(B, C) ∨ e = s(A, D) ∨ e = s(B, D) then edgeLen e - 1 else 0) =
                    (dist A C - 1) + (dist B C - 1) + (dist A D - 1) + (dist B D - 1) := by
                  rw [← Finset.sum_filter]
                  have hfilt_eq : K'.edges.filter (fun e => e = s(A, C) ∨ e = s(B, C) ∨ e = s(A, D) ∨ e = s(B, D)) =
                      {s(A, C), s(B, C), s(A, D), s(B, D)} := by
                    ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                    constructor
                    · exact fun h => h.2
                    · rintro (rfl | rfl | rfl | rfl)
                      · exact ⟨Finset.mem_erase.mpr ⟨hne_AB_AC.symm, hAC_e⟩, Or.inl rfl⟩
                      · exact ⟨Finset.mem_erase.mpr ⟨hne_AB_BC.symm, hBC_e⟩, Or.inr (Or.inl rfl)⟩
                      · exact ⟨Finset.mem_erase.mpr ⟨hne_AB_AD.symm, hAD_e⟩, Or.inr (Or.inr (Or.inl rfl))⟩
                      · exact ⟨Finset.mem_erase.mpr ⟨hne_AB_BD.symm, hBD_e⟩, Or.inr (Or.inr (Or.inr rfl))⟩
                  rw [hfilt_eq,
                    Finset.sum_insert (by simp [hne_AC_BC, hne_AC_AD, hne_AC_BD]),
                    Finset.sum_insert (by simp [hne_BC_AD, hne_BC_BD]),
                    Finset.sum_insert (by simp [hne_AD_BD]),
                    Finset.sum_singleton, edgeLen_mk, edgeLen_mk, edgeLen_mk, edgeLen_mk]
                  ring
                have hK'_def : K'.edges = K.edges.erase s(A, B) := rfl
                rw [hsum_K', hsum_four, hK'_def]
                linarith
              have hquad := quad_longest_edge_removal_pt hAC1 hBC1 hAD1 hBD1 hAC_le hBC_le hAD_le hBD_le
                hcd_ge hoppAB hoppCD
              unfold fgDefect at hIH ⊢
              linarith
            · -- SUBCASE 2b: |CD| < |AB|; flip diagonal s(A, B) ↦ s(C, D)!
              push Not at hcd_ge
              obtain ⟨K', hcard', hrank', hdef'⟩ := oler_step_inc2_flip K hemax_e hinc2
                hAB hAC hBC hAD hBD hCD hA_V hB_V hC_V hD_V hf1_F hf2_F hf12 hf_pair
                hoppAB hoppCD hAC_e hBC_e hAD_e hBD_e
                hne_AB_AC hne_AB_BC hne_AB_AD hne_AB_BD hne_AB_CD hne_AC_BC
                hne_AC_AD hne_AC_BD hne_BC_AD hne_BC_BD hne_AD_BD hne_CD_AC
                hne_CD_BC hne_CD_AD hne_CD_BD hcd_ge
              have hIH : 0 ≤ fgDefect K' := ihr (edgeRank V K'.edges) (hr ▸ hrank') K' (hcard'.trans hm) rfl
              linarith
      · -- BASE CASE: no active edges ⇒ K.faces = ∅, so every edge has inc = 0 and length ≥ 1!
        have hF_empty : K.faces = ∅ := by
          by_contra hne
          obtain ⟨f, hf⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          obtain ⟨a, b, _, hab, _, _, rfl⟩ := Finset.card_eq_three.mp (K.faces_card f hf)
          have he : s(a, b) ∈ K.edges := K.faces_edges _ hf a (by simp) b (by simp) hab
          have hinc : 0 < edgeInc K s(a, b) := Finset.card_pos.mpr
            ⟨_, Finset.mem_filter.mpr ⟨hf, fun v hv => by rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp⟩⟩
          exact hact ⟨s(a, b), Finset.mem_filter.mpr ⟨he, hinc⟩⟩
        unfold fgDefect
        rw [hF_empty, Finset.sum_empty, zero_add]
        apply Finset.sum_nonneg
        intro e he
        have hinc0 : edgeInc K e = 0 := by
          unfold edgeInc incFaces; rw [hF_empty]; simp
        rw [hinc0, Nat.cast_zero, sub_zero]
        have hlen1 : 1 ≤ edgeLen e := by
          induction e using Sym2.ind with
          | _ u v =>
            have huv : u ≠ v := fun h => K.edges_nodiag s(u, v) he (by subst h; rfl)
            exact hsep (K.edges_sub _ he u (Sym2.mem_mk_left u v))
              (K.edges_sub _ he v (Sym2.mem_mk_right u v)) huv
        linarith

/-- Oler's polygonal packing inequality (Theorem 2.1) for any embedded planar triangulation `K`
of a topological disk with `n = V.card` unit-separated vertices, boundary edges
`B = {e ∈ K.edges | edgeInc K e = 1}`, interior edges `edgeInc K e = 2`, and Euler relation
`K.faces.card + B.card = 2 * V.card - 2`:
`V.card ≤ (1 / 2) * ∑_{f ∈ F} faceNormArea f + (1 / 2) * ∑_{e ∈ B} edgeLen e + 1`! -/
theorem oler_disk_bound {V : Finset Pt}
    (hsep : Set.Pairwise (V : Set Pt) (fun x y => 1 ≤ dist x y))
    (K : PlanarComplex V)
    (hinc : ∀ e ∈ K.edges, edgeInc K e = 1 ∨ edgeInc K e = 2)
    (heuler : (K.faces.card : ℝ) + ((K.edges.filter (fun e => edgeInc K e = 1)).card : ℝ) =
      2 * (V.card : ℝ) - 2) :
    (V.card : ℝ) ≤ (1 / 2) * (∑ f ∈ K.faces, faceNormArea f) +
      (1 / 2) * (∑ e ∈ K.edges.filter (fun e => edgeInc K e = 1), edgeLen e) + 1 := by
  have hfg := oler_complex_nonneg hsep K
  unfold fgDefect at hfg
  have hsum_f : ∑ f ∈ K.faces, (faceNormArea f - 1) = (∑ f ∈ K.faces, faceNormArea f) - (K.faces.card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  set B := K.edges.filter (fun e => edgeInc K e = 1)
  have hsum_e : ∑ e ∈ K.edges, ((2 : ℝ) - (edgeInc K e : ℝ)) * (edgeLen e - 1) =
      (∑ e ∈ B, edgeLen e) - (B.card : ℝ) := by
    have h1 : ∑ e ∈ K.edges, ((2 : ℝ) - (edgeInc K e : ℝ)) * (edgeLen e - 1) =
        ∑ e ∈ B, ((2 : ℝ) - (edgeInc K e : ℝ)) * (edgeLen e - 1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e he => ?_
      rcases hinc e he with h1 | h2
      · simp only [h1, ↓reduceIte]
      · simp only [h2, show ¬(2 = 1) by omega, ↓reduceIte]; norm_num
    have h2 : ∑ e ∈ B, ((2 : ℝ) - (edgeInc K e : ℝ)) * (edgeLen e - 1) = ∑ e ∈ B, (edgeLen e - 1) := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [(Finset.mem_filter.mp he).2]; norm_num
    rw [h1, h2, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

end Conjectures.ArxivProblems.TriangularMinusOneAux
