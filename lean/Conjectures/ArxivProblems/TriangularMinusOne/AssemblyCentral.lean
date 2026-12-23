import Conjectures.ArxivProblems.TriangularMinusOne.AssemblyComplete

/-! ### AssemblyMetric -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {C : ContainerData} {P : PhysicalComplex C}


open Real

structure Metric (u v d α β γ A : ℝ) : Prop where
  u1 : 1 ≤ u
  v1 : 1 ≤ v
  d1 : 1 ≤ d
  u2 : u < 2
  v2 : v < 2
  d2 : d < 2
  h : 0 < heronExpr (u^2) (v^2) (d^2)
  rad : u^2 * v^2 * d^2 < heronExpr (u^2) (v^2) (d^2)
  a30 : 30 < α
  b30 : 30 < β
  c30 : 30 < γ
  ea : angTri (u^2) (v^2) (d^2) = α
  eb : angTri (v^2) (d^2) (u^2) = β
  ec : angTri (d^2) (u^2) (v^2) = γ
  area : Btri (u^2) (v^2) (d^2) = A

set_option maxHeartbeats 1200000 in
lemma geometric {a b c : Pt} (harea : cross2 a b c ≠ 0)
    (hbc : 1 ≤ dist b c) (hca : 1 ≤ dist c a) (hab : 1 ≤ dist a b)
    (hR : circumradius a b c < 1) :
    Metric (dist b c) (dist c a) (dist a b)
      (angleDeg b a c) (angleDeg a b c) (angleDeg a c b) (normArea a b c) := by
  set x := distSq b c
  set y := distSq c a
  set z := distSq a b
  have hx1 : 1 ≤ x := distSq_ge_one_iff.mp hbc
  have hy1 : 1 ≤ y := distSq_ge_one_iff.mp hca
  have hz1 : 1 ≤ z := distSq_ge_one_iff.mp hab
  have hx_eq : x = (dist b c) ^ 2 := distSq_eq_dist_sq b c
  have hy_eq : y = (dist c a) ^ 2 := distSq_eq_dist_sq c a
  have hz_eq : z = (dist a b) ^ 2 := distSq_eq_dist_sq a b
  -- Connect heronExpr, Btri, angTri with triArea, normArea, angleDeg:
  have hheron_eq : heronExpr x y z = 16 * (triArea a b c) ^ 2 := by
    have h := heron_sq a b c
    have h1 : distSq b a = z := distSq_symm b a
    have h2 : distSq b c = x := rfl
    have h3 : distSq a c = y := distSq_symm a c
    rw [h1, h2, h3] at h
    have hsym : heronExpr x y z = 4 * z * x - (z + x - y) ^ 2 := by unfold heronExpr; ring
    linarith
  have hA_pos : 0 < triArea a b c := by
    unfold triArea; exact div_pos (abs_pos.mpr harea) (by norm_num)
  have hh_pos : 0 < heronExpr x y z := by rw [hheron_eq]; positivity
  have hB_eq : Btri x y z = normArea a b c := by
    unfold Btri normArea
    rw [hheron_eq, show 16 * (triArea a b c) ^ 2 = (4 * triArea a b c) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  have hα_eq : angTri x y z = angleDeg b a c := by
    unfold angTri angleDeg
    have hdot := two_dotAt_eq b a c
    have h1 : distSq a b = z := rfl
    have h2 : distSq a c = y := distSq_symm a c
    have h3 : distSq b c = x := rfl
    rw [h1, h2, h3] at hdot
    have hrt : Real.sqrt (y * z) = dist a b * dist a c := by
      rw [hy_eq, hz_eq, dist_comm c a, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg, mul_comm]
    rw [hrt, show y + z - x = 2 * dotAt b a c by linarith]
    have hne : dist a b * dist a c ≠ 0 := by linarith [mul_pos (by linarith : 0 < dist a b) (by linarith [dist_comm c a] : 0 < dist a c)]
    congr 2; field_simp [hne]
  have hβ_eq : angTri y z x = angleDeg a b c := by
    unfold angTri angleDeg
    have hdot := two_dotAt_eq a b c
    have h1 : distSq b a = z := distSq_symm b a
    have h2 : distSq b c = x := rfl
    have h3 : distSq a c = y := distSq_symm a c
    rw [h1, h2, h3] at hdot
    have hrt : Real.sqrt (z * x) = dist b a * dist b c := by
      rw [hz_eq, hx_eq, dist_comm a b, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg]
    rw [hrt, show z + x - y = 2 * dotAt a b c by linarith]
    have hne : dist b a * dist b c ≠ 0 := by linarith [mul_pos (by linarith [dist_comm a b] : 0 < dist b a) (by linarith : 0 < dist b c)]
    congr 2; field_simp [hne]
  have hγ_eq : angTri z x y = angleDeg a c b := by
    unfold angTri angleDeg
    have hdot := two_dotAt_eq a c b
    have h1 : distSq c a = y := rfl
    have h2 : distSq c b = x := distSq_symm c b
    have h3 : distSq a b = z := rfl
    rw [h1, h2, h3] at hdot
    have hrt : Real.sqrt (x * y) = dist c a * dist c b := by
      rw [hx_eq, hy_eq, dist_comm b c, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg, mul_comm]
    rw [hrt, show x + y - z = 2 * dotAt a c b by linarith]
    have hne : dist c a * dist c b ≠ 0 := by linarith [mul_pos (by linarith : 0 < dist c a) (by linarith [dist_comm b c] : 0 < dist c b)]
    congr 2; field_simp [hne]
  -- Law of sines + R < 1 gives x, y, z < 4 and all angles > 30:
  have hside_lt2 : ∀ u v w : Pt, cross2 u v w ≠ 0 → 1 ≤ dist u w → circumradius u v w < 1 →
      distSq u w < 4 ∧ 30 < angleDeg u v w := by
    intro u v w hcr hd1 hRu
    have hsin := law_of_sines hcr
    have hR0 : 0 < circumradius u v w := by
      unfold circumradius triArea
      have h1 : 0 < dist u v := dist_pos.mpr (fun h => hcr (by subst h; unfold cross2; ring))
      have h2 : 0 < dist v w := dist_pos.mpr (fun h => hcr (by subst h; unfold cross2; ring))
      have h3 : 0 < dist w u := dist_pos.mpr (fun h => hcr (by subst h; unfold cross2; ring))
      have h4 : 0 < |cross2 u v w| := abs_pos.mpr hcr
      positivity
    have hs_le1 : sind (angleDeg u v w) ≤ 1 := Real.sin_le_one _
    have hd_lt2 : dist u w < 2 := by nlinarith
    have hsq4 : distSq u w < 4 := by rw [distSq_eq_dist_sq]; nlinarith [dist_nonneg (x := u) (y := w)]
    have hs_gt : (1 / 2 : ℝ) < sind (angleDeg u v w) := by nlinarith
    have h30 : 30 < angleDeg u v w := by
      by_contra hle; push Not at hle
      have hm : sind (angleDeg u v w) ≤ sind 30 := by
        unfold sind
        exact sin_monotone_Icc (by linarith [deg_nonneg (angleDeg_bounds u v w).1, Real.pi_pos])
          (deg_le_pi_div_two (by norm_num)) (by unfold deg; nlinarith [Real.pi_pos])
      have hs30 : sind 30 = 1 / 2 := by
        unfold sind deg; rw [show (30 : ℝ) * Real.pi / 180 = Real.pi / 6 by ring, Real.sin_pi_div_six]
      linarith
    exact ⟨hsq4, h30⟩
  have hcr_bac : cross2 b a c ≠ 0 := fun h => harea (by
    have h1 : cross2 a b c = -cross2 b a c := by unfold cross2; ring
    linarith)
  have hcr_acb : cross2 a c b ≠ 0 := fun h => harea (by
    have h1 : cross2 a b c = -cross2 a c b := by unfold cross2; ring
    linarith)
  have hR_bac : circumradius b a c = circumradius a b c := by
    unfold circumradius triArea
    have hc : |cross2 b a c| = |cross2 a b c| := by
      have h1 : cross2 b a c = -cross2 a b c := by unfold cross2; ring
      rw [h1, abs_neg]
    rw [hc, dist_comm b a, dist_comm a c, dist_comm c b]; ring
  have hR_acb : circumradius a c b = circumradius a b c := by
    unfold circumradius triArea
    have hc : |cross2 a c b| = |cross2 a b c| := by
      have h1 : cross2 a c b = -cross2 a b c := by unfold cross2; ring
      rw [h1, abs_neg]
    rw [hc, dist_comm a c, dist_comm c b, dist_comm b a]; ring
  have ⟨hx4, hα30⟩ := hside_lt2 b a c hcr_bac hbc (by rw [hR_bac]; exact hR)
  have ⟨hy4, hβ30⟩ := hside_lt2 a b c harea (by rw [dist_comm]; exact hca) hR
  have ⟨hz4, hγ30⟩ := hside_lt2 a c b hcr_acb hab (by rw [hR_acb]; exact hR)
  have hy4' : y < 4 := by dsimp only [y]; rw [distSq_symm]; exact hy4
  have r : x*y*z < heronExpr x y z := by
    rw [hheron_eq,hx_eq,hy_eq,hz_eq]
    unfold circumradius at hR
    have h := (div_lt_one (by positivity : 0 < 4 * triArea a b c)).mp hR
    have sq := pow_lt_pow_left₀ h (by positivity) (by decide : 2 ≠ 0)
    linarith only [show (dist b c)^2 * (dist c a)^2 * (dist a b)^2 <
        16 * (triArea a b c)^2 by nlinarith only [sq]]
  have u2 : dist b c < 2 := by rw [distSq_eq_dist_sq] at hx4; nlinarith only [hx4]
  have v2 : dist c a < 2 := by rw [hy_eq] at hy4'; nlinarith only [hy4']
  have d2 : dist a b < 2 := by rw [distSq_eq_dist_sq] at hz4; nlinarith only [hz4]
  rw [hx_eq,hy_eq,hz_eq] at hh_pos r hα_eq hβ_eq hγ_eq hB_eq
  exact ⟨hbc,hca,hab,u2,v2,d2,hh_pos,r,hα30,hβ30,hγ30,hα_eq,hβ_eq,hγ_eq,hB_eq⟩

def area (d : PhysDart C P) := faceNormArea {d.u,d.v,d.w}

lemma metric (d : PhysDart C P) : Metric (length d.nextF) (length d.nextF.nextF) (length d)
    (angle d.nextF) (angle d.nextF.nextF) (angle d) (area d) := by
  have h := geometric d.hccw.ne' (len_ge d.nextF) (len_ge d.nextF.nextF) (len_ge d) (radius d)
  rw [angleDeg_symm d.u d.v d.w] at h
  rw [area,faceNormArea_triple d.ne_uv d.ne_uw d.ne_vw]
  exact h

lemma Metric.rev {u v d α β γ A : ℝ} (m : Metric u v d α β γ A) :
    Metric v u d β α γ A := by
  have he : heronExpr (v^2) (u^2) (d^2) = heronExpr (u^2) (v^2) (d^2) := by unfold heronExpr; ring
  have sw : ∀ x y z, angTri x y z = angTri x z y := by
    intro x y z; unfold angTri; rw [add_comm y z,mul_comm y z]
  exact ⟨m.v1,m.u1,m.d1,m.v2,m.u2,m.d2,by rw [he]; exact m.h,by rw [he,mul_comm (v^2)]; exact m.rad,
    m.b30,m.a30,m.c30,(sw _ _ _).trans m.eb,(sw _ _ _).trans m.ea,(sw _ _ _).trans m.ec,
    by unfold Btri; rw [he]; exact m.area⟩

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyDiamond -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {C : ContainerData} {P : PhysicalComplex C}


def gate (a c : ℝ) : ℝ := if 60 < min a c then 2/3 else 0

lemma quad {u v r s d α β c γ ψ φ A B : ℝ}
    (m : Metric u v d ψ φ γ A) (n : Metric r s d α β c B)
    (del : γ + c ≤ 180) :
    (5/3 : ℝ) * (c-60) + gate γ c * (φ+β-120) + pFun (u^2) ψ - Hfun (u^2) +
      pFun (r^2) α + pFun (s^2) β ≤ 100 * (A - 1 + (B - 1)) := by
  have h := quad_bound m.u1 m.v1 n.u1 n.v1 m.d1 m.u2 m.v2 n.u2 n.v2 m.d2 m.h n.h
    m.rad n.rad (m.ea.symm ▸ m.a30) (m.eb.symm ▸ m.b30) (m.ec.symm ▸ m.c30)
    (n.ea.symm ▸ n.a30) (n.eb.symm ▸ n.b30) (n.ec.symm ▸ n.c30)
    (by rw [m.ec,n.ec]; exact del)
  dsimp only at h
  rw [m.ea,m.eb,m.ec,n.ea,n.eb,n.ec,m.area,n.area] at h
  exact h

lemma mixed {r s d α β c B : ℝ} (n : Metric r s d α β c B) :
    (5/3 : ℝ) * (c-60) + (if 60 < c then (2/3:ℝ) else 0) * (β-60) +
      pFun (r^2) α + pFun (s^2) β ≤ 100 * (B - 1) + 110 * (d - 1) := by
  have h := eq_F1_mixed_pair (by nlinarith [n.u1] : 1 ≤ r^2)
    (by nlinarith [n.v1] : 1 ≤ s^2) (by nlinarith [n.d1] : 1 ≤ d^2)
    (by nlinarith [n.u1,n.u2]) (by nlinarith [n.v1,n.v2]) (by nlinarith [n.d1,n.d2])
    n.h (n.ea.symm ▸ n.a30) (n.eb.symm ▸ n.b30) (n.ec.symm ▸ n.c30)
  dsimp only at h
  rw [n.ea,n.eb,n.ec,n.area,Real.sqrt_sq (by linarith [n.d1] : 0 ≤ d)] at h
  exact h

def theta : GD P → ℝ
  | .phys d => angle d
  | .ext _ _ => 120

def price (d : GD P) : ℝ := gate (theta d) (theta (gluedTwin P d))

lemma price_range (d : GD P) : price d = 2/3 ∨ price d = 0 := by
  unfold price gate; split_ifs <;> simp

lemma physical_credit (a : GluedVert C → ℝ) (d : PhysDart C P) :
    credit a {d.u,d.v,d.w} =
      100 * (area d - 1) -
      (a ((gluedDartTri P).vert (.phys d)) * (60 - angle d.nextF) +
       a ((gluedDartTri P).head (.phys d)) * (60 - angle d.nextF.nextF) +
       a ((gluedPlaneTri P).oppLeft (.phys d)) * (60 - angle d)) := by
  rw [credit,faceQ_triple _ d.ne_uv d.ne_uw d.ne_vw,angleDeg_symm d.u d.v d.w]
  simp only [wt,d.u_mem,d.v_mem,d.w_mem,dite_true]
  unfold DartTri.head
  rw [← (gluedDartTri P).vert_nextF]; rfl

lemma sum_angles (d : PhysDart C P) :
    angle d.nextF + angle d.nextF.nextF + angle d = 180 := by
  have h := angleDeg_sum_eq_180 d.hccw.ne'
  rw [angleDeg_symm d.u d.v d.w] at h; exact h

lemma fee_p (k : GD P → Option ℝ) (d : PhysDart C P) (h : k (.phys d) = some 0) :
    fee k (.phys d) = p d := by rw [fee,h]; simp

lemma fee_save (k : GD P → Option ℝ) (d : PhysDart C P) (h : k (.phys d) = some (-1)) :
    fee k (.phys d) = p d - H d := by rw [fee,h]; simp [sub_eq_add_neg]

lemma fee_null (k : GD P → Option ℝ) (d : PhysDart C P) (h : k (.phys d) = none)
    (e : realD (gluedTwin P (.phys d))) : fee k (.phys d) = 0 := by
  rw [fee,h]; simp [e]

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyPiece -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {C : ContainerData} {P : PhysicalComplex C}


def leg (d : PhysDart C P) (b : Bool) := if b then d.nextF.nextF else d.nextF

def arm (d : GD P) (b : Bool) :=
  if b then (gluedDartTri P).prevF d else (gluedDartTri P).nextF d

def endPt (d : GD P) (b : Bool) :=
  if b then (gluedDartTri P).vert d else (gluedDartTri P).head d

lemma arms (d : PhysDart C P) (b : Bool) : arm (.phys d) b = .phys (leg d b) := by
  cases b <;> rfl

lemma metric_leg (d : PhysDart C P) (b : Bool) :
    Metric (length (leg d b)) (length (leg d (!b))) (length d)
      (angle (leg d b)) (angle (leg d (!b))) (angle d) (area d) := by
  cases b
  · exact metric d
  · exact (metric d).rev

lemma null_le (k : GD P → Option ℝ) (d : PhysDart C P) (h : k (.phys d) = none) :
    fee k (.phys d) ≤ 0 := by
  have := len_ge d
  rw [fee,h]; simp only []; split_ifs <;> first | exact le_rfl | unfold length at *; linarith

lemma piece (a : GluedVert C → ℝ) (k : GD P → Option ℝ) (d : PhysDart C P)
    (b : Bool) (t v : ℝ)
    (h1 : a (endPt (.phys d) b) = 5/3 - t)
    (h2 : a (endPt (.phys d) (!b)) = 5/3)
    (h3 : a ((gluedPlaneTri P).oppLeft (.phys d)) = 5/3 - v) :
    balance a (fee k) (.phys d) = 100*(area d-1) -
      (t * (angle (leg d (!b))-60) + v * (angle d-60)) -
      (fee k (.phys d) + fee k (.phys (leg d b)) + fee k (.phys (leg d (!b)))) := by
  rw [balance,physical_credit,h3]
  have h := sum_angles d
  cases b <;> simp only [endPt,leg,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at h1 h2 ⊢ <;>
    rw [h1,h2] <;> linarith only [h]

structure Pair (a : GluedVert C → ℝ) (k : GD P → Option ℝ) (d e : GD P) (b : Bool) : Prop where
  twin : gluedTwin P d = e
  B : a (endPt d b) = 5/3 - price d
  D : a (endPt d (!b)) = 5/3
  A : a ((gluedPlaneTri P).oppLeft d) = 5/3
  C0 : a ((gluedPlaneTri P).oppLeft e) = 0
  low : (gluedPlaneTri P).oppLeft e ∈ gluedPhysV C
  zero : k d = none
  back : k e = none
  save : k (arm d b) = some (-1)
  skip : k (arm d (!b)) = none
  one : k (arm e (!b)) = some 0
  two : k (arm e b) = some 0

lemma reversePt {d e : GD P} (h : gluedTwin P d = e) (b : Bool) :
    endPt e (!b) = endPt d b := by
  subst e; cases b
  · rfl
  · exact congrArg (gluedDartTri P).vert ((gluedDartTri P).twin_invol d)

namespace Pair
variable {a : GluedVert C → ℝ} {k : GD P → Option ℝ} {d e : GD P} {b : Bool}

lemma far (h : Pair a k d e b) : a (endPt e b) = 5/3 := by
  have := reversePt h.twin (!b); rw [Bool.not_not] at this; rw [this,h.D]

lemma rightPart {g : PhysDart C P} (h : Pair a k d (.phys g) b) :
    balance a (fee k) (.phys g) = 100*(area g-1) -
      (price d * (angle (leg g b)-60) + 5/3 * (angle g-60)) -
      (fee k (.phys g) + p (leg g (!b)) + p (leg g b)) := by
  have K := piece a k g (!b) (price d) (5/3) (by rw [reversePt h.twin,h.B])
    (by rw [Bool.not_not,h.far]) (by rw [h.C0]; ring)
  rw [Bool.not_not,fee_p k (leg g (!b)) (by rw [← arms]; exact h.one),
    fee_p k (leg g b) (by rw [← arms]; exact h.two)] at K
  exact K

end Pair

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyPairBound -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {C : ContainerData} {P : PhysicalComplex C}

namespace Pair
variable {a : GluedVert C → ℝ} {k : GD P → Option ℝ} {d e : GD P} {b : Bool}

lemma both {f g : PhysDart C P} (h : Pair a k (.phys f) (.phys g) b) :
    0 ≤ balance a (fee k) (.phys f) + balance a (fee k) (.phys g) := by
  have L := piece a k f b (price (.phys f)) 0 h.B h.D (by rw [h.A]; ring)
  rw [fee_save k (leg f b) (by rw [← arms]; exact h.save)] at L
  have N := null_le k (leg f (!b)) (by rw [← arms]; exact h.skip)
  have m := metric_leg g (!b)
  rw [sameLength h.twin,Bool.not_not] at m
  have Q := quad (metric_leg f b) m (delaunay h.twin)
  have t : price (.phys f) = gate (angle f) (angle g) := by rw [price,h.twin]; rfl
  rw [L,h.rightPart,t]
  unfold p H
  linarith only [Q,N,null_le k f h.zero,null_le k g h.back]

lemma backTwin (h : Pair a k d e b) : gluedTwin P e = d := by
  rw [← h.twin]; exact (gluedDartTri P).twin_invol d

lemma single {g : PhysDart C P} (h : Pair a k d (.phys g) b) (hd : ¬ realD d)
    (eq : theta d = 120) : 0 ≤ balance a (fee k) (.phys g) := by
  have E : fee k (.phys g) = -110 * (length g-1) := by
    rw [fee,h.back]; simp [h.backTwin,hd]
  have t : price d = if 60 < angle g then 2/3 else 0 := by
    rw [price,h.twin,eq,gate,theta,min_eq_right (angles g).1.2.le]
  have Q := mixed (metric_leg g (!b))
  rw [Bool.not_not] at Q
  rw [h.rightPart,t,E]
  unfold p
  linarith only [Q]

lemma lowReal {f : PhysDart C P} (h : Pair a k (.phys f) e b) : realD e := by
  apply (real_iff _).mpr
  apply glued_dart_is_phys_of_three_phys_verts P e _ _ h.low
  · rw [← h.twin]
    change (gluedDartTri P).head (.phys f) ∈ gluedPhysV C
    unfold DartTri.head
    rw [← (gluedDartTri P).vert_nextF]
    exact (mem_gluedPhysV_iff C _).mpr ⟨f.v,f.v_mem,rfl⟩
  · change (gluedDartTri P).vert (gluedTwin P e) ∈ gluedPhysV C
    rw [h.backTwin]
    exact (mem_gluedPhysV_iff C _).mpr ⟨f.u,f.u_mem,rfl⟩

lemma nonneg (h : Pair a k d e b) :
    0 ≤ balance a (fee k) d + balance a (fee k) e := by
  cases d with
  | phys f =>
    obtain ⟨g,rfl⟩ := (real_iff _).mp h.lowReal
    exact h.both
  | ext fr hfr =>
    cases e with
    | phys g =>
      change 0 ≤ 0 + balance a (fee k) (.phys g)
      rw [zero_add]
      exact h.single (by rw [real_iff]; rintro ⟨x,hx⟩; cases hx) rfl
    | ext _ _ => simp only [balance,add_zero,le_refl]

end Pair

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyCap -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {C : ContainerData} {P : PhysicalComplex C}


lemma sine_cap {x y z : ℝ} (hy : 0 < y) (hz : 0 < z) (hh : 0 < heronExpr x y z)
    (rad : x*y*z < heronExpr x y z) : x ≤ 4 * sind (angTri x y z)^2 := by
  rw [sind_angTri hy hz hh.le,div_pow,mul_pow,Real.sq_sqrt hh.le,
    Real.sq_sqrt (mul_pos hy hz).le]
  field_simp
  linarith

lemma cap (d : PhysDart C P) : length d ^ 2 ≤ 4 * sind (angle d)^2 := by
  have m := metric d
  rw [← m.ec]
  apply sine_cap (by nlinarith [m.u1]) (by nlinarith [m.v1])
  · rw [heronExpr_cyc]; exact m.h
  · rw [heronExpr_cyc]; linarith only [m.rad]

lemma arc_mono : Monotone arcsind := by
  intro x y h; unfold arcsind
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.arcsin_le_arcsin h)
    (by norm_num)) Real.pi_pos.le

lemma arc_sin {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 90) : arcsind (sind x) = x := by
  unfold arcsind sind
  rw [Real.arcsin_sin (by linarith [deg_nonneg lo,Real.pi_pos]) (deg_le_pi_div_two hi)]
  unfold deg
  field_simp [Real.pi_pos.ne']

def limit (d : PhysDart C P) := Cstar (angle d) (length d ^ 2)

lemma interval (d : PhysDart C P) : limit d ∈ Set.Icc (60:ℝ) 120 := by
  have lo := len_ge d
  obtain ⟨a,b⟩ := (angles d).1
  unfold limit Cstar
  rw [Real.sqrt_sq (by linarith : 0 ≤ length d)]
  constructor
  · apply le_min (by linarith)
    have h := arc_mono (show 1 / 2 ≤ length d / 2 by linarith)
    rw [arcsind_half] at h
    linarith
  by_cases t : 60 ≤ angle d
  · exact min_le_of_left_le (by linarith)
  apply min_le_of_right_le
  have sn : 0 ≤ sind (angle d) := by
    unfold sind deg
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have h := arc_mono (show length d / 2 ≤ sind (angle d) by nlinarith [cap d])
  rw [arc_sin (by linarith) (by linarith)] at h
  linarith

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyEarAngle -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {C : ContainerData} {P : PhysicalComplex C}


lemma chord {x y z : ℝ} (hx1 : 1 ≤ x) (hy1 : 1 ≤ y) (hh : 0 < heronExpr x y z)
    (hc60 : 60 < angTri z x y) (hc120 : angTri z x y ≤ 120) :
    2 * sind (angTri z x y / 2) ≤ Real.sqrt z := by
    set c := angTri z x y
    have hx : 0 < x := by linarith
    have hy : 0 < y := by linarith
    have hz_ge : 2 * sind (c / 2) ≤ Real.sqrt z := by
      have hcos := cosd_angTri hx hy (by rw [heronExpr_cyc]; exact le_of_lt hh)
      have hcos_half : cosd c = 1 - 2 * (sind (c / 2)) ^ 2 := by
        unfold cosd sind deg
        rw [show c * Real.pi / 180 = 2 * (c / 2 * Real.pi / 180) by ring, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (c / 2 * Real.pi / 180)]
      have hz_id : z = (Real.sqrt x - Real.sqrt y) ^ 2 + 4 * Real.sqrt (x * y) * (sind (c / 2)) ^ 2 := by
        have hden : 2 * Real.sqrt (x * y) ≠ 0 := by positivity
        have h1 : x + y - z = 2 * Real.sqrt (x * y) * cosd c := by
          change x + y - z = 2 * Real.sqrt (x * y) * cosd (angTri z x y)
          rw [hcos]; field_simp [hden]
        rw [hcos_half] at h1
        have hsqx : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
        have hsqy : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt (le_of_lt hy)
        have hmul : Real.sqrt (x * y) = Real.sqrt x * Real.sqrt y := Real.sqrt_mul (le_of_lt hx) y
        nlinarith only [h1, hsqx, hsqy, hmul]
      have hrt1 : 1 ≤ Real.sqrt (x * y) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith only [hx1, hy1])
      have hz_sq : (2 * sind (c / 2)) ^ 2 ≤ z := by
        nlinarith only [hz_id, hrt1, sq_nonneg (Real.sqrt x - Real.sqrt y), sq_nonneg (sind (c / 2))]
      have hs0 : 0 ≤ 2 * sind (c / 2) := by
        unfold sind deg
        have hsn : 0 ≤ Real.sin (c / 2 * Real.pi / 180) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith only [Real.pi_pos, hc60])
            (by nlinarith only [Real.pi_pos, hc120])
        linarith
      rw [← Real.sqrt_sq hs0]; exact Real.sqrt_le_sqrt hz_sq
    exact hz_ge

lemma below {f g : PhysDart C P} (t : gluedTwin P (.phys f) = .phys g)
    (h : 60 < angle g) : angle g ≤ limit f := by
  have m := metric g
  have u := (angles g).1.2
  have L := chord (by nlinarith [m.u1]) (by nlinarith [m.v1]) m.h
    (by rw [m.ec]; exact h) (by rw [m.ec]; exact u.le)
  rw [m.ec,sameLength t] at L
  apply le_min (by linarith [delaunay t])
  have ha := arc_mono (show sind (angle g / 2) ≤ Real.sqrt (length f ^ 2) / 2 by linarith)
  rw [arc_sin (by linarith) (by linarith)] at ha
  linarith

lemma totalLimit (f : PhysDart C P) : fEar (limit f.nextF) + fEar (limit f.nextF.nextF)
    + fEar (limit f) ≤ 100 * (area f - 1) + 40 := by
  have m := metric f
  have h := centralarea_bound (by nlinarith [m.u1]) (by nlinarith [m.v1])
    (by nlinarith [m.d1]) m.h (by rw [m.ea]; exact m.a30) (by rw [m.eb]; exact m.b30)
    (by rw [m.ec]; exact m.c30) (by rw [m.ea]; exact cap _) (by rw [m.eb]; exact cap _)
    (by rw [m.ec]; exact cap _)
  dsimp only at h
  rw [m.ea,m.eb,m.ec,m.area] at h
  exact h

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyEarBound -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {C : ContainerData} {P : PhysicalComplex C}


lemma earBound {f g : PhysDart C P} (t : gluedTwin P (.phys f) = .phys g) :
    -fEar (limit f) ≤ 100 * (area g - 1) - 4/3 * (angle g - 60) -
      (p g.nextF + p g.nextF.nextF) := by
  have m := metric g
  have u := (angles g).1.2
  have a := interval f
  have x : 1 ≤ length g.nextF ^ 2 := by nlinarith [m.u1]
  have y : 1 ≤ length g.nextF.nextF ^ 2 := by nlinarith [m.v1]
  have z : 1 ≤ length g ^ 2 := by nlinarith [m.d1]
  by_cases h : 60 < angle g
  · have L := fEar_monotone_Icc ⟨h.le,u.le⟩ a (below t h)
    have Q := eq_Q4_bound x y m.h (by rw [m.ec]; exact h.le) (by rw [m.ec]; exact u.le)
      (by rw [m.ea]; exact m.a30.le) (by rw [m.eb]; exact m.b30.le)
      (by norm_num : (0:ℝ) ≤ 0) (by norm_num)
    dsimp only at Q
    rw [m.ea,m.eb,m.ec,m.area] at Q
    unfold p fEar at *
    linarith only [L,Q]
  have L := fEar_monotone_Icc (show (60:ℝ) ∈ Set.Icc (60:ℝ) 120 by constructor <;> norm_num) a a.1
  rw [fEar_60] at L
  have Q := facebound_abstract (a₀ := 0) (a₁ := 0) (a₂ := 0) x y z
    (by nlinarith [m.u1,m.u2]) (by nlinarith [m.v1,m.v2]) (by nlinarith [m.d1,m.d2]) m.h
    (by rw [m.ea]; exact m.a30) (by rw [m.eb]; exact m.b30) (by rw [m.ec]; exact m.c30)
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only at Q
  rw [m.ea,m.eb,m.ec,m.area] at Q
  norm_num at Q
  have hp : 0 ≤ pFun (length g ^ 2) (angle g) := by
    unfold pFun; simp only [not_lt.mpr (by linarith : angle g ≤ 90), ↓reduceIte]
    exact gPlus_nonneg _
  unfold p
  linarith only [Q,L,h,hp,Hfun_nonneg x,Hfun_nonneg y,Hfun_nonneg z]

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyCentral -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {C : ContainerData} {P : PhysicalComplex C}


structure Ear (a : GluedVert C → ℝ) (k : GD P → Option ℝ) (d e : GD P) : Prop where
  twin : gluedTwin P d = e
  phys : realD e
  u : a ((gluedDartTri P).vert e) = 4/3
  v : a ((gluedDartTri P).head e) = 4/3
  w : a ((gluedPlaneTri P).oppLeft e) = 0
  inside : k d = none
  base : k e = none
  first : k ((gluedDartTri P).nextF e) = some (-1)
  second : k ((gluedDartTri P).prevF e) = some (-1)

lemma Ear.bound {a : GluedVert C → ℝ} {k : GD P → Option ℝ} {e : GD P} {f : PhysDart C P}
    (h : Ear a k (.phys f) e) : -fEar (limit f) ≤ balance a (fee k) e := by
  obtain ⟨g,rfl⟩ := (real_iff _).mp h.phys
  rw [balance,physical_credit,h.u,h.v,h.w,fee_save k g.nextF h.first,
    fee_save k g.nextF.nextF h.second]
  linarith only [null_le k g h.base,earBound h.twin,sum_angles g,
    (cash g.nextF).1,(cash g.nextF.nextF).1]

lemma central {a : GluedVert C → ℝ} {k : GD P → Option ℝ} {d p q r : GD P}
    (h : realD d)
    (u : a ((gluedDartTri P).vert d) = 4/3)
    (v : a ((gluedDartTri P).head d) = 4/3)
    (w : a ((gluedPlaneTri P).oppLeft d) = 4/3)
    (one : Ear a k d p) (two : Ear a k ((gluedDartTri P).nextF d) q)
    (three : Ear a k ((gluedDartTri P).prevF d) r) :
    -40 ≤ balance a (fee k) d + balance a (fee k) p + balance a (fee k) q + balance a (fee k) r := by
  obtain ⟨f,rfl⟩ := (real_iff _).mp h
  have L : 100 * (area f - 1) ≤ balance a (fee k) (.phys f) := by
    rw [balance,physical_credit,u,v,w]
    linarith only [sum_angles f,null_le k f one.inside,null_le k f.nextF two.inside,
      null_le k f.nextF.nextF three.inside]
  linarith only [L,totalLimit f,one.bound,Ear.bound (f := f.nextF) two,
    Ear.bound (f := f.nextF.nextF) three]

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux
