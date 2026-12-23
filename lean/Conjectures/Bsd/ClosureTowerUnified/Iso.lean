import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Ext3
import Conjectures.Bsd.ClosureExportTowerBridge
import Conjectures.Goldbach.BsdClosureExportTowerV2

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.TowerUnified

/-! Vocabulary correspondence between the C06 (SeedC03) layer and the EC tower
(SeedEcTower) layer: coefficient sets, colors, curves, matrices, widths and steps,
followed by an explicit equivalence of the two tower structures. -/

/-! ### Coefficient sets -/

lemma mem_qRatH_iff (x : ℍ) :
    x ∈ Conjectures.Bsd.SeedC04.qRatH ↔ x ∈ Conjectures.Bsd.SeedEcTower.qRatH := by
  rw [Conjectures.Bsd.SeedEcTower.mem_qRatH]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩

lemma mem_qComplex_iff (x : ℍ) :
    x ∈ Conjectures.Bsd.SeedC04.qComplex ↔ x ∈ Conjectures.Bsd.SeedEcTower.qComplex := by
  constructor
  · rintro ⟨hj, hk⟩
    refine ⟨⟨x.re, x.imI⟩, ?_⟩
    ext <;> simp [hj, hk]
  · rintro ⟨y, rfl⟩
    constructor <;> simp

lemma mem_qRatI_iff (x : ℍ) :
    x ∈ Conjectures.Bsd.SeedC04.qRatI ↔ x ∈ Conjectures.Bsd.SeedEcTower.qRatI := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(mem_qRatH_iff x).mp h1, (mem_qComplex_iff x).mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(mem_qRatH_iff x).mpr h1, (mem_qComplex_iff x).mpr h2⟩

/-! ### Colors and coefficients -/

def ColorEquiv : Conjectures.Bsd.SeedC03.Color ≃ Conjectures.Bsd.SeedEcTower.Color where
  toFun c := match c with | .E => .E | .M => .M
  invFun c := match c with | .E => .E | .M => .M
  left_inv c := by cases c <;> rfl
  right_inv c := by cases c <;> rfl

lemma colorEquiv_color (i : ℕ) :
    ColorEquiv (Conjectures.Bsd.SeedC03.color i) = Conjectures.Bsd.SeedEcTower.color i := by
  unfold Conjectures.Bsd.SeedC03.color Conjectures.Bsd.SeedEcTower.color
  split <;> rfl

lemma colorEquiv_symm_color (i : ℕ) :
    ColorEquiv.symm (Conjectures.Bsd.SeedEcTower.color i) = Conjectures.Bsd.SeedC03.color i := by
  rw [← colorEquiv_color i, ColorEquiv.symm_apply_apply]

lemma coeff_mem_iff (c : Conjectures.Bsd.SeedC03.Color) (x : ℍ) :
    x ∈ Conjectures.Bsd.SeedC03.Color.coeff c ↔
      x ∈ Conjectures.Bsd.SeedEcTower.Color.coeff (ColorEquiv c) := by
  cases c
  · exact Iff.rfl
  · exact mem_qRatI_iff x

/-! ### Curves -/

def CurveEquiv : Conjectures.Bsd.SeedC06.Curve ≃ Conjectures.Bsd.SeedEC.Curve where
  toFun E := ⟨E.a, E.b, E.disc⟩
  invFun E := ⟨E.a, E.b, E.disc⟩
  left_inv E := by cases E; rfl
  right_inv E := by cases E; rfl

lemma curveEquiv_a (E : Conjectures.Bsd.SeedC06.Curve) : (CurveEquiv E).a = E.a := rfl

lemma curveEquiv_b (E : Conjectures.Bsd.SeedC06.Curve) : (CurveEquiv E).b = E.b := rfl

lemma colorCurve_equiv (c : Conjectures.Bsd.SeedC03.Color) (E : Conjectures.Bsd.SeedC06.Curve) :
    Conjectures.Bsd.SeedEcTower.Color.curve (ColorEquiv c) (CurveEquiv E) =
      CurveEquiv (Conjectures.Bsd.SeedC03.Color.curve c E) := by
  cases c <;> rfl

/-! ### Matrices -/

def QMatEquiv (ι κ : Type) :
    Conjectures.Bsd.SeedC03.QMat ι κ ≃ Conjectures.Bsd.SeedEcTower.QMat ι κ where
  toFun A := ⟨A.toMatrix, A.isFinite⟩
  invFun A := ⟨A.toMatrix, A.isFinite⟩
  left_inv A := by cases A; rfl
  right_inv A := by cases A; rfl

@[simp] lemma qmatEquiv_toMatrix {ι κ : Type} (A : Conjectures.Bsd.SeedC03.QMat ι κ) :
    (QMatEquiv ι κ A).toMatrix = A.toMatrix := rfl

@[simp] lemma qmatEquiv_apply {ι κ : Type} (A : Conjectures.Bsd.SeedC03.QMat ι κ) (i : ι) (j : κ) :
    QMatEquiv ι κ A i j = A i j := rfl

@[simp] lemma qmatEquiv_symm_apply {ι κ : Type} (A : Conjectures.Bsd.SeedEcTower.QMat ι κ)
    (i : ι) (j : κ) : (QMatEquiv ι κ).symm A i j = A i j := rfl

lemma qmatEquiv_add {ι κ : Type} (A B : Conjectures.Bsd.SeedC03.QMat ι κ) :
    QMatEquiv ι κ (A + B) = QMatEquiv ι κ A + QMatEquiv ι κ B := rfl

lemma qmatEquiv_smul_rat {ι κ : Type} (q : ℚ) (A : Conjectures.Bsd.SeedC03.QMat ι κ) :
    QMatEquiv ι κ (q • A) = q • QMatEquiv ι κ A := rfl

lemma qmatEquiv_smul_real {ι κ : Type} (q : ℝ) (A : Conjectures.Bsd.SeedC03.QMat ι κ) :
    QMatEquiv ι κ (q • A) = q • QMatEquiv ι κ A := rfl

lemma qmatEquiv_mul {ι κ γ : Type} (A : Conjectures.Bsd.SeedC03.QMat ι κ)
    (B : Conjectures.Bsd.SeedC03.QMat κ γ) :
    QMatEquiv ι γ (A * B) = QMatEquiv ι κ A * QMatEquiv κ γ B := rfl

lemma qmatEquiv_adj {ι κ : Type} (A : Conjectures.Bsd.SeedC03.QMat ι κ) :
    QMatEquiv κ ι A.adj = (QMatEquiv ι κ A).adj := by
  apply Conjectures.Bsd.SeedEcTower.QMat.ext
  intro i j
  rfl

lemma qmatEquiv_unitRow (i : ℕ) :
    QMatEquiv Unit ℕ (Conjectures.Bsd.SeedC03.QMat.unitRow i) =
      Conjectures.Bsd.SeedEcTower.QMat.unitRow i := rfl

lemma qmatEquiv_diagId (s : Finset ℕ) :
    QMatEquiv ℕ ℕ (Conjectures.Bsd.SeedC03.QMat.diagId s) =
      Conjectures.Bsd.SeedEcTower.QMat.diagId s := by
  apply Conjectures.Bsd.SeedEcTower.QMat.ext
  intro i j
  rfl

lemma qmatEquiv_entriesIn {ι κ : Type} (A : Conjectures.Bsd.SeedC03.QMat ι κ)
    {S : Type} [SetLike S ℍ] (s : S) :
    (QMatEquiv ι κ A).EntriesIn s ↔ A.EntriesIn s := Iff.rfl

def HMatEquiv (ι : Type) :
    Conjectures.Bsd.SeedC03.HMat ι ≃ Conjectures.Bsd.SeedEcTower.HMat ι where
  toFun A := ⟨QMatEquiv ι ι A.mat, by
    have h : QMatEquiv ι ι A.mat.adj = (QMatEquiv ι ι A.mat).adj := by
      apply Conjectures.Bsd.SeedEcTower.QMat.ext
      intro i j
      rfl
    rw [← h]
    exact congrArg (QMatEquiv ι ι) A.adj_mat⟩
  invFun A := ⟨(QMatEquiv ι ι).symm A.mat, by
    have h : (QMatEquiv ι ι).symm A.mat.adj = ((QMatEquiv ι ι).symm A.mat).adj := by
      apply Conjectures.Bsd.SeedC03.QMat.ext
      intro i j
      rfl
    rw [← h]
    exact congrArg (QMatEquiv ι ι).symm A.adj_mat⟩
  left_inv A := by
    have h : (QMatEquiv ι ι).symm (QMatEquiv ι ι A.mat) = A.mat := by
      apply Conjectures.Bsd.SeedC03.QMat.ext
      intro i j
      rfl
    cases A with
    | mk mat adj =>
      simp only [Conjectures.Bsd.SeedC03.HMat.mk.injEq]
      exact h
  right_inv A := by
    have h : QMatEquiv ι ι ((QMatEquiv ι ι).symm A.mat) = A.mat := by
      apply Conjectures.Bsd.SeedEcTower.QMat.ext
      intro i j
      rfl
    cases A with
    | mk mat adj =>
      simp only [Conjectures.Bsd.SeedEcTower.HMat.mk.injEq]
      exact h

@[simp] lemma hmatEquiv_mat {ι : Type} (A : Conjectures.Bsd.SeedC03.HMat ι) :
    (HMatEquiv ι A).mat = QMatEquiv ι ι A.mat := rfl

@[simp] lemma hmatEquiv_apply {ι : Type} (A : Conjectures.Bsd.SeedC03.HMat ι) (i j : ι) :
    HMatEquiv ι A i j = A i j := rfl

@[simp] lemma hmatEquiv_symm_apply {ι : Type} (A : Conjectures.Bsd.SeedEcTower.HMat ι) (i j : ι) :
    (HMatEquiv ι).symm A i j = A i j := rfl

lemma hmatEquiv_add {ι : Type} (A B : Conjectures.Bsd.SeedC03.HMat ι) :
    HMatEquiv ι (A + B) = HMatEquiv ι A + HMatEquiv ι B := rfl

lemma hmatEquiv_smul_nat {ι : Type} (n : ℕ) (A : Conjectures.Bsd.SeedC03.HMat ι) :
    HMatEquiv ι (n • A) = n • HMatEquiv ι A := rfl

lemma hmatEquiv_smul_rat {ι : Type} (q : ℚ) (A : Conjectures.Bsd.SeedC03.HMat ι) :
    HMatEquiv ι (q • A) = q • HMatEquiv ι A := rfl

lemma hmatEquiv_smul_real {ι : Type} (q : ℝ) (A : Conjectures.Bsd.SeedC03.HMat ι) :
    HMatEquiv ι (q • A) = q • HMatEquiv ι A := rfl

lemma hmatEquiv_diagId (s : Finset ℕ) :
    HMatEquiv ℕ (Conjectures.Bsd.SeedC03.HMat.diagId s) =
      Conjectures.Bsd.SeedEcTower.HMat.diagId s := by
  apply Conjectures.Bsd.SeedEcTower.HMat.ext
  apply Conjectures.Bsd.SeedEcTower.QMat.ext
  intro i j
  rfl

lemma hmatEquiv_sq (u : Conjectures.Bsd.SeedC03.QRow ℕ) :
    HMatEquiv ℕ u.sq = (QMatEquiv Unit ℕ u).sq := by
  apply Conjectures.Bsd.SeedEcTower.HMat.ext
  apply Conjectures.Bsd.SeedEcTower.QMat.ext
  intro i j
  rfl

lemma hmatEquiv_pull {ι κ : Type} (A : Conjectures.Bsd.SeedC03.HMat ι)
    (P : Conjectures.Bsd.SeedC03.QMat ι κ) :
    HMatEquiv κ (A.pull P) = (HMatEquiv ι A).pull (QMatEquiv ι κ P) := by
  apply Conjectures.Bsd.SeedEcTower.HMat.ext
  apply Conjectures.Bsd.SeedEcTower.QMat.ext
  intro i j
  rfl

lemma scalar_rat_real_smul (q : ℚ) (x : ℍ) : (q : ℝ) • x = q • x := by
  rw [Rat.smul_def, Algebra.smul_def]
  simp

lemma hmat_rat_real_smul (q : ℚ) (A : Conjectures.Bsd.SeedEcTower.HMat ℕ) :
    (q : ℝ) • A = q • A := by
  apply Conjectures.Bsd.SeedEcTower.HMat.ext
  apply Conjectures.Bsd.SeedEcTower.QMat.ext
  intro i j
  exact scalar_rat_real_smul q (A i j)

/-! ### Graded entries, rays, widths and steps -/

lemma qmat_allowed_iff (A : Conjectures.Bsd.SeedC03.QMat ℕ ℕ) :
    Conjectures.Bsd.SeedEcTower.QMat.Allowed (QMatEquiv ℕ ℕ A) ↔
      Conjectures.Bsd.SeedC03.QMat.Allowed A := by
  constructor
  · intro h
    refine ⟨fun i j h0 => ?_, fun i j => ?_⟩
    · apply ColorEquiv.injective
      rw [colorEquiv_color, colorEquiv_color]
      exact h.color (by simpa [qmatEquiv_apply] using h0)
    · have hm : A i j ∈ Conjectures.Bsd.SeedEcTower.Color.coeff
          (ColorEquiv (Conjectures.Bsd.SeedC03.color i)) := by
        simpa [qmatEquiv_apply, colorEquiv_color] using h.mem i j
      exact (coeff_mem_iff (Conjectures.Bsd.SeedC03.color i) (A i j)).mpr hm
  · intro h
    refine ⟨fun i j h0 => ?_, fun i j => ?_⟩
    · have := congrArg ColorEquiv (h.color (by simpa [qmatEquiv_apply] using h0))
      simpa [qmatEquiv_apply, colorEquiv_color] using this
    · have hm := (coeff_mem_iff (Conjectures.Bsd.SeedC03.color i) (A i j)).mp (h.mem i j)
      simpa [qmatEquiv_apply, colorEquiv_color] using hm

lemma hmat_allowed_iff (A : Conjectures.Bsd.SeedC03.HMat ℕ) :
    Conjectures.Bsd.SeedEcTower.HMat.Allowed (HMatEquiv ℕ A) ↔
      Conjectures.Bsd.SeedC03.HMat.Allowed A := by
  constructor
  · intro h
    refine ⟨fun i j h0 => ?_, fun i j => ?_⟩
    · apply ColorEquiv.injective
      rw [colorEquiv_color, colorEquiv_color]
      exact h.color (by simpa [hmatEquiv_apply] using h0)
    · have hm : A i j ∈ Conjectures.Bsd.SeedEcTower.Color.coeff
          (ColorEquiv (Conjectures.Bsd.SeedC03.color i)) := by
        simpa [hmatEquiv_apply, colorEquiv_color] using h.mem i j
      exact (coeff_mem_iff (Conjectures.Bsd.SeedC03.color i) (A i j)).mpr hm
  · intro h
    refine ⟨fun i j h0 => ?_, fun i j => ?_⟩
    · have := congrArg ColorEquiv (h.color (by simpa [hmatEquiv_apply] using h0))
      simpa [hmatEquiv_apply, colorEquiv_color] using this
    · have hm := (coeff_mem_iff (Conjectures.Bsd.SeedC03.color i) (A i j)).mp (h.mem i j)
      simpa [hmatEquiv_apply, colorEquiv_color] using hm

lemma hmat_on_iff (A : Conjectures.Bsd.SeedC03.HMat ℕ) (s : Finset ℕ) :
    (HMatEquiv ℕ A).On s ↔ A.On s := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j h0 => h1 (by simpa [hmatEquiv_apply] using h0),
      fun i j h0 => h2 (by simpa [hmatEquiv_apply] using h0)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j h0 => h1 (by simpa [hmatEquiv_apply] using h0),
      fun i j h0 => h2 (by simpa [hmatEquiv_apply] using h0)⟩

lemma hmat_width_iff (A : Conjectures.Bsd.SeedC03.HMat ℕ) (s : Finset ℕ) :
    Conjectures.Bsd.SeedEcTower.HMat.Width (HMatEquiv ℕ A) s ↔
      Conjectures.Bsd.SeedC03.HMat.Width A s := by
  constructor
  · rintro ⟨ha, ho⟩
    exact ⟨(hmat_allowed_iff A).mp ha, (hmat_on_iff A s).mp ho⟩
  · rintro ⟨ha, ho⟩
    exact ⟨(hmat_allowed_iff A).mpr ha, (hmat_on_iff A s).mpr ho⟩

lemma qmat_ray_iff (A : Conjectures.Bsd.SeedC03.QMat Unit ℕ)
    (c : Conjectures.Bsd.SeedC03.Color) :
    Conjectures.Bsd.SeedC03.QMat.Ray A c ↔
      Conjectures.Bsd.SeedEcTower.QMat.Ray (QMatEquiv Unit ℕ A) (ColorEquiv c) := by
  constructor
  · intro h
    refine ⟨fun i j h0 => ?_, fun i j => ?_⟩
    · rw [h.color (by simpa [qmatEquiv_apply] using h0), colorEquiv_color]
    · have hm := (coeff_mem_iff c (A i j)).mp (h.mem i j)
      simpa [qmatEquiv_apply] using hm
  · intro h
    refine ⟨fun i j h0 => ?_, fun i j => ?_⟩
    · have hc := h.color (by simpa [qmatEquiv_apply] using h0)
      rw [← colorEquiv_color j] at hc
      exact ColorEquiv.injective hc
    · have hm : (QMatEquiv Unit ℕ A) i j ∈
          Conjectures.Bsd.SeedEcTower.Color.coeff (ColorEquiv c) := h.mem i j
      exact (coeff_mem_iff c (A i j)).mpr (by simpa [qmatEquiv_apply] using hm)

lemma hmat_step_iff (A : Conjectures.Bsd.SeedC03.HMat ℕ) :
    Conjectures.Bsd.SeedC03.HMat.Step A ↔
      Conjectures.Bsd.SeedEcTower.HMat.Step (HMatEquiv ℕ A) := by
  constructor
  · rintro ⟨c, u, q, hu, hq, rfl⟩
    refine ⟨ColorEquiv c, QMatEquiv Unit ℕ u, q, (qmat_ray_iff u c).mp hu, hq, ?_⟩
    rw [hmatEquiv_smul_real, hmatEquiv_sq]
    exact (hmat_rat_real_smul q (QMatEquiv Unit ℕ u).sq).symm
  · rintro ⟨c, u, q, hu, hq, hA⟩
    refine ⟨ColorEquiv.symm c, (QMatEquiv Unit ℕ).symm u, q, ?_, hq, ?_⟩
    · apply (qmat_ray_iff ((QMatEquiv Unit ℕ).symm u) (ColorEquiv.symm c)).mpr
      simpa using hu
    · apply (HMatEquiv ℕ).injective
      rw [hA, hmatEquiv_smul_real, hmatEquiv_sq]
      rw [show QMatEquiv Unit ℕ ((QMatEquiv Unit ℕ).symm u) = u from
        (QMatEquiv Unit ℕ).apply_symm_apply u]
      exact hmat_rat_real_smul q u.sq

/-! ### Towers -/

def towerTo (T : Conjectures.Bsd.SeedC06.Tower) : Conjectures.Bsd.SeedEcTower.Tower :=
  { E := CurveEquiv T.E
    A := T.A
    commRing := T.commRing
    algebra := T.algebra
    nontrivial := T.nontrivial
    countable := T.countable
    H := fun W => T.H ((HMatEquiv ℕ).symm W)
    level := fun n W => T.level n ((HMatEquiv ℕ).symm W)
    pull := fun P => T.pull ((QMatEquiv ℕ ℕ).symm P)
    pts := T.pts
    sx := T.sx
    sy := T.sy
    sz := T.sz }

def towerInv (T : Conjectures.Bsd.SeedEcTower.Tower) : Conjectures.Bsd.SeedC06.Tower :=
  { E := CurveEquiv.symm T.E
    A := T.A
    commRing := T.commRing
    algebra := T.algebra
    nontrivial := T.nontrivial
    countable := T.countable
    H := fun W => T.H (HMatEquiv ℕ W)
    level := fun n W => T.level n (HMatEquiv ℕ W)
    pull := fun P => T.pull (QMatEquiv ℕ ℕ P)
    pts := T.pts
    sx := T.sx
    sy := T.sy
    sz := T.sz }

lemma towerInv_towerTo (T : Conjectures.Bsd.SeedC06.Tower) : towerInv (towerTo T) = T := by
  rw [Conjectures.Bsd.SeedC06.Tower.mk.injEq]
  refine ⟨?_, ?_, HEq.rfl, HEq.rfl, ?_, ?_, ?_, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  · exact CurveEquiv.symm_apply_apply T.E
  · rfl
  · exact heq_of_eq (by funext W; exact congrArg T.H (Equiv.symm_apply_apply (HMatEquiv ℕ) W))
  · exact heq_of_eq (by funext n W; exact congrArg (T.level n) (Equiv.symm_apply_apply (HMatEquiv ℕ) W))
  · exact heq_of_eq (by funext P; exact congrArg T.pull (Equiv.symm_apply_apply (QMatEquiv ℕ ℕ) P))

lemma towerTo_towerInv (T : Conjectures.Bsd.SeedEcTower.Tower) : towerTo (towerInv T) = T := by
  rw [Conjectures.Bsd.SeedEcTower.Tower.mk.injEq]
  refine ⟨?_, ?_, HEq.rfl, HEq.rfl, ?_, ?_, ?_, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  · exact CurveEquiv.apply_symm_apply T.E
  · rfl
  · exact heq_of_eq (by funext W; exact congrArg T.H (Equiv.apply_symm_apply (HMatEquiv ℕ) W))
  · exact heq_of_eq (by funext n W; exact congrArg (T.level n) (Equiv.apply_symm_apply (HMatEquiv ℕ) W))
  · exact heq_of_eq (by funext P; exact congrArg T.pull (Equiv.apply_symm_apply (QMatEquiv ℕ ℕ) P))

def TowerEquiv : Conjectures.Bsd.SeedC06.Tower ≃ Conjectures.Bsd.SeedEcTower.Tower where
  toFun := towerTo
  invFun := towerInv
  left_inv := towerInv_towerTo
  right_inv := towerTo_towerInv

lemma towerEquiv_apply (T : Conjectures.Bsd.SeedC06.Tower) : TowerEquiv T = towerTo T := rfl

/-! ### Field compatibility of the equivalence -/

lemma towerTo_E (T : Conjectures.Bsd.SeedC06.Tower) :
    (towerTo T).E = CurveEquiv T.E := rfl

lemma towerTo_A (T : Conjectures.Bsd.SeedC06.Tower) : (towerTo T).A = T.A := rfl

lemma towerTo_H (T : Conjectures.Bsd.SeedC06.Tower) (W : Conjectures.Bsd.SeedEcTower.HMat ℕ) :
    (towerTo T).H W = T.H ((HMatEquiv ℕ).symm W) := rfl

lemma towerTo_level (T : Conjectures.Bsd.SeedC06.Tower) (n : ℕ)
    (W : Conjectures.Bsd.SeedEcTower.HMat ℕ) :
    (towerTo T).level n W = T.level n ((HMatEquiv ℕ).symm W) := rfl

lemma towerTo_pull (T : Conjectures.Bsd.SeedC06.Tower) (P : Conjectures.Bsd.SeedEcTower.QMat ℕ ℕ) :
    (towerTo T).pull P = T.pull ((QMatEquiv ℕ ℕ).symm P) := rfl

lemma towerTo_pts (T : Conjectures.Bsd.SeedC06.Tower) : (towerTo T).pts = T.pts := rfl

lemma towerTo_sx (T : Conjectures.Bsd.SeedC06.Tower) : (towerTo T).sx = T.sx := rfl

lemma towerTo_sy (T : Conjectures.Bsd.SeedC06.Tower) : (towerTo T).sy = T.sy := rfl

lemma towerTo_sz (T : Conjectures.Bsd.SeedC06.Tower) : (towerTo T).sz = T.sz := rfl

lemma towerInv_E (T : Conjectures.Bsd.SeedEcTower.Tower) :
    (towerInv T).E = CurveEquiv.symm T.E := rfl

lemma towerInv_A (T : Conjectures.Bsd.SeedEcTower.Tower) : (towerInv T).A = T.A := rfl

lemma towerInv_H (T : Conjectures.Bsd.SeedEcTower.Tower) (W : Conjectures.Bsd.SeedC03.HMat ℕ) :
    (towerInv T).H W = T.H (HMatEquiv ℕ W) := rfl

lemma towerInv_level (T : Conjectures.Bsd.SeedEcTower.Tower) (n : ℕ)
    (W : Conjectures.Bsd.SeedC03.HMat ℕ) :
    (towerInv T).level n W = T.level n (HMatEquiv ℕ W) := rfl

lemma towerInv_pull (T : Conjectures.Bsd.SeedEcTower.Tower) (P : Conjectures.Bsd.SeedC03.QMat ℕ ℕ) :
    (towerInv T).pull P = T.pull (QMatEquiv ℕ ℕ P) := rfl

lemma towerTo_Bpf (T : Conjectures.Bsd.SeedC06.Tower) (s t : T.A) :
    (towerTo T).Bpf s t ↔ T.Bpf s t := Iff.rfl

lemma towerTo_Pencil (T : Conjectures.Bsd.SeedC06.Tower)
    (W : Conjectures.Bsd.SeedEcTower.HMat ℕ) (s t : T.A) :
    (towerTo T).Pencil W s t ↔ T.Pencil ((HMatEquiv ℕ).symm W) s t := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (towerTo_Bpf T s t).mp h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (towerTo_Bpf T s t).mpr h3⟩

lemma towerTo_curve (T : Conjectures.Bsd.SeedC06.Tower) (i : ℕ) :
    (towerTo T).curve i = CurveEquiv (T.curve i) := by
  unfold Conjectures.Bsd.SeedEcTower.Tower.curve Conjectures.Bsd.SeedC06.Tower.curve
  rw [← colorEquiv_color i]
  exact colorCurve_equiv (Conjectures.Bsd.SeedC03.color i) T.E

lemma towerTo_tensorMul (T : Conjectures.Bsd.SeedC06.Tower)
    (W V : Conjectures.Bsd.SeedEcTower.HMat ℕ) :
    (towerTo T).tensorMul W V =
      T.tensorMul ((HMatEquiv ℕ).symm W) ((HMatEquiv ℕ).symm V) := rfl

end Conjectures.Bsd.TowerUnified
