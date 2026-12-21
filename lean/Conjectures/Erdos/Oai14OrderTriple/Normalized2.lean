import Conjectures.Erdos.Oai14OrderTriple.Accounts2
import Conjectures.Erdos.Oai14OrderTriple.Hermitian
import Conjectures.Erdos.Oai14OrderTriple.Normalized

/-
SPDX-License-Identifier: Apache-2.0
The inverse of an invertible triangular matrix has reciprocal diagonal.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
variable {n : ℕ} {A B : Matrix (N n) (N n) K}

omit [NumberField K] in
lemma upper_diagonal (ha : A.IsUpperTriangular) (hb : B.IsUpperTriangular)
    (i : N n) : (A*B) i i = A i i * B i i := by
  rw [Matrix.mul_apply,sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h|h
    · rw [ha h,zero_mul]
    rw [hb h,mul_zero]
  simp

omit [NumberField K] in
lemma upper_inverse (ha : A.IsUpperTriangular) (hu : IsUnit A.det) :
    A⁻¹.IsUpperTriangular := by
  let _ := ((Matrix.isUnit_iff_isUnit_det A).mpr hu).invertible
  exact blockTriangular_inv_of_blockTriangular ha

omit [NumberField K] in
lemma upper_unit (ha : A.IsUpperTriangular) (hu : IsUnit A.det) (i : N n) :
    A i i * A⁻¹ i i = 1 := by
  rw [← upper_diagonal ha (upper_inverse ha hu),Matrix.mul_nonsing_inv _ hu,one_apply_eq]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Averaging the strict diagonal margin gives the required log-price bound.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press
lemma mean_logsize (z : K) (i : N n) :
    (𝔼 φ : K →+* ℂ, logsize (radial φ z) i) = logsize (heightRow z) i := by
  simp only [logsize,slopeLog,radial,heightRow,expect_add_distrib,Fintype.expect_const,
    ← mul_expect,← expect_div]

lemma Reference.major (R : Reference z n) (σ : Gal(K/ℚ)) (i : N n) :
    atInfinity (acted σ R.A⁻¹ i i) ≤ logsize (heightRow z) i := by
  rw [acted_apply,at_invariant]
  have ha : -logsize (heightRow z) i ≤ atInfinity (R.A i i) := by
    rw [← mean_logsize,← expect_neg_distrib,atInfinity]
    refine Finset.expect_le_expect fun φ _ => ?_
    have h := (R.aim φ).1 i
    exact (lt_log_iff_exp_lt ((exp_pos _).trans h)).mpr h |>.le
  have he := upper_unit R.upper R.unit i
  have hn := he.trans_ne one_ne_zero
  have ht := times_log (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
  rw [he,unit_log] at ht
  linarith

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Exact face correction and metric data for a single output block.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press
structure BlockForm (z : K) (n : ℕ) where
  face : Gal(K/ℚ) → Matrix (N n) (N n) K
  raw : Matrix (N n) (N n) K
  good : ∀ φ : K →+* ℂ, Good (raw.map φ * lens .hex n) 2
  via : Gal(K/ℚ) → Matrix (N n) (N n) K
  rev : Gal(K/ℚ) → Matrix (N n) (N n) K
  right : ∀ σ, via σ * rev σ = 1
  left : ∀ σ, rev σ * via σ = 1
  pv : ∀ σ, (via σ).IsUpperTriangular
  pr : ∀ σ, (rev σ).IsUpperTriangular
  major : ∀ σ i, atInfinity (via σ i i) ≤ logsize (heightRow z) i
  correct : ∀ σ, via σ * face σ * raw = route n z σ

def Reference.block (R : Reference z n) (g : Gal(K/ℚ))
    (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4)) : BlockForm z n where
  face σ := acted g⁻¹ ((R.bases hc).mat (g*σ))
  raw := acted g⁻¹ R.raw
  good := good_acted _ R.normalized _
  via σ := acted σ R.A⁻¹
  rev σ := acted σ R.A
  right σ := by rw [← acted_mul,Matrix.nonsing_inv_mul _ R.unit,acted_one]
  left σ := by rw [← acted_mul,Matrix.mul_nonsing_inv _ R.unit,acted_one]
  pv σ := acted_upper σ (upper_inverse R.upper R.unit)
  pr σ := acted_upper σ R.upper
  major := R.major
  correct σ := by
    have hh := congrArg (acted g⁻¹) (R.correct (g*σ) hc)
    rwa [acted_mul,acted_mul,acted_mul_action,acted_route,inv_mul_cancel_left] at hh

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
The degree-zero monomial block uses the ordinary scalar metric.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
lemma words_single (i : N 0) : words i = univ :=
  filter_true_of_mem (fun _ _ => Fin.ext (by omega))

lemma base_zero (i : N 0) : baseLog i = 0 := by
  simp [baseLog,Sym.mult,words_single,Word]

lemma logsize_zero (w : ℝ) (i : N 0) : logsize w i = 0 := by
  simp [logsize,Sym.slopeLog,base_zero]

lemma rep_scalar {L : Type} [CommRing L] (M : Two L) : rep 0 M = 1 := by
  ext i j
  rw [show j = i from Fin.ext (by omega),Matrix.one_apply_eq]
  simp [rep,words_single,Sym.entry,Word]

lemma lens_zero : lens .hex 0 = 1 := by
  have he : (baseLog : N 0 → ℝ) = 0 := funext base_zero
  rw [lens,rep_scalar,he,scale_zero,Matrix.one_mul]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
The unit block for ordinary scalar outputs.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
def scalarBlock (z : K) : BlockForm z 0 where
  face _ := 1
  raw := 1
  good φ := by
    rw [lens_zero,Matrix.map_one _ (map_zero φ) (map_one φ),Matrix.mul_one]
    have h : Controls (1 : Matrix (N 0) (N 0) ℂ) 2 :=
      (Controls.orthogonal (by simp)).widen (by norm_num)
    exact ⟨by simp,h,by simpa using h⟩
  via _ := 1
  rev _ := 1
  right _ := Matrix.one_mul _
  left _ := Matrix.one_mul _
  pv _ := fun i j h => Matrix.one_apply_ne (ne_of_gt h)
  pr _ := fun i j h => Matrix.one_apply_ne (ne_of_gt h)
  major _ i := by simp [logsize_zero]
  correct _ := by simp [route,rep_scalar]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Triangular face correction preserves monomial filtrations.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
def Rising (b : BlockIndex rank → ℕ) := ∀ h, Monotone (fun i => b ⟨h,i⟩)

omit [Fintype H] [NumberField K] in
lemma block_rises (hb : Rising b) (M : ∀ h, Matrix (N (rank h)) (N (rank h)) K)
    (hM : ∀ h, (M h).IsUpperTriangular) :
    ∀ i j : BlockIndex rank, blockDiagonal' M i j ≠ 0 → b i ≤ b j := by
  rintro ⟨h,i⟩ ⟨k,j⟩ he
  by_cases hh : h = k
  · subst k
    rw [blockDiagonal'_apply_eq] at he
    exact hb h (le_of_not_gt fun hij => he (hM _ hij))
  exact (he (blockDiagonal'_apply_ne M _ _ hh)).elim

def correction (hb : Rising b) (τ : Gal(K/ℚ)) : Passage K b b where
  via := blockDiagonal' (fun h => (B h).via τ)
  rev := blockDiagonal' (fun h => (B h).rev τ)
  right := by rw [← blockDiagonal'_mul]; simp only [BlockForm.right]; exact blockDiagonal'_one
  left := by rw [← blockDiagonal'_mul]; simp only [BlockForm.left]; exact blockDiagonal'_one
  support := block_rises hb _ (fun h => (B h).pv τ)
  reverse := block_rises hb _ (fun h => (B h).pr τ)

def rawForm (C : RationalForms K J rank) := C * blockDiagonal' (fun h => (B h).raw)

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Changing the local bases preserves the block relations above and on the diagonal.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
omit [NumberField K] in
lemma sandwich {A A' : Matrix (BlockIndex rank) (BlockIndex rank) K}
    (U V : ∀ h, Matrix (N (rank h)) (N (rank h)) K)
    (ha : ∀ i j, i.fst ≤ j.fst → A i j = A' i j)
    (i j : BlockIndex rank) (h : i.fst ≤ j.fst) :
    (blockDiagonal' U * A * blockDiagonal' V) i j =
    (blockDiagonal' U * A' * blockDiagonal' V) i j := by
  obtain ⟨a,i⟩ := i
  obtain ⟨b,j⟩ := j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine sum_congr rfl ?_
  rintro ⟨d,k⟩ _
  by_cases hd : d = b
  · subst d
    congr 1
    rw [Matrix.mul_apply,Matrix.mul_apply]
    refine sum_congr rfl ?_
    rintro ⟨e,l⟩ _
    by_cases he : a = e
    · subst e; rw [ha ⟨a,l⟩ ⟨b,k⟩ h]
    rw [blockDiagonal'_apply_ne _ _ _ he,zero_mul,zero_mul]
  rw [blockDiagonal'_apply_ne _ _ _ hd,mul_zero,mul_zero]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Average determinant bounds for all terminal cuts of each triangular correction.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
lemma cut_bound (D : BlockForm z n) (g : N n → ℕ) (τ : Gal(K/ℚ)) (l : ℕ) :
    atInfinity (trim g l (D.via τ) (Equiv.refl _)).det ≤
      ∑ i, if l < g i then logsize (heightRow z) i else 0 := by
  have ht : (trim g l (D.via τ) (Equiv.refl _)).IsUpperTriangular := by
    intro i j hij
    rw [trim_apply]
    split
    · exact D.pv τ hij
    exact Matrix.one_apply_ne (ne_of_gt hij)
  have hn : ∀ i, D.via τ i i ≠ 0 := by
    have hh := congrArg Matrix.det (D.right τ)
    rw [det_mul,det_one,det_of_isUpperTriangular (D.pv τ)] at hh
    exact fun i => prod_ne_zero_iff.mp (left_ne_zero_of_mul (ne_zero_of_eq_one hh)) i (mem_univ _)
  rw [det_of_isUpperTriangular ht,prod_log]
  · refine sum_le_sum fun i _ => ?_
    rw [trim_apply]
    split
    · exact D.major τ i
    simp
  intro i _
  rw [trim_apply]
  split
  · exact hn i
  simp

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Recover every prescribed symmetric-power block in the final tableau.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
def FacesAt (τ : Gal(K/ℚ)) (L : Lift K b q) (C : RationalForms K J rank) :=
  ∀ i j, i.fst ≤ j.fst → (L.via * C) i j = blockDiagonal' (fun h => (B h).face τ) i j

lemma face_eq (hb : Rising b) (L : Lift K b q) (ha : FacesAt B τ L C)
    (i j : BlockIndex rank) (h : i.fst ≤ j.fst) :
    ((correction B hb τ).via * L.via * rawForm B C) i j =
      blockDiagonal' (fun k => route (rank k) z τ) i j := by
  rw [rawForm,← Matrix.mul_assoc,Matrix.mul_assoc (correction B hb τ).via L.via C]
  rw [show (correction B hb τ).via = blockDiagonal' (fun k => (B k).via τ) from rfl,
    sandwich _ _ ha i j h,← blockDiagonal'_mul,← blockDiagonal'_mul]
  simp only [BlockForm.correct]

def chart (hb : Rising b) (L : Lift K b q) (ha : FacesAt B τ L C) :
    Tableau (rawForm B C) z τ q b where
  toPassage := compose (correction B hb τ) L.toPassage
  block := by
    rintro ⟨a,i⟩ ⟨d,j⟩ h
    exact (face_eq B hb L ha _ _ h.le).trans (blockDiagonal'_apply_ne _ _ _ h.ne)
  diag k i j := (face_eq B hb L ha ⟨k,i⟩ ⟨k,j⟩ le_rfl).trans (blockDiagonal'_apply_eq _ _ _ _)

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Only the diagonal correction contributes to the price at any level.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
lemma correct_log (hb : Rising b) (τ : Gal(K/ℚ)) (l : ℕ) :
    atInfinity (trim b l (correction B hb τ).via (Equiv.refl _)).det ≤
      ∑ i : BlockIndex rank, if l < b i then logsize (heightRow z) i.snd else 0 := by
  let g := fun (h : H) (i : N (rank h)) => b ⟨h,i⟩
  let U := fun h => (B h).via τ
  let e := fun h => Equiv.refl (N (rank h))
  have hn := trim_ne (correction B hb τ) l (Equiv.refl _) (fun _ => rfl)
  have he : trim b l (correction B hb τ).via (Equiv.refl _) =
      blockDiagonal' (fun h => trim (g h) l (U h) (e h)) := block_trim (c:=g) U e l
  rw [he,block_prod] at hn ⊢
  rw [prod_log _ _ (prod_ne_zero_iff.mp hn),Fintype.sum_sigma]
  exact sum_le_sum fun h _ => cut_bound (B h) (g h) τ l

lemma chart_log (hb : Rising b) (L : Lift K b q) (ha : FacesAt B τ L C)
    {l : ℕ} (d : Belt b l ≃ Belt q l) :
    atInfinity (cutMatrix (chart B hb L ha).via d).det ≤
      ∑ i : BlockIndex rank, if l < b i then logsize (heightRow z) i.snd else 0 := by
  let U := correction B hb τ
  let e := Equiv.refl (BlockIndex rank)
  have he : ∀ i, b i = b (e i) := fun i => rfl
  rw [cut_log _ (e.trans L.tag) L.aligned]
  change atInfinity (trim b l (U.via * L.via) (e.trans L.tag)).det ≤ _
  rw [trim_mul _ b _ _ _ _ _ he U.support,det_mul,det_submatrix_equiv_self,
      times_log (trim_ne U l e he) (trim_ne L.toPassage l _ L.aligned),L.clean,add_zero]
  exact correct_log B hb τ l

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform control on both the matrix and its inverse for the final direct sum.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
omit [Fintype H] in
lemma blocks_controls (M : ∀ h, Matrix (N (rank h)) (N (rank h)) ℂ)
    (hm : ∀ h, Controls (M h) w) : Controls (blockDiagonal' M) w := by
  rintro ⟨a,i⟩ ⟨b,j⟩
  by_cases he : a = b
  · subst b
    rw [blockDiagonal'_apply_eq]
    exact hm a i j
  rw [blockDiagonal'_apply_ne _ _ _ he,norm_zero]
  exact (exp_pos _).le

def regular_blocks (φ : K →+* ℂ) :
    Graph.Regular ((blockDiagonal' (fun h => (B h).raw)).map φ * metric .hex rank) 2 := by
  rw [blockDiagonal'_map _ _ (map_zero φ),metric,← blockDiagonal'_mul]
  let g := fun h => ((B h).good φ).asRegular
  exact {
    inv := blockDiagonal' (fun h => (g h).inv)
    left := by rw [← blockDiagonal'_mul]; simp only [fun h => (g h).left]; exact blockDiagonal'_one
    right := by rw [← blockDiagonal'_mul]; simp only [fun h => (g h).right]; exact blockDiagonal'_one
    ok := blocks_controls _ (fun h => (g h).ok)
    back := blocks_controls _ (fun h => (g h).back)
  }

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Compose the bounded global matrix with the uniformly normalized local blocks.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
lemma stable_form {D : ℝ} (hc : (Fintype.card (BlockIndex rank):ℝ) ≤ exp w)
    (hC : Hinge C D) : StableFrame (rawForm B C) .hex (D+2+w) := by
  intro φ
  rw [atField,rawForm,mapped_mul,Matrix.mul_assoc]
  let x := hC.view φ
  let y := regular_blocks B φ
  exact ⟨{
    inv := y.inv * x.inv
    left := by rw [← Matrix.mul_assoc,Matrix.mul_assoc y.inv,x.left,Matrix.mul_one,y.left]
    right := by rw [← Matrix.mul_assoc,Matrix.mul_assoc (C.map φ),y.right,Matrix.mul_one,x.right]
    ok := x.ok.mul y.ok hc
    back := (y.back.mul x.back hc).widen (by rw [add_comm (2:ℝ)])
  }⟩

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Sum the determinant estimate over the complete finite filtration.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
lemma chart_price (hb : Rising b) (L : Lift K b q) (ha : FacesAt B τ L C)
    {size : Channel J rank → ℝ} {A : ℝ} (e : Enlargement (rawForm B C) size A)
    (m : ℕ) (hq : ∀ j, q j ≤ m) :
    (chart B hb L ha).price e m ≤
      ∑ i : BlockIndex rank, (b i:ℝ) * logsize (heightRow z) i.snd := by
  apply (sum_le_sum (s:=range m) (fun l _ =>
    chart_log B hb L ha ((chart B hb L ha).prepared e |>.label l))).trans_eq
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have h : b i ≤ m := (L.aligned i).trans_le (hq _)
  have he : (range m).filter (fun l => l < b i) = range (b i) := by
    ext l
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp fun a => a.trans_le h
  rw [← sum_filter,he,sum_const,card_range,nsmul_eq_mul]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Exact local trace formula for all degrees and all offsets.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : Endowment K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : Tariff E G rank)
omit [LinearOrder H] [Fintype H] in
lemma orders_rising (u : α) (τ : Gal(K/ℚ)) : Rising (a.orders u τ) := by
  intro h i j hij
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hij) _

omit [LinearOrder H] in
lemma orders_log (u : α) (τ : Gal(K/ℚ)) :
    ∑ i : BlockIndex rank, (a.orders u τ i:ℝ) * logsize (heightRow E.z) i.snd =
      totalIndex rank * a.base u * heightRow E.z +
      ∑ h, central G a h u τ * totalLog (rank h) := by
  rw [Fintype.sum_sigma,totalIndex,sum_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  change ∑ i : N (rank h), ((a.offset h (a.residue τ) u + i.val*a.base u : ℕ):ℝ)
    * logsize (heightRow E.z) i = _
  simp only [Nat.cast_add,Nat.cast_mul]
  simp_rw [add_comm (a.offset h (a.residue τ) u:ℝ),mul_comm _ (a.base u:ℝ)]
  simpa only [central,meanField,extraOrder,mul_comm (a.base u:ℝ) (Sym.index (rank h))]
    using packet_logsize (rank h) (heightRow E.z) (a.base u) (a.offset h (a.residue τ) u)

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Assemble a priced delivery from compatible filtration bases over the mesh.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : Endowment K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : Tariff E G rank)
variable (F : ∀ h, BlockForm E.z (rank h))
   (L : ∀ u τ, Lift K (a.orders u τ) (Graph.counts Y sym u τ))
   (ha : ∀ u τ, FacesAt F τ (L u τ) C)
def assembly (ha : ∀ u τ, FacesAt F τ (L u τ) C) : Delivery (rawForm F C) E.z Y sym a.orders :=
  fun u τ => chart F (orders_rising a u τ) (L u τ) (ha u τ)

end OrderTriple.Exchange
end
