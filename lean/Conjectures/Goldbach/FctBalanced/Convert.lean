import Conjectures.Goldbach.FctBalanced.Metric
import Conjectures.Goldbach.FctBalanced.Centre

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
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
lemma mean_logsizeGP (z : K) (i : N n) :
    (𝔼 φ : K →+* ℂ, logsize (radialGP φ z) i) = logsize (heightRowGP z) i := by
  simp only [logsize,slopeLog,radialGP,heightRowGP,expect_add_distrib,Fintype.expect_const,
    ← mul_expect,← expect_div]

lemma ReferenceGP.major (R : ReferenceGP z n) (σ : Gal(K/ℚ)) (i : N n) :
    atInfinity (acted σ R.A⁻¹ i i) ≤ logsize (heightRowGP z) i := by
  rw [acted_apply,at_invariant]
  have ha : -logsize (heightRowGP z) i ≤ atInfinity (R.A i i) := by
    rw [← mean_logsizeGP,← expect_neg_distrib,atInfinity]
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
structure BlockFormGP (z : K) (n : ℕ) where
  face : Gal(K/ℚ) → Matrix (N n) (N n) K
  raw : Matrix (N n) (N n) K
  good : ∀ φ : K →+* ℂ, Good (raw.map φ * lens .square n) 2
  via : Gal(K/ℚ) → Matrix (N n) (N n) K
  rev : Gal(K/ℚ) → Matrix (N n) (N n) K
  right : ∀ σ, via σ * rev σ = 1
  left : ∀ σ, rev σ * via σ = 1
  pv : ∀ σ, (via σ).IsUpperTriangular
  pr : ∀ σ, (rev σ).IsUpperTriangular
  major : ∀ σ i, atInfinity (via σ i i) ≤ logsize (heightRowGP z) i
  correct : ∀ σ, via σ * face σ * raw = route n z σ

def ReferenceGP.block (R : ReferenceGP z n) (g : Gal(K/ℚ))
    (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4)) : BlockFormGP z n where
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

noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}

lemma lens_zeroGP : lens .square 0 = 1 := by
  have he : (baseLog : N 0 → ℝ) = 0 := funext base_zero
  rw [lens,rep_scalar,he,scale_zero,Matrix.one_mul]

end OrderTriple.Exchange
end

noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
def scalarBlockGP (z : K) : BlockFormGP z 0 where
  face _ := 1
  raw := 1
  good φ := by
    rw [lens_zeroGP,Matrix.map_one _ (map_zero φ) (map_one φ),Matrix.mul_one]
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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))

def correctionGP (hb : Rising b) (τ : Gal(K/ℚ)) : Passage K b b where
  via := blockDiagonal' (fun h => (B h).via τ)
  rev := blockDiagonal' (fun h => (B h).rev τ)
  right := by rw [← blockDiagonal'_mul]; simp only [BlockFormGP.right]; exact blockDiagonal'_one
  left := by rw [← blockDiagonal'_mul]; simp only [BlockFormGP.left]; exact blockDiagonal'_one
  support := block_rises hb _ (fun h => (B h).pv τ)
  reverse := block_rises hb _ (fun h => (B h).pr τ)

def rawFormGP (C : RationalForms K J rank) := C * blockDiagonal' (fun h => (B h).raw)

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
lemma cut_boundGP (D : BlockFormGP z n) (g : N n → ℕ) (τ : Gal(K/ℚ)) (l : ℕ) :
    atInfinity (trim g l (D.via τ) (Equiv.refl _)).det ≤
      ∑ i, if l < g i then logsize (heightRowGP z) i else 0 := by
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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
def FacesAtGP (τ : Gal(K/ℚ)) (L : Lift K b q) (C : RationalForms K J rank) :=
  ∀ i j, i.fst ≤ j.fst → (L.via * C) i j = blockDiagonal' (fun h => (B h).face τ) i j

lemma face_eqGP (hb : Rising b) (L : Lift K b q) (ha : FacesAtGP B τ L C)
    (i j : BlockIndex rank) (h : i.fst ≤ j.fst) :
    ((correctionGP B hb τ).via * L.via * rawFormGP B C) i j =
      blockDiagonal' (fun k => route (rank k) z τ) i j := by
  rw [rawFormGP,← Matrix.mul_assoc,Matrix.mul_assoc (correctionGP B hb τ).via L.via C]
  rw [show (correctionGP B hb τ).via = blockDiagonal' (fun k => (B k).via τ) from rfl,
    sandwich _ _ ha i j h,← blockDiagonal'_mul,← blockDiagonal'_mul]
  simp only [BlockFormGP.correct]

def chartGP (hb : Rising b) (L : Lift K b q) (ha : FacesAtGP B τ L C) :
    Tableau (rawFormGP B C) z τ q b where
  toPassage := compose (correctionGP B hb τ) L.toPassage
  block := by
    rintro ⟨a,i⟩ ⟨d,j⟩ h
    exact (face_eqGP B hb L ha _ _ h.le).trans (blockDiagonal'_apply_ne _ _ _ h.ne)
  diag k i j := (face_eqGP B hb L ha ⟨k,i⟩ ⟨k,j⟩ le_rfl).trans (blockDiagonal'_apply_eq _ _ _ _)

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
lemma correct_logGP (hb : Rising b) (τ : Gal(K/ℚ)) (l : ℕ) :
    atInfinity (trim b l (correctionGP B hb τ).via (Equiv.refl _)).det ≤
      ∑ i : BlockIndex rank, if l < b i then logsize (heightRowGP z) i.snd else 0 := by
  let g := fun (h : H) (i : N (rank h)) => b ⟨h,i⟩
  let U := fun h => (B h).via τ
  let e := fun h => Equiv.refl (N (rank h))
  have hn := trim_ne (correctionGP B hb τ) l (Equiv.refl _) (fun _ => rfl)
  have he : trim b l (correctionGP B hb τ).via (Equiv.refl _) =
      blockDiagonal' (fun h => trim (g h) l (U h) (e h)) := block_trim (c:=g) U e l
  rw [he,block_prod] at hn ⊢
  rw [prod_log _ _ (prod_ne_zero_iff.mp hn),Fintype.sum_sigma]
  exact sum_le_sum fun h _ => cut_boundGP (B h) (g h) τ l

lemma chart_logGP (hb : Rising b) (L : Lift K b q) (ha : FacesAtGP B τ L C)
    {l : ℕ} (d : Belt b l ≃ Belt q l) :
    atInfinity (cutMatrix (chartGP B hb L ha).via d).det ≤
      ∑ i : BlockIndex rank, if l < b i then logsize (heightRowGP z) i.snd else 0 := by
  let U := correctionGP B hb τ
  let e := Equiv.refl (BlockIndex rank)
  have he : ∀ i, b i = b (e i) := fun i => rfl
  rw [cut_log _ (e.trans L.tag) L.aligned]
  change atInfinity (trim b l (U.via * L.via) (e.trans L.tag)).det ≤ _
  rw [trim_mul _ b _ _ _ _ _ he U.support,det_mul,det_submatrix_equiv_self,
      times_log (trim_ne U l e he) (trim_ne L.toPassage l _ L.aligned),L.clean,add_zero]
  exact correct_logGP B hb τ l

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))

def regular_blocksGP (φ : K →+* ℂ) :
    Graph.Regular ((blockDiagonal' (fun h => (B h).raw)).map φ * metric .square rank) 2 := by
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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
lemma stable_formGP {D : ℝ} (hc : (Fintype.card (BlockIndex rank):ℝ) ≤ exp w)
    (hC : Hinge C D) : StableFrame (rawFormGP B C) .square (D+2+w) := by
  intro φ
  rw [atField,rawFormGP,mapped_mul,Matrix.mul_assoc]
  let x := hC.view φ
  let y := regular_blocksGP B φ
  exact ⟨{
    inv := y.inv * x.inv
    left := by rw [← Matrix.mul_assoc,Matrix.mul_assoc y.inv,x.left,Matrix.mul_one,y.left]
    right := by rw [← Matrix.mul_assoc,Matrix.mul_assoc (C.map φ),y.right,Matrix.mul_one,x.right]
    ok := x.ok.mul y.ok hc
    back := (y.back.mul x.back hc).widen (by rw [add_comm (2:ℝ)])
  }⟩

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
lemma chart_priceGP (hb : Rising b) (L : Lift K b q) (ha : FacesAtGP B τ L C)
    {size : Channel J rank → ℝ} {A : ℝ} (e : Enlargement (rawFormGP B C) size A)
    (m : ℕ) (hq : ∀ j, q j ≤ m) :
    (chartGP B hb L ha).price e m ≤
      ∑ i : BlockIndex rank, (b i:ℝ) * logsize (heightRowGP z) i.snd := by
  apply (sum_le_sum (s:=range m) (fun l _ =>
    chart_logGP B hb L ha ((chartGP B hb L ha).prepared e |>.label l))).trans_eq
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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentGP K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffGP E G rank)
omit [LinearOrder H] [Fintype H] in
lemma orders_risingGP (u : α) (τ : Gal(K/ℚ)) : Rising (a.orders u τ) := by
  intro h i j hij
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hij) _

omit [LinearOrder H] in
lemma orders_logGP (u : α) (τ : Gal(K/ℚ)) :
    ∑ i : BlockIndex rank, (a.orders u τ i:ℝ) * logsize (heightRowGP E.z) i.snd =
      totalIndex rank * a.base u * heightRowGP E.z +
      ∑ h, centralGP G a h u τ * totalLog (rank h) := by
  rw [Fintype.sum_sigma,totalIndex,sum_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  change ∑ i : N (rank h), ((a.offset h (a.residueGP τ) u + i.val*a.base u : ℕ):ℝ)
    * logsize (heightRowGP E.z) i = _
  simp only [Nat.cast_add,Nat.cast_mul]
  simp_rw [add_comm (a.offset h (a.residueGP τ) u:ℝ),mul_comm _ (a.base u:ℝ)]
  simpa only [centralGP,meanField,extraOrderGP,mul_comm (a.base u:ℝ) (Sym.index (rank h))]
    using packet_logsize (rank h) (heightRowGP E.z) (a.base u) (a.offset h (a.residueGP τ) u)

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentGP K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffGP E G rank)
variable (F : ∀ h, BlockFormGP E.z (rank h))
   (L : ∀ u τ, Lift K (a.orders u τ) (Graph.counts Y sym u τ))
   (ha : ∀ u τ, FacesAtGP F τ (L u τ) C)
def assemblyGP (ha : ∀ u τ, FacesAtGP F τ (L u τ) C) : Delivery (rawFormGP F C) E.z Y sym a.orders :=
  fun u τ => chartGP F (orders_risingGP a u τ) (L u τ) (ha u τ)

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
variable {α : Type}
def fullModelGP (b : α → Gal(K/ℚ) → BlockIndex rank → ℕ) :
    Space K (α × Gal(K/ℚ)) (BlockIndex rank) where
  ord ω := b ω.1 ω.2
  face ω := blockDiagonal' (fun h => (B h).face ω.2)

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
variable {I' J' : Type}
variable {α S : Type} (χ : Gal(K/ℚ) → S)
    (R : ReferenceGP z n) (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4))
    (a d : α → ℕ) (o : I → Gal(K/ℚ) → S → α → ℕ)

def formsAtGP (I : Type) (R : ReferenceGP z n) (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4)) :
    ∀ h : Parts K I, BlockFormGP z (mixed n h)
  | .inl g => R.block g hc
  | .inr _ => scalarBlockGP z

def mainFamilyGP (R : ReferenceGP z n) (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4))
    (a d : α → ℕ) := (R.bases hc).live Prod.snd (progression n a d)

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
variable {I' J' : Type}
variable {α S : Type} (χ : Gal(K/ℚ) → S)
    (R : ReferenceGP z n) (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4))
    (a d : α → ℕ) (o : I → Gal(K/ℚ) → S → α → ℕ)
variable [LinearOrder (Parts K I)]
def togetherFinalGP (R : ReferenceGP z n) (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4))
    (a d : α → ℕ) (o : I → Gal(K/ℚ) → S → α → ℕ) :
    Same (fullModelGP (formsAtGP I R hc) (prescribed χ a d o n))
      ((shiftedFamily (mainFamilyGP R hc a d)).plus (finalRows χ o)) where
  e := flattenMixed n
  ord := by
    rintro ω ⟨g|b,i⟩
    · rfl
    have hi : i = (0 : N 0) := @Subsingleton.elim (Fin 1) _ i _
    rw [hi]
    change o b.fst b.snd (χ ω.2) ω.1 + 0*a ω.1 = o b.fst b.snd (χ ω.2) ω.1
    simp
  face := by
    rintro ω ⟨g|b,i⟩ ⟨g'|b',j⟩
    · by_cases h : g = g'
      · subst g'
        simp [fullModelGP,flattenMixed,shiftedFamily,Space.plus,Space.family]
        erw [blockDiagonal'_apply_eq]; rfl
      simp [fullModelGP,flattenMixed,shiftedFamily,Space.plus,Space.family,blockDiagonal'_apply',h]
      erw [blockDiagonal'_apply_ne _ _ _ h]
    · simp [fullModelGP,flattenMixed,Space.plus,blockDiagonal'_apply']
    · simp [fullModelGP,flattenMixed,Space.plus,blockDiagonal'_apply']
    let : DecidableEq (Parts K I) := LinearOrder.toDecidableEq
    have hi : i = (0 : N 0) := @Subsingleton.elim (Fin 1) _ i _
    have hj : j = (0 : N 0) := @Subsingleton.elim (Fin 1) _ j _

    simp only [fullModelGP,flattenMixed,Space.plus,finalRows,Space.family,Equiv.coe_fn_mk,
      fromBlocks_apply₂₂,decoded,Space.plain]
    by_cases h : b = b'
    · subst b'; rw [blockDiagonal'_apply_eq,show i = j from hi.trans hj.symm]; change (1 : Matrix (N 0) (N 0) K) j j = _; exact (Matrix.one_apply_eq _).trans (congrArg (fun A : Matrix (Σ _ : I, Gal(K/ℚ)) (Σ _ : I, Gal(K/ℚ)) K => A b b) (blockDiagonal'_one (m':=fun _ : I => Gal(K/ℚ))) |>.trans (Matrix.one_apply_eq _)).symm
    rw [blockDiagonal'_apply_ne _ _ _ (show (Sum.inr b : Parts K I) ≠ .inr b' by simp [h])]
    exact ((congrArg (fun A : Matrix (Σ _ : I, Gal(K/ℚ)) (Σ _ : I, Gal(K/ℚ)) K => A b b') (blockDiagonal'_one (m':=fun _ : I => Gal(K/ℚ)))).trans (Matrix.one_apply_ne h)).symm

end OrderTriple.Exchange
end
