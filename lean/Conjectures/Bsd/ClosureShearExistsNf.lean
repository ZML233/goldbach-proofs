import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CupShear
open Matrix
open scoped Matrix ComplexConjugate

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [Fintype n] [DecidableEq m] [DecidableEq n] in
private lemma colSq (A : Matrix m n ℂ) (j : n) :
    ((Aᴴ * A) j j).re = ∑ i, ‖A i j‖ ^ 2 := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
    Complex.conj_mul',Complex.re_sum,← Complex.ofReal_pow,Complex.ofReal_re]

lemma entry (A : Matrix n n ℂ) (h : Aᴴ * A = 1) (i j : n) :
    ‖A i j‖ ≤ 1 := by
  have hc := colSq A j
  rw [h,one_apply_eq,Complex.one_re] at hc
  have hh : ‖A i j‖ ^ 2 ≤ 1 := by
    rw [hc]
    exact Finset.single_le_sum (f := fun i => ‖A i j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith

noncomputable def dg (v : n → ℝ) : Matrix n n ℂ := diagonal fun i => (v i : ℂ)

omit [DecidableEq m] in
theorem spec (A : Matrix m n ℂ) (M : ℝ) (hM : 1 ≤ M)
    (hA : ∀ i j, ‖A i j‖ ≤ M) (N : ℕ) (hm : Fintype.card m ≤ N) (hn : Fintype.card n ≤ N) :
    ∃ (V : Matrix n n ℂ) (v : n → ℝ), Vᴴ * V = 1 ∧
      (1 + Aᴴ*A)*V = V * (dg v * dg v) ∧ ∀ i, 1 ≤ v i ∧ v i ≤ 3*(N:ℝ)^2*M := by
  have h := Matrix.isHermitian_conjTranspose_mul_self A
  let V : Matrix n n ℂ := h.eigenvectorUnitary
  have hV : Vᴴ * V = 1 := h.eigenvectorUnitary.property.1
  have hV' : V * Vᴴ = 1 := h.eigenvectorUnitary.property.2
  have hdiag : Vᴴ * (Aᴴ*A) * V = dg h.eigenvalues := by
    have hh := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at hh
    exact hh
  have hd (j : n) : h.eigenvalues j = ∑ i, ‖(A*V) i j‖ ^ 2 := by
    rw [← colSq,conjTranspose_mul, ← Matrix.mul_assoc,Matrix.mul_assoc _ Aᴴ A,hdiag]
    simp [dg]
  let v (i : n) := Real.sqrt (1+h.eigenvalues i)
  have hs (j : n) : v j ^ 2 = 1 + h.eigenvalues j := by
    apply Real.sq_sqrt
    rw [hd]
    positivity
  refine ⟨V,v,hV,?_,?_⟩
  · have hdd : dg v * dg v = 1 + dg h.eigenvalues := by
      unfold dg
      rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one, Matrix.diagonal_add]
      congr 1
      funext i
      simpa [sq] using congrArg Complex.ofReal (hs i)
    rw [hdd, ← hdiag,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc,hV',Matrix.one_mul]
  · intro j
    have hr : 0 ≤ M := by linarith
    have hpos : 1 ≤ (N:ℝ) := by
      have : Nonempty n := ⟨j⟩
      exact_mod_cast (Fintype.card_pos (α := n)).trans_le hn
    have hentry (i : m) : ‖(A*V) i j‖ ≤ (N:ℝ)*M := by
      rw [Matrix.mul_apply]
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _ : n, M := Finset.sum_le_sum fun k _ => by
          rw [norm_mul]
          exact (mul_le_mul (hA i k) (entry V hV k j) (norm_nonneg _) hr).trans (mul_one M).le
        _ ≤ (N:ℝ)*M := by
          rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hr
    have heig : h.eigenvalues j ≤ (N:ℝ)^2 * ((N:ℝ)*M)^2 := by
      rw [hd]
      calc
        _ ≤ ∑ _ : m, ((N:ℝ)*M)^2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hentry i) _
        _ ≤ _ := by
          rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact (show (Fintype.card m:ℝ) ≤ N by exact_mod_cast hm).trans (by nlinarith)
    have hnonneg : 0 ≤ h.eigenvalues j := by rw [hd]; positivity
    have hv : 0 ≤ v j := Real.sqrt_nonneg _
    have hnum : 1 ≤ (N:ℝ)^2*M := one_le_mul_of_one_le_of_one_le (by nlinarith) hM
    constructor
    · nlinarith [hs j]
    · apply le_of_sq_le_sq _ (by positivity)
      rw [hs]
      nlinarith [show 1 ≤ ((N:ℝ)^2*M)^2 by nlinarith]

end CupShear


namespace CupShear
open Matrix
open scoped Matrix ComplexConjugate

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [Fintype n] in
lemma dg_adj (v : n → ℝ) : (dg v)ᴴ = dg v := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [dg]
  · simp [dg,hij,Ne.symm hij]

lemma dg_cancel (v : n → ℝ) (hv : ∀ i, 1 ≤ v i) : dg v * dg v⁻¹ = 1 := by
  unfold dg
  rw [diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext i
  have hn := (one_pos.trans_le (hv i)).ne'
  simp [hn]

structure Leg (A : Matrix m n ℂ) (L : ℝ) where
  V : Matrix n n ℂ
  P : Matrix n n ℂ
  v : n → ℝ
  bound : ∀ i, 1 ≤ v i ∧ v i ≤ L
  unit : Vᴴ * V = 1
  norm : Pᴴ * (1 + Aᴴ * A) * P = 1
  scale : P * dg v = V
  gram : (1+Aᴴ*A) * P = V * dg v
  prod : (1 + Aᴴ*A).det = (↑(∏ i, v i) : ℂ)^2

omit [DecidableEq m] in
theorem getLeg (A : Matrix m n ℂ) (M : ℝ) (hM : 1 ≤ M)
    (hA : ∀ i j, ‖A i j‖ ≤ M) (N : ℕ) (hm : Fintype.card m ≤ N) (hn : Fintype.card n ≤ N) :
    Nonempty (Leg A (3*(N:ℝ)^2*M)) := by
  classical
  obtain ⟨V,v,hV,hg,hv⟩ := spec A M hM hA N hm hn
  let P := V * dg v⁻¹
  have hd := dg_cancel v (fun i => (hv i).1)
  have hd' := mul_eq_one_comm.mp hd
  have hs : P * dg v = V := by unfold P; rw [Matrix.mul_assoc,hd',Matrix.mul_one]
  have hgp : (1+Aᴴ*A) * P = V * dg v := by
    unfold P
    rw [← Matrix.mul_assoc,hg,Matrix.mul_assoc,Matrix.mul_assoc (dg v),hd,Matrix.mul_one]
  refine ⟨⟨V,P,v,hv,hV,?_,hs,hgp,?_⟩⟩
  · rw [Matrix.mul_assoc,hgp,← Matrix.mul_assoc]
    have hPV : Pᴴ * V = dg v⁻¹ := by
      unfold P
      rw [conjTranspose_mul,dg_adj,Matrix.mul_assoc,hV,Matrix.mul_one]
    rw [hPV,hd']
  · have hdv : (dg v).det = (↑(∏ i, v i) : ℂ) := by
      rw [dg,det_diagonal,Complex.ofReal_prod]
    have hh := congrArg Matrix.det hg
    rw [det_mul,det_mul,det_mul,hdv,mul_comm _ (V.det),←sq] at hh
    exact mul_left_cancel₀ (Matrix.det_ne_zero_of_left_inverse hV) hh

variable {L : ℝ} {A : Matrix m n ℂ}

omit [DecidableEq m] in
lemma Leg.pos (q : Leg A L) (j : n) : 0 < q.v j := one_pos.trans_le (q.bound j).1
omit [DecidableEq m] in
lemma Leg.invle (q : Leg A L) (j : n) : ‖(((q.v⁻¹) j : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs, Pi.inv_apply, abs_of_pos (inv_pos.mpr (q.pos j))]
  exact inv_le_one_of_one_le₀ (q.bound j).1

omit [DecidableEq m] in
lemma Leg.scaleAdj (q : Leg A L) : dg q.v * q.Pᴴ = q.Vᴴ := by
  rw [← q.scale,conjTranspose_mul,dg_adj]

omit [DecidableEq m] in
lemma Leg.gramAdj (q : Leg A L) : q.Pᴴ * (1+Aᴴ*A) = dg q.v * q.Vᴴ := by
  have h := congrArg Matrix.conjTranspose q.gram
  simpa only [conjTranspose_mul,conjTranspose_add,conjTranspose_conjTranspose,
    conjTranspose_one,dg_adj] using h

lemma Leg.total (q : Leg A L) (p : Leg Aᴴ L) :
    (∏ i, p.v i) = (∏ i, q.v i) := by
  have he := p.prod
  rw [conjTranspose_conjTranspose,det_one_add_mul_comm,q.prod] at he
  have hr : (∏ i, q.v i)^2 = (∏ i, p.v i)^2 := by exact_mod_cast he
  exact (sq_eq_sq₀ (Finset.prod_nonneg (fun i _ => (q.pos i).le))
    (Finset.prod_nonneg (fun i _ => (p.pos i).le))).mp hr |>.symm

end CupShear


namespace CupShear
open Matrix
open scoped Matrix ComplexConjugate

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {L : ℝ} {A : Matrix m n ℂ}

noncomputable section
namespace Leg

def sh (A : Matrix m n ℂ) : Matrix (m ⊕ n) (m ⊕ n) ℂ := fromBlocks 1 A 0 1

variable (p : Leg Aᴴ L) (q : Leg A L)

def U := fromBlocks p.P (A * q.P) (-(Aᴴ * p.P)) q.P

def R := fromBlocks p.Vᴴ (0 : Matrix m n ℂ) (dg q.v⁻¹ * (A * q.P)ᴴ) q.Vᴴ

def T := fromBlocks p.V (0 : Matrix m n ℂ) (-(Aᴴ * p.P) * dg p.v⁻¹) q.V

def r : m ⊕ n → ℝ := Sum.elim p.v⁻¹ q.v

def D := fromBlocks (dg p.v⁻¹) (0 : Matrix m n ℂ) 0 (dg q.v)

lemma d_eq : D p q = dg (r p q) := by
  rw [D,dg,dg,fromBlocks_diagonal]
  unfold dg r
  congr 1
  funext i
  cases i <;> rfl

lemma prod_eq : (∏ i, r p q i) = 1 := by
  rw [Fintype.prod_sum_type]
  simp only [r,Sum.elim_inl,Sum.elim_inr, Pi.inv_apply,Finset.prod_inv_distrib]
  rw [q.total p, inv_mul_cancel₀ (Finset.prod_pos (fun i _ => q.pos i)).ne']

lemma orth : (U p q)ᴴ * U p q = 1 := by
  have h1 := p.norm
  rw [conjTranspose_conjTranspose,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul] at h1
  have h2 := q.norm
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.add_mul] at h2
  simp only [Matrix.mul_assoc] at h1 h2
  rw [U,fromBlocks_conjTranspose,fromBlocks_multiply]
  simp only [conjTranspose_mul,conjTranspose_neg,conjTranspose_conjTranspose,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc,
    ← sub_eq_add_neg, sub_self, h1, add_comm ((q.P)ᴴ * (Aᴴ * (A * q.P))), h2,
    fromBlocks_one]

lemma right : (U p q)ᴴ * sh A = D p q * R p q := by
  have h1 : dg p.v⁻¹ * p.Vᴴ = p.Pᴴ := by
    rw [← p.scaleAdj, ← Matrix.mul_assoc, mul_eq_one_comm.mp (dg_cancel p.v (fun i => (p.bound i).1)),Matrix.one_mul]
  have h2 := q.gramAdj
  rw [Matrix.mul_add,Matrix.mul_one] at h2
  have h3 := dg_cancel q.v (fun i => (q.bound i).1)
  rw [U,sh,D,R,fromBlocks_conjTranspose,fromBlocks_multiply,fromBlocks_multiply]
  simp only [conjTranspose_neg,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_zero,
    Matrix.zero_mul,Matrix.mul_one,zero_add,add_zero,← sub_eq_add_neg, sub_self,h3,← Matrix.mul_assoc,h1]
  rw [← h2,Matrix.mul_assoc,add_comm,Matrix.one_mul]

lemma left : sh A * T p q = U p q * D p q := by
  have h1 := congrArg (fun X => X * dg p.v⁻¹) p.gram
  rw [conjTranspose_conjTranspose,Matrix.mul_assoc p.V, dg_cancel p.v (fun i => (p.bound i).1),
    Matrix.mul_one, Matrix.add_mul,Matrix.one_mul, Matrix.add_mul] at h1
  have h2 : p.V - A * (Aᴴ * p.P * dg p.v⁻¹) = p.P * dg p.v⁻¹ := by
    rw [← h1,Matrix.mul_assoc A Aᴴ,Matrix.mul_assoc A,add_sub_cancel_right]
  rw [sh,T,U,D,fromBlocks_multiply,fromBlocks_multiply]
  simp only [Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,
    Matrix.mul_neg, Matrix.neg_mul, ← sub_eq_add_neg,Matrix.mul_assoc,q.scale]
  rw [Matrix.mul_assoc] at h2
  rw [h2,zero_sub]

lemma inv : R p q * T p q = 1 := by
  let B := fromBlocks (dg p.v) (0 : Matrix m n ℂ) 0 (dg q.v⁻¹)
  have hb : B * D p q = 1 := by
    have hq := mul_eq_one_comm.mp (dg_cancel q.v (fun i => (q.bound i).1))
    simp only [B,D,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,
      dg_cancel p.v (fun i => (p.bound i).1),hq,fromBlocks_one]
  calc
    _ = B * (D p q * R p q) * T p q := by rw [← Matrix.mul_assoc,hb,Matrix.one_mul]
    _ = 1 := by
      rw [← right, Matrix.mul_assoc, Matrix.mul_assoc, left, ← Matrix.mul_assoc (U p q)ᴴ, orth,
        Matrix.one_mul,hb]

lemma factor : sh A = U p q * dg (r p q) * R p q := by
  rw [← d_eq, Matrix.mul_assoc, ← right, ← Matrix.mul_assoc,
    mul_eq_one_comm.mp (orth p q),Matrix.one_mul]

end Leg
end
end CupShear


namespace CupShear.Leg
open Matrix
open scoped Matrix ComplexConjugate

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {L : ℝ} {A : Matrix m n ℂ}
variable (p : Leg Aᴴ L) (q : Leg A L)

lemma boundRT (i j : m ⊕ n) : ‖R p q i j‖ ≤ 1 ∧ ‖T p q i j‖ ≤ 1 := by
  rcases i with i|i <;> rcases j with j|j
  · change ‖p.Vᴴ i j‖ ≤ 1 ∧ ‖p.V i j‖ ≤ 1
    rw [Matrix.conjTranspose_apply,norm_star]
    exact ⟨entry p.V p.unit j i, entry p.V p.unit i j⟩
  · simp [R,T]
  · have h1 : ‖(A * q.P) j i‖ ≤ 1 := entry (U p q) (orth p q) (.inl j) (.inr i)
    have h2 : ‖(-(Aᴴ * p.P)) i j‖ ≤ 1 := entry (U p q) (orth p q) (.inr i) (.inl j)
    change ‖(dg q.v⁻¹ * (A * q.P)ᴴ) i j‖ ≤ 1 ∧ ‖(-(Aᴴ * p.P) * dg p.v⁻¹) i j‖ ≤ 1
    rw [dg,dg,Matrix.diagonal_mul,Matrix.mul_diagonal,norm_mul,norm_mul,
      Matrix.conjTranspose_apply,norm_star]
    exact ⟨(mul_le_mul (q.invle i) h1 (norm_nonneg _) zero_le_one).trans (one_mul _).le,
      (mul_le_mul h2 (p.invle j) (norm_nonneg _) zero_le_one).trans (one_mul _).le⟩
  · change ‖q.Vᴴ i j‖ ≤ 1 ∧ ‖q.V i j‖ ≤ 1
    rw [Matrix.conjTranspose_apply,norm_star]
    exact ⟨entry q.V q.unit j i, entry q.V q.unit i j⟩

end CupShear.Leg

open CupShear Matrix
open scoped Matrix

theorem Conjectures.Bsd.ClosureShearExistsNf : (by classical exact ∀ {I : Type} [Fintype I] [DecidableEq I] {p : I → Bool} {C : Matrix I I ℂ} {M : ℝ}, (∀ i j, C i j ≠ 0 → p i = false ∧ p j = true) → 1 ≤ M → (∀ i j, ‖C i j‖ ≤ M) → ∃ U : Matrix I I ℂ, ∃ R : Matrix I I ℂ, ∃ T : Matrix I I ℂ, ∃ r : I → ℝ, (∀ i, 0 < r i) ∧ (∀ i, p i → r i ∈ Set.Icc (1 : ℝ) ((3 : ℝ) * (Fintype.card I : ℝ) ^ 2 * M)) ∧ (∀ i, p i = false → (r i)⁻¹ ∈ Set.Icc (1 : ℝ) ((3 : ℝ) * (Fintype.card I : ℝ) ^ 2 * M)) ∧ (∏ i : I, r i = 1) ∧ (Matrix.conjTranspose U * U = 1) ∧ (R * T = 1) ∧ (∀ i j, p i = false → p j → R i j = 0 ∧ T i j = 0) ∧ (∀ i j, ‖R i j‖ ≤ (2 : ℝ) * (Fintype.card I : ℝ) ∧ ‖T i j‖ ≤ (2 : ℝ) * (Fintype.card I : ℝ)) ∧ (1 + C = U * Matrix.diagonal (fun i => (r i : ℂ)) * R)) := by
  classical
  intro I _ _ p C M hC hM hbound
  let m := {i : I // p i = false}
  let n := {i : I // ¬p i = false}
  let e : m ⊕ n ≃ I := Equiv.sumCompl (fun i => p i = false)
  have he₀ (i : m) : p (e (.inl i)) = false := i.property
  have he₁ (i : n) : p (e (.inr i)) = true := Bool.eq_true_of_not_eq_false i.property
  let A : Matrix m n ℂ := Matrix.of fun i j => C i.val j.val
  let N := Fintype.card I
  have hm : Fintype.card m ≤ N := Fintype.card_subtype_le _
  have hn : Fintype.card n ≤ N := Fintype.card_subtype_le _
  have ha : ∀ i j, ‖A i j‖ ≤ M := fun i j => hbound i.val j.val
  have hb : ∀ i j, ‖Aᴴ i j‖ ≤ M := fun i j => by
    rw [Matrix.conjTranspose_apply, norm_star]
    exact ha j i
  obtain ⟨l⟩ := getLeg Aᴴ M hM hb N hn hm
  obtain ⟨q⟩ := getLeg A M hM ha N hm hn
  let tr (W : Matrix (m ⊕ n) (m ⊕ n) ℂ) := W.submatrix e.symm e.symm
  have tr_one : tr 1 = 1 := Matrix.submatrix_one_equiv e.symm
  have tr_mul (X Y : Matrix (m ⊕ n) (m ⊕ n) ℂ) : tr X * tr Y = tr (X * Y) :=
    Matrix.submatrix_mul_equiv X Y e.symm e.symm e.symm
  have tr_adj (X : Matrix (m ⊕ n) (m ⊕ n) ℂ) : (tr X)ᴴ = tr Xᴴ :=
    Matrix.conjTranspose_submatrix X e.symm e.symm
  have hc : C = tr (fromBlocks 0 A 0 0) := by
    ext i j
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    simp only [tr, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases i with i|i <;> rcases j with j|j
    · change C _ _ = 0
      by_contra h
      exact Bool.false_ne_true ((he₀ j).symm.trans (hC _ _ h).2)
    · rfl
    · change C _ _ = 0
      by_contra h
      exact Bool.false_ne_true ((hC _ _ h).1.symm.trans (he₁ i))
    · change C _ _ = 0
      by_contra h
      exact Bool.false_ne_true ((hC _ _ h).1.symm.trans (he₁ i))
  have hs : 1 + C = tr (Leg.sh A) := by
    rw [hc, ← tr_one]
    change tr (1 + fromBlocks 0 A 0 0) = tr (Leg.sh A)
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_add, add_zero, zero_add, add_zero, add_zero]
    rfl
  refine ⟨tr (Leg.U l q), tr (Leg.R l q), tr (Leg.T l q), fun i => Leg.r l q (e.symm i),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    change 0 < Leg.r l q (e.symm i)
    cases e.symm i with
    | inl i => exact inv_pos.mpr (l.pos i)
    | inr i => exact q.pos i
  · intro i hi
    obtain ⟨i, rfl⟩ := e.surjective i
    simp only [Equiv.symm_apply_apply]
    rcases i with i|i
    · exact (Bool.false_ne_true ((he₀ i).symm.trans hi)).elim
    · exact q.bound i
  · intro i hi
    obtain ⟨i, rfl⟩ := e.surjective i
    simp only [Equiv.symm_apply_apply]
    rcases i with i|i
    · change ((l.v i)⁻¹)⁻¹ ∈ _
      rw [inv_inv]
      exact l.bound i
    · exact (Bool.false_ne_true (hi.symm.trans (he₁ i))).elim
  · rw [Equiv.prod_comp e.symm, Leg.prod_eq]
  · rw [tr_adj, tr_mul, Leg.orth, tr_one]
  · rw [tr_mul, Leg.inv, tr_one]
  · intro i j hi hj
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    simp only [tr, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases i with i|i
    · rcases j with j|j
      · exact (Bool.false_ne_true ((he₀ j).symm.trans hj)).elim
      · exact ⟨rfl, rfl⟩
    · exact (Bool.false_ne_true (hi.symm.trans (he₁ i))).elim
  · intro i j
    have hn' : 1 ≤ (Fintype.card I : ℝ) := by
      have : Nonempty I := ⟨i⟩
      exact_mod_cast (Fintype.card_pos (α := I))
    have hh : 1 ≤ 2 * (Fintype.card I : ℝ) := by linarith
    obtain ⟨hR, hT⟩ := Leg.boundRT l q (e.symm i) (e.symm j)
    exact ⟨hR.trans hh, hT.trans hh⟩
  · have hd : Matrix.diagonal (fun i => (Leg.r l q (e.symm i) : ℂ)) =
        tr (dg (Leg.r l q)) :=
      (Matrix.submatrix_diagonal_equiv (fun i => (Leg.r l q i : ℂ)) e.symm).symm
    rw [hs, Leg.factor l q, hd, tr_mul, tr_mul]
