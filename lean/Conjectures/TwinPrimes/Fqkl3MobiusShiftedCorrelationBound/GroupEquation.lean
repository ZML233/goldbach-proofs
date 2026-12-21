import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.GroupPull
import Mathlib.Data.Matrix.Mul

/- Compose a chain of Frobenius maps whose connection matrices can change at
   each step. The two boundary connections need not agree. -/
open Dwork
noncomputable section
namespace Kl3Mill.Group
variable {p d : ℕ} [Fact p.Prime] {R S : PosReal}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def horizontal (M G H : Matrix ι ι (TateDisk p R)) : Prop :=
  M.map TateDisk.D + H * M = M * G

omit [DecidableEq ι] in
lemma D_product (U V : Matrix ι ι (TateDisk p R)) :
    (U * V).map TateDisk.D = U.map TateDisk.D * V + U * V.map TateDisk.D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    TateDisk.D_mul, Finset.sum_add_distrib]

omit [DecidableEq ι] in
lemma horizontal_mul {U V G H J : Matrix ι ι (TateDisk p R)}
    (hu : horizontal U H J) (hv : horizontal V G H) : horizontal (U * V) G J := by
  unfold horizontal at *
  rw [D_product, ← Matrix.mul_assoc J, add_right_comm, ← Matrix.add_mul, hu,
    Matrix.mul_assoc, ← Matrix.mul_add, add_comm (H * V), hv, Matrix.mul_assoc]

lemma horizontal_id (G : Matrix ι ι (TateDisk p R)) : horizontal 1 G G := by
  have hz : (1 : Matrix ι ι (TateDisk p R)).map TateDisk.D = 0 := by
    ext i j
    by_cases e : i = j <;> simp [e]
  unfold horizontal
  rw [hz, zero_add, Matrix.one_mul, Matrix.mul_one]

variable (hR : 1 < R.1) (hrad : R.pow (p^d) = S.pow p)

def fromStep (A : ℕ → Matrix ι ι (TateDisk p S)) (i : ℕ) (hi : i < d) :=
  (A i).map (pull (p^i) (Nat.pow_pos (Fact.out : p.Prime).pos) (hstep hR hrad hi))

def fromConn (G : ℕ → Matrix ι ι (TateDisk p (S.pow p))) (i : ℕ) (hi : i ≤ d) :=
  ((p^i : ℕ) : ℂ_[p]) •
    (G i).map (pull (p^i) (Nat.pow_pos (Fact.out : p.Prime).pos) (hconn hR hrad hi))

def pathProd (A : ℕ → Matrix ι ι (TateDisk p S)) :
    (i : ℕ) → i ≤ d → Matrix ι ι (TateDisk p R)
  | 0, _ => 1
  | i+1, hi => fromStep hR hrad A i hi * pathProd A i (Nat.le_of_succ_le hi)

def stepRule (hS : 1 < S.1) (A : ℕ → Matrix ι ι (TateDisk p S))
    (G : ℕ → Matrix ι ι (TateDisk p (S.pow p))) : Prop :=
  ∀ n i j, TateDisk.D (A n i j) +
      (p : ℂ_[p]) • ∑ t, TateDisk.frob p (Fact.out : p.Prime).pos
        (G (n+1) i t) * A n t j =
      ∑ t, A n i t * TateDisk.restrict (PosReal.le_pow hS.le (Fact.out : p.Prime).one_le)
        (G n t j)

omit [DecidableEq ι] in
lemma one_step {A : ℕ → Matrix ι ι (TateDisk p S)}
    {G : ℕ → Matrix ι ι (TateDisk p (S.pow p))} {hS : 1 < S.1}
    (ha : stepRule hS A G) {n : ℕ} (hn : n < d) :
    horizontal (fromStep hR hrad A n hn) (fromConn hR hrad G n hn.le)
      (fromConn hR hrad G (n+1) hn) := by
  unfold horizontal fromStep fromConn
  rw [Matrix.smul_mul, Matrix.mul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.mul_apply, D_pull]
  have hn0 : 0 < p^n := Nat.pow_pos (Fact.out : p.Prime).pos
  have hn1 : 0 < p^(n+1) := Nat.pow_pos (Fact.out : p.Prime).pos
  have h := congrArg (pull (p^n) hn0 (hstep hR hrad hn)) (ha n i j)
  simp only [map_add, map_smul, map_sum, map_mul,
    pull_frob hn0 (Fact.out : p.Prime).pos (hstep hR hrad hn) hn1
      (pow_succ p n) (hconn hR hrad hn),
    pull_restrict hn0 (hstep hR hrad hn)
      (PosReal.le_pow hS.le (Fact.out : p.Prime).one_le) (hconn hR hrad hn.le)] at h
  have e := congrArg (fun x : TateDisk p R => ((p^n : ℕ) : ℂ_[p]) • x) h
  simp only [smul_add, smul_smul, ← Nat.cast_mul, ← pow_succ] at e
  exact e

lemma all_steps {A : ℕ → Matrix ι ι (TateDisk p S)}
    {G : ℕ → Matrix ι ι (TateDisk p (S.pow p))} {hS : 1 < S.1}
    (ha : stepRule hS A G) (n : ℕ) (hn : n ≤ d) :
    horizontal (pathProd hR hrad A n hn) (fromConn hR hrad G 0 (Nat.zero_le d))
      (fromConn hR hrad G n hn) := by
  induction n with
  | zero => rw [pathProd]; exact horizontal_id _
  | succ n ih =>
    rw [pathProd]
    exact horizontal_mul (one_step hR hrad ha hn) (ih (Nat.le_of_succ_le hn))

end Kl3Mill.Group
end
