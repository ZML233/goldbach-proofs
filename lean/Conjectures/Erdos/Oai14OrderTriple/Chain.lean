import Conjectures.Erdos.Oai14OrderTriple.Gaussian
import Conjectures.Erdos.Oai14Beal.SensorPart02

/-
SPDX-License-Identifier: Apache-2.0
Backward propagation of the Gaussian parameters through the chain of windows.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
abbrev Stream (ι : Type) (n : ℕ) := Fin (n+1) → ι → ℂ

structure Flow (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) where
  node : Fin n → Node ι
  L : Fin (n+1) → Matrix ι ι ℂ
  U : Fin n → Matrix ι ι ℂ
  R : Fin n → Matrix ι ι ℂ
  factor : ∀ j, (node j).T = L j.castSucc * U j
  cancel : ∀ j, U j * R j = 1

namespace Flow
variable (P : Flow ι n) (z a : Stream ι n)


def F : Fin (n+1) → Matrix ι ι ℂ :=
  Fin.reverseInduction (motive:=fun _ => Matrix ι ι ℂ)
    0 fun j f => spin (z j.castSucc) ((P.node j).output f)

def tail : ι → ℂ := P.L (Fin.last n) *ᵥ a (Fin.last n)
def h (j : Fin n) := P.R j *ᵥ a j.castSucc

def W : Stream ι n :=
  Fin.reverseInduction (motive:=fun _ => ι → ℂ) (z (Fin.last n)*P.tail a)
    fun j w => z j.castSucc * (P.node j).transmit (P.F z j.succ)
      (translated (P.F z j.succ) w (P.h a j))

def delta (j : Fin n) :=
  (P.node j).delta (P.F z j.succ) (P.W z a j.succ) (P.h a j)

def total : ℂ := star (P.tail a) ⬝ᵥ P.tail a + ∑ j, P.delta z a j

def fee : Fin (n+1) → ℂ :=
  Fin.reverseInduction (motive:=fun _ => ℂ) (star (P.tail a) ⬝ᵥ P.tail a)
    fun j r => r + P.delta z a j

lemma fee_zero : P.fee z a 0 = P.total z a := by
  have hh : (∑ j : Fin n, P.fee z a j.castSucc) = ∑ j : Fin n,
      (P.fee z a j.succ + P.delta z a j) := by
    exact Finset.sum_congr rfl fun j _ => by rw [fee,Fin.reverseInduction_castSucc]
  have ht := (Fin.sum_univ_succ (P.fee z a)).symm.trans (Fin.sum_univ_castSucc (P.fee z a))
  have hl : P.fee z a (Fin.last n) = star (P.tail a) ⬝ᵥ P.tail a := by
    rw [fee,Fin.reverseInduction_last]
  rw [hh,hl,Finset.sum_add_distrib] at ht
  unfold total
  linear_combination ht

@[simp] lemma F_last : P.F z (Fin.last n) = 0 := by
  rw [F,Fin.reverseInduction_last]

lemma F_cast (j : Fin n) :
    P.F z j.castSucc = spin (z j.castSucc) ((P.node j).output (P.F z j.succ)) := by
  rw [F,Fin.reverseInduction_castSucc]

@[simp] lemma W_last : P.W z a (Fin.last n) = z (Fin.last n)*P.tail a := by
  rw [W,Fin.reverseInduction_last]

lemma W_cast (j : Fin n) : P.W z a j.castSucc = z j.castSucc *
    (P.node j).transmit (P.F z j.succ)
      (translated (P.F z j.succ) (P.W z a j.succ) (P.h a j)) := by
  rw [W,Fin.reverseInduction_castSucc]

@[simp] lemma F_zero (j : Fin (n+1)) : P.F 0 j = 0 := by
  cases j using Fin.lastCases with
  | last => exact P.F_last _
  | cast j => simp [F_cast,spin]

@[simp] lemma W_zero (j : Fin (n+1)) : P.W 0 a j = 0 := by
  cases j using Fin.lastCases with
  | last => simp
  | cast j => simp [W_cast]

lemma disk (hz : ∀ j, Phase (z j)) (j : Fin (n+1)) : Disk (P.F z j) := by
  induction j using Fin.reverseInduction with
  | last => rw [F_last]; exact zero_disk
  | cast j ih =>
    rw [F_cast]
    exact ((P.node j).disk ih).spin (hz _)

end Flow

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
The optimum at the outer edge equals the sum of the changes plus the terminal quadratic form.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
namespace Flow
variable (P : Flow ι n) (z a : Stream ι n)

lemma achieves (hz : ∀ j, Phase (z j)) (j : Fin (n+1)) :
    ∃ x, Generates (P.F z j) (P.W z a j) x ∧
      (x ⬝ᵥ P.W z a j).re = (P.fee z a j).re := by
  induction j using Fin.reverseInduction with
  | last =>
    rw [fee,Fin.reverseInduction_last,F_last,W_last]
    refine ⟨star (z (Fin.last n)*P.tail a),by simp [Generates],?_⟩
    exact (hz _).sq_mul _
  | cast j ih =>
    obtain ⟨x,hx,hq⟩ := ih
    have hf := P.disk z hz j.succ
    obtain ⟨hg,hm⟩ := move hf hx (P.h a j)
    obtain ⟨y,hy,he⟩ := (P.node j).squeeze hf hg
    obtain ⟨hr,hd⟩ := hy.spin (hz j.castSucc)
    rw [F_cast,W_cast]
    refine ⟨_,hr,?_⟩
    rw [hd,he,Complex.sub_re,hm,hq]
    have hh : P.fee z a j.castSucc = P.fee z a j.succ + P.delta z a j := by
      rw [fee,Fin.reverseInduction_castSucc]
    rw [hh,delta,Node.delta,Complex.add_re,Complex.sub_re,changeAt]
    ring

lemma optimum (hz : ∀ j, Phase (z j)) :
    ∃ x, Generates (P.F z 0) (P.W z a 0) x ∧
      (x ⬝ᵥ P.W z a 0).re = (P.total z a).re := by
  rw [← fee_zero]
  exact P.achieves z a hz _

lemma total_zero : (P.total 0 a).re = sq (P.tail a) + ∑ j,
    (sq (P.h a j) - (P.h a j ⬝ᵥ (P.node j).C *ᵥ P.h a j).re) := by
  simp only [total,Complex.add_re,Complex.re_sum,delta,F_zero,W_zero,Node.delta_zero]
  rfl

lemma W_add (b : Stream ι n) (j : Fin (n+1)) :
    P.W z (a+b) j = P.W z a j + P.W z b j := by
  induction j using Fin.reverseInduction with
  | last => simp [tail,mulVec_add,mul_add]
  | cast j ih =>
    simp only [W_cast,ih,h,translated,Node.transmit,Pi.add_apply,mulVec_add,star_add,mul_add]
    abel
end Flow

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Polynomial approximation on the phase torus together with the origin.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
namespace Flow
variable (P : Flow ι n) (a : Stream ι n)
  {Ω ν A : Type} [CommRing A] [TopologicalSpace Ω] [CompactSpace Ω]
  {σ : A →+* ℂ} {v : Ω → ν → ℂ} {z : Ω → Stream ι n}

structure Rotations (σ : A →+* ℂ) (v : Ω → ν → ℂ) (z : Ω → Stream ι n) : Prop where
  dense : DenseRange σ
  phase : ∀ x, z x = 0 ∨ ∀ j, Phase (z x j)
  coord : ∀ j, ApproxVec σ v (fun x => z x j)

variable (hz : Rotations σ v z)
include hz

omit [CompactSpace Ω] in
lemma inside (j : Fin (n+1)) (x : Ω) : Disk (P.F (z x) j) := by
  rcases hz.phase x with h|h
  · rw [h,P.F_zero]
    exact zero_disk
  exact P.disk _ h _

lemma approx_F (j : Fin (n+1)) : ApproxMat σ v (fun x => P.F (z x) j) := by
  induction j using Fin.reverseInduction with
  | last => simp only [F_last]; exact approx_mat_const hz.dense _
  | cast j ih =>
    simp only [F_cast,spin,Node.output]
    have ht := approx_mat_const (v:=v) hz.dense (P.node j).T
    have hd := (hz.coord j.castSucc).diag
    exact (hd.mul ((approx_mat_const hz.dense _).add
      (((ht.mul (ih.feedback hz.dense (P.inside hz _) _)).mul ih).mul
        (approx_mat_const hz.dense _)))).mul hd

lemma approx_W (j : Fin (n+1)) : ApproxVec σ v (fun x => P.W (z x) a j) := by
  induction j using Fin.reverseInduction with
  | last =>
    simp only [W_last]
    exact (hz.coord _).mul (approx_vec_const hz.dense _)
  | cast j ih =>
    simp only [W_cast,Node.transmit,translated]
    have hF := P.approx_F hz j.succ
    have hG := hF.feedback hz.dense (P.inside hz _) (P.node j)
    exact (hz.coord _).mul ((approx_mat_const hz.dense _).mv
      (hG.mv ((ih.add (approx_vec_const hz.dense _)).add (hF.mv (approx_vec_const hz.dense _)))))

lemma approx_delta (j : Fin n) : Approx σ v (fun x => P.delta (z x) a j) := by
  have hf := P.approx_F hz j.succ
  have hg := hf.feedback hz.dense (P.inside hz _) (P.node j)
  have hw := P.approx_W a hz j.succ
  have hu := (hw.add (approx_vec_const hz.dense (P.h a j))).add
    (hf.mv (approx_vec_const hz.dense (star (P.h a j))))
  exact ((approx_vec_const hz.dense _).dot (hw.add hu)).sub
    (hu.dot ((approx_mat_const hz.dense _).mv (hg.mv hu)))

lemma approx_total : Approx σ v (fun x => P.total (z x) a) :=
  (approx_const hz.dense _).add (approx_sum (fun j => P.approx_delta a hz j))

end Flow

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Polynomial recurrence, with the identity transfer restored when the extra variable is one.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} [Fintype ι] {n : ℕ}
abbrev Rows (ι : Type) (n : ℕ) (A : Type) := Fin (n+1) → ι → A

structure Chain (ι : Type) (n : ℕ) (A : Type) where
  lo : Fin (n+1) → Matrix ι ι A
  hi : Fin n → Matrix ι ι A
  jump : Fin n → Matrix ι ι A
  direct : Fin n → Matrix ι ι A
  adj : Fin n → Matrix ι ι A

namespace Chain
variable {A B : Type} [CommRing A] [CommRing B] (P : Chain ι n A)
  (v a c : Rows ι n A) (d : A)

def map (f : A →+* B) : Chain ι n B :=
  ⟨fun j => (P.lo j).map f,fun j => (P.hi j).map f,fun j => (P.jump j).map f,
    fun j => (P.direct j).map f,fun j => (P.adj j).map f⟩

def liftAt (v : ι → A) (j : Fin n) (w : ι → A) :=
  v * (P.lo j.succ *ᵥ w)

def dest (v a c : ι → A) (j : Fin n) (w : ι → A) :=
  let u := P.liftAt v j w
  P.hi j *ᵥ (u + v * (P.jump j *ᵥ u + P.direct j *ᵥ a + P.adj j *ᵥ c))

def step (v a c : ι → A) (d : A) (j : Fin n) (w : ι → A) :=
  a + (v*w + (1-d) • (P.dest v a c j w - v*w))

def run : Rows ι n A :=
  Fin.reverseInduction (motive:=fun _ => ι → A) (a (Fin.last n))
    fun j w => P.step (v j.succ) (a j.castSucc) (c j.castSucc) d j w

def send (v : ι → A) (d : A) (x : ι → A) :=
  v * (x + (1-d) • (P.lo 0 *ᵥ x - x))

def final := P.send (v 0) d (P.run v a c d 0)

@[simp] lemma run_last : P.run v a c d (Fin.last n) = a (Fin.last n) := by
  rw [run,Fin.reverseInduction_last]

lemma run_cast (j : Fin n) : P.run v a c d j.castSucc =
    P.step (v j.succ) (a j.castSucc) (c j.castSucc) d j (P.run v a c d j.succ) := by
  rw [run,Fin.reverseInduction_castSucc]

lemma run_zero (j : Fin n) : P.run v a c 0 j.castSucc =
    a j.castSucc + P.dest (v j.succ) (a j.castSucc) (c j.castSucc) j
      (P.run v a c 0 j.succ) := by
  rw [run_cast,step,sub_zero,one_smul,add_sub_cancel]

lemma run_one (j : Fin n) : P.run v a c 1 j.castSucc =
    a j.castSucc + v j.succ * P.run v a c 1 j.succ := by
  simp [run_cast,step]

lemma final_zero : P.final v a c 0 = v 0 * (P.lo 0 *ᵥ P.run v a c 0 0) := by
  simp [final,send]

lemma final_one : P.final v a c 1 = v 0 * P.run v a c 1 0 := by simp [final,send]
end Chain

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Changing coefficient fields in the chain and reconstructing the ordinary cumulative coefficients.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace Chain
variable {A B : Type} [CommRing A] [CommRing B] (P : Chain ι n A)
  (v a c : Rows ι n A) (d : A)

def each (f : A →+* B) (a : Rows ι n A) : Rows ι n B := fun j i => f (a j i)

lemma map_mv (f : A →+* B) (L : Matrix ι ι A) (w : ι → A) (i : ι) :
    f ((L *ᵥ w) i) = (L.map f *ᵥ fun k => f (w k)) i := by
  simp [mulVec,dotProduct]

lemma map_step (f : A →+* B) (v a c w : ι → A) (j : Fin n) (i : ι) :
    f (P.step v a c d j w i) =
      (P.map f).step (f ∘ v) (f ∘ a) (f ∘ c) (f d) j (f ∘ w) i := by
  simp only [step,dest,liftAt,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,map_add,map_mul,map_sub,map_one,map_mv,map,Function.comp_apply]
  rfl

lemma map_run (f : A →+* B) (j : Fin (n+1)) :
    (fun i => f (P.run v a c d j i)) =
      (P.map f).run (each f v) (each f a) (each f c) (f d) j := by
  induction j using Fin.reverseInduction with
  | last => simp only [run_last]; rfl
  | cast j ih =>
    rw [run_cast,run_cast,← ih]
    exact funext fun i => P.map_step d f _ _ _ _ _ i

lemma map_final (f : A →+* B) (i : ι) :
    f (P.final v a c d i) =
      (P.map f).final (each f v) (each f a) (each f c) (f d) i := by
  rw [final,final,← map_run]
  simp only [send,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    map_add,map_mul,map_sub,map_one,map_mv,map,each]

lemma final_sum (t : Rows ι n A) (ht : t 0 = v 0) (hs : ∀ j : Fin n, t j.succ = t j.castSucc * v j.succ)
    (i : ι) : P.final v a c 1 i = ∑ j, t j i * a j i := by
  let f := fun j => t j i * P.run v a c 1 j i
  have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  have he (j : Fin n) : f j.castSucc = t j.castSucc i * a j.castSucc i + f j.succ := by
    simp only [f,run_one,hs,Pi.add_apply,Pi.mul_apply,mul_add,mul_assoc]
  have hl : f (Fin.last n) = t (Fin.last n) i * a (Fin.last n) i := by simp [f]
  simp only [he,Finset.sum_add_distrib,hl] at h
  rw [final_one,Fin.sum_univ_castSucc]
  rw [show (v 0 * P.run v a c 1 0) i = f 0 by simp [f,ht]]
  linear_combination h
end Chain

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Separate an edge factor on the left of the feedback correction.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
namespace Node
variable (P : Node ι) (G : Matrix ι ι ℂ) (z : ι → ℂ) {F : Matrix ι ι ℂ}

def kernel (F : Matrix ι ι ℂ) :=
  G * diagonal z * (1 - P.C * P.feedback F * F)

lemma kernel_eq (hf : Disk F) (he : F = spin z G) :
    diagonal z * P.kernel G z F = P.feedback F * F := by
  have h1 : (1 + F * P.C) * P.feedback F = 1 := mul_nonsing_inv _ (P.invertible hf)
  rw [add_mul,one_mul] at h1
  rw [kernel,← mul_assoc,← mul_assoc,← spin,← he,mul_sub,mul_one,← mul_assoc,← mul_assoc]
  exact sub_eq_of_eq_add' (by rw [← add_mul,add_comm,h1,one_mul])

lemma response (hf : Disk F) (he : F = spin z G) (w h : ι → ℂ) :
    P.feedback F *ᵥ translated F w h =
      w + h + z * (P.kernel G z F *ᵥ ((-P.C) *ᵥ w + (-P.C) *ᵥ h + star h)) := by
  have hid (x : ι → ℂ) :
      P.feedback F *ᵥ (x + F *ᵥ P.C *ᵥ x) = x := by
    have hh := congrArg (fun A : Matrix ι ι ℂ => A *ᵥ x) (nonsing_inv_mul _ (P.invertible hf))
    simpa only [← mulVec_mulVec,add_mulVec,one_mulVec,feedback] using hh
  rw [show z * (P.kernel G z F *ᵥ _) = diagonal z *ᵥ (P.kernel G z F *ᵥ _) from
    (funext (mulVec_diagonal z _)).symm,mulVec_mulVec,P.kernel_eq G z hf he,← mulVec_mulVec]
  conv_rhs => lhs; rw [← hid (w+h)]
  rw [← mulVec_add,neg_mulVec,neg_mulVec,mulVec_add P.C,translated]
  congr 1
  simp only [mulVec_add,mulVec_neg]
  abel
end Node

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Diagonal normalization on the two sides of each edge.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
namespace Flow
variable (P : Flow ι n) (z a : Stream ι n)

def G : Fin (n+1) → Matrix ι ι ℂ :=
  Fin.lastCases 0 fun j => (P.node j).output (P.F z j.succ)

lemma FG (j : Fin (n+1)) : P.F z j = spin (z j) (P.G z j) := by
  cases j using Fin.lastCases with
  | last => simp [G,spin]
  | cast j => simp [F_cast,G]

def ell (j : Fin (n+1)) := fun i => P.L j i i
def u (j : Fin n) := fun i => P.U j i i

def Tuned (ρ : Rows ι n ℝ) (s : ι → ℝ) :=
  (∀ i, (Real.exp (ρ 0 i):ℂ) = s i * P.ell 0 i) ∧
    (∀ j : Fin n, ∀ i, (Real.exp (ρ j.succ i):ℂ) = P.u j i * P.ell j.succ i)

def radius (ρ : Rows ι n ℝ) (z : Stream ι n) : Stream ι n :=
  fun j i => (Real.exp (ρ j i):ℂ)* z j i

def remnant (j : Fin n) :=
  diagonal (P.ell j.succ)⁻¹ *
    (P.node j).kernel (P.G z j.succ) (z j.succ) (P.F z j.succ)

def wires : Chain ι n ℂ where
  lo j := diagonal (P.ell j)⁻¹ * P.L j
  hi j := P.U j * diagonal (P.u j)⁻¹
  jump j := P.remnant z j * (-(P.node j).C) * diagonal (P.u j)⁻¹
  direct j := P.remnant z j * (-(P.node j).C) * P.R j
  adj j := P.remnant z j * (P.R j).map star

variable {P} {ρ : Rows ι n ℝ} {s : ι → ℝ}

lemma Tuned.nz_l (h : P.Tuned ρ s) (j : Fin (n+1)) (i : ι) : P.ell j i ≠ 0 := by
  cases j using Fin.cases with
  | zero =>
    have he := (h.1 i).symm
    exact right_ne_zero_of_mul (he.trans_ne (by simp))
  | succ j =>
    exact right_ne_zero_of_mul ((h.2 j i).symm.trans_ne (by simp))

lemma Tuned.nz_u (h : P.Tuned ρ s) (j : Fin n) (i : ι) : P.u j i ≠ 0 :=
  left_ne_zero_of_mul ((h.2 j i).symm.trans_ne (by simp))

lemma Tuned.lead (h : P.Tuned ρ s) (j : Fin n) (w : ι → ℂ) :
    diagonal (P.u j)⁻¹ *ᵥ ((P.wires z).liftAt (radius ρ z j.succ) j w) =
      z j.succ * (P.L j.succ *ᵥ w) := by
  funext i
  simp only [Chain.liftAt,wires,← mulVec_mulVec,mulVec_diagonal,Pi.mul_apply,Pi.inv_apply,
    radius,h.2]
  field_simp [h.nz_l j.succ i,h.nz_u j i]

lemma Tuned.entrance (h : P.Tuned ρ s) (j : Fin n) (w : ι → ℂ) :
    diagonal (P.u j)⁻¹ *ᵥ (radius ρ z j.succ * (diagonal (P.ell j.succ)⁻¹ *ᵥ w)) =
      z j.succ * w := by
  funext i
  simp only [mulVec_diagonal,Pi.mul_apply,Pi.inv_apply,radius,h.2]
  field_simp [h.nz_l j.succ i,h.nz_u j i]
end Flow

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
On the torus the normalized recursion exactly recovers the uncentered transfer.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
namespace Flow
variable {P : Flow ι n} {ρ : Rows ι n ℝ} {s : ι → ℝ}
  (z a : Stream ι n) (ht : P.Tuned ρ s)

lemma Tuned.dest (ht : P.Tuned ρ s) (j : Fin n) (w : ι → ℂ) :
    let u := z j.succ * (P.L j.succ *ᵥ w)
    (P.wires z).dest (radius ρ z j.succ) (a j.castSucc) (star (a j.castSucc)) j w =
      P.U j *ᵥ (u + z j.succ * ((P.node j).kernel (P.G z j.succ) (z j.succ) (P.F z j.succ) *ᵥ
        ((-(P.node j).C) *ᵥ u + (-(P.node j).C) *ᵥ P.h a j + star (P.h a j)))) := by
  have hstar : (P.R j).map star *ᵥ star (a j.castSucc) = star (P.h a j) := by
    funext i
    simp [mulVec,dotProduct,Flow.h,star_sum,star_mul']
  let u := (P.wires z).liftAt (radius ρ z j.succ) j w
  have hu := ht.lead z j w
  change (P.U j * diagonal (P.u j)⁻¹) *ᵥ (u + radius ρ z j.succ *
      ((P.remnant z j * -(P.node j).C * diagonal (P.u j)⁻¹) *ᵥ u +
       (P.remnant z j * -(P.node j).C * P.R j) *ᵥ a j.castSucc +
       (P.remnant z j * (P.R j).map star) *ᵥ star (a j.castSucc))) = _
  rw [← mulVec_mulVec, mulVec_add]
  simp only [← mulVec_mulVec,hstar]
  unfold u
  rw [hu,← mulVec_add,← mulVec_add,remnant,← mulVec_mulVec,ht.entrance]
  rfl

lemma Tuned.node (ht : P.Tuned ρ s) (hz : ∀ i, Phase (z i)) (j : Fin n) (w : ι → ℂ) :
    let u := z j.succ * (P.L j.succ *ᵥ w)
    P.L j.castSucc *ᵥ (a j.castSucc +
      (P.wires z).dest (radius ρ z j.succ) (a j.castSucc) (star (a j.castSucc)) j w) =
    (P.node j).transmit (P.F z j.succ)
      (translated (P.F z j.succ) u (P.h a j)) := by
  dsimp only
  rw [ht.dest z a, Node.transmit,P.factor,← mulVec_mulVec,
    (P.node j).response _ _ (P.disk z hz _) (P.FG z _)]
  have hh : P.U j *ᵥ P.h a j = a j.castSucc := by rw [h,mulVec_mulVec,P.cancel,one_mulVec]
  conv_rhs => rw [add_right_comm _ (P.h a j),mulVec_add (P.U j),hh,add_comm _ (a j.castSucc)]

lemma Tuned.run (ht : P.Tuned ρ s) (hz : ∀ i, Phase (z i)) (j : Fin (n+1)) :
    P.W z a j = z j * (P.L j *ᵥ (P.wires z).run (radius ρ z) a (star a) 0 j) := by
  induction j using Fin.reverseInduction with
  | last => simp [tail]
  | cast j ih =>
    rw [W_cast,ih,Chain.run_zero,Pi.star_apply,ht.node z a hz]

lemma Tuned.final (ht : P.Tuned ρ s) (hz : ∀ i, Phase (z i)) :
    (P.wires z).final (radius ρ z) a (star a) 0 = scaledVec s (P.W z a 0) := by
  rw [Chain.final_zero, ht.run z a hz]
  funext i
  simp only [wires,scaledVec,Pi.mul_apply,radius,ht.1,← mulVec_mulVec,mulVec_diagonal,Pi.inv_apply]
  field_simp [ht.nz_l 0 i]
end Flow

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Polynomial approximation preserving exact zeros, ones and vanishing at the origin.
-/
noncomputable section
namespace OrderTriple.Hermite
open Filter Topology Matrix
open scoped Classical BigOperators
variable {Ω ι ν A : Type} [CommRing A] [TopologicalSpace Ω] [CompactSpace Ω]
  {σ : A →+* ℂ} {v : Ω → ν → ℂ} {f g : Ω → ℂ}
open MvPolynomial
omit [CompactSpace Ω]
variable [Nonempty Ω]

def Approx.seq (h : Approx σ v f) (n : ℕ) : MvPolynomial ν A :=
  if f = 0 then 0 else if f = 1 then 1 else h.2.choose n

omit [Nonempty Ω] in
lemma Approx.seq_zero (h : Approx σ v f) (n : ℕ) (hf : ∀ x, f x = 0) : h.seq n = 0 :=
  ite_eq_left (funext hf)

lemma Approx.seq_one (h : Approx σ v f) (n : ℕ) (hf : ∀ x, f x = 1) : h.seq n = 1 := by
  simp only [seq,show f = 1 from funext hf,one_ne_zero,↓reduceIte]

lemma Approx.seq_limit (h : Approx σ v f) :
    Along (fun n x => eval₂Hom σ (v x) (h.seq n)) f := by
  by_cases h0 : f = 0
  · subst f
    simp [Along,seq]
  by_cases h1 : f = 1
  · subst f
    simp [Along,seq]
  simp only [seq,h0,h1,↓reduceIte]
  exact h.2.choose_spec

def Approx.trim (h : Approx σ v f) (n : ℕ) :=
  h.seq n - C (constantCoeff (h.seq n))

omit [Nonempty Ω] in
lemma Approx.trim_zero (h : Approx σ v f) (n : ℕ) : constantCoeff (h.trim n) = 0 := by
  simp [trim]

lemma Approx.trim_limit (h : Approx σ v f) (x : Ω) (hx : v x = 0) (hf : f x = 0) :
    Along (fun n y => eval₂Hom σ (v y) (h.trim n)) f := by
  have hc := (h.seq_limit x).comp (tendsto_id.prodMk tendsto_const_nhds :
    Tendsto (fun n : ℕ => (n,x)) atTop (atTop ×ˢ 𝓝 x))
  simp only [Function.comp_def,hx,eval₂Hom_zero_apply,hf] at hc
  intro y
  simp only [trim,map_sub,eval₂Hom_C]
  simpa only [id,Function.comp_def,sub_zero,Function.comp_apply] using (h.seq_limit y).sub (hc.comp (tendsto_fst : Tendsto (Prod.fst : ℕ × Ω → ℕ) (atTop ×ˢ 𝓝 y) atTop))

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Approximation of the normalized inner matrices with exact triangular and block zeros.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable {Ω ν A : Type} [CommRing A] [TopologicalSpace Ω]
  {σ : A →+* ℂ} {v : Ω → ν → ℂ} {z : Ω → Stream ι n}

structure ApproxChain (σ : A →+* ℂ) (v : Ω → ν → ℂ) (M : Ω → Chain ι n ℂ) : Prop where
  lo : ∀ j, ApproxMat σ v (fun x => (M x).lo j)
  hi : ∀ j, ApproxMat σ v (fun x => (M x).hi j)
  jump : ∀ j, ApproxMat σ v (fun x => (M x).jump j)
  direct : ∀ j, ApproxMat σ v (fun x => (M x).direct j)
  adj : ∀ j, ApproxMat σ v (fun x => (M x).adj j)

def ApproxChain.seq {M : Ω → Chain ι n ℂ} (h : ApproxChain σ v M)
    (k : ℕ) : Chain ι n (MvPolynomial ν A) :=
  ⟨fun j => .of fun i l => (h.lo j i l).seq k,
   fun j => .of fun i l => (h.hi j i l).seq k,
   fun j => .of fun i l => (h.jump j i l).seq k,
   fun j => .of fun i l => (h.direct j i l).seq k,
   fun j => .of fun i l => (h.adj j i l).seq k⟩

namespace Flow
variable [CompactSpace Ω] (P : Flow ι n) (hz : Rotations σ v z)
include hz

lemma approx_G (j : Fin (n+1)) : ApproxMat σ v (fun x => P.G (z x) j) := by
  cases j using Fin.lastCases with
  | last => simp only [G,Fin.lastCases_last]; exact approx_mat_const hz.dense _
  | cast j =>
    simp only [G,Fin.lastCases_castSucc,Node.output]
    have ht := approx_mat_const (v:=v) hz.dense (P.node j).T
    have hh := P.approx_F hz j.succ
    exact (approx_mat_const hz.dense _).add (((ht.mul (hh.feedback hz.dense
      (P.inside hz _) _)).mul hh).mul (approx_mat_const hz.dense _))

lemma approx_remnant (j : Fin n) : ApproxMat σ v (fun x => P.remnant (z x) j) := by
  have hf := P.approx_F hz j.succ
  have hh := hf.feedback hz.dense (P.inside hz _) (P.node j)
  have hc := approx_mat_const (v:=v) hz.dense (P.node j).C
  have hI := approx_mat_const (v:=v) hz.dense (1 : Matrix ι ι ℂ)
  simp only [remnant,Node.kernel,sub_eq_add_neg]
  exact (approx_mat_const hz.dense _).mul
    (((P.approx_G hz _).mul (hz.coord _).diag).mul (hI.add (((hc.mul hh).mul hf).neg)))

lemma approx_wires : ApproxChain σ v (fun x => P.wires (z x)) := by
  refine ⟨fun j => approx_mat_const hz.dense _,fun j => approx_mat_const hz.dense _,
    fun j => ?_,fun j => ?_,fun j => ?_⟩
  · exact ((P.approx_remnant hz _).mul (approx_mat_const hz.dense _)).mul (approx_mat_const hz.dense _)
  · exact ((P.approx_remnant hz _).mul (approx_mat_const hz.dense _)).mul (approx_mat_const hz.dense _)
  · exact (P.approx_remnant hz _).mul (approx_mat_const hz.dense _)
end Flow

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Continuous dependence of the transmitted vector on every polynomial approximation.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} [Fintype ι] {n : ℕ}
variable {Ω ν A : Type} [CommRing A] [TopologicalSpace Ω]
  {σ : A →+* ℂ} {v : Ω → ν → ℂ} {z : Ω → Stream ι n}

variable {J : Type} {l : Filter J} {P : Chain ι n ℂ} {C : J → Chain ι n ℂ}

structure Chain.Limit (C : J → Chain ι n ℂ) (l : Filter J) (P : Chain ι n ℂ) : Prop where
  lo : ∀ j, Tendsto (fun u => (C u).lo j) l (𝓝 (P.lo j))
  hi : ∀ j, Tendsto (fun u => (C u).hi j) l (𝓝 (P.hi j))
  jump : ∀ j, Tendsto (fun u => (C u).jump j) l (𝓝 (P.jump j))
  direct : ∀ j, Tendsto (fun u => (C u).direct j) l (𝓝 (P.direct j))
  adj : ∀ j, Tendsto (fun u => (C u).adj j) l (𝓝 (P.adj j))

omit [Fintype ι] in
lemma tend_mat {F : J → Matrix ι ι ℂ} {M : Matrix ι ι ℂ}
    (h : ∀ i j, Tendsto (fun u => F u i j) l (𝓝 (M i j))) : Tendsto F l (𝓝 M) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)

omit [Fintype ι] in
lemma ApproxChain.seq_limit [Nonempty Ω] {M : Ω → Chain ι n ℂ} (h : ApproxChain σ v M)
    (x : Ω) {k : J → ℕ} {y : J → Ω} (hk : Tendsto k l atTop) (hy : Tendsto y l (𝓝 x)) :
    Chain.Limit (fun u => (h.seq (k u)).map (MvPolynomial.eval₂Hom σ (v (y u)))) l (M x) := by
  have ht := hk.prodMk hy
  constructor <;> intro j <;> apply tend_mat <;> intro i r
  · have hq := ((h.lo j i r).seq_limit x).comp ht
    exact hq
  · have hq := ((h.hi j i r).seq_limit x).comp ht
    exact hq
  · have hq := ((h.jump j i r).seq_limit x).comp ht
    exact hq
  · have hq := ((h.direct j i r).seq_limit x).comp ht
    exact hq
  · have hq := ((h.adj j i r).seq_limit x).comp ht
    exact hq

lemma tend_mv {F : J → Matrix ι ι ℂ} {M : Matrix ι ι ℂ}
    {f : J → ι → ℂ} {x : ι → ℂ} (h : Tendsto F l (𝓝 M)) (hx : Tendsto f l (𝓝 x)) :
    Tendsto (fun u => F u *ᵥ f u) l (𝓝 (M *ᵥ x)) :=
  by
    have hc : Continuous (fun p : Matrix ι ι ℂ × (ι → ℂ) => p.1 *ᵥ p.2) := continuous_fst.matrix_mulVec continuous_snd
    have hq := (hc.tendsto (M,x)).comp (h.prodMk_nhds hx)
    exact hq

lemma Chain.Limit.final (h : Chain.Limit C l P)
    {V A B : J → Stream ι n} {v a c : Stream ι n} {d : ℂ} {D : J → ℂ}
    (hv : ∀ j, Tendsto (fun u => V u j) l (𝓝 (v j)))
    (ha : ∀ j, Tendsto (fun u => A u j) l (𝓝 (a j)))
    (hc : ∀ j, Tendsto (fun u => B u j) l (𝓝 (c j))) (hd : Tendsto D l (𝓝 d)) :
    Tendsto (fun u => (C u).final (V u) (A u) (B u) (D u)) l (𝓝 (P.final v a c d)) := by
  have hh (j) : Tendsto (fun u => (C u).run (V u) (A u) (B u) (D u) j) l (𝓝 (P.run v a c d j)) := by
    induction j using Fin.reverseInduction with
    | last => simp only [run_last]; exact ha _
    | cast j ih =>
      simp only [run_cast]
      have hg := (hv j.succ).mul (tend_mv (h.lo j.succ) ih)
      have ht := tend_mv (h.hi j) (hg.add ((hv j.succ).mul (((tend_mv (h.jump j) hg).add
        (tend_mv (h.direct j) (ha j.castSucc))).add (tend_mv (h.adj j) (hc j.castSucc)))))
      have he := (hv j.succ).mul ih
      exact (ha _).add (he.add ((tendsto_const_nhds.sub hd).smul (ht.sub he)))
  exact (hv 0).mul ((hh 0).add ((tendsto_const_nhds.sub hd).smul
    ((tend_mv (h.lo 0) (hh 0)).sub (hh 0))))

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
The polynomial coefficients of the joint deformation and their images under ring maps.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} [Fintype ι] {n : ℕ}
structure Sketch (ι : Type) (n : ℕ) (R : Type) where
  inner : Chain ι n R
  offset : ι → R
  shape : Matrix ι ι R
  correction : R

namespace Sketch
variable {A B : Type} [CommRing A] [CommRing B] (P : Sketch ι n A)
    (d : A) (v a c : Rows ι n A)

def map (f : A →+* B) : Sketch ι n B :=
  ⟨P.inner.map f,f ∘ P.offset,P.shape.map f,f P.correction⟩

def y := P.inner.final v a c d + (1-d) • P.offset
def Z : Matrix ι ι A := (1-d) • P.shape
def φ := 1 + (1-d) * P.correction

lemma map_y (f : A →+* B) (i : ι) :
    f (P.y d v a c i) = (P.map f).y (f d) (Chain.each f v) (Chain.each f a) (Chain.each f c) i := by
  simp only [y,map,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Chain.map_final,map_add,map_mul,
    Function.comp_apply,map_sub,map_one]

omit [Fintype ι] in
lemma map_Z (f : A →+* B) (i j : ι) :
    f (P.Z d i j) = (P.map f).Z (f d) i j := by
  change f ((1-d)*P.shape i j) = (1-f d)*f (P.shape i j)
  rw [map_mul,map_sub,map_one]

omit [Fintype ι] in
lemma map_φ (f : A →+* B) :
    f (P.φ d) = (P.map f).φ (f d) := by
  simp [φ,map]

lemma y_one : P.y 1 v a c = v 0 * P.inner.run v a c 1 0 := by simp [y,Chain.final_one]

omit [Fintype ι] in
@[simp] lemma Z_one : P.Z 1 = 0 := by simp [Z]
omit [Fintype ι] in
@[simp] lemma φ_one : P.φ 1 = 1 := by simp [φ]

end Sketch

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Converting perturbed data back to the normalized Gaussian parameters.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} [Fintype ι] {n : ℕ}
variable {s r : ι → ℝ} {w : ι → ℂ} {F : Matrix ι ι ℂ} {b : ℝ}

def unscale (s : ι → ℝ) (w : ι → ℂ) : ι → ℂ := fun i => w i / (s i:ℂ)
def unshape (s : ι → ℝ) (F : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  .of fun i j => -2 * F i j / ((s i:ℂ) * s j)
def targetMat (s : ι → ℝ) (F : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  .of fun i j => -(s i:ℂ) * s j * F i j / 2

omit [Fintype ι] in
lemma unscale_scale (hs : ∀ i, 0 < s i) (x : ι → ℂ) : unscale s (scaledVec s x) = x := by
  funext i
  simp only [unscale,scaledVec]
  field_simp [show (s i:ℂ) ≠ 0 by exact_mod_cast (hs i).ne']

omit [Fintype ι] in
lemma unshape_target (hs : ∀ i, 0 < s i) (F : Matrix ι ι ℂ) : unshape s (targetMat s F) = F := by
  have h (i) : (s i:ℂ) ≠ 0 := by exact_mod_cast (hs i).ne'
  ext i j : 1
  simp only [unshape,targetMat,of_apply]
  field_simp [h i,h j]

lemma rescue_major (hs : ∀ i, 0 < s i) (hb : 0 < b) (hr : ∀ i, r i * s i ^ 2 = 1)
    {M : ℝ} (h : QBound (unshape s F) (unscale s w) M) : Major w ((b:ℂ)⁻¹ • F) r b M := by
  have hx (i) : (s i:ℂ) ≠ 0 := by exact_mod_cast (hs i).ne'
  have hv : scaledVec s (unscale s w) = w := by
    funext i
    simp only [scaledVec,unscale]
    field_simp [hx i]
  have ht : scaledMat s (unshape s F) b = (b:ℂ)⁻¹ • F := by
    ext i j : 1
    change -(s i:ℂ) * s j * (-2 * F i j / ((s i:ℂ) * s j)) / (2*b) = (b:ℂ)⁻¹ * F i j
    field_simp [hx i,hx j,show (b:ℂ) ≠ 0 by exact_mod_cast hb.ne']
  exact hv ▸ ht ▸ h.major hb hr

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Choose the approximating polynomial matrices, with zero constant term in the outer corrections.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable {Ω ν A : Type} [CommRing A] [TopologicalSpace Ω]
  {σ : A →+* ℂ} {v : Ω → ν → ℂ} {z : Ω → Stream ι n}

open MvPolynomial
namespace Flow
variable [CompactSpace Ω] (P : Flow ι n) (μ : Stream ι n) (s : ι → ℝ)
  {g : Ω → ℂ} (hz : Rotations σ v z) (hg : Approx σ v g)

def target (z : Stream ι n) (γ : ℂ) : Sketch ι n ℂ :=
  ⟨P.wires z,scaledVec s (P.W z (-μ) 0),targetMat s (P.F z 0),Complex.exp γ - 1⟩

include hz in
lemma approx_offset (i : ι) :
    Approx σ v (fun x => scaledVec s (P.W (z x) (-μ) 0) i) :=
  (approx_const hz.dense _).mul (P.approx_W _ hz _ i)

include hz in
lemma approx_shape (i j : ι) :
    Approx σ v (fun x => targetMat s (P.F (z x) 0) i j) := by
  simp only [targetMat,of_apply,div_eq_mul_inv]
  exact ((approx_const hz.dense _).mul (P.approx_F hz _ i j)).mul (approx_const hz.dense _)

def sketch (k : ℕ) : Sketch ι n (MvPolynomial ν A) :=
  ⟨(P.approx_wires hz).seq k,fun i => (P.approx_offset μ s hz i).trim k,
   .of fun i j => (P.approx_shape s hz i j).trim k,((hg.exp hz.dense).sub approx_one).trim k⟩

lemma sketch_zero (k : ℕ) :
    let Q := P.sketch μ s hz hg k
    (∀ i, constantCoeff (Q.offset i) = 0) ∧ (∀ i j, constantCoeff (Q.shape i j) = 0) ∧
      constantCoeff Q.correction = 0 :=
  ⟨fun _ => Approx.trim_zero ..,fun _ _ => Approx.trim_zero ..,Approx.trim_zero ..⟩

lemma target_y (z a : Stream ι n) (γ : ℂ) {ρ : Rows ι n ℝ} (ht : P.Tuned ρ s)
    (h : ∀ j, Phase (z j)) :
    (P.target μ s z γ).y 0 (radius ρ z) a (star a) = scaledVec s (P.W z (a - μ) 0) := by
  simp only [target,Sketch.y,sub_zero,one_smul,ht.final z a h]
  rw [sub_eq_add_neg a,P.W_add]
  funext i
  simp only [scaledVec,Pi.add_apply,mul_add]

end Flow

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Simultaneous convergence of the chain coefficients and the three corrections.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
structure Sketch.Limit {J : Type} (C : J → Sketch ι n ℂ) (l : Filter J) (Q : Sketch ι n ℂ) : Prop where
  inner : Chain.Limit (fun u => (C u).inner) l Q.inner
  offset : Tendsto (fun u => (C u).offset) l (𝓝 Q.offset)
  shape : Tendsto (fun u => (C u).shape) l (𝓝 Q.shape)
  correction : Tendsto (fun u => (C u).correction) l (𝓝 Q.correction)

variable {Ω ν A : Type} [CommRing A] [TopologicalSpace Ω]
  {σ : A →+* ℂ} {v : Ω → ν → ℂ} {z : Ω → Stream ι n}

open MvPolynomial
namespace Flow
variable [CompactSpace Ω] (P : Flow ι n) (μ : Stream ι n) (s : ι → ℝ)
  {g : Ω → ℂ} (hz : Rotations σ v z) (hg : Approx σ v g)
  {J : Type} {l : Filter J} {k : J → ℕ} {y : J → Ω} {x : Ω}

lemma sketch_limit (o : Ω) (ho : v o = 0) (ho' : z o = 0) (h0 : g o = 0)
    (hk : Tendsto k l atTop) (hy : Tendsto y l (𝓝 x)) :
    Sketch.Limit (fun u => (P.sketch μ s hz hg (k u)).map (eval₂Hom σ (v (y u)))) l
      (P.target μ s (z x) (g x)) := by
  have : Nonempty Ω := ⟨o⟩
  have ht := hk.prodMk hy
  constructor
  · exact (P.approx_wires hz).seq_limit x hk hy
  · apply tendsto_pi_nhds.mpr
    intro i
    have hc := ((P.approx_offset μ s hz i).trim_limit o ho (by simp [ho',scaledVec]) x).comp ht
    exact hc
  · apply tend_mat
    intro i j
    have hc := ((P.approx_shape s hz i j).trim_limit o ho (by simp [ho',targetMat]) x).comp ht
    exact hc
  have hc := (((hg.exp hz.dense).sub approx_one).trim_limit o ho (by simp [h0]) x).comp ht
  exact hc

omit [CompactSpace Ω] [DecidableEq ι] [Fintype ι] in
lemma radius_cont (hz : Rotations σ v z) (ρ : Rows ι n ℝ) :
    Continuous fun x => radius ρ (z x) := by
  exact continuous_pi fun j => continuous_pi fun i => continuous_const.mul (hz.coord j i).cont
end Flow

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Passing from simultaneous parameter limits to the quadratic bound with a strict allowance.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable {J : Type} {l : Filter J} {Q : J → Sketch ι n ℂ}
  {P : Flow ι n} {μ z a : Stream ι n} {s : ι → ℝ} {γ : ℂ}
  {d : J → ℂ} {V A : J → Stream ι n} {ρ : Rows ι n ℝ}

namespace Sketch.Limit

lemma y (h : Sketch.Limit Q l (P.target μ s z γ)) (ht : P.Tuned ρ s) (hz : ∀ j, Phase (z j))
    (hd : Tendsto d l (𝓝 0)) (hv : Tendsto V l (𝓝 (Flow.radius ρ z))) (ha : Tendsto A l (𝓝 a)) :
    Tendsto (fun j => (Q j).y (d j) (V j) (A j) (star (A j))) l
      (𝓝 (scaledVec s (P.W z (a-μ) 0))) := by
  have hr := h.inner.final (V:=V) (A:=A) (B:=fun j => star (A j)) (c:=star a)
    (v:=Flow.radius ρ z) (a:=a) (tendsto_pi_nhds.mp hv) (tendsto_pi_nhds.mp ha)
    (tendsto_pi_nhds.mp ha.star) hd
  have hu := hr.add (((tendsto_const_nhds (x:=(1:ℂ))).sub hd).smul h.offset)
  rw [← P.target_y μ s z a γ ht hz]
  exact hu

lemma Z (h : Sketch.Limit Q l (P.target μ s z γ)) (hd : Tendsto d l (𝓝 0)) :
    Tendsto (fun j => (Q j).Z (d j)) l (𝓝 (targetMat s (P.F z 0))) := by
  have hu := ((tendsto_const_nhds (x:=(1:ℂ))).sub hd).smul h.shape
  rw [sub_zero,one_smul] at hu
  exact hu

lemma φ (h : Sketch.Limit Q l (P.target μ s z γ)) (hd : Tendsto d l (𝓝 0)) :
    Tendsto (fun j => (Q j).φ (d j)) l (𝓝 (Complex.exp γ)) := by
  have hu := (((tendsto_const_nhds (x:=(1:ℂ))).sub hd).mul h.correction).const_add 1
  simp only [Flow.target,sub_zero,one_mul,add_sub_cancel] at hu
  exact hu

lemma bound (h : Sketch.Limit Q l (P.target μ s z γ)) (ht : P.Tuned ρ s) (hz : ∀ j, Phase (z j))
    (hs : ∀ i, 0 < s i) (hd : Tendsto d l (𝓝 0)) (hv : Tendsto V l (𝓝 (Flow.radius ρ z)))
    (ha : Tendsto A l (𝓝 a))
    {m : J → ℝ} {M : ℝ} (hm : Tendsto m l (𝓝 M)) (he : (P.total z (a-μ)).re < M) :
    ∀ᶠ j in l, QBound (unshape s ((Q j).Z (d j)))
      (unscale s ((Q j).y (d j) (V j) (A j) (star (A j)))) (m j) := by
  have hu : Continuous (unscale s) := by unfold unscale; fun_prop
  have hf : Continuous (unshape s) := continuous_matrix fun _ _ => by
    simp only [unshape,of_apply]
    fun_prop
  have h1 := (hf.tendsto _).comp (h.Z hd)
  have h2 := (hu.tendsto _).comp (h.y ht hz hd hv ha)
  rw [unshape_target hs] at h1
  rw [unscale_scale hs] at h2
  obtain ⟨x,hx,heq⟩ := P.optimum z (a-μ) hz
  exact nearby_bound (P.disk z hz 0) hx (heq.trans_lt he) h1 h2 hm

end Sketch.Limit

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Joint continuity in the edge phases and the input stream.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable {Ω ν A : Type} [CommRing A] [TopologicalSpace Ω]
  {σ : A →+* ℂ} {v : Ω → ν → ℂ} {z : Ω → Stream ι n}

open MvPolynomial
namespace Flow
variable [CompactSpace Ω] (P : Flow ι n) (μ : Stream ι n) (s : ι → ℝ)
  {g : Ω → ℂ} (hz : Rotations σ v z) (hg : Approx σ v g)
  {J : Type} {l : Filter J} {k : J → ℕ} {y : J → Ω} {x : Ω}

variable {T : Type} [TopologicalSpace T] {Y : T → Ω} {a : T → Stream ι n}
  (hy : Continuous Y) (ha : Continuous a)

include hz hy ha

lemma cont_W (j : Fin (n+1)) : Continuous (fun t => P.W (z (Y t)) (a t) j) := by
  induction j using Fin.reverseInduction with
  | last =>
    simp only [W_last,tail]
    exact ((hz.coord _).cont.comp hy).mul (continuous_const.matrix_mulVec ((continuous_apply _).comp ha))
  | cast j ih =>
    simp only [W_cast,Node.transmit,translated]
    have hh : Continuous (fun t => P.h (a t) j) :=
      continuous_const.matrix_mulVec ((continuous_apply _).comp ha)
    have hc := P.approx_F hz j.succ
    have hd := (hc.feedback hz.dense (P.inside hz _) (P.node j)).cont.comp hy
    exact ((hz.coord _).cont.comp hy).mul (continuous_const.matrix_mulVec (hd.matrix_mulVec
      ((ih.add hh).add ((hc.cont.comp hy).matrix_mulVec hh.star))))

lemma cont_total : Continuous (fun t => P.total (z (Y t)) (a t)) := by
  have ht : Continuous (fun t => P.tail (a t)) :=
    continuous_const.matrix_mulVec ((continuous_apply _).comp ha)
  refine (ht.star.dotProduct ht).add (continuous_finsetSum _ fun j _ => ?_)
  have hh : Continuous (fun t => P.h (a t) j) :=
    continuous_const.matrix_mulVec ((continuous_apply _).comp ha)
  have hc := P.approx_F hz j.succ
  have hd := (hc.feedback hz.dense (P.inside hz _) (P.node j)).cont.comp hy
  have hw := P.cont_W hz hy ha j.succ
  have ht' := (hw.add hh).add ((hc.cont.comp hy).matrix_mulVec hh.star)
  exact (hh.star.dotProduct (hw.add ht')).sub
    (ht'.dotProduct (continuous_const.matrix_mulVec (hd.matrix_mulVec ht')))

end Flow

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
A common polynomial precision and a common auxiliary radius work uniformly over the compact family.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Filter Topology
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable {Ω ν A : Type} [CommRing A] [TopologicalSpace Ω]
  {σ : A →+* ℂ} {v : Ω → ν → ℂ} {z : Ω → Stream ι n}

open MvPolynomial
namespace Flow
variable [CompactSpace Ω] (P : Flow ι n) (μ : Stream ι n) (s : ι → ℝ)
  {g : Ω → ℂ} (hz : Rotations σ v z) (hg : Approx σ v g)
  {J : Type} {l : Filter J} {k : J → ℕ} {y : J → Ω} {x : Ω}

def Allows (z a : Stream ι n) (v : ν → ℂ) (σ : A →+* ℂ)
    (ρ : Rows ι n ℝ) (Q : Sketch ι n (MvPolynomial ν A)) (γ d : ℂ) (ε : ℝ) :=
  let Y := Q.map (eval₂Hom σ v)
  QBound (unshape s (Y.Z d)) (unscale s (Y.y d (radius ρ z) a (star a)))
    ((P.total z (a-μ)).re + ε) ∧ ‖Y.φ d‖ ≤ Real.exp (γ.re + ε)

variable {T : Type} [TopologicalSpace T] [CompactSpace T] {Y : T → Ω} {a : T → Stream ι n}
    {ρ : Rows ι n ℝ} {ε : ℝ}

lemma uniform (o : Ω) (ho : v o = 0) (ho' : z o = 0) (h0 : g o = 0)
    (hy : Continuous Y) (ha : Continuous a) (hp : ∀ t j, Phase (z (Y t) j))
    (ht : P.Tuned ρ s) (hs : ∀ i, 0 < s i) (he : 0 < ε) :
    ∀ᶠ kd : ℕ × ℂ in atTop ×ˢ 𝓝 0, ∀ t,
      P.Allows μ s (z (Y t)) (a t) (v (Y t)) σ ρ (P.sketch μ s hz hg kd.1) (g (Y t)) kd.2 ε := by
  refine uniform_of_local fun t => ?_
  let l : Filter ((ℕ × ℂ) × T) := (atTop ×ˢ 𝓝 (0:ℂ)) ×ˢ 𝓝 t
  have hk : Tendsto (fun u : (ℕ × ℂ) × T => u.1.1) l atTop := tendsto_fst.comp tendsto_fst
  have hd : Tendsto (fun u : (ℕ × ℂ) × T => u.1.2) l (𝓝 (0:ℂ)) := tendsto_snd.comp tendsto_fst
  have hu : Tendsto (fun u : (ℕ × ℂ) × T => u.2) l (𝓝 t) := tendsto_snd
  have hy' := (hy.tendsto _).comp hu
  have hx := P.sketch_limit μ s hz hg o ho ho' h0 hk hy'
  have hc := Complex.continuous_re.comp (P.cont_total hz hy (ha.sub (continuous_const (y:=μ))))
  have hm := ((hc.tendsto _).comp hu).add_const ε
  have hv := ((radius_cont hz ρ).tendsto _).comp hy'
  have hq := hx.bound ht (hp t) hs hd hv ((ha.tendsto _).comp hu) hm (lt_add_of_pos_right _ he)
  have hr := (((Complex.continuous_re.comp hg.cont).tendsto _).comp hy').add_const ε
  have hφ := (hx.φ hd).norm
  have hh := hφ.eventually_lt hr.rexp (by rw [Complex.norm_exp]; exact Real.exp_lt_exp.mpr (lt_add_of_pos_right _ he))
  exact (hq.and hh).mono fun _ H => ⟨H.1,H.2.le⟩
end Flow

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Closure of convergence of the second moments under linear operations with convergent coefficients.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Filter Topology Finset
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι J X : Type} {Y : J → Type} [Fintype X] [∀ j, Fintype (Y j)] {l : Filter J}
structure Samples (Y : J → Type) (X : Type) where
  seq : ∀ j, Y j → ℂ
  ref : X → ℂ

namespace Samples
variable (f g : Samples Y X)

def inProd (l : Filter J) := Tendsto (fun j => 𝔼 x, f.seq j x * g.seq j x)
  l (𝓝 (𝔼 x, f.ref x * g.ref x))

def plus : Samples Y X :=
  ⟨fun j x => f.seq j x + g.seq j x,fun x => f.ref x + g.ref x⟩

def times (a : J → ℂ) (b : ℂ) : Samples Y X :=
  ⟨fun j x => a j * f.seq j x,fun x => b*f.ref x⟩

def starred : Samples Y X :=
  ⟨fun j x => star (f.seq j x),fun x => star (f.ref x)⟩

def total [Fintype ι] (f : ι → Samples Y X) : Samples Y X :=
  ⟨fun j x => ∑ i, (f i).seq j x, fun x => ∑ i, (f i).ref x⟩

variable {f g}
lemma inProd.flip (h : f.inProd g l) : g.inProd f l := by
  simpa only [inProd,mul_comm] using h

lemma inProd.plus {k : Samples Y X} (h : f.inProd g l) (hk : f.inProd k l) :
    f.inProd (g.plus k) l := by
  simp only [inProd,Samples.plus,mul_add,expect_add_distrib]
  exact Tendsto.add h hk

lemma inProd.times {a : J → ℂ} {b : ℂ} (h : f.inProd g l) (ha : Tendsto a l (𝓝 b)) :
    f.inProd (g.times a b) l := by
  simp only [inProd,Samples.times,mul_left_comm (f.seq _ _),mul_left_comm (f.ref _),← mul_expect]
  exact ha.mul h

lemma inProd.total [Fintype ι] {g : ι → Samples Y X} (h : ∀ i, f.inProd (g i) l) :
    f.inProd (Samples.total g) l := by
  simp only [inProd,Samples.total,mul_sum,expect_sum_comm]
  exact tendsto_finsetSum _ fun i _ => h i

def first {D : Type} (a : D → Samples Y X) (l : Filter J) (f : Samples Y X) :=
  ∀ i, f.inProd (a i) l

def linear {D : Type} (a : D → Samples Y X) (l : Filter J) (f : Samples Y X) :=
  ∀ g, first a l g → g.inProd f l

def Gram {D : Type} (a : D → Samples Y X) (l : Filter J) :=
  ∀ i j, (a i).inProd (a j) l

variable {D : Type} {a : D → Samples Y X}
lemma linear.base (i : D) : linear a l (a i) := fun _ hg => hg i

lemma linear.pair (h : linear a l f) (k : linear a l g) (ha : Gram a l) :
    f.inProd g l := k _ fun i => (h _ (ha i)).flip

lemma linear.plus (h : linear a l f) (k : linear a l g) : linear a l (f.plus g) :=
  fun _ hx => (h _ hx).plus (k _ hx)

lemma linear.times (h : linear a l f) {u : J → ℂ} {b : ℂ} (hu : Tendsto u l (𝓝 b)) :
    linear a l (f.times u b) := fun _ hx => (h _ hx).times hu

lemma linear.total [Fintype ι] {f : ι → Samples Y X} (h : ∀ i, linear a l (f i)) :
    linear a l (Samples.total f) := fun _ hx => inProd.total fun i => h i _ hx

end Samples

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Vector operations preserving convergence of the Gram matrix of a sample.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Filter Topology Finset
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι J X : Type} {Y : J → Type} [Fintype X] [∀ j, Fintype (Y j)] {l : Filter J}
namespace Samples
variable {D : Type} {a : D → Samples Y X}
  {u v : ∀ j, Y j → ι → ℂ} {w z : X → ι → ℂ}

def Vec (a : D → Samples Y X) (l : Filter J) (u : ∀ j, Y j → ι → ℂ) (w : X → ι → ℂ) :=
  ∀ i, linear a l ⟨fun j x => u j x i,fun x => w x i⟩

def Quad (l : Filter J) (f : ∀ j, Y j → ℂ) (g : X → ℂ) :=
  Tendsto (fun j => 𝔼 x, f j x) l (𝓝 (𝔼 x, g x))

lemma Quad.sub {f f' : ∀ j, Y j → ℂ} {g g' : X → ℂ} (h : Quad l f g) (k : Quad l f' g') :
    Quad l (fun j x => f j x - f' j x) (fun x => g x - g' x) := by
  simp only [Quad,expect_sub_distrib]
  exact Tendsto.sub h k

lemma Quad.add {f f' : ∀ j, Y j → ℂ} {g g' : X → ℂ} (h : Quad l f g) (k : Quad l f' g') :
    Quad l (fun j x => f j x + f' j x) (fun x => g x + g' x) := by
  simp only [Quad,expect_add_distrib]
  exact Tendsto.add h k

lemma Quad.sum [Fintype ι] {f : ι → ∀ j, Y j → ℂ} {g : ι → X → ℂ} (h : ∀ i, Quad l (f i) (g i)) :
    Quad l (fun j x => ∑ i, f i j x) (fun x => ∑ i, g i x) := by
  simp only [Quad,expect_sum_comm]
  exact tendsto_finsetSum _ fun i _ => h i

lemma Vec.add (h : Vec a l u w) (k : Vec a l v z) :
    Vec a l (fun j x => u j x + v j x) (fun x => w x + z x) := by
  intro i
  simpa only [plus,Pi.add_apply] using (h i).plus (k i)

lemma Vec.prod (h : Vec a l u w) {r : J → ι → ℂ} {s : ι → ℂ}
    (hr : Tendsto r l (𝓝 s)) :
    Vec a l (fun j x => r j * u j x) (fun x => s * w x) :=
  fun i => (h i).times (tendsto_pi_nhds.mp hr i)

lemma Vec.dot [Fintype ι] (h : Vec a l u w) (k : Vec a l v z) (ha : Gram a l) :
    Quad l (fun j x => u j x ⬝ᵥ v j x) (fun x => w x ⬝ᵥ z x) := by
  simp only [Quad,dotProduct,expect_sum_comm]
  apply tendsto_finsetSum
  intro i _
  simpa only [inProd] using (h i).pair (k i) ha

lemma Vec.act [Fintype ι] (h : Vec a l u w) {r : J → Matrix ι ι ℂ} {s : Matrix ι ι ℂ}
    (hr : Tendsto r l (𝓝 s)) :
    Vec a l (fun j x => r j *ᵥ u j x) (fun x => s *ᵥ w x) := by
  intro i
  have hc (k) : Tendsto (fun j => r j i k) l (𝓝 (s i k)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hr i) k
  simpa only [total,times,mulVec,dotProduct] using linear.total (fun k => (h k).times (hc k))

end Samples

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
Linearity of the cascade in the inputs and their conjugates, with varying edge phases.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Filter Topology Finset
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι J X : Type} {Y : J → Type} [Fintype X] [∀ j, Fintype (Y j)] {l : Filter J}
open Samples
variable [Fintype ι] [DecidableEq ι] {n : ℕ} {D : Type}
  {a : D → Samples Y X} {r : ∀ j, Y j → Stream ι n} {s : X → Stream ι n}
  {Ω ν A : Type} [CommRing A] [TopologicalSpace Ω] [CompactSpace Ω]
  {σ : A →+* ℂ} {v : Ω → ν → ℂ} {z : Ω → Stream ι n}
  {p : J → Ω} {x : Ω}

structure Inputs (a : D → Samples Y X) (l : Filter J)
    (r : ∀ j, Y j → Stream ι n) (s : X → Stream ι n) : Prop where
  vec : ∀ t, Samples.Vec a l (fun j x => r j x t) (fun x => s x t)
  adj : ∀ t, Samples.Vec a l (fun j x => star (r j x t)) (fun x => star (s x t))
  gram : Gram a l

omit [DecidableEq ι] in
lemma act_star (M : Matrix ι ι ℂ) (x : ι → ℂ) : star (M *ᵥ x) = M.map star *ᵥ star x := by
  funext i
  simp [mulVec,dotProduct,star_sum,star_mul']

namespace Flow
variable (P : Flow ι n) (hz : Rotations σ v z) (hp : Tendsto p l (𝓝 x)) (ha : Inputs a l r s)

include ha
lemma h_vec (t : Fin n) :
    Samples.Vec a l (fun j u => P.h (r j u) t) (fun u => P.h (s u) t) :=
  (ha.vec _).act (tendsto_const_nhds (x:=P.R t))

lemma h_adj (t : Fin n) :
    Samples.Vec a l (fun j u => star (P.h (r j u) t)) (fun u => star (P.h (s u) t)) := by
  simp only [Flow.h,act_star]
  exact (ha.adj t.castSucc).act tendsto_const_nhds

include hp hz
lemma W_vec (t : Fin (n+1)) :
    Samples.Vec a l (fun j u => P.W (z (p j)) (r j u) t) (fun u => P.W (z x) (s u) t) := by
  have hr (i) := ((hz.coord i).cont.tendsto x).comp hp
  induction t using Fin.reverseInduction with
  | last =>
    simp only [W_last,tail]
    exact ((ha.vec _).act (tendsto_const_nhds (x:=P.L (Fin.last n)))).prod (hr _)
  | cast t ih =>
    simp only [W_cast,Node.transmit,translated]
    have hf := P.approx_F hz t.succ
    have hg := ((hf.feedback hz.dense (P.inside hz _) (P.node t)).cont.tendsto x).comp hp
    have hh := (ih.add (P.h_vec ha t)).add ((P.h_adj ha t).act ((hf.cont.tendsto x).comp hp))
    exact ((hh.act hg).act (tendsto_const_nhds (x:=(P.node t).T))).prod (hr _)
end Flow

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
The average Gaussian energy converges whenever all the paired moments of the inputs do.
-/
noncomputable section
namespace OrderTriple.Hermite
open Matrix Filter Topology Finset
open scoped Classical BigOperators ComplexConjugate Matrix
variable {ι J X : Type} {Y : J → Type} [Fintype X] [∀ j, Fintype (Y j)] {l : Filter J}
open Samples
variable [Fintype ι] [DecidableEq ι] {n : ℕ} {D : Type}
  {a : D → Samples Y X} {r : ∀ j, Y j → Stream ι n} {s : X → Stream ι n}
  {Ω ν A : Type} [CommRing A] [TopologicalSpace Ω] [CompactSpace Ω]
  {σ : A →+* ℂ} {v : Ω → ν → ℂ} {z : Ω → Stream ι n}
  {p : J → Ω} {x : Ω}

namespace Flow
variable (P : Flow ι n) (hz : Rotations σ v z) (hp : Tendsto p l (𝓝 x)) (ha : Inputs a l r s)

include hp hz ha
lemma delta_quad (t : Fin n) :
    Quad l (fun j u => P.delta (z (p j)) (r j u) t) (fun u => P.delta (z x) (s u) t) := by
  have hw := P.W_vec hz hp ha t.succ
  have hh := P.h_adj ha t
  have hf := P.approx_F hz t.succ
  have hg := ((hf.feedback hz.dense (P.inside hz _) (P.node t)).cont.tendsto x).comp hp
  have hv := (hw.add (P.h_vec ha t)).add (hh.act ((hf.cont.tendsto x).comp hp))
  have hu := (hv.act hg).act (tendsto_const_nhds (x:=(P.node t).C))
  exact (hh.dot (hw.add hv) ha.gram).sub (hv.dot hu ha.gram)

lemma total_quad :
    Quad l (fun j u => P.total (z (p j)) (r j u)) (fun u => P.total (z x) (s u)) := by
  have hh := (ha.vec (Fin.last n)).act (tendsto_const_nhds (x:=P.L (Fin.last n)))
  have hc : Samples.Vec a l (fun j u => star (P.tail (r j u))) (fun u => star (P.tail (s u))) := by
    simp only [tail,act_star]
    exact (ha.adj (Fin.last n)).act tendsto_const_nhds
  exact (hc.dot hh ha.gram).add (Quad.sum (f:=fun t j u => P.delta (z (p j)) (r j u) t)
    (g:=fun t u => P.delta (z x) (s u) t) (P.delta_quad hz hp ha))

end Flow

end OrderTriple.Hermite
end

/-
SPDX-License-Identifier: Apache-2.0
First and second moments of the finite roots of unity, including the extra copy of one.
-/
noncomputable section
namespace OrderTriple.Noise
open OAI.NumberTheory.Beal Filter Topology Finset
open scoped Classical BigOperators ComplexConjugate
variable {J D ι A : Type} [Field A] [CharZero A] [IsAlgClosed A] {b : ℝ}
open Seed

omit [CharZero A] [IsAlgClosed A] in
lemma primitive_sum {n k : ℕ} {x : A} (h : IsPrimitiveRoot x n)
    (hk : k ≠ 0) (hn : k < n) : (∑ j : Fin n,(x^k)^j.val) = 0 := by
  rw [Fin.sum_univ_eq_sum_range,← mul_left_inj' (sub_ne_zero.mpr (h.pow_ne_one_of_pos_of_lt hk hn)),
      geom_sum_mul,pow_right_comm,h.pow_eq_one,one_pow,sub_self,zero_mul]

lemma sum_slot {p : Nat.Primes} {m k : ℕ} (hk : k ≠ 0) (hn : k < q p m - 1) :
    (∑ j : Fin (q p m), slot A j ^ k) = 1 := by
  have h := primitive_sum (root_isPrimitiveRoot A p m) hk hn
  let u := root A p m
  suffices hh : (∑ j : Fin (q p m), (u^(j.val-1))^k) = 1 from hh
  generalize ht : q p m = t at h ⊢
  cases t with
  | zero => omega
  | succ t =>
    rw [Nat.succ_sub_one] at h
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.zero_sub,pow_zero,one_pow,Fin.val_succ,Nat.add_sub_cancel]
    rw [sum_congr rfl (fun j _ => pow_right_comm u j.val k),show (∑ j : Fin t,(u^k)^j.val) = 0 from h, add_zero]

lemma small (p : Nat.Primes) (m : ℕ) : m+1 < q p m :=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left p.property.two_le _)

lemma mean_seed [Fintype (Seed b)] (σ : A →+* ℂ)
    (hb : 3 ≤ cutoff b) {k : ℕ} (hk : k ≠ 0) (hk' : k ≤ 2) :
    (𝔼 j : Seed b, σ (value A j)^k) = (Nat.card (Seed b) : ℂ)⁻¹ := by
  rw [Fintype.expect_eq_sum_div_card,← Nat.card_eq_fintype_card]
  suffices hh : ∑ j : Seed b, σ (value A j)^k = 1 by rw [hh,one_div]
  have : Fintype (Index b) := Fintype.ofFinite _
  let : Fintype (Seed b) := by unfold Seed; infer_instance
  convert show (∑ j : Seed b, σ (value A j)^k) = 1 from ?_ using 2
  · congr 1
    exact Subsingleton.elim ..
  simp only [value_eq,map_prod,← prod_pow]
  erw [← Fintype.prod_sum (fun p : Index b => fun j : Fin (q p.val (cutoff b)) => σ (slot A j) ^ k)]
  refine prod_eq_one fun p _ => ?_
  have hp := small p.val (cutoff b)
  simp only [← map_pow,← map_sum,sum_slot hk (show k < q p.val (cutoff b)-1 by omega),map_one]

end OrderTriple.Noise
end

/-
SPDX-License-Identifier: Apache-2.0
Independence and moments of coordinates under the uniform product measure.
-/
noncomputable section
namespace OrderTriple.Noise
open OAI.NumberTheory.Beal Filter Topology Finset
open scoped Classical BigOperators ComplexConjugate
variable {J D ι A : Type} [Field A] [CharZero A] [IsAlgClosed A] {b : ℝ}
variable {X Y : Type} [Fintype X] [Fintype Y] [Fintype ι]

lemma avg_prod (f : X × Y → ℂ) :
    (𝔼 x, f x) = 𝔼 i, 𝔼 j, f (i,j) := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,
    ← sum_div]
  ring

lemma avg_mul (f : ι → X → ℂ) : (𝔼 x : ι → X, ∏ i, f i (x i)) = ∏ i, 𝔼 x, f i x := by
  simp only [Fintype.expect_eq_sum_div_card,prod_div_distrib,← Fintype.prod_sum f,prod_const,
    card_univ,Fintype.card_fun,Nat.cast_pow]

variable [Nonempty X]
lemma avg_at (i : ι) (f : X → ℂ) : (𝔼 x : ι → X, f (x i)) = 𝔼 x, f x := by
  have he := avg_mul (fun j : ι => if i = j then f else fun _ => 1)
  rw [prod_eq_single_of_mem i (mem_univ i) (by intro k _ hk; simp [hk.symm])] at he
  simpa [ite_apply] using he

lemma avg_two {i j : ι} (h : i ≠ j) (f g : X → ℂ) :
    (𝔼 x : ι → X, f (x i) * g (x j)) = (𝔼 x, f x) * (𝔼 x, g x) := by
  let F := fun k : ι => if i = k then f else fun _ => 1
  let G := fun k : ι => if j = k then g else fun _ => 1
  have he := avg_mul (fun k x => F k x * G k x)
  have heq (k) : (𝔼 x, F k x * G k x) =
      (if i=k then (𝔼 x, f x) else 1) * (if j=k then (𝔼 x, g x) else 1) := by
    by_cases hi : i=k
    · subst k; simp [F,G,h.symm]
    simp [F,G,hi]
    split <;> simp
  simp only [heq,prod_mul_distrib] at he
  simpa [F,G,ite_apply] using he

end OrderTriple.Noise
end

/-
SPDX-License-Identifier: Apache-2.0
The finite alphabets converge in the moments needed for the quadratic argument, uniformly in the embedding.
-/
noncomputable section
namespace OrderTriple.Noise
open OAI.NumberTheory.Beal Filter Topology Finset
open scoped Classical BigOperators ComplexConjugate
variable {J D ι A : Type} [Field A] [CharZero A] [IsAlgClosed A] {b : ℝ}
open Seed

lemma card_grows : Tendsto (fun b => Nat.card (Seed b)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tends_cutoff
  filter_upwards [tends_cutoff.eventually (eventually_gt_atTop 2)] with b hb
  let p : Index b := ⟨⟨2,Nat.prime_two⟩,hb⟩
  let x : Seed b := Classical.arbitrary _
  have h : Function.Injective (Function.update x p) :=
    fun a b hab => (Function.update_self p a x).symm.trans ((congrFun hab p).trans (Function.update_self p b x))
  have ht := Nat.card_le_card_of_injective _ h
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at ht
  exact (Nat.le_succ _).trans ((small p.val (cutoff b)).le.trans ht)

structure Grid {Y : J → Type} [∀ j, Fintype (Y j)] (l : Filter J) (a : ∀ j, Y j → ℂ) : Prop where
  norm : ∀ j x, ‖a j x‖ = 1
  avg : Tendsto (fun j => 𝔼 x, a j x) l (𝓝 0)
  sq : Tendsto (fun j => 𝔼 x, a j x ^ 2) l (𝓝 0)

lemma grid {l : Filter J} {b : J → ℝ} [∀ j, Fintype (Seed (b j))]
    (hb : Tendsto b l atTop) (σ : J → (A →+* ℂ)) :
    Grid l (Y:=fun j => Seed (b j)) (fun j x => σ j (value A x)) := by
  have he := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (card_grows.comp hb)
  have hu := (Complex.continuous_ofReal.tendsto 0).comp he.inv_tendsto_atTop
  have ht : Tendsto (fun j => (Nat.card (Seed (b j)) : ℂ)⁻¹) l (𝓝 0) := by
    simpa [Function.comp_def] using hu
  have ha (k : ℕ) (hk : k ≠ 0) (hk' : k ≤ 2) :
      Tendsto (fun j => 𝔼 x : Seed (b j), σ j (value A x)^k) l (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [(tends_cutoff.comp hb).eventually (eventually_ge_atTop 3)] with j hj
    exact (mean_seed (σ j) hj hk hk').symm
  exact ⟨fun _ _ => norm_embedding_value ..,by simpa using ha 1 one_ne_zero (by decide),
    ha 2 (by decide) le_rfl⟩

def unit : Fin 4 → ℂ := ![1,Complex.I,-1,-Complex.I]

lemma unit_norm (i : Fin 4) : ‖unit i‖ = 1 := by fin_cases i <;> simp [unit]
lemma unit_avg : 𝔼 i, unit i = 0 := by
  simp [Fintype.expect_eq_sum_div_card,Fin.sum_univ_succ,unit]
lemma unit_sq : 𝔼 i, unit i ^ 2 = 0 := by
  simp [Fintype.expect_eq_sum_div_card,Fin.sum_univ_succ,unit,Complex.I_sq]

end OrderTriple.Noise
end

/-
SPDX-License-Identifier: Apache-2.0
Paired moments of independent letters and their conjugates.
-/
noncomputable section
namespace OrderTriple.Noise
open OAI.NumberTheory.Beal Filter Topology Finset
open scoped Classical BigOperators ComplexConjugate
variable {J D ι A : Type} [Field A] [CharZero A] [IsAlgClosed A] {b : ℝ}
def side (b : Bool) (z : ℂ) := if b then star z else z

lemma avg_star {X : Type} [Fintype X] (f : X → ℂ) :
    (𝔼 x, star (f x)) = star (𝔼 x, f x) := by
  simp [Fintype.expect_eq_sum_div_card,star_div₀,star_sum]

lemma side_true (x : ℂ) : side true x = star x := rfl
lemma side_false (x : ℂ) : side false x = x := rfl
lemma unit_side (b : Bool) : (𝔼 i, side b (unit i)) = 0 := by
  cases b <;> simp only [side_true,side_false,star_zero,avg_star,unit_avg]

lemma unit_cross (b c : Bool) (z : ℂ) (h : ‖z‖ = 1) :
    side b z * side c z = if b=c then side b (z^2) else 1 := by
  cases b <;> cases c <;> simp [side,pow_two,Complex.mul_conj,mul_comm (conj z) z,Complex.normSq_eq_norm_sq,h]

lemma unit_same (b c : Bool) :
    (𝔼 i, side b (unit i) * side c (unit i)) = if b=c then 0 else 1 := by
  simp_rw [unit_cross _ _ _ (unit_norm _)]
  split
  · cases b <;> simp only [side_true,side_false,star_zero,avg_star,unit_sq]
  simp

variable {Y : J → Type} [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)] {l : Filter J}
    {a : ∀ j, Y j → ℂ}

omit [∀ j, Nonempty (Y j)] in
lemma Grid.side_avg (h : Grid l a) (b : Bool) :
    Tendsto (fun j => 𝔼 x, side b (a j x)) l (𝓝 0) := by
  cases b
  · exact h.avg
  simpa only [side_true,avg_star,star_zero] using h.avg.star

lemma Grid.same (h : Grid l a) (b c : Bool) :
    Tendsto (fun j => 𝔼 x, side b (a j x) * side c (a j x)) l (𝓝 (if b=c then 0 else 1)) := by
  simp_rw [unit_cross _ _ _ (h.norm _ _)]
  split
  · cases b
    · exact h.sq
    simpa only [side_true,avg_star,star_zero] using h.sq.star
  simp only [Fintype.expect_const]; exact tendsto_const_nhds

variable [Fintype ι]
lemma unit_cov (i k : ι) (b c : Bool) :
    (𝔼 y : ι → Fin 4, side b (unit (y i)) * side c (unit (y k))) =
      if i = k then if b = c then 0 else 1 else 0 := by
  by_cases hi : i = k
  · subst k
    rw [avg_at i (fun t => side b (unit t) * side c (unit t)),unit_same,ite_eq_left rfl]
  rw [avg_two hi (fun t => side b (unit t)) (fun t => side c (unit t)),unit_side,
    zero_mul,ite_eq_right hi]

lemma Grid.cov (h : Grid l a) (i k : ι) (b c : Bool) :
    Tendsto (fun j => 𝔼 y : ι → Y j, side b (a j (y i)) * side c (a j (y k))) l
      (𝓝 (𝔼 y : ι → Fin 4, side b (unit (y i)) * side c (unit (y k)))) := by
  rw [unit_cov]
  by_cases hi : i = k
  · subst k
    simp_rw [avg_at i (fun t => side b (a _ t) * side c (a _ t))]
    rw [ite_true]
    exact h.same b c
  simp_rw [avg_two hi (fun t => side b (a _ t)) (fun t => side c (a _ t))]
  rw [ite_eq_right hi]
  simpa using (h.side_avg b).mul (h.side_avg c)

end OrderTriple.Noise
end

/-
SPDX-License-Identifier: Apache-2.0
All deterministic signals and independent noise coordinates belong to one system of paired moments.
-/
noncomputable section
namespace OrderTriple.Noise
open OAI.NumberTheory.Beal Filter Topology Finset
open scoped Classical BigOperators ComplexConjugate
variable {J D ι A : Type} [Field A] [CharZero A] [IsAlgClosed A] {b : ℝ}
variable {Y : J → Type} [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)] {l : Filter J}
    

open Hermite Hermite.Samples
variable {X E : Type} [Fintype X] [Nonempty X] [Fintype E]
variable {a : E → ∀ j, Y j → ℂ}

abbrev Source (X E : Type) := (X → ℂ) ⊕ E × Bool
abbrev Data (X E Y : Type) := X × (E → Y)

def letters (a : E → ∀ j, Y j → ℂ) : Source X E →
    Samples (fun j => Data X E (Y j)) (Data X E (Fin 4))
  | .inl f => ⟨fun _ u => f u.1,fun u => f u.1⟩
  | .inr (i,b) => ⟨fun j u => side b (a i j (u.2 i)),fun u => side b (unit (u.2 i))⟩

omit [Nonempty X] in
lemma avg_first {Z : Type} [Fintype Z] [Nonempty Z] (f : X → ℂ) :
    (𝔼 u : X × Z, f u.1) = 𝔼 u, f u := by rw [avg_prod]; simp
lemma avg_second {Z : Type} [Fintype Z] (f : Z → ℂ) :
    (𝔼 u : X × Z, f u.2) = 𝔼 u, f u := by rw [avg_prod]; simp

omit [Nonempty X] in
lemma avg_cross {Z : Type} [Fintype Z] (f : X → ℂ) (w : Z → ℂ) (i : E) :
    (𝔼 u : Data X E Z, f u.1 * w (u.2 i)) = (𝔼 u, f u) * (𝔼 y : E → Z, w (y i)) := by
  rw [avg_prod]
  simp only [← mul_expect,← expect_mul]

omit [Nonempty X] in
lemma cov_cross (h : ∀ i, Grid l (a i)) (f : X → ℂ) (i : E) (b : Bool) :
    (letters (E:=E) a (.inl f)).inProd (letters a (.inr (i,b))) l := by
  simp only [inProd,letters,avg_cross f (fun t => side b (a i _ t)),
    avg_cross f (fun t => side b (unit t)),avg_at i (fun t => side b (a i _ t)),
    avg_at i (fun t => side b (unit t)),unit_side,mul_zero]
  simpa only [mul_zero] using ((h i).side_avg b).const_mul (𝔼 u, f u)

lemma cov_gram (h : ∀ i, Grid l (a i)) : Gram (letters (X:=X) (E:=E) a) l := by
  rintro (f|⟨i,b⟩) (g|⟨k,c⟩)
  · simp only [inProd,letters,avg_first (fun t => f t*g t)]
    exact tendsto_const_nhds
  · exact cov_cross h ..
  · exact (cov_cross h ..).flip
  simp only [inProd,letters,avg_second (X:=X) (fun t : E → Y _ => side b (a i _ (t i)) * side c (a k _ (t k))),
    avg_second (X:=X) (fun t : E → Fin 4 => side b (unit (t i)) * side c (unit (t k)))]
  by_cases hi : i = k
  · subst k; exact (h i).cov i i b c
  rw [unit_cov,ite_eq_right hi]
  simp_rw [avg_two hi (fun t => side b (a i _ t)) (fun t => side c (a k _ t))]
  simpa using ((h i).side_avg b).mul ((h k).side_avg c)

end OrderTriple.Noise
end

/-
SPDX-License-Identifier: Apache-2.0
Independent rotations do not affect the limiting moments of the grid.
-/
noncomputable section
namespace OrderTriple.Noise
open OAI.NumberTheory.Beal Filter Topology Finset
open scoped Classical BigOperators ComplexConjugate
variable {J D ι A : Type} [Field A] [CharZero A] [IsAlgClosed A] {b : ℝ}
variable {Y : J → Type} [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)] {l : Filter J}
    {a : ∀ j, Y j → ℂ}

omit [∀ j, Nonempty (Y j)] in
lemma Grid.rotate (h : Grid l a) (z : J → ℂ) (hz : ∀ j, ‖z j‖ = 1) :
    Grid l (Y:=Y) (fun j y => z j * a j y) := by
  refine ⟨fun j x => by rw [norm_mul,h.norm,hz,mul_one],?_,?_⟩
  · simp only [← mul_expect]
    apply Metric.tendsto_nhds.mpr
    intro ε he
    simpa only [dist_zero_right,norm_mul,hz,one_mul] using
      Metric.tendsto_nhds.mp h.avg ε he
  simp only [mul_pow,← mul_expect]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  simpa only [dist_zero_right,norm_mul,norm_pow,hz,one_pow,one_mul] using
    Metric.tendsto_nhds.mp h.sq ε he

end OrderTriple.Noise
end

/-
SPDX-License-Identifier: Apache-2.0
Mixed samples from an arbitrary deterministic signal and an arbitrary finite linear combination of noise variables.
-/
noncomputable section
namespace OrderTriple.Noise
open OAI.NumberTheory.Beal Filter Topology Finset
open scoped Classical BigOperators ComplexConjugate
variable {J D ι A : Type} [Field A] [CharZero A] [IsAlgClosed A] {b : ℝ}
variable {Y : J → Type} [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)] {l : Filter J}


open Hermite Hermite.Samples
variable {X E : Type} [Fintype X] [Nonempty X] [Fintype E]
  {a : E → ∀ j, Y j → ℂ}

variable {n : ℕ}

abbrev Coeff (ι E : Type) (n : ℕ) := Fin (n+1) → ι → E → ℂ
def mix (f : X → Stream ι n) (c : Coeff ι E n) {Z : Type}
    (w : E → Z → ℂ) (x : Data X E Z) : Stream ι n :=
  fun t i => f x.1 t i + ∑ e, c t i e * w e (x.2 e)

def ref (f : X → Stream ι n) (c : Coeff ι E n) :=
  mix f c (fun _ => unit)

variable (f : X → Stream ι n) (c : Coeff ι E n)

omit [Nonempty X] [∀ j, Nonempty (Y j)] in
lemma linear_mix (a : E → ∀ j, Y j → ℂ) (t : Fin (n+1)) (i : ι) (b : Bool) :
    linear (letters a) l ⟨fun j x => side b (mix f c (fun e => a e j) x t i),
      fun x => side b (ref f c x t i)⟩ := by
  have hf := linear.base (l:=l) (a:=letters (X:=X) a) (.inl (fun x => side b (f x t i)))
  have hg (e : E) := (linear.base (l:=l) (a:=letters (X:=X) a) (.inr (e,b))).times
    (tendsto_const_nhds (x:=side b (c t i e)))
  have ht := hf.plus (linear.total hg)
  cases b <;> simpa only [mix,ref,side_true,side_false,star_add,star_sum,star_mul',Samples.total,
    plus,times,letters] using ht

lemma inputs (h : ∀ i, Grid l (a i)) :
    Inputs (letters a) l (fun j => mix f c (fun e => a e j)) (ref f c) :=
  ⟨fun t i => linear_mix f c a t i false,fun t i => linear_mix f c a t i true,cov_gram h⟩

omit [Fintype X] [Nonempty X] in
lemma mix_sub (μ : Stream ι n) {Z : Type} (w : E → Z → ℂ) (x : Data X E Z) :
    mix (fun y => f y - μ) c w x = mix f c w x - μ := by
  funext t i
  simp only [mix,Pi.sub_apply]
  abel

end OrderTriple.Noise
end

/-
SPDX-License-Identifier: Apache-2.0
The average phase correction is polynomially approximable and zero at the origin.
-/
noncomputable section
namespace OrderTriple.Noise
open OAI.NumberTheory.Beal Filter Topology Finset
open scoped Classical BigOperators ComplexConjugate
variable {J D ι A : Type} [Field A] [CharZero A] [IsAlgClosed A] {b : ℝ}
variable {Y : J → Type} [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)] {l : Filter J}


open Hermite Hermite.Samples
variable {X E : Type} [Fintype X] [Nonempty X] [Fintype E]
  {a : E → ∀ j, Y j → ℂ}

variable {n : ℕ} [Fintype ι] [DecidableEq ι] (P : Flow ι n)
    (f : X → Stream ι n) (c : Coeff ι E n) (μ : Stream ι n)
    {Ω ν B : Type} [CommRing B] [TopologicalSpace Ω] [CompactSpace Ω]
    {σ : B →+* ℂ} {v : Ω → ν → ℂ} {z : Ω → Stream ι n}
    (hz : Flow.Rotations σ v z)

def avg (z : Stream ι n) : ℂ :=
  𝔼 x, P.total z (ref f c x - μ)

def counter (z : Stream ι n) := (avg P f c μ 0 - avg P f c μ z) / 2
def cost := (avg P f c μ 0).re / 2

section
omit [Nonempty X]
@[simp] lemma counter_zero : counter P f c μ 0 = 0 := by simp [counter]

include hz in
lemma approx_avg : Approx σ v (fun p => avg P f c μ (z p)) := by
  simp only [avg,Fintype.expect_eq_sum_div_card,div_eq_mul_inv]
  exact (approx_sum (fun x => P.approx_total (ref f c x-μ) hz)).mul (approx_const hz.dense _)

include hz in
lemma approx_counter : Approx σ v (fun p => counter P f c μ (z p)) := by
  simp only [counter,div_eq_mul_inv]
  exact ((approx_const hz.dense _).sub (approx_avg P f c μ hz)).mul (approx_const hz.dense _)

lemma avg_re {Z : Type} [Fintype Z] (f : Z → ℂ) :
    (𝔼 x, f x).re = 𝔼 x, (f x).re := by
  simp only [Fintype.expect_eq_sum_div_card,← Complex.ofReal_natCast,
    Complex.div_ofReal_re,Complex.re_sum]

lemma counter_eq (z : Stream ι n) :
    (avg P f c μ z).re/2 + (counter P f c μ z).re = cost P f c μ := by
  simp only [counter,cost,Complex.div_ofNat_re,Complex.sub_re]
  ring

end
include hz in
lemma sampled {p : J → Ω} {x : Ω} (h : ∀ i, Grid l (a i)) (hp : Tendsto p l (𝓝 x)) :
    Tendsto (fun j => 𝔼 u, P.total (z (p j)) (mix f c (fun e => a e j) u - μ)) l
      (𝓝 (avg P f c μ (z x))) := by
  have hh := P.total_quad hz hp (inputs (fun u => f u - μ) c h)
  simp only [Quad,ref,mix_sub] at hh
  exact hh

end OrderTriple.Noise
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform upper bound after the common multiplier cancels the phase-dependent part of the mean.
-/
noncomputable section
namespace OrderTriple.Noise
open OAI.NumberTheory.Beal Filter Topology Finset
open scoped Classical BigOperators ComplexConjugate
variable {J D ι A : Type} [Field A] [CharZero A] [IsAlgClosed A] {b : ℝ}
variable {Y : J → Type} [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)] {l : Filter J}


open Hermite Hermite.Samples
variable {X E : Type} [Fintype X] [Nonempty X] [Fintype E]
  {a : E → ∀ j, Y j → ℂ}

variable {n : ℕ} [Fintype ι] [DecidableEq ι] (P : Flow ι n)
    (f : X → Stream ι n) (c : Coeff ι E n) (μ : Stream ι n)
    {Ω ν B : Type} [CommRing B] [TopologicalSpace Ω] [CompactSpace Ω]
    {σ : B →+* ℂ} {v : Ω → ν → ℂ} {z : Ω → Stream ι n}
    (hz : Flow.Rotations σ v z)

omit [∀ j, Nonempty (Y j)] in
lemma Grid.comp {J' : Type} {l' : Filter J'} {u : J' → J} {w : ∀ j, Y j → ℂ}
    (h : Grid l w) (hu : Tendsto u l' l) : Grid (Y:=fun j => Y (u j)) l' (fun j => w (u j)) :=
  ⟨fun j => h.norm (u j),h.avg.comp hu,h.sq.comp hu⟩

include hz in
lemma mean_bound (ha : ∀ i, Grid l (a i)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in l, ∀ x,
      (𝔼 u, (((P.total (z x) (mix f c (fun i => a i j) u - μ)).re + ε)/2 +
          ((counter P f c μ (z x)).re + ε))) ≤ cost P f c μ + 2 * ε := by
  refine uniform_of_local fun x => ?_
  let L : Filter (J × Ω) := l ×ˢ 𝓝 x
  have hj : Tendsto Prod.fst L l := tendsto_fst
  have hx : Tendsto Prod.snd L (𝓝 x) := tendsto_snd
  have ht := sampled P f c μ hz (Y:=fun j : J × Ω => Y j.1)
    (a:=fun i j => a i j.1) (fun i => (ha i).comp hj) hx
  have hc := ((Complex.continuous_re.comp (approx_counter P f c μ hz).cont).tendsto x).comp hx
  have hh := (((Complex.continuous_re.tendsto _).comp ht).div_const 2).add hc
  simp only [Function.comp_apply,counter_eq] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos he)))] with j h
  rw [avg_re] at h
  rw [expect_add_distrib,Fintype.expect_const,← expect_div,expect_add_distrib,Fintype.expect_const]
  linarith only [h]

end OrderTriple.Noise
end

/-
SPDX-License-Identifier: Apache-2.0
The product torus of the edge variables with the zero specialization adjoined.
-/
noncomputable section
namespace OrderTriple.Noise
open OAI.NumberTheory.Beal Filter Topology Finset
open scoped Classical BigOperators ComplexConjugate
variable {J D ι A : Type} [Field A] [CharZero A] [IsAlgClosed A] {b : ℝ}
open Hermite
variable {n : ℕ} [Fintype ι] {B : Type} [CommRing B] {σ : B →+* ℂ}

abbrev Edge (ι : Type) (n : ℕ) := Fin (n+1) × ι
abbrev Tor (ι : Type) (n : ℕ) := Fin (n+1) → ι → Circle
abbrev Box (ι : Type) (n : ℕ) := Bool × Tor ι n

def phases (y : Box ι n) : Stream ι n :=
  if y.1 then fun j i => (y.2 j i:ℂ) else 0
def origin (ι : Type) (n : ℕ) : Box ι n := (false,1)
def coords (ρ : Rows ι n ℝ) (y : Box ι n) (i : Edge ι n) :=
  Flow.radius ρ (phases y) i.1 i.2

omit [Fintype ι] in
lemma phases_cont : Continuous (phases (ι:=ι) (n:=n)) := by
  apply continuous_prod_of_discrete_left.mpr
  rintro (_|_)
  · simp [phases]; exact continuous_const
  · simp only [phases,↓reduceIte]
    fun_prop

omit [Fintype ι] in
lemma on_tor (y : Tor ι n) (j) : Phase (phases (true,y) j) := fun _ => Circle.norm_coe _

omit [Fintype ι] in
lemma origin_zero : phases (origin ι n) = 0 := rfl

omit [Fintype ι] in
lemma coord_zero (ρ : Rows ι n ℝ) : coords ρ (origin ι n) = 0 := by
  funext i
  simp [coords,Flow.radius,origin_zero]

omit [Fintype ι] in
lemma rotations (hd : DenseRange σ) (ρ : Rows ι n ℝ) : Flow.Rotations σ (coords ρ) phases := by
  refine ⟨hd,?_,?_⟩
  · rintro ⟨_|_,y⟩
    · exact Or.inl rfl
    exact Or.inr (on_tor y)
  have hc : Continuous (coords ρ) := continuous_pi fun i =>
    continuous_const.mul ((continuous_apply i.2).comp ((continuous_apply i.1).comp phases_cont))
  intro j i
  have he : (fun x : Box ι n => phases x j i) = fun x =>
      (Real.exp (ρ j i):ℂ)⁻¹ * coords ρ x (j,i) := by
    funext x
    simp [coords,Flow.radius]
  rw [he]
  exact (approx_const hd _).mul (approx_var hc _)

omit [Fintype ι] in
lemma on_boundary (ρ : Rows ι n ℝ) {v : Edge ι n → ℂ}
    (hv : ∀ i, ‖v i‖ = Real.exp (ρ i.1 i.2)) : ∃ y : Tor ι n, coords ρ (true,y) = v := by
  let z := fun j i => v (j,i) / (Real.exp (ρ j i):ℂ)
  have hn j i : ‖z j i‖ = 1 := by
    simp [z,hv]
  refine ⟨fun j i => ⟨z j i,by change z j i ∈ Metric.sphere (0:ℂ) 1; simpa [Metric.mem_sphere] using hn j i⟩,?_⟩
  funext i
  simp [coords,Flow.radius,phases,z]
  field_simp

end OrderTriple.Noise
end

/-
SPDX-License-Identifier: Apache-2.0
The uniform polynomial precision is fixed before the magnitude of the auxiliary variable and the alphabet.
-/
noncomputable section
namespace OrderTriple.Noise
open OAI.NumberTheory.Beal Filter Topology Finset
open scoped Classical BigOperators ComplexConjugate
variable {J D ι A : Type} [Field A] [CharZero A] [IsAlgClosed A] {b : ℝ}
open Hermite
variable {n : ℕ} [Fintype ι] {B : Type} [CommRing B] {σ : B →+* ℂ}

variable [DecidableEq ι] {X E : Type} [Fintype X] [Fintype E]
    (P : Flow ι n) (f : X → Stream ι n) (c : Coeff ι E n)
    (μ : Stream ι n) (s : ι → ℝ) (ρ : Rows ι n ℝ)
    (hd : DenseRange σ) {ε : ℝ}

def paint (k : ℕ) := P.sketch μ s (rotations hd ρ)
  (approx_counter P f c μ (rotations hd ρ)) k

def Fine (Q : Sketch ι n (MvPolynomial (Edge ι n) B)) (σ : B →+* ℂ) (ε M : ℝ) :=
  ∀ d : ℂ, ‖d‖ = Real.exp (-M) → ∀ y : Tor ι n, ∀ x : X, ∀ w : E → Circle,
    P.Allows μ s (phases (true,y)) (mix f c (fun _ (u : Circle) => (u:ℂ)) (x,w))
      (coords ρ (true,y)) σ ρ Q (counter P f c μ (phases (true,y))) d ε

lemma precision (ht : P.Tuned ρ s) (hs : ∀ i, 0 < s i) (he : 0 < ε) :
    ∃ k, ∀ᶠ M in atTop, Fine P f c μ s ρ (paint P f c μ s ρ hd k) σ ε M := by
  let g := approx_counter P f c μ (rotations hd ρ)
  let Y : (Tor ι n × (E → Circle)) → Box ι n := fun t => (true,t.1)
  let A : X → (Tor ι n × (E → Circle)) → Stream ι n := fun x t => mix f c (fun _ (u : Circle) => (u:ℂ)) (x,t.2)
  have hy : Continuous Y := continuous_const.prodMk continuous_fst
  have ha (x) : Continuous (A x) := by
    apply continuous_pi; intro j
    apply continuous_pi; intro i
    simp only [A,mix]
    fun_prop
  have hx (x) := P.uniform μ s (rotations hd ρ) g
    (origin ι n) (coord_zero ρ) origin_zero (by rw [origin_zero,counter_zero])
    hy (ha x) (fun t => on_tor t.1) ht hs he
  obtain ⟨_,hk,U,hU,h⟩ := eventually_prod_iff.mp (Filter.eventually_all.mpr hx)
  obtain ⟨k,hk'⟩ := hk.exists
  obtain ⟨δ,hδ,hsub⟩ := Metric.eventually_nhds_iff.mp hU
  refine ⟨k,?_⟩
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hδ)] with M hM
  intro d hd y x w
  exact h hk' (hsub (show dist d 0 < δ by rwa [dist_zero_right,hd])) x (y,w)

end OrderTriple.Noise
end

/-
SPDX-License-Identifier: Apache-2.0
Gaussian bounds for the actual assignments on a fixed polytorus.
-/
noncomputable section
namespace OrderTriple.Noise
open OAI.NumberTheory.Beal Filter Topology Finset
open scoped Classical BigOperators ComplexConjugate
variable {J D ι A : Type} [Field A] [CharZero A] [IsAlgClosed A] {b : ℝ}
open Hermite
variable {n : ℕ} [Fintype ι] {B : Type} [CommRing B] {σ : B →+* ℂ}

variable [DecidableEq ι] {X E : Type} [Fintype X] [Fintype E]
    (P : Flow ι n) (f : X → Stream ι n) (c : Coeff ι E n)
    (μ : Stream ι n) (s : ι → ℝ) (ρ : Rows ι n ℝ)
    (hd : DenseRange σ) {ε : ℝ}

variable {P f c μ s ρ} {Q : Sketch ι n (MvPolynomial (Edge ι n) B)} {M C : ℝ}

lemma floor_exists (P : Flow ι n) (f : X → Stream ι n) (c : Coeff ι E n)
    (μ : Stream ι n) (ρ : Rows ι n ℝ) (hd : DenseRange σ) :
    ∃ C : ℝ, ∀ x : Box ι n, -(C) ≤ (counter P f c μ (phases x)).re := by
  have h := Complex.continuous_re.comp (approx_counter P f c μ (rotations hd ρ)).cont
  obtain ⟨b,hb⟩ := isCompact_univ.bddBelow_image h.continuousOn
  exact ⟨-b,fun x => (neg_neg _).trans_le (hb ⟨x,Set.mem_univ _,rfl⟩)⟩

lemma Fine.output {Y : Type} (h : Fine P f c μ s ρ Q σ ε M)
    (hs : ∀ i, 0 < s i) {b : ℝ} (hb : 0 < b) {r : ι → ℝ} (hr : ∀ i, r i * s i ^ 2 = 1)
    {d : ℂ} (hd : ‖d‖ = Real.exp (-M)) (t : Tor ι n)
    {w : E → Y → ℂ} (hw : ∀ e i, ‖w e i‖ = 1) (x : Data X E Y) :
    let z := phases (true,t)
    let R := Q.map (MvPolynomial.eval₂Hom σ (coords ρ (true,t)))
    let a := mix f c w x
    Major (R.y d (Flow.radius ρ z) a (star a)) ((b:ℂ)⁻¹ • R.Z d) r b
       ((P.total z (a-μ)).re + ε) ∧
      ‖R.φ d‖ ≤ Real.exp ((counter P f c μ z).re + ε) := by
  let W : E → Circle := fun e => ⟨w e (x.2 e),by
    change w e (x.2 e) ∈ Metric.sphere (0:ℂ) 1
    simpa [Metric.mem_sphere] using hw e (x.2 e)⟩
  have ha := h d hd t x.1 W
  exact ⟨rescue_major hs hb hr ha.1,ha.2⟩

lemma total_nonneg (P : Flow ι n) (z a : Stream ι n) (hz : ∀ i, Phase (z i)) :
    0 ≤ (P.total z a).re := by
  obtain ⟨x,hx,he⟩ := P.optimum z a hz
  rw [← he]
  simpa [Hermite.sq] using hx.max (P.disk z hz 0) 0

end OrderTriple.Noise
end

/-
SPDX-License-Identifier: Apache-2.0
The corrected Hermite array satisfies the uniform assignment-average bound for every sufficiently large grid.
-/
noncomputable section
namespace OrderTriple.Noise
open OAI.NumberTheory.Beal Filter Topology Finset
open scoped Classical BigOperators ComplexConjugate
variable {J D ι A : Type} [Field A] [CharZero A] [IsAlgClosed A] {b : ℝ}
open Hermite
variable {n : ℕ} [Fintype ι] {B : Type} [CommRing B] {σ : B →+* ℂ}

variable [DecidableEq ι] {X E : Type} [Fintype X] [Fintype E]
    (P : Flow ι n) (f : X → Stream ι n) (c : Coeff ι E n)
    (μ : Stream ι n) (s : ι → ℝ) (ρ : Rows ι n ℝ)
    (hd : DenseRange σ) {ε : ℝ}

def NormOK {Z : Type} [Fintype Z] (b : ℝ) (r : ι → ℝ) (h C : ℝ)
    (y : Z → ι → ℂ) (F : Matrix ι ι ℂ) (φ : ℂ) :=
  ∃ (q : Z → ℝ) (p : ℝ), (∀ x, Major (y x) F r b (q x)) ∧ ‖φ‖ ≤ Real.exp p ∧
    (∀ x, 0 ≤ q x/2+p+C) ∧ (𝔼 x, (q x/2 + p)) ≤ h

def Succeeds {Y : Type} [Fintype Y] (Q : Sketch ι n (MvPolynomial (Edge ι n) B))
    (σ : B →+* ℂ) (w : E → Y → ℂ) (r : ι → ℝ) (b h C M : ℝ) :=
  ∀ d : ℂ, ‖d‖ = Real.exp (-M) → ∀ v : Edge ι n → ℂ,
    (∀ j, ‖v j‖ = Real.exp (ρ j.1 j.2)) →
    let R := Q.map (MvPolynomial.eval₂Hom σ v)
    NormOK b r h C
      (fun x => R.y d (fun j i => v (j,i)) (mix f c w x) (star (mix f c w x)))
      ((b:ℂ)⁻¹ • R.Z d) (R.φ d)

variable {P f c μ s ρ} {Q : Sketch ι n (MvPolynomial (Edge ι n) B)} {M C : ℝ}
    [Nonempty X] {Y : J → Type} [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)] {l : Filter J}
    {a : E → ∀ j, Y j → ℂ}
lemma Fine.succeeds (h : Fine P f c μ s ρ Q σ ε M) (hd : DenseRange σ)
    (hs : ∀ i, 0 < s i) {r : ι → ℝ} (hr : ∀ i, r i * s i ^ 2 = 1)
    (he : 0 < ε) (hc : ∀ x : Box ι n, -C ≤ (counter P f c μ (phases x)).re)
    (ha : ∀ i, Grid l (a i)) :
    ∀ᶠ j in l, ∀ b : ℝ, 0 < b →
      Succeeds f c ρ Q σ (fun i => a i j) r b (cost P f c μ + 2*ε) C M := by
  filter_upwards [mean_bound P f c μ (rotations hd ρ) ha he] with j hj
  intro b hb d hD v hv
  obtain ⟨t,rfl⟩ := on_boundary ρ hv
  have hq := h.output hs hb hr hD t (w:=fun e => a e j) (fun e => (ha e).norm j)
  let z := phases (true,t)
  refine ⟨fun x => (P.total z (mix f c (fun e => a e j) x - μ)).re + ε,
    (counter P f c μ z).re + ε,fun x => (hq x).1,(hq (Classical.arbitrary _)).2,?_,hj (true,t)⟩
  intro x
  dsimp only [z]
  linarith only [total_nonneg P _ (mix f c (fun e => a e j) x - μ) (on_tor t),
    hc (true,t),he]

end OrderTriple.Noise
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform bound over all embeddings of the coefficients and all independent rotations of the finite alphabets.
-/
noncomputable section
namespace OrderTriple.Noise
open OAI.NumberTheory.Beal Filter Topology Finset
open scoped Classical BigOperators ComplexConjugate
variable {J D ι A : Type} [Field A] [CharZero A] [IsAlgClosed A] {b : ℝ}
open Hermite
variable {n : ℕ} [Fintype ι] {B : Type} [CommRing B] {σ : B →+* ℂ}

variable [DecidableEq ι] {X E : Type} [Fintype X] [Fintype E]
    (P : Flow ι n) (f : X → Stream ι n) (c : Coeff ι E n)
    (μ : Stream ι n) (s : ι → ℝ) (ρ : Rows ι n ℝ)
    (hd : DenseRange σ) {ε : ℝ}

variable {P f c μ s ρ} {Q : Sketch ι n (MvPolynomial (Edge ι n) B)}
    {M C : ℝ} [Nonempty X]
scoped instance (b : ℝ) : Fintype (Seed b) := Fintype.ofFinite _

lemma Fine.grids (A : Type) [Field A] [CharZero A] [IsAlgClosed A] (h : Fine P f c μ s ρ Q σ ε M)
    (hd : DenseRange σ) (hs : ∀ i, 0 < s i) {r : ι → ℝ} (hr : ∀ i, r i * s i ^ 2 = 1)
    (he : 0 < ε) (hc : ∀ x : Box ι n, -C ≤ (counter P f c μ (phases x)).re) :
    ∀ᶠ b : ℕ in atTop, ∀ (τ : A →+* ℂ) (w : E → ℂ), (∀ i, ‖w i‖ = 1) →
      Succeeds f c ρ Q σ (Y:=Seed b) (fun i u => w i * τ (Seed.value A u))
        r b (cost P f c μ + 2*ε) C M := by
  let L : Filter (ℕ × ((A →+* ℂ) × (E → Circle))) := atTop ×ˢ ⊤
  have hh : Tendsto (fun p : ℕ × ((A →+* ℂ) × (E → Circle)) => (p.1 : ℝ)) L atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_fst
  have hg := grid hh (fun p => p.2.1)
  have hw (i : E) := hg.rotate (fun p => ↑(p.2.2 i)) (fun _ => Circle.norm_coe _)
  have ht := h.succeeds hd hs hr he hc (Y:=fun p : ℕ × ((A →+* ℂ) × (E → Circle)) => Seed p.1) hw
  obtain ⟨_,hx,_,hy,hxy⟩ := eventually_prod_iff.mp ht
  filter_upwards [hx,eventually_gt_atTop 0] with b hb hb' τ w hW
  let W : E → Circle := fun i => ⟨w i,by
    change w i ∈ Metric.sphere (0:ℂ) 1
    simpa [Metric.mem_sphere] using hW i⟩
  exact hxy hb (eventually_top.mp hy (τ,W)) b (Nat.cast_pos.mpr hb')

end OrderTriple.Noise
end
