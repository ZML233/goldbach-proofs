import Conjectures.BenGreen.GowersFixed.Events
import Conjectures.BenGreen.GowersFixed.Scalar

-- SPDX-License-Identifier: Apache-2.0

/-! Projecting a triple to its first entry. -/
noncomputable section
namespace BGFixed
open Finset
open scoped Classical BigOperators

abbrev Edges (G : Type) := G × G × G

lemma prob_fst {G : Type} [Fintype G] [Nonempty G] (P : G → Prop) : prob (fun e : Edges G => P e.1) = prob P := by
  rw [prob_prod]
  simp [prob]

end BGFixed

end

/-! Tables of forms and slices. -/
noncomputable section
namespace BGFixed
open Finset
open scoped BigOperators Classical

variable {p n d : ℕ} [Fact p.Prime]

abbrev Table (p n d : ℕ) := Vec p n → Form p n d

def sl (T : Form p n (d+1)) (u : Vec p n) : Form p n d := fun z => T (Fin.cons u z)

end BGFixed

end

/-! Compatibility of affine labels controls the additive defects of the slopes. -/
noncomputable section
namespace BGFixed
open Finset
open scoped Classical BigOperators

variable {p n d : ℕ} [Fact p.Prime]

lemma agreement_score (H : Finset (Vec p n)) (T : Table p n d)
    (P : Candidate p n d) {t : ℝ} (ht : 0 < t)
    (ha : t ≤ prob (agrees H T t P)) : t^2 ≤ score H T P.val.1 P.val.2 := by
  rw [sq]
  refine (mul_le_mul_of_nonneg_right ha ht.le).trans ?_
  rw [prob,expect_mul]
  refine avg_le fun x => ?_
  by_cases h : agrees H T t P x
  · rw [bit_true h, one_mul, ite_eq_left h.1]
    exact h.2
  · rw [bit_false h,zero_mul]
    split
    · exact biasF_nn _
    · exact le_rfl

lemma agreement_triangle (hd : 0 < d) (H : Finset (Vec p n))
    (T : Vec p n → Table p n d) (hT : ∀ u x, Multi (T u x))
    (hadd : ∀ u v x, T (u+v) x = T u x + T v x)
    (C : Vec p n → Candidate p n d) (u v : Vec p n) {t : ℝ} (ht : 0 < t)
    (ha : t ≤ prob (fun x => agrees H (T u) t (C u) x ∧ agrees H (T v) t (C v) x ∧
      agrees H (T (u+v)) t (C (u+v)) x)) :
    t^4 ≤ biasF (triangle (fun u => (C u).val.2) u v) := by
  let A := triangle (fun u => (C u).val.1) u v
  let M := triangle (fun u => (C u).val.2) u v
  have hA : Multi A := multi_triangle (F := fun u => (C u).val.1)
    (fun x => (C x).property.1) u v
  have hM : Multi M := multi_triangle (F := fun u => (C u).val.2)
    (fun x => (C x).property.2) u v
  rw [show t^4 = t * (t^2*t) by ring]
  refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans (le_trans ?_
    (bias_affine_le hd hA hM))
  rw [prob,expect_mul]
  refine avg_le fun x => ?_
  by_cases h : agrees H (T u) t (C u) x ∧ agrees H (T v) t (C v) x ∧
      agrees H (T (u+v)) t (C (u+v)) x
  · rw [bit_true h,one_mul]
    let R := fun z => T z x - predict (C z) x
    have hr (z) : Multi (R z) := (hT z x).sub (multi_predict _ _)
    have h₂ := bias_sum_le (hr u) (hr v) ht.le h.1.2 h.2.1.2
    have h₃ := bias_diff_le (show Multi (R u + R v) from (hr u).add (hr v))
      (hr (u+v)) (by positivity) h₂ h.2.2.2
    have he : R u + R v - R (u+v) = fun z => -fitted A M x z := by
      funext z
      simp only [R, hadd, Pi.add_apply, Pi.sub_apply, predict, fitted, A, M, triangle]
      abel
    rw [he, biasF_neg] at h₃
    rw [sq]
    exact h₃
  · rw [bit_false h,zero_mul]
    exact biasF_nn _

def compatible (H : Finset (Vec p n)) (T : Table p n d)
    (L : Form p n (d+1)) (t : ℝ) : Prop :=
  ∃ P : Candidate p n d,
    t ≤ score H T P.val.1 P.val.2 ∧ t ≤ biasF (P.val.2 - L)

end BGFixed

end

/-! Removing the constant predictor by matching a pair of labels. -/
noncomputable section
namespace BGFixed
open Finset
open scoped Classical BigOperators

variable {p n d : ℕ} [Fact p.Prime]

def residual (T : Table p n d) (L : Form p n (d+1)) (x y : Vec p n) :=
  T x - T y - (sl L x - sl L y)

def paired (H : Finset (Vec p n)) (T : Table p n d) (L : Form p n (d+1)) : ℝ :=
  𝔼 x, 𝔼 y, bit (x ∈ H) * bit (y ∈ H) * biasF (residual T L x y)

lemma paired_nn (H : Finset (Vec p n)) (T : Table p n d) (L : Form p n (d+1)) :
    0 ≤ paired H T L :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (bit_nn _) (bit_nn _)) (biasF_nn _)

lemma residual_multi {T : Table p n d} (hT : ∀ x, Multi (T x))
    {L : Form p n (d+1)} (hL : Multi L) (x y : Vec p n) : Multi (residual T L x y) :=
  ((hT _).sub (hT _)).sub ((hL.slice _).sub (hL.slice _))

lemma residual_le {T : Table p n d} (hT : ∀ x, Multi (T x))
    {L : Form p n (d+1)} (hL : Multi L) (P : Candidate p n d) (x y : Vec p n) :
    biasF (T x - predict P x) * biasF (T y - predict P y) *
      biasF (sl (P.val.2 - L) x - sl (P.val.2 - L) y) ≤ biasF (residual T L x y) := by
  let R := fun z => T z - predict P z
  let M := P.val.2 - L
  have hr (z) : Multi (R z) := (hT _).sub (multi_predict P z)
  have hm : Multi M := P.property.2.sub hL
  have he : residual T L x y = (R x - R y) + (sl M x - sl M y) := by
    funext z
    simp only [residual, R, sl, M, predict, fitted, Pi.sub_apply, Pi.add_apply]
    abel
  rw [he]
  exact bias_sum_le (show Multi (R x - R y) from (hr _).sub (hr _))
    (show Multi (sl M x - sl M y) from (hm.slice x).sub (hm.slice y))
    (mul_nonneg (biasF_nn _) (biasF_nn _)) (biasF_sub (hr _) (hr _)) le_rfl

lemma paired_lb (hd : 0 < d) {H : Finset (Vec p n)} {T : Table p n d}
    (hT : ∀ x, Multi (T x)) {L : Form p n (d+1)} (hL : Multi L)
    {t : ℝ} (ht : 0 < t) (h : compatible H T L t) : t^3 ≤ paired H T L := by
  obtain ⟨P,hsc,hb⟩ := h
  let w := fun x => bit (x ∈ H) * biasF (T x - predict P x)
  have hw : t ≤ 𝔼 x, w x := by
    refine hsc.trans (avg_le fun x => le_of_eq ?_)
    by_cases hx : x ∈ H <;> simp [w, hx, predict, Pi.sub_def]
  have hm : Multi (P.val.2 - L) := P.property.2.sub hL
  rw [pow_succ]
  refine (mul_le_mul (pow_le_pow_left₀ ht.le hw 2) hb ht.le (sq_nonneg _)).trans
    ((kernel_lower hd hm w).trans (avg_le fun x => avg_le fun y => ?_))
  have hl := mul_le_mul_of_nonneg_left (residual_le hT hL P x y)
    (mul_nonneg (bit_nn (x ∈ H)) (bit_nn (y ∈ H)))
  refine le_trans (le_of_eq ?_) hl
  change w x * w y * biasF (sl (P.val.2 - L) x - sl (P.val.2 - L) y) = _
  unfold w
  ring

end BGFixed

end

/-! Recovering an affine fit from a lower bound on the pair score. -/
noncomputable section
namespace BGFixed
open Finset
open scoped Classical BigOperators

variable {p n d : ℕ} [Fact p.Prime]

def uncut (F : Table p n d) : Form p n (d+1) := fun z => F (z 0) (Fin.tail z)

omit [Fact p.Prime] in
@[simp] lemma uncut_cons (F : Table p n d) (u : Vec p n) (z : Tup d (Vec p n)) :
    uncut F (Fin.cons u z) = F u z := by simp [uncut]

lemma multi_uncut {F : Table p n d} (h : ∀ u, Multi (F u))
    (ha : ∀ u v, F (u+v) = F u + F v) : Multi (uncut F) := by
  apply multi_cons
  · intro z a b
    simp only [uncut_cons,ha,Pi.add_apply]
  · intro u
    simp only [uncut_cons]
    exact h u

lemma score_of_paired (H : Finset (Vec p n)) {T : Table p n d}
    (hT : ∀ x, Multi (T x)) {M : Form p n (d+1)} (hm : Multi M) :
    ∃ A : Form p n d, Multi A ∧ paired H T M ≤ score H T A M := by
  unfold paired
  rw [expect_comm]
  obtain ⟨y,_,hy⟩ := exists_le_of_le_expect univ_nonempty (le_refl
    (𝔼 y, 𝔼 x, bit (x ∈ H) * bit (y ∈ H) * biasF (residual T M x y)))
  refine ⟨T y - sl M y, (hT y).sub (hm.slice y), hy.trans (avg_le fun x => ?_)⟩
  have he : (fun z => T x z - fitted (T y - sl M y) M x z) = residual T M x y := by
    funext z
    simp only [residual, fitted, Pi.sub_apply, sl]
    abel
  rw [he]
  by_cases hx : x ∈ H
  · rw [bit_true hx,one_mul,ite_eq_left hx]
    exact mul_le_of_le_one_left (biasF_nn _) (bit_le _)
  · simp [hx]

end BGFixed

end

/-! Analytic rank and its comparison with bias. -/
noncomputable section
namespace BGFixed
open Finset
open scoped Classical BigOperators

variable {p n d : ℕ} [Fact p.Prime]

lemma p_gt_one (p : ℕ) [Fact p.Prime] : 1 < (p:ℝ) :=
  by exact_mod_cast (Fact.out : p.Prime).one_lt

lemma bias_pos (hd : 2 ≤ d) {T : Form p n d} (hT : Multi T) : 0 < biasF T := by
  obtain ⟨m,rfl⟩ : ∃ m, d = m+2 := ⟨d-2, by omega⟩
  rw [biasF_count hT,Fintype.expect_eq_sum_div_card]
  refine div_pos (sum_pos' (fun _ _ => by split <;> norm_num) ?_) (by positivity)
  refine ⟨0,mem_univ _,?_⟩
  rw [ite_eq_left (show ∀ h, T (Fin.cons h (0 : Tup (m+1) (Vec p n))) = 0 from
    fun h => hT.zero_slot _ (Fin.succ 0) (by simp))]
  norm_num

def ar (T : Form p n d) := -Real.logb (p:ℝ) (biasF T)

lemma ar_nn (T : Form p n d) : 0 ≤ ar T :=
  neg_nonneg.mpr (Real.logb_nonpos (p_gt_one p) (biasF_nn _) (biasF_le_one _))

lemma ar_le_iff (hd : 2 ≤ d) {T : Form p n d} (hT : Multi T) {t : ℝ} (ht : 0 < t) :
    ar T ≤ -Real.logb (p:ℝ) t ↔ t ≤ biasF T := by
  rw [ar, neg_le_neg_iff, Real.logb_le_logb (p_gt_one _) ht (bias_pos hd hT)]

lemma ar_add (hd : 2 ≤ d) {T S : Form p n d} (hT : Multi T) (hS : Multi S) :
    ar (T+S) ≤ ar T + ar S := by
  have h := bias_pos hd hT
  have g := bias_pos hd hS
  have he := (ar_le_iff hd (show Multi (T+S) from hT.add hS) (mul_pos h g)).mpr
    (biasF_add hT hS)
  rw [Real.logb_mul h.ne' g.ne',neg_add] at he
  exact he

lemma ar_sub (hd : 2 ≤ d) {T S : Form p n d} (hT : Multi T) (hS : Multi S) :
    ar (T-S) ≤ ar T + ar S := by
  have h := bias_pos hd hT
  have g := bias_pos hd hS
  have he := (ar_le_iff hd (show Multi (T-S) from hT.sub hS) (mul_pos h g)).mpr
    (biasF_sub hT hS)
  rw [Real.logb_mul h.ne' g.ne',neg_add] at he
  exact he

end BGFixed

end

/-! The analytic rank of a bilinear form is its matrix rank. -/
noncomputable section
namespace BGFixed
open Finset PFRLogM.Inverse
open scoped Classical BigOperators

abbrev Mat (p n : ℕ) := Matrix (Fin n) (Fin n) (ZMod p)

variable {p n : ℕ} [Fact p.Prime]

def mform (A : Mat p n) (z : Tup 2 (Vec p n)) := dot (A.mulVec (z 1)) (z 0)

lemma mform_multi (A : Mat p n) : Multi (mform A) := by
  apply multi_cons
  · intro z a b
    exact dot_add' (A.mulVec (z 0)) a b
  · intro a
    apply multi_cons
    · intro z x y
      change dot (A.mulVec (x+y)) a = dot (A.mulVec x) a + dot (A.mulVec y) a
      rw [Matrix.mulVec_add,dot_add]
    · intro x z i
      exact Fin.elim0 i

lemma mform_repr {T : Form p n 2} (hT : Multi T) : ∃ A : Mat p n, T = mform A := by
  let z : Tup 0 (Vec p n) := 0
  obtain ⟨M,hM⟩ := bilinear_repr (fun x y => T (Fin.cons y (Fin.cons x z)))
    (fun a b y => (hT.slice y).head z a b) (fun x => hT.head (Fin.cons x z))
  refine ⟨LinearMap.toMatrix' M,?_⟩
  funext w
  have he : Fin.cons (w 0) (Fin.cons (w 1) z) = w := by
    funext i
    fin_cases i <;> rfl
  refine (congrArg T he.symm).trans ((hM (w 1) (w 0)).symm.trans ?_)
  exact congrArg (fun v => dot v (w 0)) (LinearMap.congr_fun
    (Matrix.toLin'_toMatrix' M).symm (w 1))

lemma mform_add (A B : Mat p n) : mform (A+B) = mform A + mform B := by
  funext w
  simp only [mform,Pi.add_apply,Matrix.add_mulVec,dot_add]

lemma mform_sub (A B : Mat p n) : mform (A-B) = mform A - mform B := by
  funext w
  simp only [mform,Pi.sub_apply,Matrix.sub_mulVec,dot_sub]

lemma mform_bias (A : Mat p n) : biasF (mform A) = (p:ℝ)^(-(A.rank:ℝ)) := by
  have he : biasF (mform A) = vol (LinearMap.ker A.mulVecLin) := by
    rw [biasF_count (mform_multi A),avg_cons,vol]
    refine avg_ext fun y => ?_
    have eq : ∀ z : Tup 0 (Vec p n), (∀ x : Vec p n,
        mform A (Fin.cons x (Fin.cons y z)) = 0) ↔ y ∈ LinearMap.ker A.mulVecLin := by
      intro z
      change (∀ x, dot (A.mulVec y) x = 0) ↔ A.mulVec y = 0
      constructor
      · intro h
        funext i
        simpa [dot,Pi.single_apply] using h (Pi.single i 1)
      · intro h x
        simp [h,dot]
    simp only [eq,Fintype.expect_const]
  have hk : A.rank + Module.finrank (ZMod p) (LinearMap.ker A.mulVecLin) = n := by
    simpa [Matrix.rank] using LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [he,vol_card,Module.card_eq_pow_finrank (K := ZMod p),ZMod.card,Nat.cast_pow,
    Real.rpow_neg hp.le,Real.rpow_natCast,div_eq_iff (by positivity),
    ← div_eq_inv_mul,eq_div_iff (by positivity),← pow_add,Nat.add_comm,hk]

lemma ar_mform (A : Mat p n) : ar (mform A) = (A.rank:ℝ) := by
  have hp := p_gt_one p
  rw [ar,mform_bias,Real.logb_rpow (zero_lt_one.trans hp) hp.ne',neg_neg]

end BGFixed

end
