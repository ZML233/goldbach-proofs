import Mathlib
import Conjectures.Goldbach.MultiplicativeLargeSieve

/- Schur multiplication gives a positive matrix of squared moduli. Compare
two translates of a long interval against a short interval in this form.
For the short interval the ordinary multiplicative large sieve applies
to the m-th power. The von Mangoldt divisor identity controls its coefficients
pointwise, including repetitions and all prime powers. The zero-length short
interval also covers moment orders larger than the logarithm of the level. -/

section
open Finset
noncomputable section
namespace AW
def tent (j n : ℕ) := max 0 (1 - 2 * |Real.log n - (j : ℝ)/2|)
def a (t : ℝ) (j n : ℕ) :=
  Complex.exp (((-t * Real.log n : ℝ) : ℂ) * Complex.I) *
    (ArithmeticFunction.vonMangoldt n : ℂ) * (tent j n : ℂ) / (Real.sqrt n : ℂ)
def H (t : ℝ) (q : ℕ) := Real.log ((q : ℝ) * (5 + |t|))
def S (M : ℕ) (t : ℝ) (r : ℕ) (χ : DirichletCharacter ℂ (r+1)) (j : ℕ) :=
  ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod (r+1)) * a t j n
def Psd (J : ℕ) (D : ℝ) (z : ℕ → ℂ) :=
    ∀ c : Fin (2*J+1) → ℂ,
        (∑ i, ∑ j ∈ (Finset.univ.filter (fun j : Fin (2*J+1) => i < j)),
          (star (c i) * c j * z (j.val - i.val)).re) ≤ (D/2) * ∑ i, ‖c i‖^2
def mass (z : ℕ → ℂ) (k : ℕ) := ∑ j ∈ Icc 1 k, ‖z j‖^2
end AW
end
end

section
noncomputable section
namespace AW
open Finset
open scoped Classical

def W (r : ℕ) := ((r:ℝ)+1) / ((r+1).totient : ℝ)
lemma w_nn (r : ℕ) : 0 ≤ W r := by unfold W; positivity
lemma cnt (r : ℕ) :
    W r * (Fintype.card (DirichletCharacter ℂ (r+1)) : ℝ) = (r:ℝ) + 1 := by
  have hp : (0:ℝ) < ((r+1).totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.succ_pos r)
  rw [W, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, div_mul_cancel₀ _ hp.ne']

def Mean (Q : ℕ) (f : ∀ r : ℕ, DirichletCharacter ℂ (r+1) → ℝ) :=
  ∑ r ∈ range Q, W r * ∑ χ, if 2 ≤ r ∧ χ.IsPrimitive then f r χ else 0

lemma mean_mono {Q : ℕ} {f g : ∀ r : ℕ, DirichletCharacter ℂ (r+1) → ℝ}
    (h : ∀ r < Q, 2 ≤ r → ∀ χ, χ.IsPrimitive → f r χ ≤ g r χ) :
    Mean Q f ≤ Mean Q g := by
  refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ => ?_) (w_nn _)
  split
  · rename_i hb
    exact h r (mem_range.mp hr) hb.1 χ hb.2
  · exact le_rfl

lemma mean_add (Q : ℕ) (f g : ∀ r : ℕ, DirichletCharacter ℂ (r+1) → ℝ) :
    Mean Q (fun r χ => f r χ + g r χ) = Mean Q f + Mean Q g := by
  simp only [Mean, ← sum_add_distrib, ← mul_add]
  refine sum_congr rfl fun r _ => ?_
  congr 1
  exact sum_congr rfl fun χ _ => by split <;> simp

lemma mean_mul (Q : ℕ) (f : ∀ r : ℕ, DirichletCharacter ℂ (r+1) → ℝ) (d : ℝ) :
    Mean Q (fun r χ => d * f r χ) = d * Mean Q f := by
  rw [Mean,Mean,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_left_comm d]
  conv_rhs => rw [mul_sum]
  congr 1
  exact sum_congr rfl fun χ _ => by simp [mul_ite]

lemma mean_const (Q : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    Mean Q (fun _ _ => d) ≤ (Q:ℝ)^2*d := by
  have he : (Q:ℝ)^2 * d = ∑ _r ∈ range Q, (Q:ℝ) * d := by
    rw [sum_const,card_range,nsmul_eq_mul,sq,mul_assoc]
  rw [he]
  refine sum_le_sum fun r hr => ?_
  have hq := mem_range.mp hr
  calc
    _ ≤ W r * ∑ _χ : DirichletCharacter ℂ (r+1), d :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ => by split <;> simp [hd]) (w_nn _)
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,cnt]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show r+1 ≤ Q from hq)) hd

lemma mean_sum (Q k : ℕ) (f : ∀ (_j r : ℕ), DirichletCharacter ℂ (r+1) → ℝ) :
    Mean Q (fun r χ => ∑ j ∈ Icc 1 k, f j r χ) = ∑ j ∈ Icc 1 k, Mean Q (f j) := by
  unfold Mean
  rw [sum_comm (s := Icc 1 k)]
  refine sum_congr rfl fun r _ => ?_
  rw [← mul_sum, sum_comm (s := Icc 1 k)]
  congr 1
  exact sum_congr rfl fun χ _ => by split <;> simp_all only [sum_const_zero]
end AW
end
end

section
noncomputable section
namespace AW
open Finset
open scoped Classical

def Power := ∀ (Q M m j : ℕ) (t : ℝ), 2 ≤ Q → 1 ≤ m → (m:ℝ)*(j+1) ≤ Real.log Q →
    ∃ c : ℕ → ℂ, (∀ (r : ℕ) (χ : DirichletCharacter ℂ (r+1)),
      (S M t r χ j)^m = ∑ n ∈ Icc 1 Q, c n * χ (n : ZMod (r+1))) ∧
      (∑ n ∈ Icc 1 Q, ‖c n‖^2) ≤ (100 * Real.log Q)^m

def Convex := ∀ (k m : ℕ) (z : ℕ → ℂ), 1 ≤ m →
    (mass z k)^m ≤ (k:ℝ)^(m-1) * ∑ j ∈ Icc 1 k, ‖z j ^ m‖^2

lemma small_pow (hc : Power) (t : ℝ) {Q m j : ℕ} (M : ℕ)
    (hQ : 2 ≤ Q) (hm : 1 ≤ m) (hcut : (m:ℝ)*(j+1) ≤ Real.log Q) :
    Mean Q (fun r χ => ‖(S M t r χ j)^m‖^2) ≤
      5*(Q:ℝ)^2 * (100*Real.log Q)^m := by
  classical
  obtain ⟨c,hc',hL⟩ := hc Q M m j t hQ hm hcut
  have h := Conjectures.Goldbach.MultiplicativeLargeSieve 1 Q Q c
  have hi : Ico 1 (1+Q) = Icc 1 Q := by ext n; simp only [mem_Ico,mem_Icc]; omega
  rw [hi] at h
  have hq : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  refine le_trans ?_ (h.trans (mul_le_mul ?_ hL (by positivity) (by positivity)))
  · refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ => ?_) (w_nn _)
    change (if 2 ≤ r ∧ χ.IsPrimitive then ‖S M t r χ j ^ m‖^2 else 0) ≤ _
    rw [hc' r χ]
    by_cases hp : χ.IsPrimitive
    · by_cases hr' : 2 ≤ r <;> simp [hr',hp]
    · simp [hp]
  · nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (Nat.cast_nonneg (α:=ℝ) Q)]

lemma short (hc : Power) (hp : Convex) (t : ℝ) {Q m k : ℕ} (M : ℕ)
    (hQ : 2 ≤ Q) (hm : 1 ≤ m)
    (hcut : k ≠ 0 → (m:ℝ)*(k+1) ≤ Real.log Q) :
    Mean Q (fun r χ => (mass (S M t r χ) k)^m) ≤
      5*(Q:ℝ)^2 * (100*(H t Q)^2)^m := by
  let a := (k:ℝ)^(m-1)
  let f (j r : ℕ) (χ : DirichletCharacter ℂ (r+1)) := ‖(S M t r χ j)^m‖^2
  have ha : 0 ≤ a := by unfold a;positivity
  have hq : 0 < (Q:ℝ) := by positivity
  have hh : Real.log Q ≤ H t Q := Real.log_le_log hq
    (le_mul_of_one_le_right hq.le (by linarith [abs_nonneg t]))
  have hk : (k:ℝ) ≤ Real.log Q := by
    by_cases hk : k = 0
    · simpa [hk] using Real.log_natCast_nonneg Q
    exact le_trans (by linarith : (k:ℝ) ≤ (k:ℝ)+1)
      ((le_mul_of_one_le_left (by positivity) (by exact_mod_cast hm)).trans (hcut hk))
  have hkn := Nat.cast_nonneg (α:=ℝ) k
  have hl := hkn.trans hk
  calc
    _ ≤ Mean Q (fun r χ => a * ∑ j ∈ Icc 1 k, f j r χ) :=
      mean_mono fun r _ _ χ _ => hp k m _ hm
    _ = a * ∑ j ∈ Icc 1 k, Mean Q (f j) := by
      rw [mean_mul, mean_sum Q k f]
    _ ≤ a * ∑ _j ∈ Icc 1 k, 5*(Q:ℝ)^2 * (100*Real.log Q)^m := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => small_pow hc t M hQ hm ?_) ha
      obtain ⟨h1,h2⟩ := mem_Icc.mp hj
      exact (mul_le_mul_of_nonneg_left (by gcongr) (Nat.cast_nonneg (α:=ℝ) m)).trans (hcut (by omega))
    _ = 5*(Q:ℝ)^2 * (100*((k:ℝ)*Real.log Q))^m := by
      have he : a * k = (k:ℝ)^m := by
        unfold a;rw [← pow_succ, Nat.sub_add_cancel hm]
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,← mul_assoc,he,mul_pow,mul_pow]
      ring
    _ ≤ _ := by
      have he : (k:ℝ)*Real.log Q ≤ (H t Q)^2 := by
        rw [sq]
        exact mul_le_mul (hk.trans hh) hh hl (hl.trans hh)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left he (by norm_num)) _) (by positivity)
end AW
end
end

section
open Finset
noncomputable section
namespace AW
open scoped Classical
def Bound (C : ℝ) := ∀ (J k : ℕ) (D : ℝ) (z : ℕ → ℂ), 1 ≤ J → k ≤ J →
  Psd J D z → mass z J ≤ C * ((J:ℝ)/(k+1)) * (D^2 + mass z k)
def Scale (Q J m : ℕ) := 1 + (m:ℝ)*J/Real.log Q
lemma scale_nn (Q J m : ℕ) : 0 ≤ Scale Q J m := by
  have := Real.log_natCast_nonneg Q
  unfold Scale;positivity
lemma bigH (t : ℝ) {q : ℕ} (hq : 2 ≤ q) : 1 ≤ H t q := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hh := Real.log_le_log (by norm_num : (0:ℝ) < 2^2)
    (show (2:ℝ)^2 ≤ q * (5 + |t|) by nlinarith [abs_nonneg t])
  rw [Real.log_pow] at hh
  norm_num at hh
  unfold H
  linarith [Real.log_two_gt_d9]
lemma Hupper {Q r : ℕ} (t : ℝ) (hr : r < Q) (hr' : 2 ≤ r) :
    (H t (r+1)+32)^2 ≤ 1100 * (H t Q)^2 := by
  have hl := bigH t (show 2 ≤ r+1 by omega)
  have hm : H t (r+1) ≤ H t Q :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show r+1 ≤ Q by omega)) (by positivity))
  have h : 0 ≤ H t (r+1)+32 := by linarith
  have ha := pow_le_pow_left₀ h (show H t (r+1)+32 ≤ 33 * H t Q by linarith) 2
  nlinarith [sq_nonneg (H t Q)]

lemma plus_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) :
    (x+y)^m ≤ 2^m * (x^m+y^m) := by
  calc
    _ ≤ (2*max x y)^m := pow_le_pow_left₀ (by positivity) (by
      linarith [le_max_left x y,le_max_right x y]) _
    _ ≤ _ := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total x y with h|h
      · rw [max_eq_right h];exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h];exact le_add_of_nonneg_right (by positivity)

lemma one_long {C : ℝ} (hc : 1 ≤ C) (hb : Bound C) {Q J m k r : ℕ}
    (hj : 1 ≤ J) (hk : k ≤ J) (hr : r < Q) (hr' : 2 ≤ r) (t : ℝ)
    (hs : (J:ℝ)/(k+1) ≤ 2*Scale Q J m) (z : ℕ → ℂ)
    (hp : Psd J (H t (r+1)+32) z) :
    (mass z J)^m ≤ (C * (2 * Scale Q J m))^m * (2^m *
      ((1100*(H t Q)^2)^m + (mass z k)^m)) := by
  have hac : 0 ≤ C := by linarith
  have hz (i : ℕ) : 0 ≤ mass z i := sum_nonneg fun _ _ => sq_nonneg _
  have hw := scale_nn Q J m
  calc
    _ ≤ (C * (2 * Scale Q J m) * (1100*(H t Q)^2 + mass z k))^m := by
      refine pow_le_pow_left₀ (hz _) ((hb J k _ _ hj hk hp).trans ?_) _
      exact mul_le_mul (mul_le_mul_of_nonneg_left hs hac)
        (add_le_add (Hupper t hr hr') le_rfl) (add_nonneg (sq_nonneg _) (hz _)) (by positivity)
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (plus_pow (by positivity) (hz _) _) (by positivity)

lemma total_long {C : ℝ} (hc : 1 ≤ C) (hb : Bound C) (hpw : Power) (hcv : Convex)
    {Q J m k : ℕ} (M : ℕ) (t : ℝ)
    (hq : 2 ≤ Q) (hj : 1 ≤ J) (hm : 1 ≤ m) (hk : k ≤ J)
    (hcut : k ≠ 0 → (m:ℝ)*(k+1) ≤ Real.log Q)
    (hs : (J:ℝ)/(k+1) ≤ 2*Scale Q J m)
    (hp : ∀ r < Q, 2 ≤ r → ∀ χ : DirichletCharacter ℂ (r+1), χ.IsPrimitive →
      Psd J (H t (r+1)+32) (S M t r χ)) :
    Mean Q (fun r χ => (mass (S M t r χ) J)^m) ≤
      (Q:ℝ)^2 * ((26400*C) * Scale Q J m * (H t Q)^2)^m := by
  have hc' : 0 < C := by linarith
  have hw := scale_nn Q J m
  let x := 1100*(H t Q)^2
  have hx : 0 ≤ x := by unfold x;positivity
  let a := C * (2 * Scale Q J m)
  have ha : 0 ≤ a := by unfold a; positivity
  let f := fun r χ => (mass (S M t r χ) k)^m
  have hb0 : Mean Q f ≤ 5*(Q:ℝ)^2 * x^m := by
    refine (short hpw hcv t M hq hm hcut).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) _) (by positivity)
  calc
    _ ≤ Mean Q (fun r χ => a^m * (2^m * (x^m + f r χ))) :=
      mean_mono fun r hr hr' χ h => one_long hc hb hj hk hr hr' t hs _ (hp r hr hr' χ h)
    _ = a^m * (2^m * (Mean Q (fun _ _ => x^m) + Mean Q f)) := by
      rw [mean_mul,mean_mul,mean_add Q (fun _ _ => x^m) f]
    _ ≤ a^m * (2^m * ((Q:ℝ)^2 * x^m + 5*(Q:ℝ)^2 * x^m)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add (mean_const Q (by positivity)) hb0) (by positivity)) (by positivity)
    _ = (Q:ℝ)^2 * (6 * (a * 2 * x)^m) := by rw [mul_pow (a*2) x,mul_pow a 2];ring
    _ ≤ (Q:ℝ)^2 * (6 * (a * 2 * x))^m := by
      rw [mul_pow 6]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 6) (by omega))
          (by positivity)) (by positivity)
    _ = _ := by unfold a x;congr 2;ring
end AW
end
end

section
noncomputable section
namespace AW
open Matrix Finset
open scoped ComplexOrder ComplexConjugate

def phi (D : ℝ) (z : ℕ → ℂ) (d : ℕ) : ℝ := if d = 0 then D^2 else ‖z d‖^2

lemma phi_nn (D : ℝ) (z : ℕ → ℂ) (d : ℕ) : 0 ≤ phi D z d := by
  unfold phi
  split <;> positivity

private def A (J : ℕ) (D : ℝ) (z : ℕ → ℂ) : Matrix (Fin (2*J+1)) (Fin (2*J+1)) ℂ :=
  Matrix.of fun i j => if i = j then (D:ℂ) else if i < j then -z (j.val-i.val)
                       else -conj (z (i.val-j.val))

private lemma posA {J : ℕ} {D : ℝ} {z : ℕ → ℂ} (hp : Psd J D z) :
    (A J D z).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · unfold Matrix.IsHermitian
    ext i j
    rcases lt_trichotomy i j with h | h | h
    · simp [A,h,h.ne,h.ne',h.not_gt]
    · subst j; simp [A]
    · simp [A,h,h.ne,h.ne',h.not_gt]
  intro c
  let U (i j : Fin (2*J+1)) := if i < j then star (c i) * c j * z (j.val-i.val) else 0
  have eq (i j : Fin (2*J+1)) :
      star (c i) * (A J D z i j * c j) =
        (if i = j then ((D * ‖c i‖^2:ℝ):ℂ) else 0) - (U i j + conj (U j i)) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [A,U,h,h.ne,h.not_gt]; ring
    · subst j
      simp [A,U]
      rw [← Complex.conj_mul']
      ring
    · simp [A,U,h,h.ne',h.not_gt]; ring
  have ub : (∑ i, ∑ j, U i j).re ≤ D/2 * ∑ i, ‖c i‖^2 := by
    simpa only [U,Complex.re_sum,apply_ite Complex.re,Complex.zero_re,sum_filter] using hp c
  have he : star c ⬝ᵥ ((A J D z) *ᵥ c) =
      ((D * (∑ i, ‖c i‖^2) - 2 * (∑ i, ∑ j, U i j).re : ℝ) : ℂ) := by
    simp only [dotProduct,mulVec,Pi.star_apply,mul_sum,eq,sum_sub_distrib,sum_add_distrib]
    rw [sum_comm (f := fun i j => conj (U j i))]
    simp only [← map_sum,Complex.add_conj]
    simp [mul_sum]
  rw [he,Complex.nonneg_iff]
  simp only [Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨by linarith only [ub],trivial⟩

theorem schur {J : ℕ} {D : ℝ} {z : ℕ → ℂ} (hp : Psd J D z) :
    (Matrix.of fun i j : Fin (2*J+1) => (phi D z (Nat.dist i.val j.val):ℂ)).PosSemidef := by
  have h := posA hp
  convert h.hadamard h.transpose using 1
  ext i j
  rcases lt_trichotomy i j with h | h | h
  · have hi : i.val < j.val := h
    simp [A,phi,h,h.ne,h.ne',h.not_gt,Nat.dist_eq_sub_of_le hi.le,
      (show j.val-i.val ≠ 0 by omega),Complex.mul_conj']
  · subst j; simp [A,phi,sq]
  · have hi : j.val < i.val := h
    rw [Matrix.of_apply,Nat.dist_comm]
    simp [A,phi,h,h.ne,h.ne',h.not_gt,Nat.dist_eq_sub_of_le hi.le,
      (show i.val-j.val ≠ 0 by omega),Complex.conj_mul']
end AW
end
end

section
noncomputable section
namespace AW
open Matrix Finset
open scoped ComplexOrder ComplexConjugate

def rect (D : ℝ) (z : ℕ → ℂ) (s t b : ℕ) :=
  ∑ i ∈ range (s+1), ∑ j ∈ range (t+1), phi D z (Nat.dist i (b+j))

private lemma schur_sum {J : ℕ} {D : ℝ} {z : ℕ → ℂ} (hp : Psd J D z)
    {ι : Type} [Fintype ι] (f : ι → ℕ) (hf : ∀ i, f i ≤ 2*J) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * phi D z (Nat.dist (f i) (f j)) := by
  let g : ι → Fin (2*J+1) := fun i => ⟨f i,Nat.lt_succ_of_le (hf i)⟩
  have h := ((schur hp).submatrix g).dotProduct_mulVec_nonneg (fun i => (c i:ℂ))
  have e : (star (fun i => (c i:ℂ)) ⬝ᵥ
      ((Matrix.of (fun i j : Fin (2*J+1) => (phi D z (Nat.dist i.val j.val):ℂ))).submatrix g g
        *ᵥ (fun i => (c i:ℂ)))) =
        ((∑ i, ∑ j, c i * c j * phi D z (Nat.dist (f i) (f j)) : ℝ):ℂ) := by
    simp [dotProduct,mulVec,g,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [e,Complex.nonneg_iff] at h
  exact h.1

private lemma rr (D : ℝ) (z : ℕ → ℂ) (s t b : ℕ) :
    (∑ i : Fin (s+1), ∑ j : Fin (t+1), phi D z (Nat.dist i.val (b+j.val))) =
      rect D z s t b := by
  unfold rect
  exact (Fin.sum_univ_eq_sum_range
      (fun i => ∑ j : Fin (t+1), phi D z (Nat.dist i (b+j.val))) (s+1)).trans
    (sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range
      (fun j => phi D z (Nat.dist i (b+j))) (t+1))

lemma rect_bound {J k b : ℕ} {D : ℝ} {z : ℕ → ℂ} (hp : Psd J D z)
    (hk : k ≤ J) (hb : b ≤ J) (a : ℝ) :
    2*a * rect D z k J b ≤ a^2 * rect D z k k 0 + rect D z J J 0 := by
  let f : Fin (k+1) ⊕ Fin (J+1) → ℕ := Sum.elim (fun i => i.val) (fun j => b+j.val)
  have hf : ∀ i, f i ≤ 2*J := by
    rintro (i|j) <;> simp only [f,Sum.elim_inl,Sum.elim_inr] <;> omega
  have h := schur_sum hp f hf (Sum.elim (fun _ => a) (fun _ => -1))
  simp only [Fintype.sum_sum_type,f,Sum.elim_inl,Sum.elim_inr,
    Nat.dist_add_add_left,sum_add_distrib,← mul_sum] at h
  have hsym : (∑ j : Fin (J+1), ∑ i : Fin (k+1), phi D z (Nat.dist (b+j.val) i.val)) =
      rect D z k J b := by
    rw [sum_comm,← rr]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg _ (Nat.dist_comm _ _)
  have h0 (s : ℕ) : (∑ i : Fin (s+1), ∑ j : Fin (s+1), phi D z (Nat.dist i.val j.val)) =
      rect D z s s 0 := by simpa only [zero_add] using rr D z s s 0
  rw [hsym,rr,h0,h0] at h
  linarith only [h]
end AW
end
end

section
noncomputable section
namespace AW
open Finset

private lemma inj_dist {s i : ℕ} {A : Finset ℕ} (hi : i ≤ s)
    (ha : A ⊆ range (s+1)) (hd : Set.InjOn (Nat.dist i) (A : Set ℕ))
    (D : ℝ) (z : ℕ → ℂ) :
    (∑ j ∈ A, phi D z (Nat.dist i j)) ≤ D^2 + mass z s := by
  have hs : A.image (Nat.dist i) ⊆ insert 0 (Icc 1 s) := by
    intro j hj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
    have := mem_range.mp (ha hu)
    simp only [mem_insert,mem_Icc,Nat.dist]
    omega
  rw [← sum_image hd]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => phi_nn D z j)).trans_eq ?_
  rw [sum_insert (by simp)]
  congr 1
  · refine sum_congr rfl fun d hd => ?_
    rw [phi,ite_eq_right (by have := (mem_Icc.mp hd).1; omega)]

lemma rect_self (s : ℕ) (D : ℝ) (z : ℕ → ℂ) :
    rect D z s s 0 ≤ 2 * ((s:ℝ)+1) * (D^2 + mass z s) := by
  have hr (i : ℕ) (hi : i ∈ range (s+1)) :
      (∑ j ∈ range (s+1), phi D z (Nat.dist i (0+j))) ≤ 2 * (D^2 + mass z s) := by
    simp only [zero_add]
    rw [← sum_filter_add_sum_filter_not (range (s+1)) (fun j => j ≤ i),two_mul]
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    apply add_le_add
    · refine inj_dist hi' (filter_subset _ _) ?_ D z
      intro x hx y hy he
      have hx := (mem_filter.mp hx).2
      have hy := (mem_filter.mp hy).2
      unfold Nat.dist at he
      omega
    · refine inj_dist hi' (filter_subset _ _) ?_ D z
      intro x hx y hy he
      have hx := (mem_filter.mp hx).2
      have hy := (mem_filter.mp hy).2
      unfold Nat.dist at he
      omega
  refine (sum_le_sum hr).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

lemma rect_cross {J k : ℕ} (hk : k ≤ J) (D : ℝ) (z : ℕ → ℂ) :
    ((k:ℝ)+1) * mass z J ≤ rect D z k J 0 + rect D z k J J := by
  have hr (i : ℕ) (hi : i ∈ range (k+1)) :
      mass z J ≤ (∑ j ∈ range (J+1), phi D z (Nat.dist i (0+j))) +
        ∑ j ∈ range (J+1), phi D z (Nat.dist i (J+j)) := by
    have hs : (Icc 1 J).image (fun d => i+d) ⊆ range (J+(J+1)) := by
      intro j hj
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
      have := (mem_Icc.mp hd).2
      have := mem_range.mp hi
      exact mem_range.mpr (by omega)
    calc
      mass z J = ∑ j ∈ (Icc 1 J).image (fun d => i+d), phi D z (Nat.dist i j) := by
        rw [sum_image (by intro x hx y hy he; exact Nat.add_left_cancel he)]
        refine sum_congr rfl fun d hd => ?_
        rw [Nat.dist_eq_sub_of_le (by omega),Nat.add_sub_cancel_left,phi,
          ite_eq_right (by have := (mem_Icc.mp hd).1; omega)]
      _ ≤ ∑ j ∈ range (J+(J+1)), phi D z (Nat.dist i j) :=
        sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => phi_nn D z _)
      _ ≤ _ := by
        rw [sum_range_add]
        simp only [zero_add]
        exact add_le_add (sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          (fun _ _ _ => phi_nn D z _)) le_rfl
  have hh := sum_le_sum hr
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hh
  exact hh
end AW
end
end

section
noncomputable section
namespace AW
open Finset

private lemma end_bound (x y D s t : ℝ) (hx : 2 ≤ x) (hy : 0 < y) (hyx : y ≤ x)
    (ht : 0 ≤ t) (h : ∀ a : ℝ, 0 ≤ a →
      a * (y*s) ≤ a^2 * (2*y*(D^2+t)) + 2*x*(D^2+s)) :
    s ≤ 34 * ((x-1)/y) * (D^2+t) := by
  have hx' : 0 < x := by linarith
  let a := 4*x/y
  have he : a*y = 4*x := div_mul_cancel₀ _ hy.ne'
  have h1 : s ≤ 4*a*(D^2+t)+D^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*x by positivity)
    linear_combination h a (by unfold a; positivity) + (2*a*(D^2+t)-s) * he
  have h2 : D^2 ≤ x/y * (D^2+t) := by
    exact (le_add_of_nonneg_right ht).trans
      (le_mul_of_one_le_left (by positivity) (one_le_div hy |>.mpr hyx))
  calc
    s ≤ 4*a*(D^2+t) + x/y*(D^2+t) := h1.trans (add_le_add le_rfl h2)
    _ = (17*x)/y * (D^2+t) := by unfold a; ring
    _ ≤ (34*(x-1))/y * (D^2+t) := by
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hy.le)
        (by positivity)
    _ = _ := by ring

theorem psd_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ (J k : ℕ) (D : ℝ) (z : ℕ → ℂ),
    1 ≤ J → k ≤ J → Psd J D z →
    mass z J ≤ C * ((J:ℝ)/(k+1)) * (D^2 + mass z k) := by
  refine ⟨34,by norm_num,?_⟩
  intro J k D z hJ hk hp
  have hJ' : (2:ℝ) ≤ J + 1 := by exact_mod_cast (show 2 ≤ J+1 by omega)
  have hk' : (k:ℝ)+1 ≤ J+1 := by exact_mod_cast Nat.add_le_add_right hk 1
  have hh := end_bound ((J:ℝ)+1) ((k:ℝ)+1) D (mass z J) (mass z k) hJ'
    (by positivity) hk' (by unfold mass; positivity)
  rw [add_sub_cancel_right] at hh
  apply hh
  intro a ha
  have s := rect_self k D z
  have t := rect_self J D z
  have hu := add_le_add (mul_le_mul_of_nonneg_left s (sq_nonneg a)) t
  have hl := mul_le_mul_of_nonneg_left (rect_cross hk D z) ha
  have h0 := rect_bound hp hk (Nat.zero_le J) a
  have h1 := rect_bound hp hk (le_refl J) a
  linarith only [hu,hl,h0,h1]
end AW
end
end

section
namespace AW

theorem select_k (Q J m : ℕ) (hq : 2 ≤ Q) (hm : 1 ≤ m) :
    ∃ k : ℕ, k ≤ J ∧ (k ≠ 0 → (m:ℝ)*(k+1) ≤ Real.log Q) ∧
      (J:ℝ)/(k+1) ≤ 2*(1+(m:ℝ)*J/Real.log Q) := by
  have hq' : 1 < (Q:ℝ) := by exact_mod_cast (show 1 < Q by omega)
  have hl : 0 < Real.log Q := Real.log_pos hq'
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  let b := Real.log Q/(2*(m:ℝ))
  let k := min J ⌊b⌋₊
  have hb : 0 ≤ b := by unfold b; positivity
  have hk : (k:ℝ) ≤ b := (show (k:ℝ) ≤ ⌊b⌋₊ by exact_mod_cast (min_le_right J ⌊b⌋₊)).trans
    (Nat.floor_le hb)
  refine ⟨k,min_le_left _ _,?_,?_⟩
  · intro hn
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hmul := (le_div_iff₀ (by positivity : 0 < 2*(m:ℝ))).mp hk
    nlinarith [mul_le_mul_of_nonneg_left hk1 hp.le]
  · have hpos : 0 < (k:ℝ)+1 := by positivity
    by_cases h : J ≤ ⌊b⌋₊
    · have hkj : k = J := min_eq_left h
      have hle : (J:ℝ)/(k+1) ≤ 1 := (div_le_one hpos).mpr (by rw [hkj]; linarith)
      linarith [show (0:ℝ) ≤ (m:ℝ)*J/Real.log Q by positivity]
    · have hkb : b < (k:ℝ)+1 := by
        rw [show k = ⌊b⌋₊ from min_eq_right (le_of_not_ge h)]
        exact Nat.lt_floor_add_one b
      have hmul := (div_lt_iff₀ (by positivity : 0 < 2*(m:ℝ))).mp hkb
      have hle : (J:ℝ)/(k+1) ≤ (2*(m:ℝ)*J)/Real.log Q := by
        rw [div_le_div_iff₀ hpos hl]
        nlinarith only [mul_le_mul_of_nonneg_left hmul.le (Nat.cast_nonneg (α:=ℝ) J)]
      rw [mul_assoc, mul_div_assoc] at hle
      linarith

end AW
end

section
noncomputable section
namespace AW
open Finset Real ArithmeticFunction

lemma win_support {j n : ℕ} (hn : 1 ≤ n) (ht : 0 < tent j n) :
    exp ((j:ℝ)/2-1/2) ≤ n ∧ (n:ℝ) ≤ exp ((j:ℝ)/2+1/2) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h : |Real.log n - (j:ℝ)/2| < 1/2 := by
    unfold tent at ht
    rcases lt_max_iff.mp ht with h|h <;> linarith
  rw [← le_log_iff_exp_le hp,← log_le_iff_le_exp hp]
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  constructor <;> linarith

theorem log_mass (M j : ℕ) (t : ℝ) :
    (∑ n ∈ Icc 1 M, ‖a t j n‖ / Real.sqrt n) ≤ 100 := by
  let U := exp ((j:ℝ)/2+1/2)
  let V := exp ((j:ℝ)/2-1/2)
  let s := (Icc 1 M).filter fun n => 0 < tent j n
  have hu : 0 < U := exp_pos _
  have hv : 0 < V := exp_pos _
  have hvm (n : ℕ) : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
  have hs : s ⊆ Ioc 0 ⌊U⌋₊ := by
    intro n hn
    obtain ⟨hn,ht⟩ := mem_filter.mp hn
    have h1 := (mem_Icc.mp hn).1
    exact mem_Ioc.mpr ⟨h1, Nat.le_floor (win_support h1 ht).2⟩
  have hvu : U = V * exp 1 := by
    unfold U V
    rw [← exp_add]
    congr 1
    ring
  have hd : Chebyshev.psi U / V ≤ 100 := by
    apply (div_le_iff₀ hv).mpr
    apply (Chebyshev.psi_le_const_mul_self hu.le).trans
    rw [hvu, mul_left_comm, mul_comm 100]
    apply mul_le_mul_of_nonneg_left _ hv.le
    have h4 : Real.log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
    nlinarith [exp_one_lt_d9,exp_pos 1]
  calc
    _ = ∑ n ∈ s, ‖a t j n‖ / Real.sqrt n := by
      symm
      apply sum_subset (filter_subset _ _)
      intro n hn ht
      have hz : tent j n = 0 := le_antisymm
        (le_of_not_gt fun h => ht (mem_filter.mpr ⟨hn,h⟩)) (le_max_left _ _)
      simp [a,hz]
    _ ≤ ∑ n ∈ s, vonMangoldt n / V := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn,ht⟩ := mem_filter.mp hn
      have h1 := (mem_Icc.mp hn).1
      have hmin : V ≤ (n:ℝ) := (win_support h1 ht).1
      have hmax : tent j n ≤ 1 := max_le zero_le_one
        (sub_le_self _ (mul_nonneg (by norm_num) (abs_nonneg _)))
      rw [a,norm_div,norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,
        Complex.norm_real,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg (hvm n),Real.norm_of_nonneg ht.le,Real.norm_of_nonneg (sqrt_nonneg _),
        div_div,Real.mul_self_sqrt (Nat.cast_nonneg _)]
      exact div_le_div₀ (hvm n) (mul_le_of_le_one_right (hvm n) hmax) hv hmin
    _ ≤ Chebyshev.psi U / V := by
      rw [← sum_div]
      exact div_le_div_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => hvm n)) hv.le
    _ ≤ 100 := hd

theorem mass_pow (k m : ℕ) (z : ℕ → ℂ) (hm : 1 ≤ m) :
    (mass z k)^m ≤ (k:ℝ)^(m-1) * ∑ j ∈ Icc 1 k, ‖z j ^ m‖^2 := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (Icc 1 k)
    (f:=fun i => ‖z i‖^2) (show 1 ≤ (m:ℝ) by exact_mod_cast hm) (fun _ _ => sq_nonneg _)
  rw [← Nat.cast_one (R:=ℝ), ← Nat.cast_sub hm] at h
  simpa only [mass,Real.rpow_natCast,Nat.card_Icc,Nat.add_sub_cancel,norm_pow,
    ← pow_mul, mul_comm 2 m] using h

end AW
end
end

section
noncomputable section
namespace AW.Coeff
open Finset ArithmeticFunction

def step (M Q : ℕ) (a c : ℕ → ℂ) (n : ℕ) :=
  ∑ x ∈ Icc 1 M, ∑ y ∈ Icc 1 Q, if x*y=n then a x * c y else 0

lemma fiber {β : Type*} [AddCommMonoid β] (M Q : ℕ) (g : ℕ → ℕ → ℕ → β) :
    (∑ n ∈ Icc 1 Q, ∑ x ∈ Icc 1 M, ∑ y ∈ Icc 1 Q, if x*y=n then g x y n else 0) =
    ∑ x ∈ Icc 1 M, ∑ y ∈ Icc 1 Q, if x*y ∈ Icc 1 Q then g x y (x*y) else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [sum_ite_eq]

lemma step_total (M Q : ℕ) (a c : ℕ → ℂ) :
    (∑ n ∈ Icc 1 Q, ‖step M Q a c n‖ / Real.sqrt n) ≤
    (∑ x ∈ Icc 1 M, ‖a x‖ / Real.sqrt x) * (∑ y ∈ Icc 1 Q, ‖c y‖ / Real.sqrt y) := by
  let g (x y n : ℕ) := ‖a x * c y‖ / Real.sqrt n
  refine le_trans (b := ∑ n ∈ Icc 1 Q, ∑ x ∈ Icc 1 M, ∑ y ∈ Icc 1 Q,
    if x*y=n then g x y n else 0) ?_ ?_
  · refine sum_le_sum fun n _ => ?_
    unfold step
    refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (Real.sqrt_nonneg _)).trans ?_
    rw [sum_div]
    refine sum_le_sum fun x _ => ?_
    refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (Real.sqrt_nonneg _)).trans ?_
    rw [sum_div]
    refine sum_le_sum fun y _ => ?_
    split <;> simp [g]
  · rw [fiber, sum_mul_sum]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    split
    · unfold g
      rw [norm_mul, Nat.cast_mul, Real.sqrt_mul (by positivity), div_mul_div_comm]
    · positivity

lemma step_max {M Q n : ℕ} (a c : ℕ → ℂ) (hn : n ∈ Icc 1 Q) {D : ℝ} (hD : 0 ≤ D)
    (ha : ∀ x ∈ Icc 1 M, ‖a x‖ * Real.sqrt x ≤ vonMangoldt x)
    (hc : ∀ y ∈ Icc 1 Q, ‖c y‖ * Real.sqrt y ≤ D) :
    ‖step M Q a c n‖ * Real.sqrt n ≤ D * Real.log Q := by
  obtain ⟨hn,hnQ⟩ := mem_Icc.mp hn
  unfold step
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [sum_mul]
  let b (x : ℕ) := if x ∣ n then vonMangoldt x * D else 0
  refine le_trans (b := ∑ x ∈ Icc 1 M, b x) (sum_le_sum fun x hx => ?_) ?_
  · have hx' := (mem_Icc.mp hx).1
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.sqrt_nonneg _)).trans ?_
    rw [sum_mul]
    have hb : 0 ≤ b x := by
      unfold b; split
      · exact mul_nonneg vonMangoldt_nonneg hD
      · exact le_rfl
    refine le_trans (b := ∑ y ∈ Icc 1 Q, if y=n/x then b x else 0) ?_ ?_
    · refine sum_le_sum fun y hy => ?_
      by_cases he : x*y=n
      · have he' : n/x=y := by rw [← he, Nat.mul_div_cancel_left _ hx']
        have hd : x ∣ n := ⟨y,he.symm⟩
        rw [ite_eq_left he, ite_eq_left he'.symm, norm_mul]
        unfold b
        rw [ite_eq_left hd, ← he, Nat.cast_mul, Real.sqrt_mul (by positivity), mul_mul_mul_comm]
        exact mul_le_mul (ha x hx) (hc y hy) (by positivity) vonMangoldt_nonneg
      · rw [ite_eq_right he, norm_zero, zero_mul]; split <;> first | assumption | exact le_rfl
    · rw [sum_ite_eq']; split
      · exact le_rfl
      · exact hb
  · unfold b
    rw [← sum_filter, ← sum_mul, mul_comm D]
    apply mul_le_mul_of_nonneg_right _ hD
    have hs : (Icc 1 M).filter (fun x => x ∣ n) ⊆ n.divisors :=
      fun x hx => Nat.mem_divisors.mpr ⟨(mem_filter.mp hx).2,by omega⟩
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
    rw [vonMangoldt_sum]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hnQ)

end AW.Coeff
end
end

section
noncomputable section
namespace AW.Coeff
open Finset ArithmeticFunction

lemma a_max (t : ℝ) (j x : ℕ) (hx : 1 ≤ x) :
    ‖a t j x‖ * Real.sqrt x ≤ vonMangoldt x := by
  have hv : 0 ≤ vonMangoldt x := vonMangoldt_nonneg
  have ht : 0 ≤ tent j x := le_max_left _ _
  have ht' : tent j x ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg (Real.log x - (j:ℝ)/2)])
  rw [a, norm_div, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hv,
    Real.norm_of_nonneg ht, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_mul_cancel₀ _ (by positivity)]
  exact mul_le_of_le_one_right hv ht'

lemma a_log (t : ℝ) (j x : ℕ) (hx : a t j x ≠ 0) :
    Real.log x ≤ (j:ℝ)+1 := by
  have he : tent j x ≠ 0 := by intro hz; exact hx (by simp [a,hz])
  have ht : 0 < 1 - 2 * |Real.log x - (j:ℝ)/2| := by
    by_contra! hl
    exact he (max_eq_left hl)
  linarith [le_abs_self (Real.log x - (j:ℝ)/2), Nat.cast_nonneg (α:=ℝ) j]

def Supp (Q m j : ℕ) (c : ℕ → ℂ) : Prop :=
  ∀ y ∈ Icc 1 Q, c y ≠ 0 → Real.log y ≤ (m:ℝ)*(j+1)

lemma pair_log {Q m j : ℕ} {t : ℝ} {c : ℕ → ℂ} (hc : Supp Q m j c)
    {x y : ℕ} (hx : 1 ≤ x) (hy : y ∈ Icc 1 Q) (he : a t j x * c y ≠ 0) :
    Real.log ((x*y:ℕ):ℝ) ≤ ((m+1:ℕ):ℝ)*(j+1) := by
  have hy1 := (mem_Icc.mp hy).1
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Nat.cast_succ, add_mul, one_mul]
  rw [add_comm]
  exact add_le_add (hc y hy (right_ne_zero_of_mul he)) (a_log t j x (left_ne_zero_of_mul he))

lemma step_support {Q m j : ℕ} (M : ℕ) (t : ℝ) {c : ℕ → ℂ} (hc : Supp Q m j c) :
    Supp Q (m+1) j (step M Q (a t j) c) := by
  intro n _ hn
  by_contra! h
  apply hn
  refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
  split
  · rename_i he
    by_contra hxy
    subst n
    exact h.not_ge (pair_log hc (mem_Icc.mp hx).1 hy hxy)
  · rfl

lemma step_identity {Q m j : ℕ} (M : ℕ) (t : ℝ) (hQ : 2 ≤ Q) {c : ℕ → ℂ} (hc : Supp Q m j c)
    (hcut : ((m+1:ℕ):ℝ)*(j+1) ≤ Real.log Q) (r : ℕ) (χ : DirichletCharacter ℂ (r+1)) :
    (∑ n ∈ Icc 1 Q, step M Q (a t j) c n * χ (n : ZMod (r+1))) =
    S M t r χ j * ∑ y ∈ Icc 1 Q, c y * χ (y : ZMod (r+1)) := by
  unfold step S
  simp_rw [sum_mul, ite_mul, zero_mul]
  rw [fiber M Q (fun x y n => a t j x * c y * χ (n : ZMod (r+1)))]
  simp_rw [mul_sum]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  have hx1 := (mem_Icc.mp hx).1
  have hy1 := (mem_Icc.mp hy).1
  by_cases he : a t j x * c y = 0
  · rcases mul_eq_zero.mp he with ha | hb
    · simp [ha]
    · simp [hb]
  have hxy1 := one_le_mul_of_one_le_of_one_le hx1 hy1
  have hxy : x*y ≤ Q := by
    have h := (pair_log hc hx1 hy he).trans hcut
    have h' := (Real.log_le_log_iff (by positivity) (by positivity)).mp h
    exact_mod_cast h'
  rw [ite_eq_left (mem_Icc.mpr ⟨hxy1,hxy⟩), Nat.cast_mul, map_mul]
  ring
end AW.Coeff
end
end

section
noncomputable section
namespace AW
open Finset

private lemma pow_aux (Q M m j : ℕ) (t : ℝ) (hQ : 2 ≤ Q)
    (hcut : (m:ℝ)*(j+1) ≤ Real.log Q)
    (hL : ∑ n ∈ Icc 1 M, ‖a t j n‖ / Real.sqrt n ≤ 100) :
    ∃ c : ℕ → ℂ, Coeff.Supp Q m j c ∧
      (∀ (r : ℕ) (χ : DirichletCharacter ℂ (r+1)),
        (S M t r χ j)^m = ∑ n ∈ Icc 1 Q, c n * χ (n : ZMod (r+1))) ∧
      (∀ n ∈ Icc 1 Q, ‖c n‖ * Real.sqrt n ≤ (Real.log Q)^m) ∧
      (∑ n ∈ Icc 1 Q, ‖c n‖ / Real.sqrt n) ≤ 100^m := by
  induction m with
  | zero =>
    have h1 : 1 ∈ Icc 1 Q := mem_Icc.mpr ⟨le_rfl, by omega⟩
    refine ⟨fun n => if n = 1 then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro y _ hy
      by_cases he : y = 1
      · simp [he]
      · simp [he] at hy
    · intro r χ
      simp [ite_mul,h1]
    · intro n _
      by_cases he : n = 1 <;> simp [he]
    · simp [apply_ite norm,ite_div,h1]
  | succ m ih =>
    have hcut' : (m:ℝ)*(j+1) ≤ Real.log Q := by
      rw [Nat.cast_succ] at hcut
      linarith [Nat.cast_nonneg (α := ℝ) j]
    obtain ⟨c,hs,hi,hb,hc⟩ := ih hcut'
    refine ⟨Coeff.step M Q (a t j) c, Coeff.step_support M t hs, ?_, ?_, ?_⟩
    · intro r χ
      rw [pow_succ',hi,Coeff.step_identity M t hQ hs hcut r χ]
    · intro n hn
      rw [pow_succ]
      exact Coeff.step_max _ _ hn (pow_nonneg (Real.log_natCast_nonneg Q) _)
        (fun x hx => Coeff.a_max t j x (mem_Icc.mp hx).1) hb
    · rw [pow_succ']
      exact (Coeff.step_total M Q (a t j) c).trans (mul_le_mul hL hc (by positivity) (by positivity))

theorem pow_coeff (Q M m j : ℕ) (t : ℝ) (hQ : 2 ≤ Q) (_hm : 1 ≤ m)
    (hcut : (m:ℝ)*(j+1) ≤ Real.log Q)
    (hL : ∑ n ∈ Icc 1 M, ‖a t j n‖ / Real.sqrt n ≤ 100) :
    ∃ c : ℕ → ℂ, (∀ (r : ℕ) (χ : DirichletCharacter ℂ (r+1)),
        (S M t r χ j)^m = ∑ n ∈ Icc 1 Q, c n * χ (n : ZMod (r+1))) ∧
      (∑ n ∈ Icc 1 Q, ‖c n‖^2) ≤ (100 * Real.log Q)^m := by
  obtain ⟨c,_,hi,hb,hc⟩ := pow_aux Q M m j t hQ hcut hL
  refine ⟨c,hi,?_⟩
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (pow_nonneg (Real.log_natCast_nonneg Q) m))
  rw [sum_mul]
  refine sum_le_sum fun n hn => ?_
  have hn1 := (mem_Icc.mp hn).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb n hn) (by positivity : 0 ≤ ‖c n‖ / Real.sqrt n))
  exact le_of_eq (by field_simp)

end AW
end
end

section
open AW Finset

theorem Conjectures.Goldbach.RoughAllMomentsOfLogWindowsFromPositiveForms : (by
  classical
  exact
    let tent := fun (j n : ℕ) => max 0 (1 - 2 * |Real.log n - (j : ℝ)/2|)
    ∃ C : ℝ, 0 < C ∧
    ∀ (Q J M m : ℕ) (t : ℝ),
      2 ≤ Q → 1 ≤ J → 1 ≤ m → Real.exp ((J : ℝ) + 1) ≤ M →
    let H := fun q : ℕ => Real.log ((q : ℝ) * (5 + |t|))
    let S := fun (r : ℕ) (χ : DirichletCharacter ℂ (r+1)) (j : ℕ) =>
      ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod (r+1)) *
        Complex.exp (((-t * Real.log n : ℝ) : ℂ) * Complex.I) *
        (ArithmeticFunction.vonMangoldt n : ℂ) *
        (tent j n : ℂ) / (Real.sqrt n : ℂ)
    (∀ r < Q, 2 ≤ r → ∀ χ : DirichletCharacter ℂ (r+1), χ.IsPrimitive →
      ∀ c : Fin (2*J+1) → ℂ,
        (∑ i, ∑ j ∈ (Finset.univ.filter (fun j : Fin (2*J+1) => i < j)),
          (star (c i) * c j * S r χ (j.val - i.val)).re) ≤
          (H (r+1) / 2 + 16) * ∑ i, ‖c i‖^2) →
    (∑ r ∈ Finset.range Q, ((r : ℝ) + 1) / ((r+1).totient : ℝ) *
      ∑ χ : DirichletCharacter ℂ (r+1),
        if 2 ≤ r ∧ χ.IsPrimitive then
          (∑ j ∈ Finset.Icc 1 J, ‖S r χ j‖^2)^m
        else 0) ≤ (Q : ℝ)^2 *
          (C * (1 + (m : ℝ) * J / Real.log Q) * (H Q)^2)^m) := by
  classical
  intro tent'
  obtain ⟨C,hc,hb⟩ := AW.psd_bound
  refine ⟨26400*C,by positivity,?_⟩
  intro Q J M m t hQ hj hm _ H' S' hp
  obtain ⟨k,hk,hcut,hs⟩ := AW.select_k Q J m hQ hm
  have he (r : ℕ) (χ : DirichletCharacter ℂ (r+1)) : S' r χ = AW.S M t r χ := by
    funext j
    unfold AW.S
    dsimp only [S']
    refine sum_congr rfl fun n hn => ?_
    simp only [AW.a,AW.tent,tent',mul_assoc,mul_div_assoc]
  have hp' : ∀ r < Q, 2 ≤ r → ∀ χ : DirichletCharacter ℂ (r+1), χ.IsPrimitive →
      Psd J (AW.H t (r+1)+32) (AW.S M t r χ) := by
    intro r hr hr' χ hc' c
    rw [← he r χ,show (AW.H t (r+1)+32)/2 = H' (r+1)/2+16 by
      unfold AW.H; dsimp only [H'];ring]
    exact hp r hr hr' χ hc' c
  simp_rw [he]
  have hpw : AW.Power := fun Q M m j t hQ hm hcut =>
    AW.pow_coeff Q M m j t hQ hm hcut (AW.log_mass M j t)
  exact AW.total_long hc hb hpw AW.mass_pow M t hQ hj hm hk hcut hs hp'
end
