import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Conjectures.CenterManuscripts.ConicIntegralReflection
import Conjectures.CenterManuscripts.ConicSimultaneousApproximation

namespace ConicSmallZero

abbrev V := ℤ × ℤ × ℤ
def H (x : V) : ℤ := max |x.1| (max |x.2.1| |x.2.2|)
def B (a x y : V) : ℤ := a.1*x.1*y.1+a.2.1*x.2.1*y.2.1+a.2.2*x.2.2*y.2.2
def Q (a x : V) : ℤ := B a x x
def S (a : V) : ℤ := |a.1|+|a.2.1|+|a.2.2|
def R (a x z : V) : V :=
  (Q a z*x.1-2*B a x z*z.1,Q a z*x.2.1-2*B a x z*z.2.1,Q a z*x.2.2-2*B a x z*z.2.2)

def scale (t : ℤ) (x : V) : V := (t*x.1,t*x.2.1,t*x.2.2)
def minus (x y : V) : V := (x.1-y.1,x.2.1-y.2.1,x.2.2-y.2.2)

theorem H_nonneg (x : V) : 0≤H x := (abs_nonneg _).trans (le_max_left _ _)
theorem S_nonneg (x : V) : 0≤S x := by unfold S; positivity

theorem H_scale (t : ℤ) (x : V) : H (scale t x)=|t| * H x := by
  simp only [H,scale,abs_mul]
  rw [mul_max_of_nonneg _ _ (abs_nonneg t),mul_max_of_nonneg _ _ (abs_nonneg t)]

theorem H_pos {x : V} (hx : x≠0) : 0<H x := by
  by_contra! hh
  have h1 : |x.1|≤0 := (le_max_left _ _).trans hh
  have h2 : |x.2.1|≤0 := (le_max_left _ _).trans ((le_max_right _ _).trans hh)
  have h3 : |x.2.2|≤0 := (le_max_right _ _).trans ((le_max_right _ _).trans hh)
  apply hx
  exact Prod.ext (abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _)))
    (Prod.ext (abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _)))
      (abs_eq_zero.mp (le_antisymm h3 (abs_nonneg _))))

theorem H_triangle (x y : V) : H x≤H (minus x y)+H y := by
  have clause (a b : ℤ) (ha : |a-b|≤H (minus x y)) (hb : |b|≤H y) :
      |a|≤H (minus x y)+H y := by
    have h := abs_add_le (a-b) b
    rw [sub_add_cancel] at h
    omega
  exact max_le (clause _ _ (le_max_left _ _) (le_max_left _ _))
    (max_le (clause _ _ ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans (le_max_right _ _)))
      (clause _ _ ((le_max_right _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _))))

theorem reflect_error (a x z : V) (M k : ℤ) (h : Q a x=0) :
    R a x (minus (scale M z) (scale k x))=scale (M^2) (R a x z) := by
  apply Prod.ext
  · dsimp [R,Q,B,minus,scale] at *
    linear_combination (2*k*M*z.1-k^2*x.1)*h
  · apply Prod.ext
    · dsimp [R,Q,B,minus,scale] at *
      linear_combination (2*k*M*z.2.1-k^2*x.2.1)*h
    · dsimp [R,Q,B,minus,scale] at *
      linear_combination (2*k*M*z.2.2-k^2*x.2.2)*h

theorem small_zero (a : V) (h : ∃ x : V, x≠0 ∧ Q a x=0) :
    ∃ x : V, x≠0 ∧ Q a x=0 ∧ H x≤(3*S a+2)^3 := by
  let Good (n : ℕ) := ∃ x : V, x≠0 ∧ Q a x=0 ∧ H x=(n:ℤ)
  have hex : ∃ n, Good n := by
    obtain ⟨x,hx,hq⟩ := h
    exact ⟨(H x).toNat,x,hx,hq,(Int.toNat_of_nonneg (H_nonneg x)).symm⟩
  classical
  obtain ⟨x,hx,hq,hh⟩ := Nat.find_spec hex
  have hmin (y : V) (hy : y≠0) (hqy : Q a y=0) : H x≤H y := by
    have hy' : Good (H y).toNat := ⟨y,hy,hqy,(Int.toNat_of_nonneg (H_nonneg y)).symm⟩
    have hm := Nat.find_min' hex hy'
    have hm' : (↑(Nat.find hex):ℤ)≤((H y).toNat:ℤ) := by exact_mod_cast hm
    simpa only [← hh,Int.toNat_of_nonneg (H_nonneg y)] using hm'
  refine ⟨x,hx,hq,?_⟩
  by_contra! hlarge
  let n : ℕ := (3*S a+2).toNat
  have hS := S_nonneg a
  have hn' : (n:ℤ)=3*S a+2 := by dsimp [n]; rw [Int.toNat_of_nonneg (by omega)]
  have hn : 0<n := by omega
  let D : ℤ := (n:ℤ)^3
  let M : ℤ := (n:ℤ)*D
  have hpD : 0<D := by dsimp [D]; positivity
  have hpM : 0<M := by dsimp [M]; positivity
  obtain ⟨k,z,hk,hkb,he⟩ := Conjectures.CenterManuscripts.ConicSimultaneousApproximation x n hn
  let e : V := minus (scale M z) (scale k x)
  have herr : H e<D := he
  have hbig : D<H x := by dsimp [D]; rwa [hn']
  have hxH := H_pos hx
  have hz : z≠0 := by
    intro h
    have heq : e=scale (-k) x := by
      dsimp [e]; rw [h]
      apply Prod.ext
      · simp [minus,scale,neg_mul]
      · apply Prod.ext <;> simp [minus,scale,neg_mul]
    rw [heq,H_scale,abs_neg] at herr
    have hk1 : 1≤|k| := by omega
    have hle := mul_le_mul_of_nonneg_right hk1 hxH.le
    simp only [one_mul] at hle
    exact (not_lt_of_ge hle) (herr.trans hbig)
  by_cases hzq : Q a z=0
  · have hminz := hmin z hz hzq
    have htri := H_triangle (scale M z) (scale k x)
    change H (scale M z)≤H e+H (scale k x) at htri
    rw [H_scale,H_scale,abs_of_pos hpM] at htri
    have hmz := mul_le_mul_of_nonneg_left hminz hpM.le
    have hkb' : |k| * H x≤D*H x := mul_le_mul_of_nonneg_right hkb hxH.le
    have hx1 : 1≤H x := by omega
    have hx2 : 2≤(n:ℤ) := by omega
    have hDle : D≤D*H x := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hx1 hpD.le
    have hm2 : 2*(D*H x)≤M*H x := calc
      _ ≤ (n:ℤ)*(D*H x) := mul_le_mul_of_nonneg_right hx2 (mul_nonneg hpD.le hxH.le)
      _ = _ := by simp only [M,mul_assoc]
    omega
  · obtain ⟨hr,hqr,_⟩ := Conjectures.CenterManuscripts.ConicIntegralReflection a x z hx hq hzq
    have hminr := hmin (R a x z) hr hqr
    have hmineq := mul_le_mul_of_nonneg_left hminr (sq_nonneg M)
    have hMb : M^2≠0 := pow_ne_zero 2 hpM.ne'
    have hRerr : R a x e=scale (M^2) (R a x z) := reflect_error a x z M k hq
    have hnz : Q a e≠0 := by
      intro hh
      -- A zero in the error direction is already small, unless the error vector vanishes.
      by_cases hzero : e=0
      · have hz0 : Q a e=0 := by simp [hzero,Q,B]
        have hR0 : R a x e=0 := by simp [hzero,R,Q,B]
        rw [hR0] at hRerr
        apply hr
        have hh0 : H (scale (M^2) (R a x z))=0 := by rw [← hRerr]; simp [H]
        rw [H_scale,abs_of_nonneg (sq_nonneg M)] at hh0
        have below := (mul_eq_zero.mp hh0).resolve_left hMb
        exact False.elim ((H_pos hr).ne' below)
      · exact (not_lt_of_ge (hmin e hzero hh)) (herr.trans hbig)
    have ⟨_,_,hbd⟩ := Conjectures.CenterManuscripts.ConicIntegralReflection a x e hx hq hnz
    change H (R a x e)≤3*S a*H e^2*H x at hbd
    rw [hRerr,H_scale,abs_of_nonneg (sq_nonneg M)] at hbd
    have he2 : H e^2≤D^2 := pow_le_pow_left₀ (H_nonneg e) herr.le _
    have hbD : 3*S a*H e^2*H x≤3*S a*D^2*H x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he2 (by positivity)) hxH.le
    have hnI : (1:ℤ)≤n := by omega
    have hns : 3*S a<(n:ℤ)^2 := by
      have h₀ : (n:ℤ)≤(n:ℤ)^2 := by nlinarith [mul_nonneg (show (0:ℤ) ≤ n by omega) (sub_nonneg.mpr hnI)]
      omega
    have hsD := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hns (pow_pos hpD 2)) hxH
    have heM : (n:ℤ)^2*D^2*H x=M^2*H x := by dsimp [M]; ring
    rw [heM] at hsD
    omega

end ConicSmallZero

theorem Conjectures.CenterManuscripts.ConicSmallZero : (by
  classical
  exact let V := ℤ × ℤ × ℤ; let H := fun x : V => max |x.1| (max |x.2.1| |x.2.2|); let B := fun a x y : V => a.1*x.1*y.1+a.2.1*x.2.1*y.2.1+a.2.2*x.2.2*y.2.2; let Q := fun a x : V => B a x x; let S := fun a : V => |a.1| + |a.2.1| + |a.2.2|; ∀ a : V, (∃ x : V, x ≠ 0 ∧ Q a x = 0) → ∃ x : V, x ≠ 0 ∧ Q a x = 0 ∧ H x ≤ (3*S a+2)^3) := by
  exact ConicSmallZero.small_zero
