import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
open Finset BettinChandee
noncomputable section
open scoped ComplexConjugate
namespace Mixed

abbrev Pt := ℕ × ℕ × ℕ
def delta (u v : Pt) := Nat.dist (u.2.2 * v.2.1 * v.1) (v.2.2 * u.2.1 * u.1)
def fld (q : ℕ) (u : Pt) := u.1 * q
def pairq (q : ℕ) (u v : Pt) := (u.1*v.1)*q
def term (q N : ℕ) (u v : Pt) := N * u.2.2 * invVal u.2.1 (fld q u) * v.1
def coeff (q N : ℕ) (u v : Pt) : ℤ := (term q N u v : ℤ) - (term q N v u : ℤ)
def proper (q : ℕ) (u : Pt) := Nat.Coprime u.2.1 (fld q u)
variable {q N X : ℕ} {u v : Pt}

lemma rightMod (q : ℕ) (u v : Pt) : pairq q u v = fld q u * v.1 := by
  unfold pairq fld;ring
lemma swapQ (q : ℕ) (u v : Pt) : pairq q u v = pairq q v u := by
  unfold pairq;rw [mul_comm u.1]
lemma cong (N : ℕ) (h : 1 ≤ fld q u) (hu : proper q u) (v : Pt) :
    u.2.1 * v.2.1 * term q N u v ≡ N * (u.2.2*v.2.1*v.1) [MOD q] := by
  have M := (invVal_mul_modEq h hu).of_dvd (show q ∣ fld q u from dvd_mul_left _ _)
  have A := M.mul_left (N * (u.2.2*v.2.1*v.1))
  rw [mul_one] at A
  exact (show u.2.1*v.2.1*term q N u v =
    N*(u.2.2*v.2.1*v.1)*(u.2.1*invVal u.2.1 (fld q u)) by unfold term;ring) ▸ A

lemma reduceGcd (hq : 1 ≤ q) (hc : q.Coprime N)
    (a : 1 ≤ u.1) (b : 1 ≤ v.1) (hu : proper q u) (hv : proper q v) :
    Nat.gcd (coeff q N u v).natAbs (pairq q u v) ≤ u.1*v.1 * Nat.gcd (delta u v) q := by
  let d := Nat.gcd (coeff q N u v).natAbs q
  have l : d ∣ q := Nat.gcd_dvd_right _ _
  have ham : term q N u v ≡ term q N v u [MOD d] := by
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd,Int.natCast_dvd]
    exact Nat.gcd_dvd_left (coeff q N u v).natAbs q
  have m := (cong N (q := q) (u := u) (by unfold fld;exact Nat.mul_le_mul a hq) hu v).of_dvd l
  have n := (cong N (q := q) (u := v) (by unfold fld;exact Nat.mul_le_mul b hq) hv u).of_dvd l
  rw [mul_comm v.2.1 u.2.1] at n
  have H := Nat.ModEq.cancel_left_of_coprime (show Nat.gcd d N = 1 from hc.of_dvd_left l)
    (m.symm.trans ((ham.mul_left (u.2.1*v.2.1)).trans n))
  have hd : d ∣ delta u v := by
    unfold delta
    rcases le_total (u.2.2*v.2.1*v.1) (v.2.2*u.2.1*u.1) with le|le
    · rw [Nat.dist_eq_sub_of_le le]
      exact (Nat.modEq_iff_dvd' le).mp H
    · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le le]
      exact (Nat.modEq_iff_dvd' le).mp H.symm
  have dd := Nat.dvd_gcd hd l
  apply Nat.le_of_dvd (by have := Nat.gcd_pos_of_pos_right (delta u v) hq;positivity)
  apply dvd_trans _ (Nat.mul_dvd_mul_left (u.1*v.1) dd)
  unfold d
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)

end Mixed
