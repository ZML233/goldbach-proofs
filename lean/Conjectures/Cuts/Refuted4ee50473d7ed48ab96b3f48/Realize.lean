import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.RealizePlace

namespace Drift.Realize
open Finset

variable {t a w s Q D r ell : ℕ}

theorem cost_bound (ha : 10 ≤ a) (hw : w = 2^a) (hs : s ≤ w^2) (hq : Q ≤ w^2) :
    512*a*(Q+1+s) + (bits a s + 512*a + 14) + 2 ≤ 2^(10*a) := by
  have hw' : a ≤ w := hw.symm ▸ Nat.lt_two_pow_self.le
  have h1 : 1 ≤ w := by omega
  have hw2 : w ≤ w^2 := by rw [sq]; exact Nat.le_mul_of_pos_right w h1
  have hw3 : w^2 ≤ w^3 := Nat.pow_le_pow_right h1 (by decide)
  have hqa : a*Q ≤ w^3 := by
    rw [pow_succ']
    exact Nat.mul_le_mul hw' hq
  have hsa : a*s ≤ w^3 := by
    rw [pow_succ']
    exact Nat.mul_le_mul hw' hs
  calc
    _ ≤ 2^20*w^3 := by
      unfold bits cost
      have hh : 1 ≤ w^3 := by omega
      have hh' : a ≤ w^3 := by omega
      have hs' : s ≤ w^3 := by omega
      linarith only [hqa,hsa,hh,hh',hs']
    _ = 2^(20+a*3) := by rw [hw, pow_add, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem param_bounds (ht : 10 ≤ t) (hw : w = 2^(t^2)) :
    10 ≤ t^2 ∧ 7 ≤ w ∧ 4*(w*t^5) ≤ w*t^10 ∧ w ≤ w*t^10 ∧ w*t^10 ≤ w^2 ∧
    w*t^10 < 2^(256*t^2)/2 := by
  have ht' : 10 * t ≤ t^2 := by rw [sq]; exact Nat.mul_le_mul_right _ ht
  have h : 10 ≤ t^2 := by omega
  have hw7 : 7 ≤ w := by
    rw [hw]
    exact (show 7 ≤ 2^10 by decide).trans (Nat.pow_le_pow_right (by decide) h)
  have h10 : t^10 ≤ w := by
    calc
      _ ≤ (2^t)^10 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2^(10*t) := by rw [← pow_mul, Nat.mul_comm t]
      _ ≤ w := hw.symm ▸ Nat.pow_le_pow_right (by decide) ht'
  have hq : w*t^10 ≤ w^2 := by rw [sq]; exact Nat.mul_le_mul_left _ h10
  have h5 : 4 ≤ t^5 := by
    have hl : t^1 ≤ t^5 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [pow_one] at hl
    omega
  refine ⟨h,hw7,?_,Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0 < t)),hq,?_⟩
  · rw [Nat.mul_comm 4, show t^10 = t^5*t^5 by rw [← pow_add], ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ h5
  · have hpow : 4*w^2 ≤ 2^(256*t^2) := by
      rw [hw, ← Nat.pow_mul, show (4:ℕ) = 2^2 by decide, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : 0 < w^2 := by positivity
    omega

theorem place {S : Finset ℕ} {p : ℕ → ℕ} (ha : 0 < a) (hQ : 2^a ≤ Q)
    (hc : 4*S.card ≤ Q) (hh : Datum S p Q D r)
    (hD : D ≤ 2^(512*a*(Q+1+S.card)))
    (hcost : 512*a*(Q+1+S.card) + (bits a S.card + 512*a + 14) + 2 ≤ 2^(10*a))
    (hy : ∀ y ∈ S, y ≤ 2^(512*a)) (hp : ∀ y ∈ S, (p y).Prime ∧ p y ≤ 2^(512*a)) :
    ∃ n X : ℕ, 16384 ≤ n ∧ Even n ∧ 105 ∣ n ∧ 210 ∣ X ∧
      4*2^(512*a) ≤ X ∧ X+4*2^(512*a) ≤ n ∧ Nat.log 2 n ≤ 2^(10*a) ∧
      ∀ y ∈ S, Nat.minFac (X+y) = p y ∧ Nat.minFac (n-(X+y)) = p y := by
  let L := bits a S.card + 512*a + 14
  let R := 512*a*(Q+1+S.card)
  let ell := 2^L
  let n := D*ell*4
  have hell : 2^(bits a S.card) ≤ ell :=
    Nat.pow_le_pow_right (by decide) (by unfold L; omega)
  have hr := hh.bound
  have hd : 0 < D := by omega
  have hsize : 4*2^(512*a) ≤ ell := by
    rw [show (4:ℕ) = 2^2 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold L; omega)
  have hmin : 16384 ≤ ell := by
    exact Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (show 14 ≤ L by unfold L; omega)
  have hle := Nat.le_mul_of_pos_left ell hd
  have hb : D ∣ n := (Nat.dvd_mul_right _ _).trans (Nat.dvd_mul_right _ _)
  have hdn := hh.mult.trans hb
  have hn : Nat.log 2 n ≤ 2^(10*a) := by
    have hn : n ≤ 2^(R+L+2) := by
      rw [Nat.pow_add, Nat.pow_add]
      exact Nat.mul_le_mul_right 4 (Nat.mul_le_mul_right ell hD)
    exact (Nat.log_mono_right hn).trans ((Nat.log_pow (by decide) _).le.trans hcost)
  obtain ⟨u,hul,hur,hu⟩ := find_multiplier n ha hQ hc hh hell
  have hx := Nat.mul_le_mul_left D hul
  have hx' := Nat.mul_lt_mul_of_pos_left hur hd
  rw [Nat.mul_left_comm D 2] at hx'
  have hxx := Nat.le_mul_of_pos_right D (show 0 < ell by omega)
  have hl : 4*2^(512*a) ≤ r+D*u := by omega
  have hhigh : r+D*u + 4*2^(512*a) ≤ n := by unfold n; omega
  refine ⟨n,r+D*u,by unfold n; omega,
    even_iff_two_dvd.mpr ((show 2 ∣ 210 by decide).trans hdn),
    (show 105 ∣ 210 by decide).trans hdn, Nat.dvd_add hh.residue
      (dvd_mul_of_dvd_left hh.mult u), hl, hhigh, hn, ?_⟩
  intro y h
  have hyy := hy y h
  have h1 : 0 < (2:ℕ)^(512*a) := by positivity
  exact label_realized hh hb hu h (hp y h).1 (hp y h).2 (by omega) (by omega)

end Drift.Realize

namespace Drift
open Filter Realize

theorem realize : ∀ᶠ t : ℕ in atTop, Realizable t := by
  refine (eventually_ge_atTop 10).mono ?_
  intro t ht
  let W := 2^(t^2)
  let Q := W*t^10
  let M := 2^(256*t^2)
  obtain ⟨ha,hw,h5,hq,hq',hm⟩ := param_bounds ht (show W = 2^(t^2) by rfl)
  have he : M^2 = 2^(512*t^2) := by
    rw [show M = 2^(256*t^2) by rfl, ← pow_mul, show 256*t^2*2=512*t^2 by omega]
  intro S p v hc hy hp hi hd hv
  obtain ⟨r,hr⟩ := solve_crt (show 7 ≤ Q from hw.trans hq)
    (fun y h => ⟨(hp y h).1, hm.trans_le (hp y h).2.1⟩) hi hd hv
  have hs := (Nat.mul_le_mul_left 4 hc).trans h5
  have hs' := (Nat.le_mul_of_pos_left S.card (by decide : 0 < 4)).trans (hs.trans hq')
  have hqH : Q ≤ 2^(512*t^2) := hq'.trans (by
    rw [show W = 2^(t^2) by rfl, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega))
  have hp' (y) (h : y ∈ S) : p y ≤ 2^(512*t^2) := (hp y h).2.2.trans_eq he
  have hD := factors_size hqH (by positivity) hp'
  rw [← pow_mul] at hD
  have hh := place (by omega) hq hs hr hD (cost_bound ha rfl hs' hq')
    (fun y h => (hy y h).1.trans_eq he) (fun y h => ⟨(hp y h).1, hp' y h⟩)
  simpa only [← he] using hh

end Drift
