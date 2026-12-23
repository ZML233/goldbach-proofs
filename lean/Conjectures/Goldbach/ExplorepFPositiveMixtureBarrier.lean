import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace ExplorepFMixAux

theorem mixture (J : Finset ℕ) (w t : ℕ → ℝ)
    (hw : ∀ i ∈ J, 0 ≤ w i ∧ 0 < t i) (hsum : (∑ i ∈ J, w i) = 1) :
    1/(1+∑ i ∈ J, w i/t i) ≤ ∑ i ∈ J, w i*(t i/(t i+1)) := by
  let z (i : ℕ) := 1+1/t i
  let a := 1+∑ i ∈ J, w i/t i
  have ha : 0 < a := by
    have hh : 0 ≤ ∑ i ∈ J, w i/t i :=
      Finset.sum_nonneg fun i hi => div_nonneg (hw i hi).1 (hw i hi).2.le
    dsimp [a]
    linarith
  have hzsum : ∑ i ∈ J, w i*z i = a := by
    calc
      _ = ∑ i ∈ J, (w i+w i/t i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [z, mul_add, mul_one, ← mul_div_assoc]
      _ = a := by rw [Finset.sum_add_distrib, hsum]
  have hpt (i : ℕ) (hi : i ∈ J) : 2/a-z i/a^2 ≤ t i/(t i+1) := by
    have ht := (hw i hi).2
    have hz : 0<z i := by dsimp [z]; positivity
    have hfrac : t i/(t i+1)=1/z i := by
      dsimp [z]
      field_simp
    have hdiff : 1/z i-(2/a-z i/a^2) = (a-z i)^2/(z i*a^2) := by
      field_simp
      ring
    rw [hfrac]
    have hzero : 0≤(a-z i)^2/(z i*a^2) := by positivity
    linarith
  have hcalc : (∑ i ∈ J, w i*(2/a-z i/a^2)) = 1/a := by
    calc
      _ = ∑ i ∈ J, (w i*(2/a)-(w i*z i)*(1/a^2)) := by
        exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = (∑ i ∈ J, w i)*(2/a)-(∑ i ∈ J, w i*z i)*(1/a^2) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_mul]
      _ = _ := by
        rw [hsum, hzsum]
        field_simp
        norm_num
  change 1/a ≤ _
  rw [← hcalc]
  exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hpt i hi) (hw i hi).1)

theorem prime_sum {m : ℕ} (hm : m.Prime) :
    (∑ j ∈ (Finset.Ico 2 m).filter (fun j => j ∣ m), j) = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  obtain ⟨hi,hd⟩ := Finset.mem_filter.mp hj
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hi
  rcases (Nat.dvd_prime hm).mp hd with h | h <;> omega

theorem square_sum {p : ℕ} (hp : p.Prime) :
    (∑ j ∈ (Finset.Ico 2 (p^2)).filter (fun j => j ∣ p^2), j) = p := by
  have hset : (Finset.Ico 2 (p^2)).filter (fun j => j ∣ p^2) = {p} := by
    ext j
    constructor
    · intro hj
      obtain ⟨hi,hd⟩ := Finset.mem_filter.mp hj
      obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hi
      obtain ⟨k,hk,hj'⟩ := (Nat.dvd_prime_pow hp).mp hd
      rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with h | h | h
      · rw [h,pow_zero] at hj'
        omega
      · simpa only [Finset.mem_singleton,h,pow_one] using hj'
      · rw [h] at hj'
        omega
    · intro hj
      rw [Finset.mem_singleton.mp hj]
      have htwo := hp.two_le
      have hdouble : 2*p≤p^2 := by simpa only [pow_two] using Nat.mul_le_mul_right p htwo
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨htwo,by omega⟩,by simp [pow_two]⟩
  rw [hset,Finset.sum_singleton]

end ExplorepFMixAux

theorem Conjectures.Goldbach.ExplorepFPositiveMixtureBarrier : (by
  classical
  exact ∀ N : ℕ, 8 ≤ N → Even N →
    let A := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ (N-m).Prime ∧
      (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b))
    let B := A.filter (fun m => m.Prime)
    let d := fun m : ℕ => ∑ j ∈ (Finset.Ico 2 m).filter (fun j => j ∣ m), j
    let x := fun m : ℕ => (d m : ℝ)^2 / (m : ℝ)
    let R := fun t : ℝ => ∑ m ∈ A, t / (t + x m)
    ∀ (J : Finset ℕ) (w t : ℕ → ℝ), (∀ i ∈ J, 0 ≤ w i ∧ 0 < t i) →
    (∑ i ∈ J, w i) = 1 →
    let h := ∑ i ∈ J, w i / t i
    (B.card:ℝ) + ((A.filter (fun m => ∃ p : ℕ, p.Prime ∧ m = p^2)).card:ℝ)/(1+h) ≤
      ∑ i ∈ J, w i * R (t i)) := by
  classical
  intro N hN he
  let A := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ (N-m).Prime ∧
      (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b))
  let B := A.filter Nat.Prime
  let Q := A.filter (fun m => ∃ p : ℕ, p.Prime ∧ m = p^2)
  let d := fun m : ℕ => ∑ j ∈ (Finset.Ico 2 m).filter (fun j => j ∣ m), j
  let x := fun m : ℕ => (d m : ℝ)^2 / (m : ℝ)
  let R := fun t : ℝ => ∑ m ∈ A, t / (t + x m)
  change ∀ (J : Finset ℕ) (w t : ℕ → ℝ), (∀ i ∈ J, 0 ≤ w i ∧ 0 < t i) →
    (∑ i ∈ J, w i) = 1 →
    (B.card:ℝ) + (Q.card:ℝ)/(1+∑ i ∈ J, w i/t i) ≤ ∑ i ∈ J, w i * R (t i)
  intro J w t hw hsum
  have hx0 (m : ℕ) (hm : m.Prime) : x m=0 := by
    have hd : d m=0 := ExplorepFMixAux.prime_sum hm
    simp [x,hd]
  have hx1 (m : ℕ) (hm : ∃ p : ℕ, p.Prime ∧ m=p^2) : x m=1 := by
    obtain ⟨p,hp,rfl⟩ := hm
    have hd : d (p^2)=p := ExplorepFMixAux.square_sum hp
    have hreal : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    simp only [x,hd,Nat.cast_pow]
    exact div_self (pow_ne_zero _ hreal)
  have hdis (m : ℕ) (hb : m.Prime) (hq : ∃ p : ℕ, p.Prime ∧ m=p^2) : False := by
    obtain ⟨p,hp,rfl⟩ := hq
    exact Nat.not_prime_mul hp.ne_one hp.ne_one (by simpa only [pow_two] using hb)
  have hR (u : ℝ) (hu : 0 < u) : (B.card:ℝ)+(Q.card:ℝ)*(u/(u+1)) ≤ R u := by
    have ho : (B.card:ℝ) = ∑ m ∈ A, if m.Prime then (1:ℝ) else 0 := by
      calc
        _ = ∑ _m ∈ B, (1:ℝ) := by simp
        _ = _ := by
          change (∑ _m ∈ A.filter Nat.Prime, (1:ℝ)) = _
          rw [Finset.sum_filter]
    have ht : (Q.card:ℝ)*(u/(u+1)) =
        ∑ m ∈ A, if ∃ p : ℕ, p.Prime ∧ m=p^2 then u/(u+1) else 0 := by
      calc
        _ = ∑ _m ∈ Q, u/(u+1) := by simp [nsmul_eq_mul]
        _ = _ := by
          change (∑ _m ∈ A.filter (fun m => ∃ p : ℕ, p.Prime ∧ m=p^2), u/(u+1)) = _
          rw [Finset.sum_filter]
    rw [ho,ht, ← Finset.sum_add_distrib]
    unfold R
    apply Finset.sum_le_sum
    intro m hm
    by_cases hp : m.Prime
    · have hn : ¬∃ p : ℕ, p.Prime ∧ m=p^2 := hdis m hp
      simp [hp,hn,hx0 m hp,hu.ne']
    · by_cases hq : ∃ p : ℕ, p.Prime ∧ m=p^2
      · simp [hp,hq,hx1 m hq]
      · have hx : 0≤x m := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
        simpa [hp,hq] using (show 0≤u/(u+x m) by positivity)
  have hm := ExplorepFMixAux.mixture J w t hw hsum
  calc
    _ = (B.card:ℝ)+(Q.card:ℝ)*(1/(1+∑ i ∈ J, w i/t i)) := by ring
    _ ≤ (B.card:ℝ)+(Q.card:ℝ)*(∑ i ∈ J, w i*(t i/(t i+1))) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))
    _ = ∑ i ∈ J, w i*((B.card:ℝ)+(Q.card:ℝ)*(t i/(t i+1))) := by
      calc
        _ = (∑ i ∈ J, w i)*(B.card:ℝ)+(Q.card:ℝ)*(∑ i ∈ J, w i*(t i/(t i+1))) := by rw [hsum,one_mul]
        _ = _ := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun i _ => by ring)
    _ ≤ _ := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hR (t i) (hw i hi).2) (hw i hi).1)

