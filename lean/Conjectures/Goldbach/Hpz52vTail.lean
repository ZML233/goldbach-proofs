import Mathlib

open Finset

private theorem countFilter {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
  rw [sum_boole, Nat.cast_id]

private theorem factorCases {p r s : ℕ} (hp : p.Prime) (hr : r.Prime) (hs : s.Prime)
    (hd : s ∣ p*r) : s = p ∨ s = r :=
  (hs.dvd_mul.mp hd).imp (Nat.prime_dvd_prime_iff_eq hs hp).mp
    (Nat.prime_dvd_prime_iff_eq hs hr).mp

private theorem invisiblePrime {V : Finset ℕ} (hv : ∀ p ∈ V, Nat.Prime p)
    {q p : ℕ} (hq : q.Prime) (hn : q ∉ V) (hp : p ∈ V) : ¬ p ∣ q :=
  fun hd => hn ((Nat.prime_dvd_prime_iff_eq (hv p hp) hq).mp hd ▸ hp)

theorem Conjectures.Goldbach.Hpz52vTail : (by
  classical
  exact
    ∀ (A V : Finset ℕ) (D M z : ℕ), M ≤ D^2 →
      (∀ p ∈ V, Nat.Prime p) → (∀ p : ℕ, p.Prime → p ≤ D → p ∈ V) →
      (∀ q ∈ A, D < q ∧ q < M ∧
        ((Nat.Prime q ∧ q ∉ V) ∨
          (∃ p r : ℕ, p.Prime ∧ r.Prime ∧ z ≤ p ∧ z ≤ r ∧ q = p*r))) →
      (∑ p ∈ V, (A.filter (fun q => p ∣ q ∧ q/p ∉ V)).card) +
        (∑ r ∈ V.filter (fun r => D < r), (A.filter (fun q => r ∣ q)).card) =
        ∑ p ∈ V.filter (fun p => z ≤ p ∧ D*p < M),
          (A.filter (fun q => p ∣ q ∧ D*p < q)).card) := by
  classical
  intro A V D M z hM hv hall ha
  let L := fun q s : ℕ => (if s ∣ q ∧ q/s ∉ V then 1 else 0) +
    (if D < s then (if s ∣ q then 1 else 0) else 0)
  let R := fun q s : ℕ => if z ≤ s ∧ D*s < M then
    (if s ∣ q ∧ D*s < q then 1 else 0) else 0
  have off {q s : ℕ} (hn : ¬ s ∣ q) : L q s = 0 ∧ R q s = 0 := by simp [L,R,hn]
  have semiprime (p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hz : z ≤ p)
      (hle : p ≤ r) (hlt : p*r < M) : ∑ s ∈ V, L (p*r) s = ∑ s ∈ V, R (p*r) s := by
    have small : p ≤ D := by
      by_contra! he
      have h := Nat.mul_le_mul he.le (he.le.trans hle)
      rw [sq] at hM
      omega
    have vp := hall p hp small
    have nr : ¬ D*r < p*r := not_lt.mpr (Nat.mul_le_mul_right r small)
    have zr : L (p*r) r = (if D < r then 1 else 0) ∧ R (p*r) r = 0 := by
      simp [L, R, Nat.mul_div_cancel _ hr.pos, vp, nr]
    by_cases hbig : D < r
    · have high : D*p < p*r := by
        rw [mul_comm p r]
        exact Nat.mul_lt_mul_of_pos_right hbig hp.pos
      have zp : L (p*r) p = (if r ∉ V then 1 else 0) ∧ R (p*r) p = 1 := by
        simp [L,R,not_lt.mpr small,Nat.mul_div_cancel_left _ hp.pos,hz,high,high.trans hlt]
      have outside (s : ℕ) (hs : s ∈ V) (hn : s ≠ p) (hm : s ≠ r) :
          L (p*r) s = 0 ∧ R (p*r) s = 0 :=
        off fun hd => (factorCases hp hr (hv s hs) hd).elim hn hm
      by_cases vm : r ∈ V
      · have sub : ({p,r} : Finset ℕ) ⊆ V := insert_subset vp (singleton_subset_iff.mpr vm)
        have hz' (s : ℕ) (hs : s ∈ V) (hn : s ∉ ({p,r} : Finset ℕ)) :
            L (p*r) s = 0 ∧ R (p*r) s = 0 := by
          simp only [mem_insert, mem_singleton, not_or] at hn
          exact outside s hs hn.1 hn.2
        have ne : p ≠ r := by omega
        rw [← sum_subset sub (fun s hs hn => (hz' s hs hn).1),
          ← sum_subset sub (fun s hs hn => (hz' s hs hn).2), sum_pair ne, sum_pair ne]
        simp [zp.1,zp.2,zr.1,zr.2,vm,hbig]
      · rw [sum_eq_single_of_mem p vp, sum_eq_single_of_mem p vp]
        · simp [zp.1,zp.2,vm]
        · exact fun s hs hn => (outside s hs hn (fun e => vm (e ▸ hs))).2
        · exact fun s hs hn => (outside s hs hn (fun e => vm (e ▸ hs))).1
    · have vr := hall r hr (le_of_not_gt hbig)
      have np : ¬ D*p < p*r := by
        rw [mul_comm p r]
        exact not_lt.mpr (Nat.mul_le_mul_right p (le_of_not_gt hbig))
      refine sum_congr rfl fun s hs => ?_
      by_cases hd : s ∣ p*r
      · rcases factorCases hp hr (hv s hs) hd with rfl | rfl
        · simp [L,R,Nat.mul_div_cancel_left _ hp.pos,vr,not_lt.mpr small,np]
        · simp [zr.1,zr.2,hbig]
      · exact (off hd).1.trans (off hd).2.symm
  simp only [countFilter]
  rw [sum_comm, sum_comm (s := V.filter _), sum_comm (s := V.filter _), ← sum_add_distrib]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  change ∑ s ∈ V, L q s = ∑ s ∈ V, R q s
  obtain ⟨_,hlt,h⟩ := ha q hq
  rcases h with ⟨hq',hn⟩ | ⟨p,r,hp,hr,hzp,hzr,rfl⟩
  · refine sum_congr rfl fun s hs => ?_
    obtain ⟨hl,hr⟩ := off (invisiblePrime hv hq' hn hs)
    exact hl.trans hr.symm
  · rcases le_total p r with he | he
    · exact semiprime p r hp hr hzp he hlt
    · rw [mul_comm p r] at hlt ⊢
      exact semiprime r p hr hp hzr he hlt
