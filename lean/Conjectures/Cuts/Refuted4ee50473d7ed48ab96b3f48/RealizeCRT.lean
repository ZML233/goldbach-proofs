import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.RealizeBase
import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.RealizeSieve

/-!
The modulus contains the prescribed labels and all primes up to the
cutoff. The two targets for each remaining prime are checked using a
one-dimensional sieve on the multiplier of this modulus.
-/

namespace Drift.Realize
open Finset

variable {S : Finset ℕ} {p v : ℕ → ℕ} {Q D H q n r y X : ℕ}

/-- The modulus involves each of its prime factors exactly once. -/
def factors (S : Finset ℕ) (p : ℕ → ℕ) (Q : ℕ) : Finset ℕ :=
  ((range (Q+1)).filter Nat.Prime) ∪ S.image p

theorem factors_prime (hp : ∀ y ∈ S, (p y).Prime) (h : q ∈ factors S p Q) :
    q.Prime := by
  rcases mem_union.mp h with h | h
  · exact (mem_filter.mp h).2
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact hp _ hz

theorem mem_factors_small (S : Finset ℕ) (p : ℕ → ℕ) (hq : q.Prime) (hl : q ≤ Q) :
    q ∈ factors S p Q :=
  mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hq⟩)

theorem mem_factors_label (p : ℕ → ℕ) (Q : ℕ) (hy : y ∈ S) :
    p y ∈ factors S p Q :=
  mem_union_right _ (mem_image_of_mem p hy)

theorem mem_of_prime_dvd {A : Finset ℕ} (hA : ∀ z ∈ A, Nat.Prime z) (hq : q.Prime)
    (hd : q ∣ modulus A) : q ∈ A := by
  by_contra hn
  have hc : q.Coprime (modulus A) := Nat.Coprime.prod_right
    (fun i hi => (Nat.coprime_primes hq (hA i hi)).mpr (fun he => hn (he.symm ▸ hi)))
  exact (hq.coprime_iff_not_dvd.mp hc) hd

theorem factors_size (hQ : Q ≤ H) (hH : 0 < H)
    (hp : ∀ y ∈ S, p y ≤ H) :
    modulus (factors S p Q) ≤ H^(Q + 1 + S.card) := by
  have hc : (factors S p Q).card ≤ Q+1+S.card := by
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ card_image_le)
    exact (card_filter_le _ _).trans_eq (card_range _)
  calc
    _ ≤ ∏ _i ∈ factors S p Q, H := by
      apply prod_le_prod
      intro i hi
      rcases mem_union.mp hi with hs | hs
      · exact (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hs).1)).trans hQ
      · obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
        exact hp _ hz
    _ = H^(factors S p Q).card := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right hH hc

private theorem dvd210 {z : ℕ}
    (h : ∀ q : ℕ, q.Prime → q ≤ 7 → q ∣ z) : 210 ∣ z := by
  have h6 := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd
    (h 2 (by decide) (by decide)) (h 3 (by decide) (by decide))
  have h30 := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd h6
    (h 5 (by decide) (by decide))
  exact (show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd h30
    (h 7 (by decide) (by decide))

private theorem neg_residue (y : ℕ) (hq : q.Prime) :
    q ∣ q - y % q + y := by
  have hlt := Nat.mod_lt y hq.pos
  have he : q - y % q + y = q + q * (y / q) := by
    have hi := Nat.div_add_mod y q
    omega
  rw [he]
  exact Nat.dvd_add (dvd_refl _) (Nat.dvd_mul_right _ _)

structure Datum (S : Finset ℕ) (p : ℕ → ℕ) (Q D r : ℕ) : Prop where
  bound : r < D
  mult : 210 ∣ D
  residue : 210 ∣ r
  small : ∀ q : ℕ, q.Prime → q ≤ Q → q ∣ D
  label : ∀ y ∈ S, p y ∣ D ∧ p y ∣ r + y
  avoid : ∀ y ∈ S, ∀ q : ℕ, q.Prime → q < p y → q ∣ D → ¬ q ∣ r + y

theorem solve_crt (hQ : 7 ≤ Q)
    (hp : ∀ y ∈ S, (p y).Prime ∧ Q < p y)
    (hi : Set.InjOn p (↑S : Set ℕ))
    (hd : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → ¬ y ≡ z [MOD p y])
    (hv : ∀ q : ℕ, q.Prime → q ≤ Q → (∀ y ∈ S, ¬ q ∣ v q + y) ∧
      (q ≤ 7 → v q = 0)) :
    ∃ r : ℕ, Datum S p Q (modulus (factors S p Q)) r := by
  classical
  let A := factors S p Q
  let D := modulus A
  have hA (q) (hh : q ∈ A) : Nat.Prime q :=
    factors_prime (fun y hy => (hp y hy).1) hh
  have hdiv (q) (hh : q ∈ A) : q ∣ D := dvd_prod_of_mem (fun i => i) hh
  have hs (q) (hq : Nat.Prime q) (hl : q ≤ Q) : q ∣ D :=
    hdiv _ (mem_factors_small S p hq hl)
  let residue (q : ℕ) :=
    if q ≤ Q then v q
    else if h : ∃ y ∈ S, p y = q then q - h.choose % q else 0
  obtain ⟨r,hr,hrm⟩ := crt_residue hA residue
  have hv' (q) (hq : Nat.Prime q) (hl : q ≤ Q) : r ≡ v q [MOD q] := by
    have hm := hrm q (mem_factors_small S p hq hl)
    simpa only [residue, ite_eq_left hl, Nat.ModEq] using hm
  have hlabel (y) (hy : y ∈ S) : p y ∣ D ∧ p y ∣ r + y := by
    have hm : p y ∈ A := mem_factors_label p Q hy
    have hex : ∃ z ∈ S, p z = p y := ⟨y,hy,rfl⟩
    have he : hex.choose = y := hi hex.choose_spec.1 hy hex.choose_spec.2
    have hres : r ≡ p y - y % p y [MOD p y] := by
      simpa only [residue, ite_eq_right (hp y hy).2.not_ge, dite_eq_left hex, he, Nat.ModEq] using hrm _ hm
    exact ⟨hdiv _ hm, ((hres.add_right y).dvd_iff (dvd_refl _)).mpr
      (neg_residue y (hp y hy).1)⟩
  refine ⟨r,hr,dvd210 (fun q hq hl => hs q hq (hl.trans hQ)), ?_, hs, hlabel, ?_⟩
  · apply dvd210
    intro q hq hl
    have hle := hl.trans hQ
    rw [← Nat.modEq_zero_iff_dvd, ← (hv q hq hle).2 hl]
    exact hv' _ hq hle
  · intro y hy q hq hlt hdvd hbad
    by_cases hle : q ≤ Q
    · exact (hv q hq hle).1 y hy (((hv' q hq hle).add_right y).dvd_iff
        (dvd_refl _)|>.mp hbad)
    have hm := mem_of_prime_dvd hA hq hdvd
    rcases mem_union.mp hm with hm' | hm'
    · exact hle (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hm').1))
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hm'
    have hne : z ≠ y := by rintro rfl; exact (Nat.lt_irrefl _) hlt
    apply hd z hz y hy hne
    exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl r)
      ((Nat.modEq_zero_iff_dvd.mpr (hlabel z hz).2).trans (Nat.modEq_zero_iff_dvd.mpr hbad).symm)

end Drift.Realize
