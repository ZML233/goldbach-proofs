import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Rows
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Complex.Basic

/- Split the sum according to the complementary factor d after
   removing one copy of the largest prime. Repeated primes have
   a single representation in this decomposition. -/
noncomputable section
namespace L4Edge
open Finset
open scoped Classical

variable {H n d p q r z : ℕ} {a : ℕ → ℝ}

theorem Last.maximal (hd : 0 < d) (hp : Last d p) (hr : r.Prime) (he : r ∣ p*d) :
    r ≤ p := by
  rcases hr.dvd_mul.mp he with ht|ht
  · exact Nat.le_of_dvd hp.1.pos ht
  exact hp.2 _ (hr.mem_primeFactors ht hd.ne')

theorem last_exists (hn : 1 < n) :
    ∃ d p : ℕ, 0 < d ∧ Last d p ∧ p*d = n := by
  have hn₀ := zero_lt_one.trans hn
  have he : n.primeFactors.Nonempty :=
    ⟨_,(Nat.minFac_prime hn.ne').mem_primeFactors (Nat.minFac_dvd n) hn₀.ne'⟩
  let p := n.primeFactors.max' he
  have hp : p ∈ n.primeFactors := max'_mem _ _
  have hv := Nat.dvd_of_mem_primeFactors hp
  have hm := Nat.prime_of_mem_primeFactors hp
  refine ⟨n/p,p,Nat.div_pos (Nat.le_of_dvd hn₀ hv) hm.pos,⟨hm,?_⟩,Nat.mul_div_cancel' hv⟩
  intro q hq
  exact le_max' _ _ (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hv) hn₀.ne' hq)

def column (H d : ℕ) (a : ℕ → ℝ) : Finset ℕ :=
  (Icc 1 H).filter fun p => Last d p ∧ a (p*d) ≠ 0

theorem column_sum (hs : ∀ n : ℕ, a n ≠ 0 → 1 < n ∧ n ≤ H)
    (f : ℕ → ℂ) :
    (∑ n ∈ (Icc 1 H).filter (fun n => a n ≠ 0), f n) =
    ∑ d ∈ Icc 1 H, ∑ p ∈ column H d a, f (p*d) := by
  symm
  rw [sum_sigma']
  refine sum_bij (fun b _ => b.2*b.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨d,p⟩ ht
    obtain ⟨_,hp⟩ := mem_sigma.mp ht
    obtain ⟨_,_,hn⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hs _ hn).1.le,(hs _ hn).2⟩,hn⟩
  · rintro ⟨d,p⟩ ht ⟨e,q⟩ hu he
    obtain ⟨hd,hp⟩ := mem_sigma.mp ht
    obtain ⟨he',hq⟩ := mem_sigma.mp hu
    have hp' : Last d p := (mem_filter.mp hp).2.1
    have hq' : Last e q := (mem_filter.mp hq).2.1
    change p*d = q*e at he
    have h₁ := hp'.maximal (mem_Icc.mp hd).1 hq'.1 (by rw [he];exact dvd_mul_right _ _)
    have h₂ := hq'.maximal (mem_Icc.mp he').1 hp'.1 (by rw [← he];exact dvd_mul_right _ _)
    obtain rfl := le_antisymm h₁ h₂
    obtain rfl := Nat.eq_of_mul_eq_mul_left hp'.1.pos he
    rfl
  · intro n hn
    obtain ⟨hi,hv⟩ := mem_filter.mp hn
    obtain ⟨d,p,hd,hp,rfl⟩ := last_exists (hs _ hv).1
    have hu := (mem_Icc.mp hi).2
    refine ⟨⟨d,p⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd,?_⟩,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hp.1.pos,?_⟩,hp,hv⟩⟩,rfl⟩
    · exact (Nat.le_mul_of_pos_left _ hp.1.pos).trans hu
    exact (Nat.le_mul_of_pos_right _ hd).trans hu

theorem column_interval (hd : 0 < d) (ha : Regular a)
    (he : (column H d a).Nonempty) (ψ : ℕ → ℂ) (hm : ∀ x y, ψ (x*y) = ψ x * ψ y) :
    let u := (column H d a).min' he
    let v := (column H d a).max' he
    ∃ (c : ℝ) (g : ℕ → ℝ), |c| ≤ 1 ∧ Antitone g ∧ (∀ r, 0 ≤ g r ∧ g r ≤ 2) ∧
      (∑ p ∈ column H d a, (a (p*d):ℂ)*ψ (p*d)) =
      (c:ℂ)*ψ d * ∑ p ∈ (Icc u v).filter Nat.Prime, ((g p - 1:ℝ):ℂ)*ψ p := by
  let u := (column H d a).min' he
  let v := (column H d a).max' he
  have hu : u ∈ column H d a := min'_mem _ _
  have hv : v ∈ column H d a := max'_mem _ _
  obtain ⟨hu₀,hu₁,hu₂⟩ := mem_filter.mp hu
  obtain ⟨hv₀,hv₁,hv₂⟩ := mem_filter.mp hv
  obtain ⟨c,g,hc,hg,hg',hg''⟩ := ha d u v hd hu₁ hv₁ (min'_le _ _ hv) hu₂ hv₂
  refine ⟨c,g,hc,hg,hg',?_⟩
  calc
    _ = ∑ p ∈ (Icc u v).filter Nat.Prime, (a (p*d):ℂ)*ψ (p*d) := by
      apply sum_subset
      · intro p hp
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨min'_le _ _ hp,le_max' _ _ hp⟩,
          (mem_filter.mp hp).2.1.1⟩
      intro p hp ht
      obtain ⟨hi,hp⟩ := mem_filter.mp hp
      obtain ⟨hu',hv'⟩ := mem_Icc.mp hi
      have hz : a (p*d) = 0 := by
        by_contra hn
        exact ht (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hv'.trans (mem_Icc.mp hv₀).2⟩,
          hu₁.middle hp hu',hn⟩)
      simp [hz]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      obtain ⟨ht,hp⟩ := mem_filter.mp hp
      rw [hg'' _ hp (mem_Icc.mp ht).1 (mem_Icc.mp ht).2,hm,Complex.ofReal_mul]
      ring

end L4Edge
end
