import Conjectures.Goldbach.ZpManyPositive.Identity
import Conjectures.Goldbach.ZpManyPositive.Hyper
import Conjectures.Goldbach.ZpManyPositive.Local
import Conjectures.Goldbach.ZpManyPositive.Global

namespace ZpMass
open Finset Filter
noncomputable section

def block (X : ℕ) := (Ioc X (2*X)).filter Even

def charge (n m : ℕ) : ℝ :=
  (Real.log (n:ℝ))^2 * (weight m ^ 4 * (1 - 2*weight m)) / (n:ℝ)

def splitAtPrime (m : ℕ) : Σ _ : ℕ, ℕ := ⟨m.minFac, m/m.minFac⟩

lemma split_product (m : ℕ) : (splitAtPrime m).1 * (splitAtPrime m).2 = m :=
  Nat.mul_div_cancel' (Nat.minFac_dvd m)

lemma split_prime {n m : ℕ} (hn : 8 ≤ n) (hm : m ∈ composites n) :
    m.minFac.Prime ∧ (m / m.minFac).Prime ∧ m.minFac ≤ m / m.minFac := by
  classical
  obtain ⟨ha, hnp⟩ := mem_filter.mp hm
  have hm2 := min_two hn ha
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  refine ⟨hp, ?_, Nat.minFac_le_div (by omega) hnp⟩
  obtain ⟨u,v,hu,hv,he⟩ := (mem_filter.mp ha).2.1.resolve_left hnp
  have hd : m.minFac ∣ u*v := by rw [← he]; exact Nat.minFac_dvd m
  rcases hp.dvd_mul.mp hd with h | h
  · have heq := (Nat.prime_dvd_prime_iff_eq hp hu).mp h
    rw [heq, he, Nat.mul_div_cancel_left _ hu.pos]
    exact hv
  · have heq := (Nat.prime_dvd_prime_iff_eq hp hv).mp h
    rw [heq, he, Nat.mul_comm, Nat.mul_div_cancel_left _ hv.pos]
    exact hu

def triples (Y : ℕ) : Finset ((Σ _ : ℕ, ℕ) × ℕ) :=
  ((Nat.sqrt Y).primesLE.sigma fun a => (Y/a).primesLE) ×ˢ Y.primesLE

def tripleMass (t : (Σ _ : ℕ, ℕ) × ℕ) : ℝ :=
  Real.log (t.1.1:ℝ) * Real.log (t.1.2:ℝ) * Real.log (t.2:ℝ)

lemma sum_triples (Y : ℕ) :
    (∑ t ∈ triples Y, tripleMass t) = hyper Y * Chebyshev.theta Y := by
  rw [triples, sum_product, hyper, Chebyshev.theta_eq_sum_primesLE_log, sum_sigma]
  simp only [tripleMass, sum_mul, mul_sum]
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  exact sum_comm

def mark (z : Σ _ : ℕ, ℕ) : (Σ _ : ℕ, ℕ) × ℕ :=
  (splitAtPrime z.2, z.1 - z.2)

lemma bounds {n m : ℕ} (hm : m ∈ composites n) :
    m < n ∧ n ≤ 4*m ∧ 4*m ≤ 3*n ∧ (n-m).Prime := by
  classical
  obtain ⟨hi, _, hq⟩ := mem_filter.mp (mem_filter.mp hm).1
  obtain ⟨hr, hlo, hhi, _⟩ := mem_filter.mp hi
  exact ⟨mem_range.mp hr, hlo, hhi, hq⟩

def domain (X : ℕ) : Finset (Σ _ : ℕ, ℕ) := (block X).sigma composites

lemma mark_inj (X : ℕ) : Set.InjOn mark (↑(domain X) : Set (Σ _ : ℕ, ℕ)) := by
  rintro ⟨n,m⟩ hz ⟨r,s⟩ hw he
  have hm : m < n := (bounds (mem_sigma.mp hz).2).1
  have hs : s < r := (bounds (mem_sigma.mp hw).2).1
  have ha : splitAtPrime m = splitAtPrime s := congrArg Prod.fst he
  have hb : n-m = r-s := congrArg Prod.snd he
  have hms : m = s := by rw [← split_product m, ha, split_product s]
  have hnr : n = r := by omega
  rw [hms, hnr]

lemma mark_mem {X : ℕ} (hx : 8 ≤ X) : (domain X).image mark ⊆ triples (3*X/2) := by
  intro t ht
  obtain ⟨⟨n,m⟩, hz, rfl⟩ := mem_image.mp ht
  obtain ⟨hn, hm⟩ := mem_sigma.mp hz
  change n ∈ block X at hn
  change m ∈ composites n at hm
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  obtain ⟨_,hm1,hm2,hq⟩ := bounds hm
  obtain ⟨ha,hb,_⟩ := split_prime (by omega) hm
  have hmy : m ≤ 3*X/2 := by omega
  have hmpos : 0 < m := by omega
  have hfac := Nat.minFac_sq_le_self hmpos (mem_filter.mp hm).2
  apply mem_product.mpr
  exact ⟨mem_sigma.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_sqrt'.mpr (hfac.trans hmy), ha⟩,
    Nat.mem_primesLE.mpr ⟨Nat.div_le_div_right hmy, hb⟩⟩,
    Nat.mem_primesLE.mpr ⟨show n-m ≤ 3*X/2 by omega, hq⟩⟩

lemma loss_bound : ∀ᶠ X : ℕ in atTop, (∑ n ∈ block X, loss n) ≤ (9/100:ℝ) * X := by
  filter_upwards [local_bound, global_bound, eventually_ge_atTop (8:ℕ)] with X hl hg hx
  apply hg
  have eq : (∑ n ∈ block X, loss n) = ∑ z ∈ domain X, charge z.1 z.2 := by
    rw [domain, sum_sigma]
    simp only [loss, cost, charge, mul_sum, sum_div]
  rw [eq, ← sum_triples, mul_sum, mul_sum]
  apply Finset.sum_le_sum_of_injOn mark (mark_inj X) (mark_mem hx)
  · rintro ⟨n,m⟩ hz
    obtain ⟨hn, hm⟩ := mem_sigma.mp hz
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp (mem_filter.mp hn).1
    obtain ⟨_,hm1,hm2,_⟩ := bounds hm
    obtain ⟨ha,_,hab⟩ := split_prime (by omega) hm
    exact hl n m m.minFac (m/m.minFac) hlo hhi hm1 hm2 ha.two_le hab (split_product m).symm
  · intro t ht _
    obtain ⟨hab,hq⟩ := mem_product.mp ht
    obtain ⟨ha,hb⟩ := mem_sigma.mp hab
    have pos {u v : ℕ} (hu : u ∈ v.primesLE) : 0 ≤ Real.log (u:ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hu).one_le)
    exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (pos ha) (pos hb)) (pos hq))

end
end ZpMass
