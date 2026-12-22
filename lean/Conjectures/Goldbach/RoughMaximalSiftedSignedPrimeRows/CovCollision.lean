import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.CovBasic

-- Adapted from allezgavin, RoughAsymmetricMaximalSiftedCovariance.Collision (Codex, GPT-6.3-Astra and GPT-6.2-Sol).
noncomputable section
open Finset
open scoped Classical
namespace QCov

variable {N d q R U V : ℕ} {η : ℝ}

theorem dsub (hr : R ≤ N) : D N η R ⊆ Icc 1 N := by
  intro i hi
  obtain ⟨a,b,_⟩ := dmem hi
  exact mem_Icc.mpr ⟨a,b.trans hr⟩

theorem dcard (N R : ℕ) (η : ℝ) : ((D N η R).card:ℝ) ≤ R := by
  exact_mod_cast (card_filter_le _ _).trans (by simp [Nat.card_Icc] : (Icc 1 R).card ≤ R)

theorem recip (h : B N η) : ∑ n ∈ Icc 1 N, (n:ℝ)⁻¹ ≤ A N := by
  simpa [one_div, A, L, ReflectedTail.M] using ReflectedTail.allMoments N (np h) 0

theorem recD (h : B N η) (hr : R ≤ N) : ∑ n ∈ D N η R, (n:ℝ)⁻¹ ≤ A N :=
  (sum_le_sum_of_subset_of_nonneg (dsub hr) (fun _ _ _ => by positivity)).trans (recip h)

private def hit (p n : ℕ) : ℝ := if p ∣ n then (n:ℝ)⁻¹ else 0
private theorem hit_pos (p n : ℕ) : 0 ≤ hit p n := by unfold hit; split <;> positivity

private theorem hit_sum (h : B N η) (hr : R ≤ N) (p : ℕ) (hp : 1 ≤ p) :
    (∑ n ∈ D N η R, hit p n) ≤ A N * (p:ℝ)⁻¹ := by
  refine (sum_le_sum_of_subset_of_nonneg (dsub hr) (fun _ _ _ => hit_pos _ _)).trans ?_
  unfold hit
  rw [← sum_filter]
  refine ReflectedTail.mult_bound hp (fun n => (n:ℝ)⁻¹) (fun _ => by positivity) _ ?_
  simp only [Nat.cast_mul, mul_inv_rev, ← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self N p))
    (fun _ _ _ => by positivity)).trans (recip h)

def conflict (d q : ℕ) : ℝ := if d.Coprime q then 0 else (d:ℝ)⁻¹ * (q:ℝ)⁻¹

theorem collides (h : B N η) (hu : U ≤ N) (hv : V ≤ N) :
    (∑ d ∈ D N η U, ∑ q ∈ D N η V, conflict d q) ≤ 4 * A N ^ 2 / z N η := by
  let c := max 1 ⌊z N η/2⌋₊
  have hc : 1 ≤ c := le_max_left _ _
  have hc' : z N η ≤ 4 * (c:ℝ) := by
    have h₁ : (1:ℝ) ≤ c := by exact_mod_cast hc
    have h₂ : (⌊z N η/2⌋₊:ℝ) ≤ c := by exact_mod_cast (le_max_right 1 ⌊z N η/2⌋₊)
    linarith [Nat.lt_floor_add_one (z N η/2)]
  have hs : (∑ p ∈ Ioc c N, ((p^2:ℕ):ℝ)⁻¹) ≤ 4 / z N η :=
    (ReflectedTail.tail_sq N c hc).trans (by
      rw [div_le_div_iff₀ (by exact_mod_cast hc : (0:ℝ) < c) (zp h)]
      linarith)
  have hw (d : ℕ) (hd : d ∈ D N η U) (q : ℕ) (_hq : q ∈ D N η V) :
      conflict d q ≤ ∑ p ∈ Ioc c N, hit p d * hit p q := by
    unfold conflict
    split
    · exact sum_nonneg fun p _ => mul_nonneg (hit_pos _ _) (hit_pos _ _)
    · rename_i hg
      obtain ⟨p,hp,ha,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hg
      obtain ⟨hd0,hdu,hdo,_⟩ := dmem hd
      have hl := hdo.2.2 p (Nat.mem_primeFactors.mpr ⟨hp,ha,hd0.ne'⟩)
      have hp' : p ∈ Ioc c N := mem_Ioc.mpr ⟨max_lt hp.one_lt
        ((Nat.floor_lt (by linarith [zp h] : 0 ≤ z N η / 2)).mpr (by linarith [zp h])),
          (Nat.le_of_dvd hd0 ha).trans (hdu.trans hu)⟩
      simpa only [hit,ha,hb,↓reduceIte] using single_le_sum
        (f := fun p => hit p d * hit p q) (fun p _ => mul_nonneg (hit_pos _ _) (hit_pos _ _)) hp'
  calc
    _ ≤ ∑ d ∈ D N η U, ∑ q ∈ D N η V, ∑ p ∈ Ioc c N, hit p d * hit p q :=
      sum_le_sum fun d hd => sum_le_sum fun q hq => hw d hd q hq
    _ = ∑ p ∈ Ioc c N, (∑ d ∈ D N η U, hit p d) * ∑ q ∈ D N η V, hit p q := by
      simp only [sum_mul]
      simp only [mul_sum]
      rw [sum_comm (s := Ioc c N) (t := D N η U)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ p ∈ Ioc c N, A N ^ 2 * ((p^2:ℕ):ℝ)⁻¹ := by
      refine sum_le_sum ?_
      intro p hp
      have hp0 := hc.trans (mem_Ioc.mp hp).1.le
      refine (mul_le_mul (hit_sum h hu p hp0) (hit_sum h hv p hp0)
        (sum_nonneg fun _ _ => hit_pos _ _) (mul_nonneg (ap h).le (by positivity))).trans ?_
      push_cast
      rw [← inv_pow]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hs (sq_nonneg (A N))).trans (le_of_eq (by ring))

end QCov
