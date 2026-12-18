import QuarterIncidence11
namespace QuarterFifth.Dyadic11
open Finset
noncomputable section

def full (L U s j : ℕ) : ℂ :=
  if (L+2^j-1)/2^j ≤ s/2^j ∧ s/2^j < U/2^j then 1 else 0

theorem step (L U s j : ℕ) :
    (if s/2^j ∈ edge ((L+2^j-1)/2^j) (U/2^j) then (1:ℂ) else 0) =
    full L U s j - full L U s (j+1) := by
  have hp : 0 < 2^j := by positivity
  have he : (L+2^(j+1)-1)/2^(j+1) = ((L+2^j-1)/2^j+1)/2 := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul, show L+2^j*2-1 = L+2^j-1+2^j by omega,
      Nat.add_div_right _ hp]
  unfold full
  rw [he, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  simp only [edge, mem_filter, mem_Ico]
  split_ifs <;> first | norm_num; done | omega

theorem cover (L U s J : ℕ) (hu : U < 2^J) :
    (∑ j ∈ range J, if s/2^j ∈ edge ((L+2^j-1)/2^j) (U/2^j) then (1:ℂ) else 0) =
    if L ≤ s ∧ s < U then 1 else 0 := by
  simp_rw [step]
  rw [sum_range_sub']
  simp [full, Nat.div_eq_of_lt hu]

abbrev alpha11 (ok : ℕ → Bool) (j : ℕ) :=
  incidence (leftRows ok) (leftBlocks (2^j))
abbrev beta11 (T : Parents) (L U : Endpoint) (j : ℕ) :=
  incidence T (rightBlocks (2^j) L U)

def raw (ok : ℕ → Bool) (T : Parents) (L U : Endpoint) (s v : ℕ) : ℂ :=
  if ok s then ((T v).filter fun p => L v p ≤ s ∧ s < U v p).card else 0

theorem kernel (ok : ℕ → Bool) (T : Parents) (L U : Endpoint) (s v J M : ℕ)
    (hs : s < M) (hu : ∀ p ∈ T v, U v p < 2^J) :
    raw ok T L U s v = ∑ j ∈ range J, ∑ i ∈ range M,
      alpha11 ok j i s * beta11 T L U j i v := by
  unfold raw
  split
  next h =>
    have hα (j i : ℕ) : alpha11 ok j i s = if i = s/2^j then 1 else 0 := by
      by_cases e : i = s/2^j <;> simp [alpha11, incidence, leftRows, leftBlocks, h, e]
    simp_rw [hα, ite_mul, one_mul, zero_mul, sum_ite_eq']
    have hi (j : ℕ) : s/2^j ∈ range M := mem_range.mpr ((Nat.div_le_self _ _).trans_lt hs)
    simp only [ite_eq_left (hi _)]
    unfold beta11 incidence rightBlocks
    simp_rw [← sum_boole]
    rw [sum_comm]
    exact sum_congr rfl fun p hp => (cover _ _ _ _ (hu p hp)).symm
  next h => simp [alpha11, incidence, leftRows, h]

def bilinear (S V : Finset ℕ) (c : ℕ → ℕ → ℂ) (f g : ℕ → ℂ) :=
  ∑ s ∈ S, ∑ v ∈ V, c s v * (f s * g v)

theorem rearrange (ok : ℕ → Bool) (T : Parents) (L U : Endpoint)
    (S V : Finset ℕ) (f g : ℕ → ℂ) (J M : ℕ)
    (hs : ∀ s ∈ S, s < M) (hu : ∀ v ∈ V, ∀ p ∈ T v, U v p < 2^J) :
    bilinear S V (raw ok T L U) f g =
    ∑ j ∈ range J, ∑ i ∈ range M,
      (∑ s ∈ S, alpha11 ok j i s * f s) * (∑ v ∈ V, beta11 T L U j i v * g v) := by
  unfold bilinear
  calc
    _ = ∑ s ∈ S, ∑ v ∈ V, ∑ j ∈ range J, ∑ i ∈ range M,
        (alpha11 ok j i s * f s) * (beta11 T L U j i v * g v) := by
      refine sum_congr rfl fun s h => sum_congr rfl fun v h' => ?_
      rw [kernel ok T L U s v J M (hs s h) (hu v h'), sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by
      simp_rw [sum_mul_sum, ← sum_product' (range J) (range M), ← sum_product' S V]
      rw [sum_comm]

open scoped Classical
theorem strip_total (m l k D B N J : ℕ) (ok : ℕ → Bool) (T : Parents) (L U : Endpoint)
    (hd : 0 < D) (hb : N^3 ≤ B^50) (hn : 0 < N)
    (hv : ∃ s : ℕ, k*s < N ∧ N^3 ≤ s^50)
    (ht : ∀ v ∈ Ico 1 (1+k), T v ⊆ powersetCard 2 (v.primeFactors.filter fun p => B ≤ p))
    (hu : ∀ v ∈ Ico 1 (1+k), ∀ p ∈ T v, U v p < 2^J) :
    (∑ r ∈ Icc 1 (2*D), |weight D r| *
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
        ‖bilinear (Ico m (m+l)) (Ico 1 (1+k)) (raw ok T L U)
          (fun s => ψ s) (fun v => ψ v)‖) ≤
    J * (1 / (D : ℝ) * (Real.sqrt l + 2*D) * (Real.sqrt k + 2*D) *
      (Real.sqrt l * Real.sqrt ((k : ℝ) * 22050))) := by
  let S := Ico m (m+l)
  let V := Ico 1 (1+k)
  let P := range J ×ˢ range (m+l)
  let chars (r : ℕ) := (univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive)
  let F (x : ℕ × ℕ) (r : ℕ) (ψ : DirichletCharacter ℂ r) :=
    ‖∑ s ∈ S, alpha11 ok x.1 x.2 s * ψ s‖ * ‖∑ v ∈ V, beta11 T L U x.1 x.2 v * ψ v‖
  have bound (r : ℕ) (ψ : DirichletCharacter ℂ r) :
      ‖bilinear S V (raw ok T L U) (fun s => ψ s) (fun v => ψ v)‖ ≤
      ∑ x ∈ P, F x r ψ := by
    rw [rearrange ok T L U S V _ _ J (m+l) (fun _ h => (mem_Ico.mp h).2) hu,
      ← sum_product' (range J) (range (m+l))]
    exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => norm_mul _ _)
  let G (x : ℕ × ℕ) (r : ℕ) := |weight D r| * ∑ ψ ∈ chars r, F x r ψ
  refine le_trans (b := ∑ r ∈ Icc 1 (2*D), ∑ x ∈ P, G x r) ?_ ?_
  · refine sum_le_sum fun r _ => ?_
    unfold G
    rw [← mul_sum, sum_comm]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun ψ _ => bound r ψ) (abs_nonneg _)
  · rw [sum_comm]
    unfold P
    rw [sum_product]
    refine (sum_le_sum (fun j _ => strip_scale (range (m+l)) m l k D (2^j) B N
      ok T L U hd (by positivity) hb hn hv ht)).trans_eq ?_
    simp
#print axioms strip_total
theorem unique_scale (L U s J : ℕ) (hu : U < 2^J) (hs : L ≤ s ∧ s < U) :
    ((range J).filter fun j => s/2^j ∈ edge ((L+2^j-1)/2^j) (U/2^j)).card = 1 := by
  have h := cover L U s J hu
  rw [sum_boole, ite_eq_left hs] at h
  exact_mod_cast h

#print axioms unique_scale
#print axioms rearrange
end
end QuarterFifth.Dyadic11
