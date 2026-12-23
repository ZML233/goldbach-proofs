import Conjectures.LonelyRunner.CommonSafeTime
import Conjectures.LonelyRunner.TopHalfBlockGapAndFullPeriodGcd.Bottom

namespace LRTop

def top {n k : ℕ} (h : k ≤ n) (i : Fin (n-k)) : Fin n := ⟨k + i.val, by omega⟩

theorem topSum {n k : ℕ} (h : k ≤ n) (w : Fin n → ℕ) :
    (∑ i : Fin (n-k), (1 : ℝ) / w (top h i)) =
      ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => k ≤ j.val), (1 : ℝ) / w j := by
  apply Finset.sum_bij (fun i _ => top h i)
  · intro i _; simp [top]
  · intro i _ j _ he; apply Fin.ext; simpa [top] using congrArg Fin.val he
  · intro j hj
    have hjk := (Finset.mem_filter.mp hj).2
    let i : Fin (n-k) := ⟨j.val-k, by omega⟩
    exact ⟨i, Finset.mem_univ _, Fin.ext (show k+(j.val-k)=j.val by omega)⟩
  · intros; rfl

theorem budgetSafe {n k : ℕ} (hk : 0 < k) (hkn : k < n) (h2 : n ≤ 2*k)
    (hm : 2 ≤ n-k) (w : Fin n → ℕ) (hp : ∀ i, 0 < w i) (kp : Fin n)
    (a b : ℝ) (ha : 0 < a)
    (hlen : b-a = 2*((n:ℝ)-k)/(((k:ℝ)+1)*((n:ℝ)+1)*(w kp:ℝ)))
    (hlow : ∀ t ∈ Set.Icc a b, ∀ i : Fin n, i.val < k → 1/((n:ℝ)+1) ≤ rho ((w i:ℝ)*t))
    (hcut : (∑ i : Fin (n-k), (1 : ℝ) / w (top hkn.le i)) <
      (((n:ℝ)-k)*(2*(k:ℝ)-n+1))/(((k:ℝ)+1)*((n:ℝ)+1)*(w kp:ℝ))) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/((n:ℝ)+1) ≤ rho ((w i:ℝ)*t) := by
  classical
  let N := n+1
  let m := n-k
  let L := b-a
  let β : ℝ := 2 / ((n:ℝ)+1)
  let U := fun z : ℝ => β * (⌊z⌋ : ℤ) + min (Int.fract z) β
  let v : Fin (N-1-m) → ℝ := fun i => w ⟨i.val, by dsimp [N,m] at *; omega⟩
  let u : Fin m → ℝ := fun i => w (top hkn.le i)
  have hkR : 0 < (k:ℝ)+1 := by positivity
  have hnR : 0 < (n:ℝ)+1 := by positivity
  have hW : 0 < (w kp:ℝ) := by exact_mod_cast hp kp
  have hD := mul_pos (mul_pos hkR hnR) hW
  have hdiff : 0 < (n:ℝ)-k := sub_pos.mpr (by exact_mod_cast hkn)
  have hL : 0 < L := by dsimp [L]; rw [hlen]; positivity
  have hu (j) : 0 < u j := by dsimp [u]; exact_mod_cast hp (top hkn.le j)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have term (i : Fin m) : U (u i * L) / u i ≤ β*L + β*(1 / u i) := by
    apply (div_le_iff₀ (hu i)).mpr
    have A := mul_le_mul_of_nonneg_left (Int.floor_le (u i * L)) hβ
    have B := min_le_right (Int.fract (u i * L)) β
    have E : (β*L+β*(1/u i))*u i = β*(u i * L)+β := by field_simp [(hu i).ne']
    rw [E]; dsimp [U]; linarith
  have sumBound : (∑ i : Fin m, U (u i * L) / u i) ≤ L := by
    apply (Finset.sum_le_sum (fun i _ => term i)).trans
    have re : (∑ i : Fin m, (β*L + β*(1/u i))) =
        (m:ℝ)*(β*L) + β*(∑ i : Fin m, 1/u i) := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    rw [re]
    have hmR : (m:ℝ) = (n:ℝ)-k := Nat.cast_sub hkn.le
    have e : (m:ℝ) * (β*L) + β * ((((n:ℝ)-k)*(2*(k:ℝ)-n+1)) /
         (((k:ℝ)+1)*((n:ℝ)+1)*(w kp:ℝ))) = L := by
      dsimp [L,β]; rw [hmR,hlen]; field_simp; ring
    exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hcut.le hβ) _) e.le
  have htop := Conjectures.LonelyRunner.CommonSafeTime N m hm (by dsimp [N,m]; omega)
    a L v u (fun _ => 0) ha.le hL
    (fun i => by dsimp [v]; exact_mod_cast hp _) hu
  have low : ∀ t ∈ Set.Icc a (a+L), ∀ i, 1/(N:ℝ) ≤ rho (v i*t) := by
    intro t ht i
    have ht' : t ∈ Set.Icc a b := by simpa [L] using ht
    have hi : i.val < k := by have := i.isLt; dsimp [N,m] at this; omega
    simpa [v,N] using hlow t ht' ⟨i.val, hi.trans hkn⟩ hi
  obtain ⟨t,ht,htpos,_,hi⟩ := htop low (by simpa [U,β,N] using sumBound)
  refine ⟨t,htpos,fun i => ?_⟩
  by_cases hik : i.val < k
  · exact hlow t (by simpa [L] using ht) i hik
  · let j : Fin m := ⟨i.val-k, by dsimp [m]; omega⟩
    have e : top hkn.le j = i := Fin.ext (by dsimp [top,j]; omega)
    simpa [N,u,e,rho] using hi j

end LRTop
