import Mathlib
import Conjectures.Goldbach.ZpFactorGap
import Conjectures.Goldbach.ZpMomentInversion

namespace ZpMass
open Finset
noncomputable section

def weight (m : ℕ) : ℝ := Real.log (m.minFac : ℝ) / Real.log (m : ℝ)

def window (N : ℕ) := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)

def support (N : ℕ) : Finset ℕ := by
  classical
  let ok := fun m : ℕ => m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b
  exact (window N).filter (fun m => ok m ∧ (N-m).Prime)

def pairs (N : ℕ) := (support N).filter (fun m => m.Prime)

def composites (N : ℕ) := (support N).filter (fun m => ¬ m.Prime)

def cost (N : ℕ) : ℝ := ∑ m ∈ composites N, (weight m)^4 * (1 - 2 * weight m)

def mainTerm (N : ℕ) : ℝ := (Real.log (N:ℝ))^2 * ((pairs N).card : ℝ) / (N:ℝ)
def loss (N : ℕ) : ℝ := (Real.log (N:ℝ))^2 * cost N / (N:ℝ)

def spectral : (N : ℕ) → NeZero N → ℝ := by
  classical
  exact fun (N : ℕ) (hN : NeZero N) =>
      letI : NeZero N := hN
      let I := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
      let ok := fun m : ℕ => m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b
      let x := fun m : ℕ => Real.log (m.minFac : ℝ) / Real.log (m:ℝ)
      let D := fun m : ℕ => if m.Prime then (1:ℝ) else 0
      let J := fun (k m : ℕ) => if ok m then (x m)^k else (0:ℝ)
      let W := fun (g : ℕ → ℝ) (χ : DirichletCharacter ℂ N) => ∑ m ∈ I, (g m : ℂ) * star (χ m)
      let C := fun k : ℕ => (∑ χ : DirichletCharacter ℂ N, χ (-1) * W (J k) χ * star (W D χ)).re / (N.totient : ℝ)
      let A := I.filter (fun m => ok m ∧ (N-m).Prime)
      let B := A.filter (fun m => m.Prime)
      let Q := A.filter (fun m => ¬ m.Prime)
      2*C 5 - C 4

lemma min_two {N m : ℕ} (hn : 8 ≤ N) (hm : m ∈ support N) : 2 ≤ m := by
  classical
  have h : N ≤ 4*m := (mem_filter.mp (mem_filter.mp hm).1).2.1
  omega

lemma loss_nonneg {N : ℕ} (hn : 8 ≤ N) : 0 ≤ loss N := by
  have hc : 0 ≤ cost N := by
    apply sum_nonneg
    intro m hm
    obtain ⟨h, hp⟩ := mem_filter.mp hm
    have hhalf : weight m ≤ 1/2 := ((Conjectures.Goldbach.ZpFactorGap m
      (min_two hn h)).2 hp).2.1
    exact mul_nonneg (by positivity) (by linarith)
  unfold loss
  positivity

lemma decompose (N : ℕ) [hN : NeZero N] (hn : 8 ≤ N) (he : Even N) :
    spectral N hN = ((pairs N).card : ℝ) - cost N := by
  classical
  let I := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
  let ok := fun m : ℕ => m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b
  let x := fun m : ℕ => Real.log (m.minFac : ℝ) / Real.log (m:ℝ)
  let D := fun m : ℕ => if m.Prime then (1:ℝ) else 0
  let J := fun (k m : ℕ) => if ok m then (x m)^k else (0:ℝ)
  let W := fun (g : ℕ → ℝ) (χ : DirichletCharacter ℂ N) => ∑ m ∈ I, (g m : ℂ) * star (χ m)
  let C := fun k : ℕ => (∑ χ : DirichletCharacter ℂ N, χ (-1) * W (J k) χ * star (W D χ)).re / (N.totient : ℝ)
  have inv (k : ℕ) : C k = ∑ m ∈ support N, weight m ^ k :=
    Conjectures.Goldbach.ZpMomentInversion N hn he k
  change 2 * C 5 - C 4 = _
  rw [inv 5, inv 4, mul_sum, ← sum_sub_distrib,
    ← sum_filter_add_sum_filter_not (support N) Nat.Prime]
  have hb : (∑ m ∈ pairs N, (2 * weight m ^ 5 - weight m ^ 4)) =
      ((pairs N).card : ℝ) := by
    calc
      _ = ∑ _m ∈ pairs N, (1:ℝ) := by
        apply sum_congr rfl
        intro m hm
        obtain ⟨h, hp⟩ := mem_filter.mp hm
        have h1 : weight m = 1 := (Conjectures.Goldbach.ZpFactorGap m (min_two hn h)).1 hp
        rw [h1]
        norm_num
      _ = _ := by simp
  have hq : (∑ m ∈ composites N, (2 * weight m ^ 5 - weight m ^ 4)) = -cost N := by
    unfold cost
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro m _
    ring
  exact (congrArg₂ (· + ·) hb hq).trans (sub_eq_add_neg _ _).symm

lemma threshold (N : ℕ) [hN : NeZero N] (hn : 8 ≤ N) (he : Even N) (c : ℝ) :
    c ≤ mainTerm N - loss N ↔ c * (N:ℝ) ≤ (Real.log (N:ℝ))^2 * spectral N hN := by
  rw [decompose N hn he, mainTerm, loss, ← sub_div, ← mul_sub]
  exact le_div_iff₀ (by positivity)

end
end ZpMass
