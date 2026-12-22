import Conjectures.Goldbach.RoughHyperbolaErrorAtArbitraryResidues.Window
open Finset
open scoped Classical
namespace Rhe
noncomputable section

theorem periods (T : ℕ → ℝ) {Q : ℕ} (hq : 0 < Q)
    (h : ∀ x, T (Q+x) = T x) (z : ∑ x ∈ range Q, T x = 0) (n : ℕ) :
    ∑ x ∈ range n, T x = ∑ x ∈ range (n % Q), T x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < Q
    · rw [Nat.mod_eq_of_lt hn]
    have le := le_of_not_gt hn
    calc
      _ = ∑ x ∈ range (Q+(n-Q)), T x := by rw [Nat.add_sub_of_le le]
      _ = ∑ x ∈ range (n-Q), T x := by rw [sum_range_add,z,zero_add];simp_rw [h]
      _ = _ := by rw [ih (n-Q) (by omega),Nat.mod_eq_sub_mod le]

theorem noWeights {ε C : ℝ} (hc : 0 < C) (est : Estimate ε C)
    (Q c : ℕ) (hq : 0 < Q) (co : c.Coprime Q) (L H M B : ℕ) :
    |∑ x ∈ Ioc L H, ∑ y ∈ Ioc M B, w Q c (x*y)| ≤
      4*C*(Q:ℝ)^((1/2:ℝ)+ε) := by
  by_cases hh : H ≤ L
  · rw [Ioc_eq_empty_of_le hh,sum_empty,abs_zero];positivity
  obtain ⟨z,s⟩ := finite_est hc est Q c hq co (M+1) B
  let T := fun x : ℕ => ∑ y ∈ Icc (M+1) B, w Q c (x*y)
  have h (x : ℕ) : T (Q+x) = T x := by
    apply sum_congr rfl
    intro y _
    have me : (Q+x)*y ≡ x*y [MOD Q] :=
      (show Q+x ≡ x [MOD Q] by simp [Nat.ModEq]).mul_right y
    have ce : ((Q+x)*y).Coprime Q ↔ (x*y).Coprime Q := by
      rw [Nat.coprime_iff_gcd_eq_one,me.gcd_eq,Nat.coprime_iff_gcd_eq_one]
    simp only [w,ce,show (Q+x)*y % Q = x*y % Q from me]
  have r (k : ℕ) : |∑ x ∈ range k, T x| ≤ 2*C*(Q:ℝ)^((1/2:ℝ)+ε) := by
    rw [periods T hq h z k]
    exact s _ (Nat.mod_lt _ hq)
  rw [show Ioc L H = Ico (L+1) (H+1) by ext; simp,
    show Ioc M B = Icc (M+1) B by ext; simp, sum_Ico_eq_sub _ (by omega)]
  exact (abs_sub _ _).trans ((add_le_add (r (H+1)) (r (L+1))).trans_eq (by ring))

theorem scaled {ε C : ℝ} (hc : 0 < C) (est : Estimate ε C)
    (Q c : ℕ) (hq : 0 < Q) (co : c.Coprime Q) (e L H M B : ℕ) :
    |∑ x ∈ Ioc L H, ∑ y ∈ Ioc M B, w Q c (e*(x*y))| ≤
      4*C*(Q:ℝ)^((1/2:ℝ)+ε) := by
  by_cases he : e.Coprime Q
  · obtain ⟨z,hz,zc⟩ := Nat.chineseRemainder he 0 c
    obtain ⟨u,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hz
    have cu : u.Coprime Q := (Nat.coprime_mul_iff_left.mp
      (show (e*u).Coprime Q by rw [Nat.coprime_iff_gcd_eq_one,zc.gcd_eq];exact co)).2
    have eq (a : ℕ) : w Q c (e*a) = w Q u a := by
      have iff : e*a % Q = c % Q ↔ a % Q = u % Q := by
        change e*a ≡ c [MOD Q] ↔ a ≡ u [MOD Q]
        exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime he.symm.gcd_eq_one (h.trans zc.symm),
          fun h => (h.mul_left e).trans zc⟩
      have cu' : (e*a).Coprime Q ↔ a.Coprime Q := Nat.coprime_mul_iff_left.trans (and_iff_right he)
      simp only [w,iff,cu']
    simp_rw [eq]
    exact noWeights hc est Q u hq cu L H M B
  have eq (a : ℕ) : w Q c (e*a) = 0 := by
    have ne : e*a % Q ≠ c % Q := by
      intro h
      have m : e*a ≡ c [MOD Q] := h
      exact he (Nat.coprime_mul_iff_left.mp
        (show (e*a).Coprime Q by rw [Nat.coprime_iff_gcd_eq_one,m.gcd_eq];exact co)).1
    simp [w,ne,Nat.coprime_mul_iff_left,he]
  simp only [eq,sum_const_zero,abs_zero]
  positivity

end
end Rhe
