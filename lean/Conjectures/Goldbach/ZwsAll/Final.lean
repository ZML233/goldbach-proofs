import Conjectures.Goldbach.ZwsAll.Batch01
import Conjectures.Goldbach.ZwsAll.Batch47

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- AllEvenGRH -/
section
namespace SignedReflection
open Packets.Quantitative Targets Real

theorem quantitative_all (G : GRH) (N : ℕ) (hn : 4 ≤ N) (he : Even N) :
    (N:ℝ)/(1000*(log N)^2) < Rstar N := by
  rcases lt_or_ge (log N) 21 with h|h
  · exact below21 G N hn he h
  rcases lt_or_ge (log N) 42.28 with h'|h'
  · exact Reciprocal.Micro.s03 G N hn he h h'
  exact Reciprocal.Tiny.above42_28 G N hn he h'

theorem chen_grh (G : GRH) (N : ℕ) (hn : 4 ≤ N) (he : Even N) :
    (N:ℝ)/(1000*(log N)^2) < ((Rj N 1 + Rj N 2 : ℕ) : ℝ) := by
  rw [counts_exact]
  exact (quantitative_all G N hn he).trans_le (Nat.cast_le.mpr (Nat.le_add_right _ _))

theorem count_positive (G : GRH) (N : ℕ) (hn : 4 ≤ N) (he : Even N) :
    0 < Rj N 1 + Rj N 2 := by
  exact Nat.cast_pos (α:=ℝ) |>.mp (lt_of_le_of_lt (by positivity) (chen_grh G N hn he))

theorem all_even_grh (G : GRH) : allEven := by
  intro N hn he
  have h4 : 4 ≤ N := by obtain ⟨k,hk⟩ := he; omega
  exact solution_of_count (by positivity) (quantitative_all G N h4 he)

theorem chen_statement
    (hz : ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1/2)
    (hL : ∀ (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f),
      χ.IsPrimitive → χ ≠ 1 → ∀ s : ℂ, 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction χ s = 0 → s.re = 1/2)
    (N : ℕ) (hn : 2 < N) (he : Even N) :
    ∃ p : ℕ, p.Prime ∧ ((∃ q : ℕ, q.Prime ∧ N = p+q) ∨
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ N = p+q*r) :=
  all_even_grh ⟨hz,hL⟩ N hn he

end SignedReflection
end
