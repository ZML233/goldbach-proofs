import Conjectures.ChromaticTrees.FourBranchingReconstruction.PathPlace
import Conjectures.ChromaticTrees.FourBranchingReconstruction.PathMarked
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Inverse
import Conjectures.ChromaticTrees.FourBranchingReconstruction.PathLimits

noncomputable section
namespace Line
open FourHub FourBoughs TwigTree SimpleGraph ForestSignature
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B U D M O Z N : Multiset ℕ} {g k h s t r : ℕ}
variable {a i j : ℕ}


theorem high_gap (x : Match A B U D g k h M O Z N s t r)
    (fe : fringe g A + fringe h D = fringe s M + fringe r N) :
    max g h = max s r := by
  have p := shape x.left
  have q := shape x.right
  have a := fringe_pair_first p.pg p.ph p.va p.vd
  have b := fringe_pair_first q.pg q.ph q.va q.vd
  rw [fe] at a
  have v := (a.eq_of_ne b (by split <;> norm_num) (by split <;> norm_num)).1
  omega

theorem same_gap_sum (pg : 0 < g)
    (fe : fringe g A + fringe g D = fringe g M + fringe g N) :
    (decay u0 A)⁻¹ + (decay u0 D)⁻¹ = (decay u0 M)⁻¹ + (decay u0 N)⁻¹ := by
  apply mul_left_cancel₀ (mul_ne_zero (inv_ne_zero (pow_ne_zero g u0_ne)) (delta_ne pg))
  unfold fringe at fe
  simp only [div_eq_mul_inv] at fe
  linear_combination fe

theorem reflect_solo (x : Match A B U D g k h M O Z N g t h)
    (ad : A.card=D.card) (mn : M.card=N.card) (am : A.card=M.card)
    (i : A.sum=M.sum) (j : D.sum=N.sum) (l : A.sum ≤ D.sum)
    (z : A.sum+g ≠ D.sum+h)
    (fe : fringe g A + fringe h D = fringe g M + fringe h N) : A = M := by
  obtain ⟨δ,w⟩ := Nat.exists_eq_add_of_le l
  have y := reflected ad mn am i j w fe
  have n : u0^g-u0^(δ+h) ≠ 0 := sub_ne_zero.mpr (param_injective.ne (by omega))
  have e : fringe g A = fringe g M := by
    apply mul_left_cancel₀ n
    linear_combination y - u0^(δ+h) * fe
  have a := shape x.left
  have b := shape x.right
  exact (fringe_eq a.pg b.pg a.va b.va e).2

theorem fixed_left (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (a : PathForm G A B U D g k h) (b : PathForm H A O Z N g t r)
    (fe : fringe g A + fringe h D = fringe g A + fringe r N) : Nonempty (G ≃g H) := by
  have x := matched ht hu hs a b
  have p := shape x.left
  have q := shape x.right
  obtain ⟨rfl,rfl⟩ := fringe_eq p.ph q.ph p.vd q.vd (add_left_cancel fe)
  have w := congrArg Multiset.sum x.lengths.2
  simp [gaps] at w
  obtain rfl : k=t := by omega
  exact terminals_iso ht hu hs a b

theorem all_tied (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (a : PathForm G A B U D g k g) (b : PathForm H M O Z N g t g)
    (ad : A.card=D.card) (mn : M.card=N.card) (am : A.card=M.card)
    (i : A.sum=M.sum) (j : D.sum=N.sum) (p : A.sum=D.sum)
    (fe : fringe g A + fringe g D = fringe g M + fringe g N) : Nonempty (G ≃g H) := by
  have x := matched ht hu hs a b
  have u := same_gap_sum a.1 fe
  have w : A=M ∧ D=N ∨ A=N ∧ D=M := by
    have v := (shape x.left).ha
    by_cases d : A.card=2
    · exact PathMarked.pairTwo ht hu hs a b ad mn am i j p d u
    exact PathMarked.pair ht hu hs a b ad mn am i j p (by omega) u
  have y := congrArg Multiset.sum x.lengths.2
  simp [gaps] at y
  obtain rfl : k=t := by omega
  rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact terminals_iso ht hu hs a b
  exact terminals_iso ht hu hs a (b.flip hu)

theorem aligned (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (a : PathForm G A B U D g k h) (b : PathForm H M O Z N g t r)
    (ad : A.card=D.card) (mn : M.card=N.card) (am : A.card=M.card)
    (i : A.sum=M.sum) (j : D.sum=N.sum) (l : A.sum ≤ D.sum)
    (z : max g h = max g r)
    (fe : fringe g A + fringe h D = fringe g M + fringe r N) : Nonempty (G ≃g H) := by
  by_cases p : A.sum < D.sum ∧ 1 < g
  · obtain rfl := PathMarked.solo ht hu hs a b ad mn am i j p.1 p.2 p.2
    exact fixed_left ht hu hs a b fe
  have x := matched ht hu hs a b
  have pg := (shape x.left).pg
  have ph := (shape x.left).ph
  have pr := (shape x.right).ph
  by_cases v : A.sum = D.sum
  · have ed := PathLimits.ends ht hu hs a b l (by omega) i j
    obtain rfl : h=r := by omega
    by_cases w : g=h
    · subst h
      exact all_tied ht hu hs a b ad mn am i j v fe
    obtain rfl := reflect_solo x ad mn am i j l (by omega) fe
    exact fixed_left ht hu hs a b fe
  obtain rfl : h=r := by omega
  obtain rfl := reflect_solo x ad mn am i j l (by omega) fe
  exact fixed_left ht hu hs a b fe

end Line
