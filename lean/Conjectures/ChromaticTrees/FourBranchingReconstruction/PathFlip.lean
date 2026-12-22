import Conjectures.ChromaticTrees.FourBranchingReconstruction.PathRun

noncomputable section
namespace Line
open FourHub FourBoughs TwigTree SimpleGraph ForestSignature
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B U D M O Z N : Multiset ℕ} {g k h s t r : ℕ}
variable {a i j : ℕ}

open Polynomial
open scoped Polynomial

lemma vector_free (p : good A) (q : good D)
    (e : X^i * series D - X^j * series A = 0) : A = D := by
  have y := sub_eq_zero.mp e
  have u := X_same_order i j _ _ (by rw [constant_series]; exact arms_nonzero q)
    (by rw [constant_series]; exact arms_nonzero p) y
  subst i
  have k := congrArg (eval (0:F)) (mul_left_cancel₀ (pow_ne_zero j X_ne_zero) y)
  rw [constant_series,constant_series] at k
  exact decay_injective p q k.symm

lemma swap_formula {R : Type} [CommRing R] (g k a b c d P Q T V : R) :
    spPath g k g a b c d P Q T V - spPath g k g a c b d P T Q V =
    (1-k)*g*((a*V-d*P)*(b*T-c*Q)) := by
  unfold spPath
  ring

theorem swapped (x : Match A B U D g k g A U B D g k g) : A = D ∨ B = U := by
  have p := shape x.left
  have w := x.connected X (C u0)
  rw [path_connected,path_connected] at w
  have j := sub_eq_zero.mpr w
  rw [swap_formula] at j
  have nz : (1 - C u0 ^ k) * C u0 ^ g ≠ 0 :=
    mul_ne_zero (by simpa using (C_ne_zero.mpr (delta_ne p.pk)))
      (pow_ne_zero g (C_ne_zero.mpr u0_ne))
  rcases mul_eq_zero.mp ((mul_eq_zero.mp j).resolve_left nz) with b|c
  · exact Or.inl (vector_free p.va p.vd b)
  exact Or.inr (vector_free p.vb p.vc c)

theorem swap_iso (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ μ, countS G μ = countS H μ)
    (p : PathForm G A B U D g k g) (q : PathForm H A U B D g k g) :
    Nonempty (G ≃g H) := by
  rcases swapped (matched ht hu hs p q) with rfl|rfl
  · exact PathForm.iso ht hu p (q.flip hu)
  exact PathForm.iso ht hu p q

end Line
