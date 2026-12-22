import Conjectures.ChromaticTrees.FourBranchingReconstruction.CrossProfiles

noncomputable section
namespace Cross
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs FourBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D U : Finset (Fin n)} {x y z w : Fin n} {k l : ℕ}
variable {L M N P : Multiset ℕ}
variable {R : Type} [CommRing R]

variable (μ : ℕ → R) (p q r : R[X]) (i j : ℕ)

/-- Read a moment after attaching i further marks to the root. -/
def view (μ : ℕ → R) (p : R[X]) (i : ℕ) := mom μ (p*X^i)

theorem view_zero : mom μ p = view μ p 0 := by simp [view]

theorem view_pow : view μ (X^j) i = μ (j+i) := by rw [view,← pow_add,mom_pow]
theorem view_X : view μ X i = μ (1+i) := by simpa using view_pow μ i 1

theorem view_add : view μ (p+q) i = view μ p i + view μ q i := by
  simp [view,add_mul]

theorem view_scale : view μ ((j:R[X])*p) i = j*view μ p i := by
  have e := mom_mul μ (j:R) (p*X^i)
  simpa [view,mul_assoc] using e

theorem view_pow_tail : view μ (p*X^j) i = view μ p (j+i) := by
  rw [view,view,mul_assoc,← pow_add]

theorem view_X_tail : view μ (p*X) i = view μ p (1+i) := by simpa using view_pow_tail μ p i 1

theorem view_center : view μ (center μ p) i = view μ p i - view μ p 0 * μ i := by
  simp [view,center,sub_mul,mom_mul,mom_pow]

theorem view_step :
    view μ (p*center μ q) i = view μ (p*q) i - view μ p i * view μ q 0 := by
  rw [view,view,view,view,center,mul_sub,sub_mul,map_sub,pow_zero,mul_one,
    mul_comm p (C _),mul_assoc (C _),mom_mul,mul_comm (mom μ q)]

theorem view_assoc : view μ (p*(q*r)) i = view μ (p*q*r) i := by rw [mul_assoc]

theorem view_left : view μ ((p+q)*r) i = view μ (p*r) i + view μ (q*r) i := by
  rw [add_mul,view_add]

theorem view_right : view μ (p*(q+r)) i = view μ (p*q) i + view μ (p*r) i := by
  rw [mul_add,view_add]

theorem view_const : view μ (p*(j:R[X])) i = j*view μ p i := by
  rw [mul_comm,view_scale]

def pathMom (μ : ℕ → R) (a b c d : ℕ) : R :=
  μ (a+b+c+d) - μ a*μ (b+c+d) - μ d*μ (a+b+c) - μ (a+b)*μ (c+d) +
  μ a*μ d*μ (b+c) + μ (a+b)*μ c*μ d + μ a*μ b*μ (c+d) -
  μ a*μ b*μ c*μ d

def starMom (μ : ℕ → R) (a b c d : ℕ) : R :=
  μ (a+b+c+d) - μ a*μ (b+c+d) - μ c*μ (a+b+d) - μ d*μ (a+b+c) +
  μ a*μ c*μ (b+d) + μ a*μ d*μ (b+c) + μ c*μ d*μ (a+b) -
  μ a*μ b*μ c*μ d

def weighted (μ : ℕ → R) (d : Data) :=
  (if d.star then starMom μ else pathMom μ) d.a.card d.b.card d.c.card d.d.card

theorem leading (d : Data) : mom μ (germ μ d).1 = weighted μ d := by
  rcases d with ⟨s,A,B,D,E,g,k,h⟩
  cases s <;>
    simp only [germ,crown,connect,weighted,Bool.false_eq_true,ite_false,ite_true,
      pathMom,starMom,view_zero,view_step,view_assoc,view_pow_tail,view_pow,
      Nat.add_zero,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] <;> ring

variable {a b : Data}

theorem moments (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ ν, countS G ν = countS H ν)
    (p : Realizes G a) (q : Realizes H b) (har : FourHub.arms a = FourHub.arms b)
    (μ : ℕ → R) (h₀ : μ 0 = 1) (h₁ : μ 1 = 0) :
    weighted μ a = weighted μ b := by
  rw [← leading,← leading]
  exact (coefficients ht hu hs p q har μ h₀ h₁).1

end Cross
end
