import Conjectures.Goldbach.DswStepRoughFourthMoment.MixedMarkedK4

section
-- ActualMarkedK4
open Finset Polynomial UniqueFactorizationMonoid
noncomputable section
namespace Seat6Mixed
open Seat6PrimitiveRow Seat6ExactRow
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
theorem prim_congr_on_degreeType (ψ : K → ℂ) (f₁ f₂ : K[X] → ℂ) (b : K → ℂ) (a H r : ℕ)
    (ds : Multiset ℕ) (u c w : K[X]) (hf : ∀P : K[X], P.natDegree∈ds → f₁ P=f₂ P) :
    prim ψ f₁ b a H r ds u c w = prim ψ f₂ b a H r ds u c w := by
  classical
  apply sum_congr rfl; intro A hA
  apply sum_congr rfl;intro t ht
  by_cases h : IsCoprime t A
  · simp only [if_pos h]
    by_cases hD : Squarefree A ∧ dt A=ds
    · have hw : W f₁ A=W f₂ A := by
        unfold W;congr 1;apply Multiset.map_congr rfl
        intro P hp
        apply hf P;rw [← hD.2];exact Multiset.mem_map_of_mem _ hp
      simp only [term,if_pos hD,hw]
    · simp [term,hD]
  · simp only [if_neg h]
def clip (ds:Multiset ℕ) (g:K[X]→ℂ) (P:K[X]) : ℂ := if P.natDegree∈ds then g P else 0
theorem actual_signed_markedK4 {C : ℝ} (hC : 0<C) (ψ:K→ℂ) (b:K→ℂ) (a H r j:ℕ) (ds:Multiset ℕ)
    (f g : K[X]→ℂ) (hf : ∀P,‖f P‖≤1) (hg : ∀P:K[X], P.natDegree∈ds → ‖g P‖≤C) (M:ℝ)
    (hK : ∀F:K[X]→ℂ, (∀P,‖F P‖≤1) → DSWMain.K4 ψ F b a H ds r j ≤ M) :
    let R := valR ψ b a H r ds
    let G := fun P=>f P*g P
    let J := fun P=>f P*star (g P)
    ‖∑ x∈Seat6Conclude.sample K r j, R G x * R G x * star (R J x * R J x)‖ /
      (Fintype.card K:ℝ)^(4*(a+H)+r+j) ≤ C^(4*ds.card)*M := by
  intro R G J
  have hclip (P : K[X]) : ‖clip ds g P‖≤C := by
    by_cases h : P.natDegree∈ds
    · simpa [clip,h] using hg P h
    · simpa [clip,h] using hC.le
  have h := signed_markedK4 hC ψ b a H r j ds f (clip ds g) hf hclip M hK
  have h1 (x : Obs K) : R G x = R (fun P=>f P*clip ds g P) x :=
    prim_congr_on_degreeType ψ _ _ b a H r ds _ _ _ (fun P hp => by simp [G,clip,hp])
  have h2 (x : Obs K) : R J x = R (fun P=>f P*star (clip ds g P)) x :=
    prim_congr_on_degreeType ψ _ _ b a H r ds _ _ _ (fun P hp => by simp [J,clip,hp])
  simp_rw [h1,h2]
  exact h
end Seat6Mixed
end
end
