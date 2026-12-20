import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SmoothCoefficientMinorArc
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.WeightedRationalKernel

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PrimeRationalBilinear.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

theorem prime_rational_bilinear_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (Q X Y q a : ℕ) (P : Finset ℕ) (b : ℕ → ℂ) (c : ℤ → ℂ) (v : ℤ),
    2 ≤ Q → 1 ≤ X → 0 < q → a.Coprime q →
    (∀ p ∈ P, p.Prime ∧ p ≤ Q) → (∀ p ∈ P, ∀ r ∈ P, r-p ≤ X) →
    (∀ p ∈ P, ‖b p‖ ≤ Real.log Q) →
    (∀ n ∈ Ico v (v+Y), ‖c n‖ ≤ 1) →
    ‖∑ n ∈ Ico v (v+Y), c n * ∑ p ∈ P, b p * additivePhase ((a:ℝ)/q*p*n)‖^2 ≤
      C*((Q:ℝ)*Real.log Q*(Y:ℝ)^2 +
        Q*(Y:ℝ)^2*X*(1+Real.log q)/q + Q*Y*X + Q*Y*q*(1+Real.log X)) := by
  obtain ⟨C,hC,hbase⟩ := prime_bilinear_kernel_bound
  refine ⟨8*Real.exp 2*C,by positivity,?_⟩
  intro Q X Y q a P b c v hQ hX hq ha hP hspan hb hc
  let A := (Q:ℝ)*Real.log Q*(Y:ℝ)^2
  let B := (Y:ℝ)^2*X*(1+Real.log q)/q
  let D := (Y:ℝ)*X
  let E := (Y:ℝ)*q*(1+Real.log X)
  have hqlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hXlog : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX)
  have hA : 0 ≤ A := by
    dsimp [A]
    have hlog : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Q by omega))
    positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hi : Ioc 0 X = Icc 1 X := by
    ext h
    simp only [mem_Ioc,mem_Icc]
    omega
  have hk := totient_weighted_rational_kernel_bound q hq a ha (2*Y) X
  rw [hi] at hk
  have hk' : (∑ h ∈ Icc 1 X, ((h:ℝ)/h.totient)*
      geometricSquareKernel (2*Y) ((a:ℝ)/q*h)) ≤
      2*Real.exp 2*(4*B+2*D+2*E) := by
    convert hk using 1
    dsimp [B,D,E]
    push_cast
    ring
  have hk'' : (∑ h ∈ Icc 1 X, ((h:ℝ)/h.totient)*
      geometricSquareKernel (2*Y) ((a:ℝ)/q*h)) ≤ 8*Real.exp 2*(B+D+E) := by
    apply hk'.trans
    nlinarith [mul_nonneg (Real.exp_pos 2).le hD,mul_nonneg (Real.exp_pos 2).le hE]
  have hp := hbase Q X Y P b c ((a:ℝ)/q) v hQ hP hspan hb hc
  have hp' := hp.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hk'' (Nat.cast_nonneg Q))) hC.le)
  have hexp : 1 ≤ 8*Real.exp 2 := by
    have h := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 2)
    linarith
  have heq : (Q:ℝ)*Real.log Q*(Y:ℝ)^2 +
      Q*(Y:ℝ)^2*X*(1+Real.log q)/q + Q*Y*X + Q*Y*q*(1+Real.log X) =
      A+(Q:ℝ)*(B+D+E) := by dsimp [A,B,D,E]; ring
  rw [heq]
  change _ ≤ C*(A+(Q:ℝ)*(8*Real.exp 2*(B+D+E))) at hp'
  apply hp'.trans
  have haexp := mul_le_mul_of_nonneg_right hexp hA
  nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/NaturalPrimeRectangle.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset

lemma sum_Ioc_nat_as_int {R : Type*} [AddCommMonoid R] (F : ℤ → R) (Z K : ℕ) :
    (∑ n ∈ Ioc Z K, F n) = ∑ n ∈ Ioc (Z:ℤ) K, F n := by
  apply sum_bij (fun (n : ℕ) _ => (n:ℤ))
  · intro n hn
    simp only [mem_Ioc] at hn ⊢
    exact_mod_cast hn
  · intro n hn m hm he
    exact_mod_cast he
  · intro n hn
    have hn0 : 0 ≤ n := (Int.natCast_nonneg Z).trans (mem_Ioc.mp hn).1.le
    refine ⟨n.toNat,?_,Int.toNat_of_nonneg hn0⟩
    simp only [mem_Ioc] at hn ⊢
    omega
  · intro n hn
    rfl

lemma prime_rectangle_nat_int (P : Finset ℕ) (b c : ℕ → ℂ)
    (θ : ℝ) (Z K : ℕ) (hZ : Z ≤ K) :
    (∑ p ∈ P, ∑ n ∈ Ioc Z K, b p*c n*additivePhase (θ*p*n)) =
      ∑ n ∈ Ico ((Z:ℤ)+1) ((Z:ℤ)+1+(K-Z:ℕ)), c n.toNat *
        ∑ p ∈ P, b p*additivePhase (θ*p*n) := by
  rw [sum_comm]
  have he : Ioc (Z:ℤ) K = Ico ((Z:ℤ)+1) ((Z:ℤ)+1+(K-Z:ℕ)) := by
    ext n
    simp only [mem_Ioc,mem_Ico]
    omega
  rw [←he,←sum_Ioc_nat_as_int]
  apply sum_congr rfl
  intro n hn
  simp only [Int.toNat_natCast,Int.cast_natCast,mul_sum]
  apply sum_congr rfl
  intro p hp
  ring

theorem natural_prime_rational_rectangle_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (Q U q a Z K : ℕ) (P : Finset ℕ) (b c : ℕ → ℂ),
    2 ≤ Q → 0 < q → a.Coprime q → Z ≤ K → K-Z ≤ U →
    (∀ p ∈ P, p.Prime ∧ p ≤ Q) →
    (∀ p ∈ P, ‖b p‖ ≤ Real.log Q) → (∀ n, ‖c n‖ ≤ 1) →
    ‖∑ p ∈ P, ∑ n ∈ Ioc Z K, b p*c n*additivePhase ((a:ℝ)/q*p*n)‖^2 ≤
      C*((Q:ℝ)*Real.log Q*(U:ℝ)^2 +
        Q*(U:ℝ)^2*Q*(1+Real.log q)/q + Q*U*Q + Q*U*q*(1+Real.log Q)) := by
  obtain ⟨C,hC,hbound⟩ := prime_rational_bilinear_bound
  refine ⟨C,hC,?_⟩
  intro Q U q a Z K P b c hQ hq ha hZ hU hP hb hc
  rw [prime_rectangle_nat_int P b c ((a:ℝ)/q) Z K hZ]
  have h := hbound Q Q (K-Z) q a P b (fun n => c n.toNat) ((Z:ℤ)+1)
    hQ (by omega) hq ha hP
    (fun p hp r hr => (Nat.sub_le r p).trans (hP r hr).2) hb (fun n _ => hc n.toNat)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Q by omega))
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hUR : ((K-Z:ℕ):ℝ) ≤ U := by exact_mod_cast hU
  have hsq : (((K-Z:ℕ):ℝ))^2 ≤ (U:ℝ)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hUR 2
  gcongr

end JointDickman

end OAI

end
