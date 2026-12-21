import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Filter Finset

theorem Conjectures.Goldbach.Bsd386Density : (by
  classical
  exact
    let A := fun p : ℕ => ((p:ℤ) - (((Finset.range p ×ˢ Finset.range p).filter fun v =>
      (v.2^2+v.1) % p=(v.1^3+1) % p).card:ℤ))
    let t := fun p : ℕ => (A p:ℝ)/(2*Real.sqrt p)
    let z := fun p : ℕ => (t p:ℂ)+(Real.sqrt (1-(t p)^2):ℂ)*Complex.I
    let B := fun p k : ℕ => 2*((z p)^k).re
    let U := fun m : ℕ => if IsPrimePow m ∧ 23 < m.minFac then
      (B m.minFac (m.factorization m.minFac))^2*Real.log m.minFac else 0
    let R := fun n : ℕ => ∑ m ∈ Finset.Icc 1 (n-1), U m*U (n-m)
    let P := fun n : ℕ => ∑ m ∈ Finset.Icc 1 (n-1), if m.Prime ∧ (n-m).Prime then U m*U (n-m) else 0
    (∀ p : ℕ, p.Prime → 23<p → |(A p:ℝ)| ≤ 2*Real.sqrt p) → (∃ M : ℕ, ∀ n : ℕ, M≤n → Even n → (n:ℝ)/8 ≤ R n) → (∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 2≤n → |R n-P n| ≤ C*Real.sqrt n*(Real.log n)^3) →
     ∃ M : ℕ, ∀ n : ℕ, M≤n → Even n →
     let T := (Finset.Icc 1 (n-1)).filter fun m => m.Prime ∧ (n-m).Prime ∧ A m ≠ 0 ∧ A (n-m) ≠ 0
     (n:ℝ) ≤ 256*(Real.log n)^2*T.card) := by
  classical
  intro A t z B U R P H mass tail
  obtain ⟨m,hm⟩ := mass
  obtain ⟨C,hC,hE⟩ := tail
  have asym := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (by norm_num : 0 < (1/2:ℝ))).def
    (by positivity : 0 < (16*C)⁻¹)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually asym)
  refine ⟨max (max N m) 2,?_⟩
  intro n hn even T
  have nn : 2 ≤ n := by omega
  have sq := Real.sqrt_nonneg (n:ℝ)
  have lg := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast (show 1 ≤ n by omega))
  have b := hN n (by omega)
  simp only [Real.norm_eq_abs,←Real.sqrt_eq_rpow,abs_of_nonneg sq] at b
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,abs_of_nonneg (pow_nonneg lg _),
     ← div_eq_inv_mul,le_div_iff₀ (by positivity)] at b
  have small : C*Real.sqrt n*(Real.log n)^3 ≤ (n:ℝ)/16 := by
    nlinarith [mul_le_mul_of_nonneg_right b sq, Real.sq_sqrt (Nat.cast_nonneg n)]
  have lower : (n:ℝ)/16 ≤ P n := by
    linarith [(le_abs_self _).trans (hE n nn),hm n (by omega) even]
  have term (p : ℕ) (hp : p.Prime) (pn : p ≤ n) :
      0 ≤ U p ∧ U p ≤ 4 * Real.log n ∧ (A p = 0 → U p = 0) := by
    unfold U
    split
    next h =>
      have l : 23 < p := by simpa [hp.minFac_eq] using h.2
      have pos : 0 < 2 * Real.sqrt p := by have := hp.pos; positivity
      have ht : |t p| ≤ 1 := by
        unfold t;rw [abs_div,abs_of_pos pos,div_le_iff₀ pos,one_mul];exact H p hp l
      have a := Real.log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast hp.one_le)
      have d := Real.log_le_log (show 0 < (p:ℝ) by exact_mod_cast hp.pos) (by exact_mod_cast pn : (p:ℝ) ≤ n)
      simp only [hp.minFac_eq,hp.factorization_self,B,pow_one,z,Complex.add_re,
        Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
      refine ⟨by positivity,?_,?_⟩
      · exact (mul_le_mul_of_nonneg_right (show (2*t p)^2 ≤ 4 by nlinarith [sq_abs (t p),abs_nonneg (t p)]) a).trans
          (mul_le_mul_of_nonneg_left d (by norm_num))
      intro hz;simp [t,hz]
    exact ⟨le_rfl,by positivity,fun _ => rfl⟩
  have upper : P n ≤ ∑ _ ∈ T, 16 * Real.log n ^ 2 := by
    unfold P T;rw [sum_filter]
    apply sum_le_sum
    intro x hx
    have xn := (mem_Icc.mp hx).2
    split
    next e =>
      obtain ⟨a,d,f⟩ := term x e.1 (by omega)
      obtain ⟨b,g,k⟩ := term (n-x) e.2 (by omega)
      split
      · convert mul_le_mul d g b (by positivity) using 1;ring
      next h =>
        by_cases u : A x = 0
        · simp [f u]
        have v : A (n-x) = 0 := by by_contra w;exact h ⟨e.1,e.2,u,w⟩
        simp [k v]
    next h => split <;> positivity
  rw [sum_const,nsmul_eq_mul] at upper
  linarith
