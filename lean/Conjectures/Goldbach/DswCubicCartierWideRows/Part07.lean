import Conjectures.Goldbach.DswCubicCartierWideRows.Part06

section
/- Closure179 -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical

theorem scale_select {δ : ℝ} (hd : 0 < δ) :
    ∃ D : ℕ, 1 ≤ D ∧ (3000000 : ℝ) ≤ δ * D := by
  refine ⟨⌈3000000 / δ⌉₊ + 1, by omega, ?_⟩
  rw [mul_comm,←div_le_iff₀ hd]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))

theorem scale_round {n D : ℕ} (hd : 1 ≤ D) (hn : D ≤ n) :
    1 ≤ n/D ∧ n ≤ (2*D)*(n/D) ∧ (1/(D:ℝ))*n ≤ 9000*↑(n/D) := by
  have he := Nat.div_pos hn hd
  have ht : n ≤ 2*D*(n/D) := by
    rw [mul_assoc,mul_left_comm]
    exact (Nat.lt_mul_div_succ n hd).le.trans (Nat.mul_le_mul_left D (by omega))
  refine ⟨he,ht,?_⟩
  rw [one_div,inv_mul_le_iff₀ (by exact_mod_cast hd : (0:ℝ) < D)]
  have hh : (n:ℝ) ≤ 2*D*↑(n/D) := by exact_mod_cast ht
  nlinarith [show 0 ≤ (D:ℝ)*↑(n/D) by positivity]

theorem divide_range {δ : ℝ} {D n u v : ℕ} (hd : 1 ≤ D) (hn : D ≤ n)
    (hD : (3000000:ℝ) ≤ δ*D) (hr : Range δ n u v) :
    2*((v-u:ℕ):ℝ)+(1/(D:ℝ))*n ≤ ((n-u-v:ℕ):ℝ) ∨
      (30000*(100*(n/D)) ≤ n-u-v ∧
       3*(v-u)+30000*(100*(n/D)) ≤ 2*(n-u-v) ∧
       n-u-v < 2*(v-u)+90*(100*(n/D))) := by
  by_cases h : 2*(v-u)+90*(100*(n/D)) ≤ n-u-v
  · left
    have h' : 2*((v-u:ℕ):ℝ)+9000*↑(n/D) ≤ ((n-u-v:ℕ):ℝ) := by
      exact_mod_cast (show 2*(v-u)+9000*(n/D) ≤ n-u-v by omega)
    exact (add_le_add_right (scale_round hd hn).2.2 _).trans h'
  right
  have he : (D:ℝ)*↑(n/D) ≤ (n:ℝ) := by exact_mod_cast Nat.mul_div_le n D
  have hm : (30000:ℝ)*↑(100*(n/D)) ≤ δ*n := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left he hr.positive.le,
      mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg (α := ℝ) (n/D))]
  exact ⟨(integral_margin hr hm).1,(integral_margin hr hm).2,lt_of_not_ge h⟩
end
end CubicRows
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical

def density (y : ℕ) {K : Type} [Field K] [Fintype K] (F : K[X]) :=
  ∏ P ∈ (upTo K y).filter Irreducible,
    (1 - (if P ∣ F then 1 else 2 : ℝ) / (Fintype.card K:ℝ)^P.natDegree)

def remainder (q : ℝ) (n : ℕ) :=
  Real.rpow q (-((1/20:ℝ)*Real.rpow (n:ℝ) (1/10:ℝ)))

def rowClaim (K : Type) [Field K] [Fintype K] (κ : ℝ) (L n u v : ℕ) : Prop :=
  let m := n-u-v
  let y := ⌊κ * (n:ℝ)⌋₊
  ∀ c : K, c ≠ 0 → ∀ F : K[X], F ≠ 0 → F - C (1-c)*X^n ∈ V K n →
  ∀ R : Finset (K[X] × K[X]), ∀ A C₀ : K[X] × K[X] → K[X],
  (∀ z ∈ R, RowData c F m u v y z.1 z.2 (A z) (C₀ z)) →
  ∀ b : K[X] → K[X] → ℂ, (∀ x j, ‖b x j‖ ≤ 1) →
  ∀ χ : K[X] × K[X] → K[X] → ℂ, (∀ z ∈ R, Wave m (χ z)) →
  (∑ z ∈ R, ‖frozenRow m y c z.1 z.2 (A z) (C₀ z) b (χ z)‖) / (Fintype.card K:ℝ)^n ≤
    (2:ℝ)^L * κ^L * R.card * density y F / (Fintype.card K:ℝ)^(u+v) +
      remainder (Fintype.card K) n

def boundedRows (K : Type) [Field K] [Fintype K] (L : ℕ) (P : ℕ → ℕ → ℕ → Prop) :=
  ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k → ∃ N : ℕ, ∀ n ≥ N,
    ∀ u v : ℕ, u ≤ v → 2*v ≤ n → n ≤ (v-u)^2 → P n u v → rowClaim K κ L n u v

def narrowRange (δ : ℝ) (n u v : ℕ) :=
  2*((v-u:ℕ):ℝ)+δ*n ≤ ((n-u-v:ℕ):ℝ)

def wideRange (D n u v : ℕ) :=
  30000*(100*(n/D)) ≤ n-u-v ∧
  3*(v-u)+30000*(100*(n/D)) ≤ 2*(n-u-v) ∧
  n-u-v < 2*(v-u)+90*(100*(n/D))

def narrowReady (K : Type) [Field K] [Fintype K] :=
  ∀ δ : ℝ, 0 < δ → ∀ L : ℕ, 1 ≤ L → boundedRows K L (narrowRange δ)

def wideReady (K : Type) [Field K] [Fintype K] :=
  ∀ D : ℕ, 1 ≤ D → ∀ L : ℕ, 1 ≤ L → boundedRows K L (wideRange D)

theorem combine_rows {K : Type} [Field K] [Fintype K]
    (hs : narrowReady K) (hw : wideReady K) {δ : ℝ} (hd : 0 < δ) {L : ℕ} (hl : 1 ≤ L) :
    boundedRows K L (Range δ) := by
  obtain ⟨D,hD,hDδ⟩ := scale_select hd
  obtain ⟨k,hk,hs'⟩ := hs (1/D) (by positivity) L hl
  obtain ⟨l,hl',hw'⟩ := hw D hD L hl
  refine ⟨min k l,lt_min hk hl',?_⟩
  intro κ hκ he
  obtain ⟨N,hN⟩ := hs' κ hκ (lt_min_iff.mp he).1
  obtain ⟨M,hM⟩ := hw' κ hκ (lt_min_iff.mp he).2
  refine ⟨max D (max N M),?_⟩
  intro n hn u v hu hv hsep hr
  rcases divide_range hD (by omega : D ≤ n) hDδ hr with h|h
  · exact hN n (by omega) u v hu hv hsep h
  · exact hM n (by omega) u v hu hv hsep h

end
end CubicRows

namespace CubicRows
set_option maxHeartbeats 1000000 in
theorem from_ranges
    (short : ∀ (K : Type) [Field K] [Fintype K] [CharP K 3], narrowReady K)
    (long : ∀ (K : Type) [Field K] [Fintype K] [CharP K 3], wideReady K) : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K] (p : ℕ) [CharP K p], p = 3 →
    let q : ℝ := Fintype.card K
    let V := fun d : ℕ => (Finset.univ : Finset (Fin d → K)).image
      (fun a => ∑ i : Fin d, Polynomial.C (a i) * (Polynomial.X : Polynomial K) ^ i.val)
    let M := fun d : ℕ => (V d).image (fun x => (Polynomial.X : Polynomial K) ^ d + x)
    let upto := fun d : ℕ => (Finset.range (d + 1)).biUnion M
    let rough := fun (y : ℕ) (F : Polynomial K) => Squarefree F ∧
      ∀ P ∈ upto y, Irreducible P → ¬ P ∣ F
    let mu := fun F : Polynomial K => (-1 : ℂ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card
    let density := fun (y : ℕ) (h : Polynomial K) =>
      ∏ P ∈ (upto y).filter Irreducible, (1 - (if P ∣ h then 1 else 2 : ℝ) / q ^ P.natDegree)
    ∀ δ : ℝ, 0 < δ → ∀ L : ℕ, 1 ≤ L → ∃ B : ℝ, 0 < B ∧ ∃ k : ℝ, 0 < k ∧
    ∀ κ : ℝ, 0 < κ → κ < k → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * n⌋₊
    ∀ (a : K), a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
    h - Polynomial.C (1 - a) * Polynomial.X ^ n ∈ V n →
    ∀ u v : ℕ, u ≤ v → 2 * v ≤ n → n ≤ (v - u) ^ 2 →
    let m := n - u - v
    δ * n ≤ (m : ℝ) → 5 * (v : ℝ) + δ * n ≤ 2 * (n : ℝ) + u →
    ∀ R : Finset (Polynomial K × Polynomial K),
    (∀ r ∈ R, r.1 ∈ M v ∧ r.2 ∈ M u ∧ rough y (r.1 * r.2) ∧ IsCoprime (r.1 * r.2) h) →
    ∀ A₀ C₀ : Polynomial K × Polynomial K → Polynomial K,
    (∀ r ∈ R, A₀ r ∈ M (n - v) ∧ C₀ r ∈ M (n - u) ∧
      r.2 * C₀ r = Polynomial.C a * r.1 * A₀ r + h) →
    ∀ b : Polynomial K → Polynomial K → ℂ, (∀ A J, ‖b A J‖ ≤ 1) →
    ∀ χ : Polynomial K × Polynomial K → Polynomial K → ℂ,
    (∀ r ∈ R, (∀ x ∈ V m, ‖χ r x‖ = 1) ∧
      ∀ x ∈ V m, ∀ z ∈ V m, χ r (x + z) = χ r x * χ r z) →
    (∑ r ∈ R, ‖∑ x ∈ V m,
      let A := A₀ r + r.2 * x
      let C := C₀ r + Polynomial.C a * r.1 * x
      if rough y (A * C) then b A r.2 * mu C * χ r x else 0‖) / q ^ n ≤
      B * κ ^ L * R.card * density y h / q ^ (u + v) +
      Real.rpow q (-(c * Real.rpow (n : ℝ) (1 / 10 : ℝ)))) := by
  classical
  intro K _ _ p hc hp
  subst p
  intro q V₀ M₀ upto rough mu dens δ hd L hl
  obtain ⟨k,hk,hb⟩ := combine_rows (short K) (long K) hd hl
  refine ⟨(2:ℝ)^L,by positivity,k,hk,?_⟩
  intro κ hκ hκ'
  obtain ⟨N,hN⟩ := hb κ hκ hκ'
  refine ⟨1/20,by norm_num,N,?_⟩
  intro n hn y c hcn F hf ht u v hu hv hsep m hm hsl R hr A C₀ ha b hbb χ hχ
  have hs : Range δ n u v := ⟨hd,hu,hv,hsep,hm,hsl⟩
  have H : ∀ z ∈ R, RowData c F m u v y z.1 z.2 (A z) (C₀ z) := by
    intro z hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hr z hz
    obtain ⟨h₅,h₆,h₇⟩ := ha z hz
    rw [show n-v=u+m by omega] at h₅
    rw [show n-u=v+m by omega] at h₆
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  have h := hN n hn u v hu hv hsep hs c hcn F hf ht R A C₀ H b hbb χ hχ
  have hsum : (∑ r ∈ R, ‖∑ x ∈ V₀ m,
      let a := A r + r.2*x
      let t := C₀ r + Polynomial.C c*r.1*x
      if rough y (a*t) then b a r.2 * mu t * χ r x else 0‖) =
      ∑ r ∈ R, ‖frozenRow m y c r.1 r.2 (A r) (C₀ r) b (χ r)‖ := by
    refine Finset.sum_congr rfl fun r _ => congrArg norm ?_
    unfold frozenRow
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    by_cases hx : rough y ((A r+r.2*x)*(C₀ r+Polynomial.C c*r.1*x))
    · have hc : clean y ((A r+r.2*x)*(C₀ r+Polynomial.C c*r.1*x)) := hx
      rw [ite_eq_left hx,ite_eq_left hc]
      rfl
    · have hc : ¬clean y ((A r+r.2*x)*(C₀ r+Polynomial.C c*r.1*x)) := hx
      rw [ite_eq_right hx,ite_eq_right hc]
  rw [hsum]
  exact h

end CubicRows
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical

theorem point_decay {q : ℝ} {z n : ℕ} (hq : 1 ≤ q) (hn : n ≤ (20*z)^10) :
    1/q^z ≤ remainder q n := by
  have h₁ : (n:ℝ) ≤ (20*(z:ℝ))^10 := by exact_mod_cast hn
  have h₂ : Real.rpow (n:ℝ) (1/10:ℝ) ≤ 20*z := by
    have hh := Real.rpow_le_rpow (Nat.cast_nonneg n) h₁ (by norm_num : (0:ℝ) ≤ 1/10)
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity)] at hh
    norm_num at hh
    exact hh
  rw [remainder,one_div,←Real.rpow_natCast,←Real.rpow_neg (by linarith : 0 ≤ q)]
  exact Real.rpow_le_rpow_of_exponent_le hq (by linarith)

theorem price_uniform {X A B : ℝ} (hx : 4 ≤ X) (ha : 0 ≤ A) (ha' : A ≤ X)
    (hb : B ≤ X) :
    A^2*(B*(3/X^16)+1/X^16) ≤ (1/X^5)^2 := by
  have hx' : 0 < X := by linarith
  calc
    _ ≤ A^2*(X*(3/X^16)+1/X^16) := by gcongr
    _ ≤ X^2*(X*(3/X^16)+1/X^16) := by gcongr
    _ ≤ _ := by
      have hh : 3*X+1 ≤ X^4 := by
        nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ X) (by decide : 2 ≤ 4)]
      field_simp
      nlinarith

theorem price_power {q H F : ℝ} {z a : ℕ} (hq : 1 ≤ q) (hx : 4 ≤ q^z)
    (hf : 0 ≤ F) (hf' : F ≤ q^z) (hh : H ≤ q^z) (ha : z ≤ a) :
    F^2*(H*(3/q^(16*z))+1/q^(95*(100*a))) ≤ (1/(q^z)^5)^2 := by
  apply le_trans _ (price_uniform hx hf hf' hh)
  rw [mul_comm 16 z,pow_mul]
  gcongr
  rw [←pow_mul]
  exact pow_le_pow_right₀ hq (by omega)

theorem sum_error {X p e f g l M : ℝ} (h : 4 ≤ X)
    (hp : 0 ≤ p) (hp' : p ≤ X) (he : e ≤ X) (hf : f ≤ X)
    (hg : 0 ≤ g) (hg' : g ≤ X) (hl : 0 ≤ l) (hl' : l ≤ 1)
    (hm : M ≤ 1/X^6) :
    p*(e/X^6+f/X^6)*l+(M+p*g*(1/X^5)) ≤ 1/X := by
  have hx : 0 < X := by linarith
  calc
    _ ≤ p*(X/X^6+X/X^6)*l+(M+p*g*(1/X^5)) := by gcongr
    _ ≤ X*(X/X^6+X/X^6)*1+(1/X^6+X*X*(1/X^5)) := by gcongr
    _ ≤ _ := by
      field_simp
      have h₂ : 1 ≤ X^3 := one_le_pow₀ (by linarith)
      have h₃ : X^2 ≤ X^3 := pow_le_pow_right₀ (by linarith) (by decide)
      have h₄ : 4*X^3 ≤ X^5 := by
        rw [show X^5 = X^2*X^3 by ring]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      linarith

theorem row_budget {q p e f g l ε ρ Z X M : ℝ} (h : 4 ≤ X)
    (hp : 0 ≤ p) (hp' : p ≤ X) (he : e ≤ X) (hf : f ≤ X)
    (hg : 0 ≤ g) (hg' : g ≤ X) (hl : 0 ≤ l) (hl' : l ≤ 1)
    (hm : M ≤ 1/X^6) (hρ : 0 ≤ ρ) (hr : p*(ε+ε) ≤ Z) (hq : 1/X ≤ q) :
    p*(e/X^6+ρ*ε+(f/X^6+ρ*ε))*l+(M+p*g*(1/X^5)) ≤
      Z*l*ρ+q := by
  have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hl) hρ
  have hb := (sum_error h hp hp' he hf hg hg' hl hl' hm).trans hq
  linarith only [ha,hb]

theorem row_budget_nat {q n u v a z w h i b : ℕ} {μ ε ρ κ : ℝ}
    (hq : 1 ≤ (q:ℝ)) (hx : 4 ≤ (q:ℝ)^z)
    (hm : 0 < μ) (hm' : 8/μ ≤ (q:ℝ)^z)
    (hi : 2*(i:ℝ)+4 ≤ (q:ℝ)^z)
    (hg : w-h ≤ z) (ha : z ≤ a)
    (hn : n ≤ (20*z)^10) (hl : b ≤ q^(u+v))
    (hρ : 0 ≤ ρ) (hr : 8/μ*(ε+ε) ≤ κ) :
    (8/μ*((2*i+2:ℝ)/(q:ℝ)^(6*z)+ρ*ε+
        (trimCost q i (6*z)+ρ*ε)))*b/(q:ℝ)^(u+v) +
       (2/(q:ℝ)^(88*a) + (8/μ*(q:ℝ)^(w-h))*(1/((q:ℝ)^z)^5)) ≤
      κ*b*ρ/(q:ℝ)^(u+v)+remainder q n := by
  have hl' : (b:ℝ)/(q:ℝ)^(u+v) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hl
  have hp : 2/(q:ℝ)^(88*a) ≤ 1/((q:ℝ)^z)^6 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,←pow_mul]
    refine (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ (q:ℝ)^z) (by positivity)).trans ?_
    rw [←pow_add]
    exact pow_le_pow_right₀ hq (by omega)
  have hv := row_budget hx (by positivity) hm'
    (by linarith : 2*(i:ℝ)+2 ≤ (q:ℝ)^z)
    (by linarith : (i:ℝ)+4 ≤ (q:ℝ)^z)
    (by positivity) (pow_le_pow_right₀ hq hg) (by positivity) hl' hp hρ hr (point_decay hq hn)
  rw [trimCost,mul_comm 6 z,pow_mul,mul_div_assoc]
  rw [←mul_div_assoc κ,div_mul_eq_mul_div (κ*↑b)] at hv
  exact hv
end
end CubicRows
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical

variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ]
  {n q z a C₁ s d j N : ℕ} {E I F : K[X]}

def ceilingBase (n : ℕ) := (6*(n+1))^2

theorem base_lb (n : ℕ) : 6*(n+1)*(n+1) ≤ ceilingBase n := by
  unfold ceilingBase
  nlinarith

theorem base_two (n : ℕ) : 2 ≤ ceilingBase n := by
  unfold ceilingBase
  exact le_trans (by decide : 2 ≤ 6^2) (by gcongr;omega)

theorem base_bound {k : ℕ} (hk : k ≤ n) : 6*k ≤ ceilingBase n := by
  exact le_trans (by nlinarith) (base_lb n)

omit [Fintype K] in
theorem price_bound (he : E.natDegree ≤ n) (hi : I.natDegree+j ≤ n) (hd : d ≤ n) :
    price E I j d ≤ ceilingBase n := by
  have h := natDegree_mul_le (p:=E) (q:=I)
  have h₁ : ((E*I).natDegree+j+2)^2 ≤ (2*(n+1))^2 := by gcongr;omega
  unfold price ceilingBase
  nlinarith

theorem prod_base (p : ι → ℕ) (hc : Fintype.card ι ≤ C₁)
    (hp : ∀ t, p t ≤ ceilingBase n) : ∏ t, p t ≤ ceilingBase n ^ C₁ := by
  calc
    _ ≤ ∏ _ : ι, ceilingBase n := Finset.prod_le_prod fun t _ => hp t
    _ ≤ _ := by
      rw [prod_const,card_univ]
      exact Nat.pow_le_pow_right (by have := base_two n;omega) hc

def polyCost (n C₁ : ℕ) := ceilingBase n ^ (C₁+C₁+2)

theorem prod_small (p : ι → ℕ) (hc : Fintype.card ι ≤ C₁)
    (hp : ∀ t, p t ≤ ceilingBase n) :
    ∏ t, p t ≤ polyCost n C₁ := by
  exact prod_base (C₁:=C₁+C₁+2) p (by omega) hp

theorem base_small (n C₁ : ℕ) : ceilingBase n ≤ polyCost n C₁ :=
  Nat.le_self_pow (by omega : C₁+C₁+2 ≠ 0) _

theorem factor_small (p : τ → ℕ) (hc : Fintype.card ι ≤ C₁)
    (hc' : Fintype.card τ ≤ C₁) (hs : s ≤ n) (hp : ∀ t, p t ≤ n) :
    factor ι s p ≤ polyCost n C₁ := by
  have h := prod_base (fun t => 6*p t) hc' (fun t => base_bound (hp t))
  have hx := base_two n
  unfold factor unitPrice polyCost
  calc
    _ ≤ ceilingBase n * ceilingBase n ^ C₁ * ceilingBase n ^ C₁ := by
      have := base_bound hs
      gcongr
      omega
    _ ≤ _ := by
      rw [←pow_succ',←pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)

theorem exp_room (hq : 1 ≤ q) (hx : polyCost n C₁ ≤ q^z) {b t : ℕ}
    (ht : t ≤ ceilingBase n) (hd : z+b ≤ d) : t*q^b ≤ q^d := by
  have h := ht.trans ((base_small _ _).trans hx)
  apply le_trans (Nat.mul_le_mul_right _ h)
  rw [←pow_add]
  exact Nat.pow_le_pow_right hq hd

theorem count_room (hq : 1 ≤ q) (hx : polyCost n C₁ ≤ q^z) {b t : ℕ}
    (ht : t ≤ n) (hd : d ≤ n) (hl : z+b ≤ d) : 6*d*((t+1)*q^b) ≤ q^d := by
  rw [←mul_assoc]
  apply exp_room hq hx _ hl
  refine le_trans ?_ (base_lb n)
  gcongr
  omega

theorem draw_bound (he : E ≠ 0) (hi : I ≠ 0) (hs : enough E I d)
    (hf : F.natDegree ≤ n) (hx : polyCost n C₁ ≤ Fintype.card K^z)
    (hd : d ≤ n) (hl : 7*z ≤ d) :
    (F.natDegree+1)*Fintype.card K^(6*z) ≤ (eligible E I d).card := by
  apply (Nat.mul_le_mul_left_iff (show 0 < 6*d by have := hs.1;omega)).mp
  exact (count_room Fintype.card_pos hx hf hd (by omega)).trans
    (eligible_floor he hi hs.2.1 hs.2.2)

theorem large_input (he : E.natDegree ≤ n) (hi : I.natDegree ≤ n)
    (hx : polyCost n C₁ ≤ Fintype.card K^z) (hz : 1 ≤ z) (hd : z ≤ d)
    (hp : Fintype.card K ^ d ≤ 3*d*(primes K d).card) :
    enough E I d := by
  have h := natDegree_mul_le (p:=E) (q:=I)
  refine ⟨by omega,hp,?_⟩
  apply le_trans _ (Nat.pow_le_pow_right Fintype.card_pos hd)
  apply le_trans _ ((base_small _ _).trans hx)
  unfold ceilingBase
  nlinarith [Nat.zero_le (n^2)]

def rankScale (c : ℕ) := 4*2^c
def cutScale (c : ℕ) := 4*rankScale c*c
def divScale (c N z : ℕ) := z+2*N/(cutScale c+1)

theorem divisor_bound (h : divCap K (2*N)
    ((2*N+1)^(Fintype.card K^(cutScale C₁+1))*2^(2*N/(cutScale C₁+1))))
    (hq : 2 ≤ Fintype.card K) (hN : N ≤ n)
    (hx : (2*n+1)^(Fintype.card K^(cutScale C₁+1)) ≤ Fintype.card K^z) :
    divCap K (2*N) (Fintype.card K^divScale C₁ N z) := by
  intro R hr hd S hs
  apply le_trans (h R hr hd S hs)
  rw [divScale,pow_add _ z]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega : 2*N+1 ≤ 2*n+1) _).trans hx) (Nat.pow_le_pow_left hq _)

theorem rank_room {t : ℕ} (ht : t ≤ C₁) (hN : N ≤ C₁*a)
    (hx : 2*rankScale C₁*(65*z+2) ≤ a) :
    2*(2^t*(2*(4*(16*z)+divScale C₁ N z+2))) ≤ a := by
  have hb : 2*rankScale C₁*(2*N/(cutScale C₁+1)) ≤ a := by
    by_cases hc : C₁ = 0
    · subst C₁
      simp only [zero_mul] at hN
      simp [show N=0 by omega]
    apply (Nat.mul_le_mul_left_iff (show 0 < 2*C₁ by omega)).mp
    rw [←mul_assoc,show 2*C₁*(2*rankScale C₁)=cutScale C₁ by unfold cutScale;ring]
    apply le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    exact (Nat.mul_div_le _ _).trans (by rw [mul_assoc];omega)
  calc
    _ ≤ 2*(2^C₁*(2*(4*(16*z)+divScale C₁ N z+2))) := by gcongr
    _ = rankScale C₁*(65*z+2)+rankScale C₁*(2*N/(cutScale C₁+1)) := by
      unfold rankScale divScale
      ring
    _ ≤ a := by rw [mul_assoc] at hb hx;omega

theorem cut_room {t i : ℕ} (hi : i+j ≤ z) :
    i+j < 2^t*(2*(4*(16*z)+divScale C₁ N z+2)) := by
  have h := Nat.mul_le_mul_right (2*(4*(16*z)+divScale C₁ N z+2))
    (show 1 ≤ 2^t from Nat.one_le_two_pow)
  omega

def loss (q C₁ : ℕ) := (6+2*((16*2^(C₁+C₁+2)+1)*q))*(16*2^(C₁+C₁+2))

theorem loss_room (hz : 1 ≤ z) (h : loss q C₁*z^2 ≤ a) :
    (6*z+2*((16*z*2^(C₁+C₁+2)+1)*q))*(16*z*2^(C₁+C₁+2)) ≤ 100*a := by
  refine le_trans ?_ (show loss q C₁*z^2 ≤ 100*a by omega)
  calc
    _ ≤ (6*z+2*((16*z*2^(C₁+C₁+2)+z)*q))*(16*z*2^(C₁+C₁+2)) := by gcongr
    _ = _ := by unfold loss;ring

theorem prod_room {μ : ℝ} (hq : 1 ≤ q) (hx : polyCost n C₁ ≤ q^z)
    (hp : 8/(μ:ℝ) ≤ (q:ℝ)^z) (hm : 0 < μ) (hz : z ≤ a) :
    1 ≤ (q:ℝ)^a*μ ∧ 2*(C₁:ℝ)+4 ≤ (q:ℝ)^z := by
  constructor
  · have h : 1 ≤ (q:ℝ) := by exact_mod_cast hq
    have := (div_le_iff₀ hm).mp (hp.trans (pow_le_pow_right₀ h hz))
    linarith
  · have hl := base_two n
    have h₀ : 2*C₁+4 ≤ 2^(C₁+C₁+2) := by
      clear hx
      induction C₁ with
      | zero => decide
      | succ k ih =>
        rw [show k.succ+k.succ+2=k+k+2+2 by omega,pow_add]
        omega
    exact_mod_cast (h₀.trans (Nat.pow_le_pow_left hl _)).trans hx

theorem main_degree {c : K} (h : F - C (1-c)*X^n ∈ V K n) : F.natDegree ≤ n := by
  have hl : (F-C (1-c)*X^n).natDegree ≤ n := natDegree_le_of_degree_le (V_small h).le
  have hh : (C (1-c)*X^n).natDegree ≤ n := by
    apply le_trans (natDegree_mul_le)
    simp
  have hr := (natDegree_add_le (F-C (1-c)*X^n) (C (1-c)*X^n)).trans (max_le hl hh)
  rwa [sub_add_cancel] at hr

theorem eligible_some (he : E ≠ 0) (hi : I ≠ 0) (hs : enough E I d) :
    0 < (eligible E I d).card := by
  have h := eligible_floor he hi hs.2.1 hs.2.2
  by_contra! hn
  rw [show (eligible E I d).card = 0 by omega,mul_zero] at h
  exact (pow_pos Fintype.card_pos _).not_ge h

theorem row_sift {c : K} {J : K[X]} {y : ℕ} (hc : c ≠ 0) (h : clean y (E*J)) :
    sift y (J*(C c*E)) := by
  obtain ⟨he,hj⟩ := sift_mul.mp h.2
  exact sift_mul.mpr ⟨hj,sift_mul.mpr ⟨sift_unit ((isUnit_iff_ne_zero.mpr hc).map C),he⟩⟩

omit [Fintype K] in
theorem price_all (p : τ → ℕ) (hc : Fintype.card τ ≤ C₁)
    (hp : ∀ t, p t ≤ n) (he : E.natDegree ≤ n) (hi : I.natDegree+j ≤ n)
    (hx : polyCost n C₁ ≤ q^z) (hq : 1 ≤ q) (ha : z ≤ a) :
    ∏ t, price E I j (p t) ≤ q^a :=
  (prod_small _ hc (fun t => price_bound he hi (hp t))).trans
    (hx.trans (Nat.pow_le_pow_right hq ha))

theorem small_budget (hp : C₁ ≤ n) (hq : 1 ≤ q) (hx : polyCost n C₁ ≤ q^z)
    (ht : Fintype.card τ ≤ C₁) (ha : z ≤ a) :
    4*Fintype.card τ*q^a ≤ q^(199*a) :=
  exp_room hq hx ((show 4*Fintype.card τ ≤ 6*n by omega).trans (base_bound le_rfl)) (by omega)

end
end CubicRows
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical

structure Plan (m Δ a c i j L : ℕ) where
  r : ℕ
  ℓ : ℕ
  N : ℕ
  s : ℕ
  w : ℕ
  x : ℕ
  h : ℕ
  k : ℕ
  b : ℕ
  e : ℕ
  p : Fin b → ℕ
  d : Fin e → ℕ
  b_le : b ≤ c
  e_le : e ≤ c
  slots : Slots m Δ (100*a) r
  lengthQ : ℓ = Δ-r+100*(100*a)
  space : 3*ℓ+13000*(100*a) ≤ r
  r_eq : r = 3*ℓ+N
  n_lb : 13000*(100*a) ≤ N
  l_pos : 0 < ℓ
  l_lt : ℓ < r
  s_lo : 1000*a ≤ s
  s_hi : s ≤ 1000*a+2
  s_le : s ≤ 2*N
  w_lo : 2600*a ≤ w
  w_hi : w ≤ 2800*a
  total : 2*r+s+3*w = m+2
  w_pay : 3*(100*a)+2*L ≤ w
  room : i+h+j=m
  fit : 2*r+s < h
  gap : 3*ℓ+s ≤ h
  fits : 3*ℓ < h
  k_eq : k+3*ℓ=h+r
  x_eq : i+k+j=s+x+1
  x_div : 3 ∣ x
  x_lo : m ≤ x
  x_hi : x ≤ 2*m
  wide : 3*(ℓ+101*(100*a)) < m
  screen : 3*ℓ+L ≤ m
  pinj : Function.Injective p
  dinj : Function.Injective d
  psum : ∑ t, p t = r
  dsum : ∑ t, d t = ℓ
  sep : ∀ t u, p t ≠ d u
  psize : ∀ t, 199*a ≤ p t ∧ p t ≤ 401*a ∧ 2*p t ≤ s
  dsize : ∀ u, 39*a ≤ d u ∧ d u ≤ 100*a ∧ d u < s ∧ 6*d u ≤ 2*N+s

structure Large (q n a c z : ℕ) : Prop where
  field_lb : 2 ≤ q
  lower : c ≤ n
  upper : n ≤ c*a
  many : c*c+2*c ≤ a
  z_pos : 1 ≤ z
  z_le : z ≤ a
  growth : n ≤ (20*z)^10
  prices : polyCost n c ≤ q^z
  divisors : (2*n+1)^(q^(cutScale c+1)) ≤ q^z
  ranks : 2*rankScale c*(65*z+2) ≤ a
  depth : loss q c*z^2 ≤ a

variable {m Δ a c i j L n q z u v y : ℕ}

theorem choose_plan (g : Large q n a c z)
    (hm : m ≤ n) (h₁ : 30000*(100*a) ≤ m) (h₂ : 3*Δ+30000*(100*a) ≤ 2*m)
    (h₃ : m < 2*Δ+90*(100*a)) (hij : i+j ≤ z) (hL : 2*L ≤ 100*a) :
    Nonempty (Plan m Δ a c i j L) := by
  obtain ⟨r,l,N,s,w,x,h,k,b,hb,e,he,p,d,hp⟩ :=
    wide_layout (g.z_pos.trans g.z_le) g.many (hm.trans g.upper) h₁ h₂ h₃
      (hij.trans g.z_le) hL
  rcases hp with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,
    h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32⟩
  exact ⟨⟨r,l,N,s,w,x,h,k,b,e,p,d,hb,he,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,
    h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32⟩⟩

theorem Plan.margin (P : Plan m (v-u) a c i j L) :
    v+100*a ≤ u+(P.r+P.ℓ) := by
  have := P.lengthQ
  omega

theorem Plan.extent (P : Plan m Δ a c i j L) (g : Large q n a c z)
    (hn : m+u+v=n) : 2*v+P.s+m+P.r ≤ c*(100*a) := by
  have := P.fit
  have := P.room
  rw [mul_left_comm]
  have := g.upper
  omega

variable {K S : Type} [Field K] [Fintype K] [CommGroup S] [Fintype S]
    {I F : K[X]} {J : ℕ}

structure Inputs (U : Upper K S (3*(J+1))) (ψ : AddChar K ℂ) (I F : K[X])
    (v n y z : ℕ) (Z : ℝ) (P : Plan m Δ a c I.natDegree (3*(J+1)) L) where
  μ : ℝ
  ε : ℝ
  B : ℝ
  θ : ℝ
  D : ℝ
  H : ℝ
  H₁ : ℝ
  coeff : Finset K[X] → ℝ
  primitive : ψ.IsPrimitive
  monic : I.Monic
  derivative_eq : derivative I = 0
  coprime : ∀ E ∈ M K v, clean y E → IsCoprime E I
  universal : ∀ A : K[X], A ≠ 0 → A.natDegree < 3*(J+1) → A ∣ I
  size : Fintype.card S ≤ Fintype.card K ^ (3*(J+1))
  count : ∀ t : ℕ, 0 < t → Fintype.card K^t ≤ 3*t*(primes K t).card
  hayes : ∀ E ∈ M K v, IsCoprime E I → ∀ t, enough E I t → PrimeInput U E I t
  box : ∀ E ∈ M K v, clean y E → ∀ A ∈ eligible E I P.s, ∀ w,
    μ * (Fintype.card K:ℝ)^(v+P.k) ≤
      boxMass U (E*A) I (v+I.natDegree+P.k+3*(J+1)) w (smoothUnit E A a)
  divs : divCap K (2*P.N)
    ((2*P.N+1)^(Fintype.card K^(cutScale c+1))*2^(2*P.N/(cutScale c+1)))
  mu_pos : 0 < μ
  mu_size : 8/μ ≤ (Fintype.card K:ℝ)^z
  rate : 8/μ*(ε+ε) ≤ Z
  weight : ∀ T, |coeff T| ≤ 1
  density_pos : 0 ≤ density y F
  eps_pos : 0 ≤ ε
  screen : ScreenBound y L F (screenWeight y L coeff F) (density y F * ε)
  pellet : PelletInput ψ P.w (100*a) c (16*z)
  double : doubleScreen F (screenWeight y L coeff F) y P.w (2*L) H₁
  dual_pos : 0 ≤ H₁
  dual_cost : H₁ ≤ (Fintype.card K:ℝ)^z
  d_pos : 0 ≤ D
  h_pos : 0 ≤ H
  b_pos : 0 ≤ B
  theta_pos : 0 ≤ θ
  card : ∀ A G : K[X], sift y G →
    ((sieveSet m y F A G).card:ℝ) ≤ (Fintype.card K:ℝ)^m*density y F*D
  energy : ∀ A G : K[X], sift y G → ∀ t ∈ Ioc J P.w, ∀ T ⊆ modeSet K m,
    (∀ f ∈ T, probe (dualScan P.w f) 1 (P.s+2*P.r) ≤ t) →
    ∀ g : Test K → ℂ, ∑ x ∈ sieveSet m y F A G,
      ‖synth T (tone ψ) g x‖^2 ≤
      ((Fintype.card K:ℝ)^m*∑ f ∈ T, ‖g f‖^2)*(density y F*(2*(t:ℝ)+1)^2*H)
  direction : ∀ f : Test K, ((fullLive P.s P.w P.p f).card:ℝ) ≤
    (B*θ^(probe (dualScan P.w f) 1 (P.s+2*P.r)))^2*(primes K P.s ×ˢ allSlots K P.p).card
  tail : ∑ t ∈ Ioc J P.w, Real.sqrt (D*((2*(t:ℝ)+1)^2*H))*
    ((Real.sqrt (2^(P.b+1))*B)*θ^t) ≤ ε

theorem Large.four (g : Large q n a c z) : 4 ≤ (q:ℝ)^z := by
  have h := (base_small n c).trans g.prices
  have h' := base_lb n
  have he : 4 ≤ q^z := by nlinarith [Nat.zero_le (n^2)]
  exact_mod_cast he

theorem row_left {R : Finset (K[X] × K[X])} {A C₀ : K[X] × K[X] → K[X]} {c₀ : K}
    (hr : ∀ z ∈ R, RowData c₀ F m u v y z.1 z.2 (A z) (C₀ z)) :
    ∀ E ∈ R.image Prod.fst, E ∈ M K v ∧ clean y E := by
  intro E he
  obtain ⟨t,ht,rfl⟩ := mem_image.mp he
  have h := hr t ht
  exact ⟨h.first,(squarefree_mul_iff.mp h.small.1).2.1,(sift_mul.mp h.small.2).1⟩

variable [CharP K 3] {ψ : AddChar K ℂ} {U : Upper K S (3*(J+1))} {κ : ℝ} {l : ℕ}

/- Numerical conditions are isolated from the polynomial and sieve data. -/
structure RowSizes (m n a z y i J r l s w h N : ℕ) : Prop where
  dim : i+3*(J+1) ≤ n
  total : s+2*r+3*w ≤ m+2
  sBound : s ≤ n
  nBound : N ≤ n
  size : 3*(J+1) ≤ a-i
  deficit : m-h ≤ z
  sCount : z+16*z ≤ s
  room : 4*(16*z)+1 ≤ N
  aWidth : a ≤ w
  mRoom : 3*a+3*l ≤ m
  jWidth : J < w
  degree : i+3*(J+1) ≤ 2*r+s
  cover : m ≤ 2*r+s+3*w
  small : 3*(6*z)+1 ≤ 100*a
  below : y < s

theorem numerical_sizes {m n a z y i J r l s w h N : ℕ}
    (hm : m ≤ n) (hz : 1 ≤ z) (ha : z ≤ a) (hy : y ≤ a)
    (hi : i+3*(J+1) ≤ z) (hr : r = 3*l+N)
    (hs : 1000*a ≤ s) (hw : 2600*a ≤ w) (hN : 13000*(100*a) ≤ N)
    (ht : 2*r+s+3*w = m+2) (hh : i+h+3*(J+1)=m)
    (hfit : 2*r+s < h) (hgap : 3*l+s ≤ h) :
    RowSizes m n a z y i J r l s w h N := by
  constructor <;> omega

theorem p_sizes {a z y s x : ℕ} (hz : 1 ≤ z) (ha : z ≤ a) (hy : y ≤ a)
    (hl : 199*a ≤ x) (hr : 2*x ≤ s) : x < s ∧ z ≤ x ∧ y < x := by
  omega

theorem d_sizes {a z y x : ℕ} (hz : 1 ≤ z) (ha : z ≤ a) (hy : y ≤ a)
    (h : 39*a ≤ x) : z ≤ x ∧ 7*z ≤ x ∧ y < x ∧ z+16*z ≤ x ∧ 3*a ≤ x := by
  omega

set_option maxHeartbeats 4000000 in
theorem rows_from_inputs (P : Plan m (v-u) a c I.natDegree (3*(J+1)) L)
    (g : Large (Fintype.card K) n a c z) (hn : m+u+v=n) (hu : u ≤ v)
    (hij : I.natDegree+3*(J+1) ≤ z) (hL : 2*L ≤ 100*a)
    (hy : y ≤ a) (he : y = ⌊κ * (n:ℝ)⌋₊)
    (hin : ∀ F : K[X], F ≠ 0 → F.natDegree ≤ n →
      Nonempty (Inputs U ψ I F v n y z ((2:ℝ)^l*κ^l) P)) :
    rowClaim K κ l n u v := by
  unfold rowClaim
  rw [show n-u-v=m by omega,←he]
  dsimp only
  intro c₀ hc F hf hdeg R A C₀ hr b hb χ hχ
  have hnF := main_degree hdeg
  obtain ⟨W⟩ := hin F hf hnF
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  have hqr : 1 ≤ (Fintype.card K:ℝ) := by exact_mod_cast hq
  have hpos := g.z_pos
  have ha := g.z_le
  have hmn : m ≤ n := hn ▸ (Nat.le_add_right m u).trans (Nat.le_add_right (m+u) v)
  have hnum := numerical_sizes hmn hpos ha hy hij P.r_eq P.s_lo P.w_lo P.n_lb
    P.total P.room P.fit P.gap
  have hps (i : Fin P.b) := p_sizes hpos ha hy (P.psize i).1 (P.psize i).2.2
  have hds (i : Fin P.e) := d_sizes hpos ha hy (P.dsize i).1
  have hd (i : Fin P.e) := P.dsize i
  have hp (i : Fin P.b) := P.psize i
  have hcP : Fintype.card (Fin P.b) ≤ c := by rw [Fintype.card_fin];exact P.b_le
  have hcQ : Fintype.card (Fin P.e) ≤ c := by rw [Fintype.card_fin];exact P.e_le
  have hE := row_left hr
  have hei : ∀ E ∈ R.image Prod.fst, IsCoprime E I :=
    fun E h => W.coprime E (hE E h).1 (hE E h).2
  have hem (E) (h : E ∈ R.image Prod.fst) := memM.mp (hE E h).1
  have hen (E) (h : E ∈ R.image Prod.fst) : E.natDegree ≤ n := by
    rw [(hem E h).2, ← hn]; exact Nat.le_add_left _ _
  have hs (E) (h : E ∈ R.image Prod.fst) (t) (ht : z ≤ t) : enough E I t :=
    large_input (hen E h) ((Nat.le_add_right _ _).trans hnum.dim) g.prices hpos ht (W.count t (hpos.trans ht))
  have hs' (E) (h : E ∈ R.image Prod.fst) := hs E h P.s ((Nat.le_add_right _ _).trans hnum.sCount)
  have ht (E) (h : E ∈ R.image Prod.fst) :=
    eligible_some (hem E h).1.ne_zero W.monic.ne_zero (hs' E h)
  have hpi (E) (h : E ∈ R.image Prod.fst) (t) (ht : z ≤ t) :=
    W.hayes E (hE E h).1 (hei E h) t (hs E h t ht)
  have hnP (i) : P.p i ≤ n := (hps i).1.le.trans hnum.sBound
  have hnQ (i) : P.d i ≤ n := (hd i).2.2.1.le.trans hnum.sBound
  have hmu := prod_room hq g.prices W.mu_size W.mu_pos ha
  have hsize := W.size.trans (Nat.pow_le_pow_right hq
    hnum.size)
  have hprice := ((prod_small (fun t => 6*P.p t) hcP
    (fun t => base_bound (hnP t))).trans g.prices)
  have hdiv := divisor_bound W.divs g.field_lb hnum.nBound g.divisors
  have hrank := rank_room hcQ (le_trans hnum.nBound g.upper) g.ranks
  have hfactor : (factor (Fin P.e) P.s P.p:ℝ) ≤ (Fintype.card K:ℝ)^z := by
    exact_mod_cast (factor_small P.p hcQ hcP hnum.sBound hnP).trans g.prices
  have hpay := price_power hqr g.four (by positivity) hfactor W.dual_cost ha
  have hdraw (x) (hx : x ∈ R) (i) :=
    draw_bound (E:=x.1) (memM.mp (hr x hx).first).1.ne_zero W.monic.ne_zero
      (hs x.1 (mem_image_of_mem _ hx) (P.d i) (hds i).1)
      hnF g.prices (hnQ i) (hds i).2.1
  have htotal := row_count K R fun x hx => ⟨(hr x hx).first,(hr x hx).second⟩
  have hcard : 2*(Fintype.card (Fin P.e):ℝ)+4 ≤ (Fintype.card K:ℝ)^z := by
    apply le_trans _ hmu.2
    gcongr
  refine le_trans ?_ (row_budget_nat (a:=a) (w:=m) (h:=P.h) hqr g.four
    W.mu_pos W.mu_size hcard hnum.deficit ha g.growth htotal W.density_pos W.rate)
  exact pellet_result (t:=199*a) (g:=a) (J:=J) (a:=a) (m:=m) (h:=P.h) (r:=P.r) (s:=P.s) (ℓ:=P.ℓ) (N:=P.N)
    (A₁:=100*a) (g₁:=6*z) (b₃:=16*z) (u₁:=divScale c P.N z) (b:=16*z) (e:=z) (β:=6*z) (w:=P.w)
    (t₁:=16*z*2^(c+c+2)) (b₂:=6*z+2*((16*z*2^(c+c+2)+1)*Fintype.card K))
    U W.monic.ne_zero W.derivative_eq hc R A C₀ (fun E => eligible E I P.s) hr hei ht
    (fun _ _ => filter_subset _ _) (fun i => (hps i).1) (fun i => (hd i).2.2.1)
    P.psum P.dsum
    (fun E h => price_all P.p hcP hnP (hen E h) hnum.dim g.prices hq ha)
    (fun E h => price_all P.d hcQ hnQ (hen E h) hnum.dim g.prices hq ha)
    (fun E h i => hpi E h _ (hps i).2.1)
    (fun E h i => hpi E h _ (hds i).1)
    P.pinj P.sep P.l_pos P.l_lt P.fit P.fits P.k_eq P.room (hpos.trans ha) P.margin P.gap
    (fun i => (hp i).1) (small_budget g.lower hq g.prices hcP ha) hmu.1
    (fun E h => W.box E (hE E h).1 (hE E h).2) hu (((Nat.le_add_right _ _).trans hij).trans ha) hsize W.primitive hn χ hχ b hb
    W.mu_pos (fun i => (hds i).2.2.1) P.screen
    L W.coeff W.weight (mul_nonneg W.density_pos W.eps_pos) W.screen (fun _ _ => rfl) hs'
    (fun i => count_room hq g.prices (hcQ.trans g.lower) (hnQ i) (hds i).2.2.2.1)
    (count_room hq g.prices (hcQ.trans g.lower) hnum.sBound hnum.sCount) hprice
    (fun i => (hd i).2.2.2) P.s_le P.r_eq hdiv hnum.room hnum.total
    (calc z+2*(6*z) = 13*z := by ring
          _ ≤ 16*z := Nat.mul_le_mul_right z (by decide : 13 ≤ 16))
    ((Nat.mul_le_mul (by decide : 6 ≤ 2600) ha).trans P.w_lo)
    (fun i => (Nat.mul_le_mul (by decide : 6 ≤ 39) ha).trans (hd i).1)
    hrank hnum.aWidth (fun i => (hds i).2.2.2.2) hnum.mRoom
    W.universal hnum.jWidth rfl hnum.degree hnum.cover (cut_room hij)
    (density y F) W.D W.H W.B W.θ W.ε W.density_pos W.d_pos W.h_pos W.b_pos W.theta_pos W.eps_pos
    (fun x hx => W.card _ _ (row_sift hc (hr x hx).small))
    (fun x hx t ht T hT hprobe f => by
      exact W.energy _ _ (row_sift hc (hr x hx).small) t ht T hT hprobe f)
    W.direction hf hdraw P.wide le_rfl (loss_room hpos g.depth) hnum.small (Nat.le_mul_of_pos_left _ (by decide : 0 < 100)) hnF
    P.slots P.space P.lengthQ W.pellet W.double hnum.below (fun i => (hps i).2.2)
    (fun i => (hd i).2.1) (P.extent g hn) hL P.w_pay le_rfl W.dual_pos (by positivity) hpay
    (by rw [Fintype.card_fin];exact W.tail)
end
end CubicRows

namespace CubicRows
noncomputable section
open Filter Polynomial Finset
open scoped Classical
variable {q n d : ℕ}

/- Fourth-root estimates adapted from OddGoldbach.Pick in the published
   FfsumOdd/UniformRows.lean and FfsumOdd/WindowSupply.lean. -/
def rootIndex (n : ℕ) := Nat.sqrt (Nat.sqrt n)

theorem root_limit : Tendsto rootIndex atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [eventually_ge_atTop ((M^2)^2)] with N hn
  exact Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr hn)

theorem root_lb (hn : 1 ≤ n) : n ≤ 16*(rootIndex n)^4 := by
  have hb : 1 ≤ rootIndex n :=
    Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr (by simpa using hn))
  have h : Nat.sqrt n+1 ≤ (2*rootIndex n)^2 :=
    (Nat.lt_succ_sqrt' (Nat.sqrt n)).trans_le
      (Nat.pow_le_pow_left (show rootIndex n+1 ≤ 2*rootIndex n by omega) _)
  exact ((Nat.lt_succ_sqrt' n).le.trans (Nat.pow_le_pow_left h _)).trans_eq (by ring)

theorem root_small (C : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, C*rootIndex n^2 ≤ n/d := by
  filter_upwards [root_limit.eventually (eventually_ge_atTop (C*d))] with n hn
  rw [Nat.le_div_iff_mul_le hd,show C*rootIndex n^2*d = C*d*rootIndex n^2 by ring]
  have hb : C*d ≤ rootIndex n := hn
  have hs := Nat.sqrt_le' (Nat.sqrt n)
  have hb' : C*d ≤ Nat.sqrt n := hb.trans (Nat.sqrt_le_self _)
  exact (Nat.mul_le_mul hb' hs).trans (Nat.sqrt_le _)

theorem powers_win (hq : 2 ≤ q) (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*n^k ≤ q^n := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt k
    (show 1 < (q:ℝ) by exact_mod_cast show 1 < q by omega)).const_mul (C:ℝ)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn
  change (C:ℝ) * (n^k/(q:ℝ)^n) < 1 at hn
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hn
  exact_mod_cast hn.le

theorem root_exp (hq : 2 ≤ q) (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*n^k ≤ q^rootIndex n := by
  filter_upwards [root_limit.eventually (powers_win hq (C*16^k) (4*k)),
    eventually_ge_atTop 1] with n hn hp
  refine (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (root_lb hp) k)).trans ?_
  rw [mul_pow,←mul_assoc,←pow_mul]
  exact hn

theorem root_cost (hq : 2 ≤ q) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (6*(n+1))^k ≤ q^rootIndex n := by
  filter_upwards [root_exp hq (12^k) k,eventually_ge_atTop 1] with n h hn
  rw [←mul_pow] at h
  exact (Nat.pow_le_pow_left (by omega : 6*(n+1) ≤ 12*n) _).trans h

theorem root_growth (hn : 1 ≤ n) (hz : 1 ≤ rootIndex n) :
    n ≤ (20*rootIndex n)^10 := by
  rw [mul_pow]
  exact (root_lb hn).trans (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hz (by decide)))

theorem root_rank (hd : 1 ≤ d) (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2*rankScale c*(65*rootIndex n+2) ≤ n/d := by
  filter_upwards [root_small (2*rankScale c*67) hd,
    root_limit.eventually (eventually_ge_atTop 1)] with n h hn
  rw [mul_assoc] at h
  have hh := Nat.le_self_pow (by decide : 2 ≠ 0) (rootIndex n)
  have : 1 ≤ rootIndex n := hn
  exact le_trans (Nat.mul_le_mul_left _ (by omega : 65*rootIndex n+2 ≤ 67*rootIndex n^2)) h

theorem root_large (hd : 1 ≤ d) (hq : 2 ≤ q) :
    ∀ᶠ n : ℕ in atTop, Large q n (n/d) (2*d) (rootIndex n) := by
  let c := 2*d
  filter_upwards [eventually_ge_atTop c,eventually_ge_atTop ((c*c+2*c)*d),
    root_limit.eventually (eventually_ge_atTop 1),root_small 1 hd,
    root_cost hq (2*(c+c+2)),root_cost hq (q^(cutScale c+1)),
    root_rank hd c,root_small (loss q c) hd] with n hc hm h₁ h₂ h₃ h₄ h₅ h₆
  have hn : d ≤ n := by unfold c at hc;omega
  have hz : 1 ≤ rootIndex n := h₁
  refine ⟨hq,hc,(scale_round hd hn).2.1,(Nat.le_div_iff_mul_le hd).mpr hm,hz,?_,
    root_growth (hd.trans hn) hz,?_,?_,h₅,h₆⟩
  · rw [one_mul] at h₂
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans h₂
  · rw [polyCost,ceilingBase,←pow_mul]
    exact h₃
  · exact (Nat.pow_le_pow_left (by omega : 2*n+1 ≤ 6*(n+1)) _).trans h₄

def sieveLen (k y : ℕ) := 3+4*(k+2)*y
def coarse (d Q : ℕ) := Q/(16*d)
def level (κ : ℝ) (n : ℕ) := ⌊κ*(n:ℝ)⌋₊
def reciprocal (κ : ℝ) := ⌊1/κ⌋₊
def allowance (C Q : ℕ) : ℝ := 16*(C:ℝ)*160000*Q

variable {κ : ℝ} {Q k y u v m a i j L z b : ℕ}

theorem reciprocal_lb (hκ : 0 < κ) (hk : κ < 1/((Q+1:ℕ):ℝ)) : Q ≤ reciprocal κ := by
  have h : ((Q+1:ℕ):ℝ) < 1/κ := by
    rw [lt_div_iff₀ hκ,mul_comm]
    exact (lt_div_iff₀ (by positivity : (0:ℝ) < ((Q+1:ℕ):ℝ))).mp hk
  exact (Nat.le_succ Q).trans (Nat.le_floor h.le)

theorem reciprocal_pow (hκ : 0 < κ) (hQ : 1 ≤ reciprocal κ) (l : ℕ) :
    1 / (reciprocal κ:ℝ)^l ≤ 2^l * κ^l := by
  have h : 1/κ < (reciprocal κ:ℝ)+1 := Nat.lt_floor_add_one _
  have hp : 1 ≤ (reciprocal κ:ℝ) := by exact_mod_cast hQ
  have h' : 1 / (reciprocal κ:ℝ) ≤ 2*κ := by
    rw [div_le_iff₀ (by linarith : 0 < (reciprocal κ:ℝ))]
    have := (div_lt_iff₀ hκ).mp h
    nlinarith
  rw [←one_div_pow,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) h' _

theorem level_top (hκ : 0 < κ) : Tendsto (level κ) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [eventually_ge_atTop ⌈(M:ℝ)/κ⌉₊] with n hn
  apply Nat.le_floor
  rw [mul_comm,←div_le_iff₀ hκ]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)

theorem total_bound (hκ : 0 < κ) (hQ : 1 ≤ reciprocal κ) (hy : 5000 ≤ level κ n) :
    4*n ≤ 160000*reciprocal κ*(level κ n/5000) := by
  have h : 1/κ < (reciprocal κ:ℝ)+1 := Nat.lt_floor_add_one _
  have hp : 1 ≤ (reciprocal κ:ℝ) := by exact_mod_cast hQ
  have h' : 1 ≤ 2*(reciprocal κ:ℝ)*κ := (div_le_iff₀ hκ).mp (by linarith)
  have hl : κ*n < (level κ n:ℝ)+1 := Nat.lt_floor_add_one _
  have hu : level κ n + 1 ≤ 10000*(level κ n/5000) := by omega
  have he : κ*n ≤ 10000*↑(level κ n/5000) :=
    hl.le.trans (by exact_mod_cast hu)
  have h₀ : (4:ℝ)*n ≤ 160000*↑(reciprocal κ)*↑(level κ n/5000) := by
    calc
      _ ≤ 4*(2*(reciprocal κ:ℝ)*κ)*n := by gcongr;linarith
      _ = 8*↑(reciprocal κ)*(κ*n) := by ring
      _ ≤ 8*↑(reciprocal κ)*(10000*↑(level κ n/5000)) := by gcongr
      _ ≤ _ := by ring_nf;gcongr;norm_num
  exact_mod_cast h₀

theorem sieve_space (hκ : 0 < κ) (hd : 1 ≤ d)
    (hk : 4 ≤ coarse d (reciprocal κ)) (hy : 1 ≤ level κ n) :
    sieveLen (coarse d (reciprocal κ)) (level κ n) ≤ n/d := by
  have hq : (reciprocal κ:ℝ)*κ ≤ 1 := (le_div_iff₀ hκ).mp (Nat.floor_le (by positivity))
  have h : reciprocal κ*level κ n ≤ n := by
    have hr : (reciprocal κ:ℝ)*(level κ n:ℝ) ≤ n := by
      apply le_trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ κ*n))
        (Nat.cast_nonneg _))
      rw [←mul_assoc]
      exact mul_le_of_le_one_left (by positivity) hq
    exact_mod_cast hr
  have hb := Nat.mul_le_mul_right (level κ n) (Nat.div_mul_le_self (reciprocal κ) (16*d))
  change coarse d (reciprocal κ)*(16*d)*level κ n ≤ _ at hb
  rw [Nat.le_div_iff_mul_le hd]
  refine le_trans ?_ (hb.trans h)
  rw [show coarse d (reciprocal κ)*(16*d)*level κ n =
    16*coarse d (reciprocal κ)*level κ n*d by ring]
  apply Nat.mul_le_mul_right
  unfold sieveLen
  nlinarith

def mass (price N y : ℕ) : ℝ := ((y/5000:ℕ):ℝ)/↑(price*N)

structure Tune (d n Q y i j k price base : ℕ) : Prop where
  positive : 1 ≤ d
  index : k = coarse d Q
  small : sieveLen k y ≤ n/d
  base_le : base ≤ k
  count : 4*n ≤ 160000*Q*(y/5000)
  head : i+j ≤ y/5000
  height : i+j ≤ rootIndex n
  enough : 5000 ≤ y
  price_pos : 1 ≤ price

variable {price base : ℕ}

theorem Tune.y_le (t : Tune d n Q y i j k price base) : y ≤ n/d := by
  have := t.small
  unfold sieveLen at this
  nlinarith [Nat.zero_le (k*y)]

theorem Tune.room (t : Tune d n Q y i j k price base) :
    base*(y/5000) ≤ n/d := by
  apply le_trans _ t.small
  apply le_trans (Nat.mul_le_mul t.base_le (Nat.div_le_self y 5000))
  unfold sieveLen
  nlinarith

theorem Tune.ratio (t : Tune d n Q y i j k price base)
    {N : ℕ} (hn : 1 ≤ N) (hN : N ≤ 4*n) :
    0 < mass price N y ∧ 8 / mass price N y ≤ allowance price Q := by
  have hp := t.price_pos
  have hy : 0 < y/5000 := by have := t.enough;omega
  have hr : (N:ℝ) ≤ 160000*(Q:ℝ)*↑(y/5000) := by exact_mod_cast hN.trans t.count
  unfold mass allowance
  constructor
  · positivity
  rw [div_div_eq_mul_div,div_le_iff₀ (by positivity),Nat.cast_mul]
  calc
    _ ≤ 8*((price:ℝ)*(160000*(Q:ℝ)*↑(y/5000))) := by gcongr
    _ ≤ _ := by ring_nf;gcongr;norm_num

theorem cost_fit (hd : 1 ≤ d) (hκ : 0 < κ) (hQ : 1 ≤ reciprocal κ)
    (hk : 4 ≤ coarse d (reciprocal κ)) (hp : 1 ≤ price)
    (hb : base ≤ coarse d (reciprocal κ)) (i j : ℕ) :
    ∀ᶠ n : ℕ in atTop, Tune d n (reciprocal κ) (level κ n) i j
      (coarse d (reciprocal κ)) price base := by
  filter_upwards [(level_top hκ).eventually (eventually_ge_atTop ((i+j+1)*5000)),
    root_limit.eventually (eventually_ge_atTop (i+j))] with n hy hz
  have h : (i+j+1)*5000 ≤ level κ n := hy
  exact ⟨hd,rfl,sieve_space hκ hd hk (by omega),hb,total_bound hκ hQ (by omega),
    by omega,hz,by omega,hp⟩

def sampleSize (v s x : ℕ) := 2*(v+s)+x

theorem Plan.costs {x : ℕ} (P : Plan m (v-u) (n/d) (2*d) i j (sieveLen k y))
    (t : Tune d n Q y i j k price base) (hn : m+u+v=n)
    (hg : Large q n (n/d) (2*d) x) :
    1 ≤ sampleSize v P.s P.x ∧ sampleSize v P.s P.x ≤ 4*n ∧
    sampleSize v P.s P.x ≤ 160000*Q*(y/5000) ∧
    sampleSize v P.s P.x ≤ (16*d)*P.x ∧
    sampleSize v P.s P.x ≤ (16*d)*(100*(n/d)) ∧ base*(y/5000) ≤ P.x := by
  have h₀ := P.fit
  have h₁ := P.room
  have h₂ := P.s_lo
  have h₃ := P.x_hi
  have h₄ := P.x_lo
  have h₅ := hg.z_le
  have h₆ := hg.z_pos
  have h₇ := t.room
  have h₈ : sampleSize v P.s P.x ≤ 4*n := by unfold sampleSize;omega
  have h₉ : 4*n ≤ (16*d)*(n/d) := by
    have := hg.upper
    rw [mul_assoc] at this ⊢
    omega
  have h₁₀ : n/d ≤ P.x := by omega
  exact ⟨by unfold sampleSize;omega,h₈,h₈.trans t.count,
    (h₈.trans h₉).trans (Nat.mul_le_mul_left _ h₁₀),
    (h₈.trans h₉).trans (Nat.mul_le_mul_left _ (by omega)),h₇.trans h₁₀⟩

theorem Plan.sieve {x : ℕ} (P : Plan m (v-u) (n/d) (2*d) i j (sieveLen k y))
    (t : Tune d n Q y i j k price base) (hg : Large q n (n/d) (2*d) x) :
    1 ≤ y ∧ sieveLen k y ≤ P.s+2*P.r ∧ y ≤ P.w ∧ P.s+2*P.r+3*y ≤ m ∧
      2*sieveLen k y ≤ P.w ∧
      (∀ i, 0 < P.p i ∧ 2*P.p i ≤ P.s ∧ P.w ≤ max (2^(2*d)) 2800 * P.p i) := by
  have := t.small
  have := t.enough
  have := t.y_le
  have := P.w_lo
  have := P.w_hi
  have := P.s_lo
  have := P.total
  have := hg.z_pos
  have := hg.z_le
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
  intro r
  have := P.psize r
  exact ⟨by omega,by omega,le_trans (by omega : P.w ≤ 2800*P.p r)
    (Nat.mul_le_mul_right _ (le_max_right _ _))⟩

def Bands (c J : ℕ) (D H B θ ε : ℝ) :=
  ∀ b ≤ c, ∀ w > J, ∑ t ∈ Ioc J w, Real.sqrt (D*((2*(t:ℝ)+1)^2*H))*
    ((Real.sqrt (2^(b+1))*B)*θ^t) ≤ ε

theorem select_bands (c : ℕ) (D H B : ℝ) {θ ε : ℝ}
    (hb : 0 ≤ B) (hθ : 0 ≤ θ) (ht : θ < 1) (he : 0 < ε) :
    ∃ J, Bands c J D H B θ ε := by
  obtain ⟨J,hJ⟩ := geometric_bands (Real.sqrt (2^(c+1))*B) D H hθ ht he
  refine ⟨J,?_⟩
  intro t h w hw
  apply le_trans _ (hJ J le_rfl w hw).le
  apply sum_le_sum
  intro x _
  gcongr
  norm_num

theorem real_cost (hq : 2 ≤ q) (A : ℝ) (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, A*(n:ℝ)^b ≤ (q:ℝ)^rootIndex n := by
  filter_upwards [root_exp hq ⌈A⌉₊ b] with n hn
  exact le_trans (mul_le_mul_of_nonneg_right (Nat.le_ceil A) (by positivity)) (by exact_mod_cast hn)

theorem double_cost (hq : 2 ≤ q) (E : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ y ≤ n, ((y:ℝ)/E)^8 ≤ (q:ℝ)^rootIndex n := by
  filter_upwards [real_cost hq ((1/E)^8) 8] with n h y hy
  rw [show (y:ℝ)/E = 1/E*y by ring,mul_pow]
  apply le_trans _ h
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr hy) _) (by positivity)

theorem price_cost (hq : 2 ≤ q) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A ≤ (q:ℝ)^rootIndex n := by
  simpa using real_cost hq A 0

end
end CubicRows

namespace CubicRows
noncomputable section
open Filter Polynomial Finset
open scoped Classical
variable {K S : Type} [Field K] [Fintype K] [CommGroup S] [Fintype S]
    {I F : K[X]} {J d Q m n u v y k a j price base : ℕ}
    {ψ : AddChar K ℂ} {U : Upper K S (3*(J+1))} {κ ε : ℝ}

structure Library (U : Upper K S (3*(J+1))) (ψ : AddChar K ℂ) (I : K[X])
    (d Q price base : ℕ) (ε : ℝ) where
  B : ℝ
  θ : ℝ
  H : ℝ
  E₀ : ℝ
  coeff : ℕ → Finset K[X] → ℝ
  ready : ℕ → Prop
  ready_top : ∀ᶠ x : ℕ in atTop, ready x
  primitive : ψ.IsPrimitive
  monic : I.Monic
  derivative_eq : derivative I = 0
  coprime : ∀ y, 3*(J+1) ≤ y → ∀ E : K[X], clean y E → IsCoprime E I
  universal : ∀ A : K[X], A ≠ 0 → A.natDegree < 3*(J+1) → A ∣ I
  size : Fintype.card S ≤ Fintype.card K ^ (3*(J+1))
  count : ∀ t : ℕ, 0 < t → Fintype.card K^t ≤ 3*t*(primes K t).card
  hayes : ∀ E : K[X], E.Monic → IsCoprime E I → ∀ t, enough E I t → PrimeInput U E I t
  box : ∀ y v s x a h : ℕ, ready (y/5000) →
    sampleSize v s x ≤ 160000*Q*(y/5000) →
    sampleSize v s x ≤ (16*d)*x → sampleSize v s x ≤ (16*d)*(100*a) →
    I.natDegree+3*(J+1) ≤ y/5000 → base*(y/5000) ≤ x → 3 ∣ x →
    I.natDegree+h+3*(J+1)=s+x+1 → y < s →
    ∀ E ∈ M K v, clean y E → ∀ A ∈ eligible E I s, ∀ w,
    mass price (sampleSize v s x) y * (Fintype.card K:ℝ)^(v+h) ≤
      boxMass U (E*A) I (v+I.natDegree+h+3*(J+1)) w (smoothUnit E A a)
  divs : ∀ c n, divCap K n ((n+1)^(Fintype.card K^(c+1))*2^(n/(c+1)))
  weight : ∀ y T, |coeff y T| ≤ 1
  density_pos : ∀ y, 1 ≤ y → ∀ F : K[X], 0 ≤ density y F
  eps_pos : 0 ≤ ε
  screen : ∀ y, 1 ≤ y → ∀ F : K[X],
    ScreenBound y (sieveLen (coarse d Q) y) F
      (screenWeight y (sieveLen (coarse d Q) y) (coeff y) F) (density y F * ε)
  pellet : ∀ w a z, PelletInput ψ w (100*a) (2*d) (16*z)
  double : ∀ y w, 1 ≤ y → 2*sieveLen (coarse d Q) y ≤ w → ∀ F : K[X],
    doubleScreen F (screenWeight y (sieveLen (coarse d Q) y) (coeff y) F)
      y w (2*sieveLen (coarse d Q) y) (((y:ℝ)/E₀)^8)
  h_pos : 0 ≤ H
  b_pos : 0 ≤ B
  theta_pos : 0 ≤ θ
  card : ∀ m y l w, 1 ≤ y → sieveLen (coarse d Q) y ≤ l → y ≤ w → l+3*y ≤ m →
    ∀ F A G : K[X], sift y G →
    ((sieveSet m y F A G).card:ℝ) ≤ (Fintype.card K:ℝ)^m*density y F*(1+ε)
  energy : ∀ m y l w, 1 ≤ y → sieveLen (coarse d Q) y ≤ l → y ≤ w → l+3*y ≤ m →
    ∀ F A G : K[X], sift y G → ∀ t : ℕ, ∀ T ⊆ modeSet K m,
    (∀ f ∈ T, probe (dualScan w f) 1 l ≤ t) →
    ∀ g : Test K → ℂ, ∑ x ∈ sieveSet m y F A G,
      ‖synth T (tone ψ) g x‖^2 ≤
      ((Fintype.card K:ℝ)^m*∑ f ∈ T, ‖g f‖^2)*(density y F*(2*(t:ℝ)+1)^2*H)
  direction : ∀ b ≤ 2*d, ∀ p : Fin b → ℕ, ∀ r s w, 0 < s → ∑ t, p t = r →
    (∀ t, 0 < p t ∧ 2*p t ≤ s ∧ w ≤ max (2^(2*d)) 2800 * p t) →
    ∀ f : Test K, ((fullLive s w p f).card:ℝ) ≤
    (B*θ^(probe (dualScan w f) 1 (s+2*r)))^2*(primes K s ×ˢ allSlots K p).card
  tail : Bands (2*d) J (1+ε) H B θ ε

theorem make_inputs {Z : ℝ}
    (P : Plan m (v-u) (n/d) (2*d) I.natDegree (3*(J+1)) (sieveLen (coarse d Q) y))
    (g : Large (Fintype.card K) n (n/d) (2*d) (rootIndex n))
    (t : Tune d n Q y I.natDegree (3*(J+1)) (coarse d Q) price base)
    (hn : m+u+v=n) (W : Library U ψ I d Q price base ε)
    (hready : W.ready (y/5000)) (hr : allowance price Q*(ε+ε) ≤ Z)
    (hp : allowance price Q ≤ (Fintype.card K:ℝ)^rootIndex n)
    (hd : ((y:ℝ)/W.E₀)^8 ≤ (Fintype.card K:ℝ)^rootIndex n) (F : K[X]) :
    Nonempty (Inputs U ψ I F v n y (rootIndex n) Z P) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := P.costs t hn g
  obtain ⟨hy,hl,hw,hm,hw',hp'⟩ := P.sieve t g
  obtain ⟨hμ,hμ'⟩ := t.ratio h₁ h₂
  have hx := t.head
  have hz := t.height
  have := t.y_le
  have := g.z_pos
  have := g.z_le
  have := P.w_lo
  have := P.s_lo
  have he := W.eps_pos
  exact ⟨⟨mass price (sampleSize v P.s P.x) y,ε,W.B,W.θ,1+ε,W.H,((y:ℝ)/W.E₀)^8,
    W.coeff y,W.primitive,W.monic,W.derivative_eq,(fun E _ => W.coprime y (by omega) E),
    W.universal,W.size,W.count,(fun E h => W.hayes E (memM.mp h).1),
    W.box y v P.s P.x (n/d) P.k hready h₃ h₄ h₅ t.head h₆ P.x_div P.x_eq (by omega),
    W.divs _ _,hμ,hμ'.trans hp,(mul_le_mul_of_nonneg_right hμ' (by positivity)).trans hr,
    W.weight y,W.density_pos y hy F,he,W.screen y hy F,W.pellet _ _ _,W.double y _ hy hw' F,
    by positivity,hd,by positivity,W.h_pos,W.b_pos,W.theta_pos,
    W.card m y _ _ hy hl hw hm F,
    (fun A G hg x _ => W.energy m y _ _ hy hl hw hm F A G hg x),
    W.direction _ P.b_le P.p _ _ _ (by omega) P.psum hp',W.tail _ P.b_le _ (by omega)⟩⟩

theorem level_packets (hκ : 0 < κ) :
    Tendsto (fun n => level κ n/5000) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [(level_top hκ).eventually (eventually_ge_atTop (M*5000))] with n hn
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 5000)).mpr hn

variable [CharP K 3] {l : ℕ}

theorem uniform_rows (hd : 1 ≤ d) (hκ : 0 < κ)
    (hQ : 1 ≤ reciprocal κ) (hk : 4 ≤ coarse d (reciprocal κ))
    (hb : base ≤ coarse d (reciprocal κ)) (hp : 1 ≤ price)
    (W : Library U ψ I d (reciprocal κ) price base ε)
    (hr : allowance price (reciprocal κ)*(ε+ε) ≤ 1/(reciprocal κ:ℝ)^l) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ u v : ℕ, u ≤ v → 2*v ≤ n →
      n ≤ (v-u)^2 → wideRange d n u v → rowClaim K κ l n u v := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hcost := cost_fit hd hκ hQ hk hp hb I.natDegree (3*(J+1))
  apply eventually_atTop.mp
  filter_upwards [root_large hd hq,hcost,(level_packets hκ).eventually W.ready_top,
    price_cost hq (allowance price (reciprocal κ)),double_cost hq W.E₀] with n g t h₁ h₂ h₃
  intro u v hu hv _ h
  obtain ⟨h₄,h₅,h₆⟩ := h
  have hl : 2*sieveLen (coarse d (reciprocal κ)) (level κ n) ≤ 100*(n/d) := by
    have := t.small
    omega
  have hy := t.y_le
  obtain ⟨P⟩ := choose_plan g (by omega : n-u-v ≤ n) h₄ h₅ h₆ t.height hl
  have hn : n-u-v+u+v=n := by omega
  exact rows_from_inputs (U:=U) (ψ:=ψ) P g hn hu t.height hl hy rfl fun F _ _ =>
    make_inputs P g t hn W h₁ (hr.trans (reciprocal_pow hκ hQ l)) h₂
      (h₃ _ (hy.trans (Nat.div_le_self n d))) F

def available (K : Type) [Field K] [Fintype K] (d Q price base : ℕ) (ε : ℝ) : Prop :=
  ∃ J : ℕ, ∃ S : Type, ∃ _ : CommGroup S, ∃ _ : Fintype S, ∃ U : Upper K S (3*(J+1)),
    ∃ ψ : AddChar K ℂ, ∃ I : K[X], Nonempty (Library U ψ I d Q price base ε)

def analytic (K : Type) [Field K] [Fintype K] :=
  ∀ d : ℕ, 1 ≤ d → ∃ price base : ℕ, 1 ≤ price ∧ ∃ rate : ℕ → ℝ,
    (∀ l : ℕ, 1 ≤ l → ∀ᶠ Q : ℕ in atTop,
      allowance price Q*(rate (coarse d Q)+rate (coarse d Q)) ≤ 1/(Q:ℝ)^l) ∧
    (∀ Q : ℕ, 1 ≤ Q → base ≤ coarse d Q →
      available K d Q price base (rate (coarse d Q)))

theorem wide_of_analytic (W : analytic K) : wideReady K := by
  intro d hd l hl
  obtain ⟨price,base,hp,rate,hr,hav⟩ := W d hd
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hr l hl)
  let R := M+1+max base 4*(16*d)
  refine ⟨1/((R+1:ℕ):ℝ),by positivity,?_⟩
  intro κ hκ hκ'
  have h := reciprocal_lb hκ hκ'
  have hq : 1 ≤ reciprocal κ := by unfold R at h;omega
  have hb : max base 4 ≤ coarse d (reciprocal κ) := by
    unfold coarse
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 16*d)]
    unfold R at h;omega
  obtain ⟨J,S,gs,fs,U,ψ,I,⟨Z⟩⟩ := hav _ hq (le_trans (le_max_left _ _) hb)
  exact uniform_rows hd hκ hq ((le_max_right _ _).trans hb)
    ((le_max_left _ _).trans hb) hp Z (hM _ (by unfold R at h;omega))

end
end CubicRows

namespace CubicRows
theorem finish_with_estimates
    (short : ∀ (K : Type) [Field K] [Fintype K] [CharP K 3], narrowReady K)
    (estimates : ∀ (K : Type) [Field K] [Fintype K] [CharP K 3], analytic K) : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K] (p : ℕ) [CharP K p], p = 3 →
    let q : ℝ := Fintype.card K
    let V := fun d : ℕ => (Finset.univ : Finset (Fin d → K)).image
      (fun a => ∑ i : Fin d, Polynomial.C (a i) * (Polynomial.X : Polynomial K) ^ i.val)
    let M := fun d : ℕ => (V d).image (fun x => (Polynomial.X : Polynomial K) ^ d + x)
    let upto := fun d : ℕ => (Finset.range (d + 1)).biUnion M
    let rough := fun (y : ℕ) (F : Polynomial K) => Squarefree F ∧
      ∀ P ∈ upto y, Irreducible P → ¬ P ∣ F
    let mu := fun F : Polynomial K => (-1 : ℂ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card
    let density := fun (y : ℕ) (h : Polynomial K) =>
      ∏ P ∈ (upto y).filter Irreducible, (1 - (if P ∣ h then 1 else 2 : ℝ) / q ^ P.natDegree)
    ∀ δ : ℝ, 0 < δ → ∀ L : ℕ, 1 ≤ L → ∃ B : ℝ, 0 < B ∧ ∃ k : ℝ, 0 < k ∧
    ∀ κ : ℝ, 0 < κ → κ < k → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * n⌋₊
    ∀ (a : K), a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
    h - Polynomial.C (1 - a) * Polynomial.X ^ n ∈ V n →
    ∀ u v : ℕ, u ≤ v → 2 * v ≤ n → n ≤ (v - u) ^ 2 →
    let m := n - u - v
    δ * n ≤ (m : ℝ) → 5 * (v : ℝ) + δ * n ≤ 2 * (n : ℝ) + u →
    ∀ R : Finset (Polynomial K × Polynomial K),
    (∀ r ∈ R, r.1 ∈ M v ∧ r.2 ∈ M u ∧ rough y (r.1 * r.2) ∧ IsCoprime (r.1 * r.2) h) →
    ∀ A₀ C₀ : Polynomial K × Polynomial K → Polynomial K,
    (∀ r ∈ R, A₀ r ∈ M (n - v) ∧ C₀ r ∈ M (n - u) ∧
      r.2 * C₀ r = Polynomial.C a * r.1 * A₀ r + h) →
    ∀ b : Polynomial K → Polynomial K → ℂ, (∀ A J, ‖b A J‖ ≤ 1) →
    ∀ χ : Polynomial K × Polynomial K → Polynomial K → ℂ,
    (∀ r ∈ R, (∀ x ∈ V m, ‖χ r x‖ = 1) ∧
      ∀ x ∈ V m, ∀ z ∈ V m, χ r (x + z) = χ r x * χ r z) →
    (∑ r ∈ R, ‖∑ x ∈ V m,
      let A := A₀ r + r.2 * x
      let C := C₀ r + Polynomial.C a * r.1 * x
      if rough y (A * C) then b A r.2 * mu C * χ r x else 0‖) / q ^ n ≤
      B * κ ^ L * R.card * density y h / q ^ (u + v) +
      Real.rpow q (-(c * Real.rpow (n : ℝ) (1 / 10 : ℝ)))) :=
  from_ranges short fun K _ _ _ => wide_of_analytic (estimates K)
end CubicRows
end
