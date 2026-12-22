import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakCounting
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakTuple

section
-- WeakTerminal
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
def tauN (q d k : ℕ) := (d+1)^(q^k)*2^(d/k)

def kernel (ψ : K→ℂ) (r : ℕ) (D Z : Polynomial K) :=
  ∑ c ∈ (Mi.M K r).filter (fun c => IsCoprime c D),
     ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), Mi.E ψ c (w*Z)



theorem nonzero_terminal (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x≠1) (a H r j k m d : ℕ)
    (hH : 0<H) (hle : H≤a) (hk : 0<k)
    (den : Finset (Polynomial K)) (hden : den ⊆ Mi.M K a)
    (W : Rows K→ℂ) (hW : ∀ x, ‖W x‖≤1)
    (hm : ∀ x ∈ Fintype.piFinset (fun _ : Fin 4 => den ×ˢ Mi.V K H),
      (normalizedFactors (prodD x)).toFinset.card ≤ m)
    (hd : ∀ x ∈ Fintype.piFinset (fun _ : Fin 4 => den ×ˢ Mi.V K H), (num4 x).natDegree ≤ d) :
    let B := Fintype.piFinset (fun _ : Fin 4 => den ×ˢ Mi.V K H)
    let q : ℝ := Fintype.card K
    let θ : Polynomial K := X^(a-H)
    let j' := min j (4*H)
    let T : ℝ := tauN (Fintype.card K) d k
    let T' : ℝ := tauN (Fintype.card K) (a-H+j') k
    ‖∑ x ∈ B.filter (fun x => num4 x ≠ 0 ∧ window (prodD x) (θ*num4 x) j),
        W x * kernel ψ r (prodD x) (num4 x)‖ * q^j' ≤
       (q^(4*(a+H))+q^j'*(q^a*T')^4) * (q^r*(2*T)*primeConstant m) := by
  classical
  let q : ℝ := Fintype.card K
  let s := den ×ˢ Mi.V K H
  let B := Fintype.piFinset (fun _ : Fin 4 => s)
  let θ : Polynomial K := X^(a-H)
  let l := min j (4*H)
  let T : ℝ := tauN (Fintype.card K) d k
  let T' : ℝ := tauN (Fintype.card K) (a-H+l) k
  let C := q^r*(2*T)*primeConstant m
  let G := B.filter (fun x => num4 x≠0 ∧ window (prodD x) (θ*num4 x) j)
  let F := B.filter (fun x => window (prodD x) (θ*num4 x) l)
  have hp : ∀ v ∈ s, v.1.Monic := fun v hv => (Mi.miff.mp (hden (mem_product.mp hv).1)).1
  have hh (x : Rows K) (hx : x∈B) : (prodD x).Monic :=
    monic_prod_of_monic _ _ (fun i _ => hp _ (Fintype.mem_piFinset.mp hx i))
  have hc : 0≤C := by
    have hpc : 0≤primeConstant m := tsum_nonneg (fun i => by positivity)
    dsimp [C,T,q];positivity
  have sub : G⊆F := by
    intro x hx
    obtain ⟨mem,_,hw⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem,?_⟩
    exact hw.elim Or.inl fun h => Or.inr ((Nat.add_le_add_left (min_le_left _ _) _).trans_lt h)
  have point (x : Rows K) (hx : x∈G) : ‖W x*kernel ψ r (prodD x) (num4 x)‖ ≤ C := by
    obtain ⟨mem,h0,_⟩ := mem_filter.mp hx
    have hz := ramanujan_bound ψ ha hn hne _ _ (hh x mem).ne_zero h0 r k m hk (hm x mem)
    have hτ : tauN (Fintype.card K) (num4 x).natDegree k ≤ tauN (Fintype.card K) d k :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.succ_le_succ (hd x mem)) _)
        (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (hd x mem)))
    have hpc : 0≤primeConstant m := tsum_nonneg (fun i => by positivity)
    rw [norm_mul]
    calc
      _ ≤ ‖kernel ψ r (prodD x) (num4 x)‖ := mul_le_of_le_one_left (norm_nonneg _) (hW x)
      _ ≤ _ := hz.trans (by
        change q^r*(2*(tauN (Fintype.card K) (num4 x).natDegree k:ℝ))*primeConstant m ≤ C
        dsimp [C,T]
        gcongr)
  have sumle : ‖∑ x ∈ G, W x*kernel ψ r (prodD x) (num4 x)‖ ≤ (F.card:ℝ)*C := by
    calc
      _ ≤ ∑ x ∈ G, ‖W x*kernel ψ r (prodD x) (num4 x)‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ G, C := sum_le_sum point
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) hc
  have c4 := four_count ψ ha hn hne s hp θ l
  have shell := fourth_infinity_bound ψ ha hn hne a H l k hH hle hk den hden
  have cnt : (F.card:ℝ)*q^l ≤ q^(4*(a+H))+q^l*(q^a*T')^4 := by
    change (F.card:ℝ)*q^l = _ at c4
    rw [c4]
    simpa only [s,θ,sum_product,q,T',tauN] using shell
  change _*q^l ≤ _*C
  calc
    _ ≤ ((F.card:ℝ)*C)*q^l := mul_le_mul_of_nonneg_right sumle (by dsimp[q];positivity)
    _ = ((F.card:ℝ)*q^l)*C := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right cnt hc

end DSWWeak
end
end
