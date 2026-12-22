import Conjectures.Goldbach.DswStepRoughFourthMoment.PrimitiveWeakFull
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakBootstrap

section
-- WeakBootstrapActual
open Finset Polynomial Filter
open scoped Classical Topology
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
def tauR (a H r j : ℕ) : ℝ :=
  min (4*(H:ℝ)) (min (2*((a:ℝ)+H)-r) (max 0 ((r:ℝ)+H-a+j)))





theorem actual_weak_terminal (ψ : K→ℂ) (hadd : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hnorm : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x≠1) (κ ε : ℝ) (hκ : 0<κ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a H : ℕ, 0<H → H≤a → a≤n →
    ∀ ds : Multiset ℕ, (∀ d∈ds, κ*(n:ℝ)<(d:ℝ)) →
    ∀ (f : Polynomial K→ℂ) (b : K→ℂ), (∀ p, ‖f p‖≤1) → (∀ z, ‖b z‖≤1) →
    let q : ℝ := Fintype.card K
    let S := DSWMain.K4 ψ f b a H ds
    (∀ r j : ℕ, ∀ t : ℝ, t≤j → t≤4*(H:ℝ) → t≤2*((a:ℝ)+H)-r →
       S r j ≤ q^(ε*(n:ℝ)-t)) ∧
    (∀ j : ℕ, ∀ t : ℝ, ∀ I : Finset ℕ, I ⊆ range (4*n+1) → t≤j → t≤4*(H:ℝ) →
       (∀ r ∈ I, t≤2*((a:ℝ)+H)-r) → ∑ r ∈ I, S r j ≤ q^(ε*(n:ℝ)-t)) ∧
    (∀ r j : ℕ, (r=0 ∨ 2*(a+H)≤r ∨ tauR a H r j≤j) → S r j≤q^(ε*(n:ℝ)-tauR a H r j)) := by
  classical
  let q : ℝ := Fintype.card K
  have hq : 1<q := by dsimp[q];exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hε' : 0<ε/2 := by positivity
  obtain ⟨N,hN⟩ := full_primitive_weak ψ hadd hnorm hne κ (ε/2) hκ hε'
  obtain ⟨N',hN'⟩ := eventually_atTop.mp (linear_cost q (ε/2) hq hε')
  refine ⟨max N N',?_⟩
  intro n hn a H hH hHa han ds hd f b hf hb
  dsimp only
  let v := ε/2*(n:ℝ)
  have hl (r j : ℕ) := hN n ((le_max_left ..).trans hn) a H r j hH hHa han ds hd f b hf hb
  have hc := hN' n ((le_max_right ..).trans hn)
  have h3 : (3:ℝ)≤q^v := by
    refine (le_trans ?_ hc)
    norm_num
  have hp : 0<q := by linarith
  have eq (t : ℝ) : q^v*q^(v-t) = q^(ε*(n:ℝ)-t) := by
    rw [←Real.rpow_add hp]; dsimp[v];congr 1;ring
  have point (r j : ℕ) (t : ℝ) (hj : t≤j) (hh : t≤4*(H:ℝ)) (hr : t≤2*((a:ℝ)+H)-r) :
       DSWMain.K4 ψ f b a H ds r j ≤ q^(ε*(n:ℝ)-t) := by
    refine (three_point q v t _ hq a H r j hj hh hr (hl r j)).trans ?_
    rw [←eq];gcongr
  refine ⟨point,?_,?_⟩
  · intro j t I hI htj ht4 htr
    have h := terminal_interval_of_weak ψ f b a H n j ds v t I hI htj ht4 htr (fun r _ => hl r j)
    exact h.trans ((mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hp.le _)).trans_eq (eq t))
  · intro r j hcase
    apply point
    · rcases hcase with rfl|hr|ht
      · simpa [tauR] using tau_le_j_zero_r a H j hHa
      · exact tau_le_j_large_r a H r j hr
      · exact ht
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
end DSWWeak
end
end
