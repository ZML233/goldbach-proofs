import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakCounting
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakRealRow
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakScale
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakTerminal

section
-- WeakFinal
open Polynomial Finset UniqueFactorizationMonoid Filter
open scoped Classical Topology
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem true_polydegree (den : Finset (Polynomial K)) (a H n : ℕ) (h : den ⊆ Mi.M K a)
    (ha : a≤n) (hH : H≤a) (x : Rows K)
    (hx : x ∈ Fintype.piFinset (fun _ : Fin 4 => den ×ˢ Mi.V K H)) : (num4 x).natDegree≤4*n := by
  classical
  apply natDegree_sum_le_of_forall_le
  intro i _
  have hrow (u : Fin 4) := mem_product.mp (Fintype.mem_piFinset.mp hx u)
  have hA (u : Fin 4) : (x u).1.natDegree≤n := (Mi.miff.mp (h (hrow u).1)).2.trans_le ha
  have ht : (signed i (x i).2).natDegree≤n := by
    have ht0 := Mi.memV.mp (hrow i).2
    by_cases hz : (x i).2=0
    · simp [signed,hz]
    · rw [degree_eq_natDegree hz] at ht0
      have h' : (x i).2.natDegree<H := WithBot.coe_lt_coe.mp ht0
      by_cases si : i.val<2 <;> simp only [signed,si,ite_true,ite_false,natDegree_neg] <;> omega
  have hpr : (∏ k ∈ univ.erase i, (x k).1).natDegree≤3*n := by
    refine (natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ (univ.erase i), n := sum_le_sum (fun k _ => hA k)
      _ = 3*n := by simp [card_erase_of_mem (mem_univ i)]
  exact (natDegree_mul_le ..).trans (by omega)

theorem weak_offdiag_uniform (ψ : K→ℂ) (hadd : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hnorm : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x≠1) (κ ε : ℝ) (hκ : 0<κ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a H r j : ℕ, 0<H → H≤a → a≤n →
    ∀ ds : Multiset ℕ, (∀ d∈ds, κ*(n:ℝ)<(d:ℝ)) →
    let den := (Mi.M K a).filter (fun A => Squarefree A ∧ Seat6PrimitiveRow.dt A=ds)
    let B := Fintype.piFinset (fun _ : Fin 4 => den ×ˢ Mi.V K H)
    let q : ℝ := Fintype.card K
    ∀ W : Rows K→ℂ, (∀ x, ‖W x‖≤1) →
     ‖∑ x ∈ B.filter (fun x => num4 x≠0 ∧ window (prodD x) (X^(a-H)*num4 x) j),
       W x*kernel ψ r (prodD x) (num4 x)‖ / q^(4*(a+H)+r)
       ≤ q^(ε*(n:ℝ))*(1/q^j+1/q^(4*H)) := by
  classical
  let q : ℝ := Fintype.card K
  obtain ⟨M,hM⟩ := exists_nat_gt (1/κ)
  have hM' : 1≤κ*(M:ℝ) := by have g:=(div_lt_iff₀ hκ).mp hM;nlinarith
  obtain ⟨k,hk,hev⟩ := choose_loss (K:=K) (4*M) ε hε
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N,hN⟩ := hev
  refine ⟨max N 1,?_⟩
  intro n hn a H r j hH hHa han ds hd
  dsimp only
  intro W hW
  let den := (Mi.M K a).filter (fun A => Squarefree A ∧ Seat6PrimitiveRow.dt A=ds)
  let B := Fintype.piFinset (fun _ : Fin 4 => den ×ˢ Mi.V K H)
  let L := q^(ε/7*(n:ℝ))
  let d := 4*n
  let l := min j (4*H)
  let T : ℝ := tauN (Fintype.card K) d k
  let T' : ℝ := tauN (Fintype.card K) (a-H+l) k
  obtain ⟨hL,hC,hleq,hτ⟩ := hN n (le_trans (le_max_left _ _) hn)
  have hden : den ⊆ Mi.M K a := filter_subset _ _
  have hz := nonzero_terminal ψ hadd hnorm hne a H r j k (4*M) d hH hHa hk den hden W hW
  have hsup (x : Rows K) (hx : x ∈ B) : (normalizedFactors (prodD x)).toFinset.card ≤ 4*M := by
    have g (i : Fin 4) := mem_filter.mp (mem_product.mp (Fintype.mem_piFinset.mp hx i)).1
    have hh (i : Fin 4) := Mi.miff.mp (g i).1
    apply prod_factors_length (fun i => (x i).1) (fun i => (hh i).1.ne_zero)
    intro i
    have de : (normalizedFactors (x i).1).map natDegree=ds := (g i).2.2
    have e : ds.sum=(x i).1.natDegree := by rw [←de,sum_natDegree_normalizedFactors]
    have hc := length_bound ds κ n M (by omega) hκ hM' hd (e.trans_le ((hh i).2.trans_le han))
    rwa [←de,Multiset.card_map] at hc
  specialize hz hsup (true_polydegree den a H n hden han hHa)
  have hT (e : ℕ) (he : e≤5*n) : (tauN (Fintype.card K) e k:ℝ) ≤ L := by
    simpa [tauN,L,q] using hτ e he
  have hT' : T'≤L := hT _ (by dsimp [l];omega)
  have hT0 : 0≤T := by dsimp [T];positivity
  have hT1 : T≤L := hT _ (by dsimp [d];omega)
  have cp : 0≤primeConstant (4*M) := tsum_nonneg fun i => by positivity
  have hA : 2*T*primeConstant (4*M) ≤ L^2 := by
    calc _ = T*(2*primeConstant (4*M)) := by ring
         _ ≤ L*L := mul_le_mul hT1 hC (by positivity) (by linarith)
         _ = _ := by ring
  have hqn : 1≤Fintype.card K := Fintype.card_pos
  have hq : 1≤q := by dsimp [q]; exact_mod_cast hqn
  have hg := scale q _ (2*T*primeConstant (4*M)) T' L a H r j hq (by positivity) (by dsimp[T'];positivity)
    hL hA hT' (by simpa only [mul_assoc] using hz)
  rw [hleq] at hg
  exact hg
end DSWWeak
end
end
