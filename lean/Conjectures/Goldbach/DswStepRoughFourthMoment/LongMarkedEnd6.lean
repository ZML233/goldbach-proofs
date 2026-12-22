import Conjectures.Goldbach.DswStepRoughFourthMoment.LongMarkedPrim6

section
-- LongMarkedEnd6
open Finset Polynomial
noncomputable section
namespace Seat6Long
open Seat6MarkedDivisors
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def cap (u:K[X]) (a H r k:ℕ) : ℝ := env (Fintype.card K) k (r+max (a+1) (X^(a-H)*u).natDegree)+1
lemma cap_nonneg (u:K[X]) (a H r k:ℕ):0≤cap u a H r k:=by unfold cap env;positivity
theorem all_layer (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1)
    (f:K[X]→ℂ) (hf:∀P,‖f P‖≤1) (ds:Multiset ℕ) (u M w:K[X]) (a H r v k:ℕ) (γ:K)
    (hM:M.Monic) (hr:M.natDegree=r) (hw0:w≠0) (hw:w.natDegree<M.natDegree) (hv:v<H) (hHa:H≤a) (hk:0<k) :
    ∑ x∈layerItems a v (fun _=>True),‖exactSlice ψ f ds u M w a H r γ x‖ ≤
       (Fintype.card K:ℝ)^(a+1)*cap u a H r k := by
  have hs:layerItems a v (fun _ : K[X]=>True) ⊆ markItems a (Mi.M K v) 1 := by
    intro x hx;simp only [layerItems,mem_filter] at hx;obtain ⟨hi,_,hv'⟩:=hx
    obtain ⟨hA,hS⟩:=(mem_items a x).mp hi
    exact mem_filter.mpr ⟨hi,Mi.miff.mpr ⟨monic_chosen _ (Mi.miff.mp hA).1.ne_zero _ hS,hv'⟩,one_dvd _⟩
  exact (sum_le_sum_of_subset_of_nonneg hs (fun x _ _=>norm_nonneg _)).trans
    (genuine_layer ψ ha hn hnt f hf ds u M w 1 a H r v k v (a+1) γ _ (fun _ h=>h)
      hM hr monic_one hw0 hw hv hk (Mi.cardM K v).le (by simp;omega) (by simp;omega))
theorem prime_layer (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1)
    (f:K[X]→ℂ) (hf:∀P,‖f P‖≤1) (ds:Multiset ℕ) (u M w P:K[X]) (a H r v k:ℕ) (γ:K)
    (hM:M.Monic) (hr:M.natDegree=r) (hP:P.Monic) (hP':Prime P) (hl:a-H<P.natDegree)
    (hw0:w≠0) (hw:w.natDegree<M.natDegree) (hv:v<H) (hHa:H≤a) (hk:0<k) :
    ∑ x∈layerItems a v (fun A=>P∣A),‖exactSlice ψ f ds u M w a H r γ x‖ ≤
       2*((Fintype.card K:ℝ)^H*cap u a H r k) := by
  let L:=layerItems a v (fun A=>P∣A)
  let T:=(Mi.M K v).filter fun V=>P∣V
  let F:=fun x=>‖exactSlice ψ f ds u M w a H r γ x‖
  let B:=(Fintype.card K:ℝ)^H*cap u a H r k
  have hB:0≤B:=mul_nonneg (by positivity) (cap_nonneg ..)
  have hmem {x:Item K} (hx:x∈L) : chosen x.2∈Mi.M K v := by
    obtain ⟨hi,_,hv'⟩:=mem_filter.mp hx
    obtain ⟨hA,hS⟩:=(mem_items a x).mp hi
    exact Mi.miff.mpr ⟨monic_chosen _ (Mi.miff.mp hA).1.ne_zero _ hS,hv'⟩
  have hleft:∑ x∈L.filter (fun x=>P∣chosen x.2),F x ≤ B := by
    by_cases hd:P.natDegree≤v
    · have hs:L.filter (fun x=>P∣chosen x.2) ⊆ markItems a T 1 := by
        intro x hx;obtain ⟨hi,hdv⟩:=mem_filter.mp hx
        exact mem_filter.mpr ⟨(mem_filter.mp hi).1,mem_filter.mpr ⟨hmem hi,hdv⟩,one_dvd _⟩
      refine (sum_le_sum_of_subset_of_nonneg hs (fun x _ _=>norm_nonneg _)).trans ?_
      exact genuine_layer ψ ha hn hnt f hf ds u M w 1 a H r v k (v-P.natDegree) H γ T (filter_subset _ _) hM hr
        monic_one hw0 hw hv hk (monic_multiples P hP v _ rfl hd).le (by simp;omega) (by simp;omega)
    · have he:L.filter (fun x=>P∣chosen x.2)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr;intro x hx;obtain ⟨hi,hdiv⟩:=mem_filter.mp hx
        obtain ⟨hm,hdeg⟩:=Mi.miff.mp (hmem hi)
        exact hd (hdeg ▸ natDegree_le_of_dvd hdiv hm.ne_zero)
      simpa [he] using hB
  have hright:∑ x∈L.filter (fun x=>¬P∣chosen x.2),F x ≤ B := by
    have hs:L.filter (fun x=>¬P∣chosen x.2) ⊆ markItems a (Mi.M K v) P := by
      intro x hx;obtain ⟨hx,hnv⟩:=mem_filter.mp hx
      obtain ⟨hi,hdiv,_⟩:=mem_filter.mp hx
      obtain ⟨hA,hS⟩:=(mem_items a x).mp hi
      have hV:=(Mi.miff.mp (hmem hx)).1
      have he:=EuclideanDomain.mul_div_cancel' hV.ne_zero (selected_dvd x.1 x.2 hS)
      exact mem_filter.mpr ⟨hi,hmem hx,(hP'.dvd_or_dvd (he.symm ▸ hdiv)).resolve_left hnv⟩
    exact (sum_le_sum_of_subset_of_nonneg hs (fun x _ _=>norm_nonneg _)).trans
      (genuine_layer ψ ha hn hnt f hf ds u M w P a H r v k v H γ _ (fun _ h=>h) hM hr
        hP hw0 hw hv hk (Mi.cardM K v).le (by omega) (by omega))
  change ∑ x∈L,F x ≤ 2*B
  rw [←sum_filter_add_sum_filter_not L (fun x=>P∣chosen x.2) F];linarith
end Seat6Long
end
end
