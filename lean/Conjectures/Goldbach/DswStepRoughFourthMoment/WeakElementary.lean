import Conjectures.Goldbach.DswStepRamanujanRoughCoeff
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

section
-- FiniteFilters
namespace Score5Filter
open Finset Polynomial
private theorem geom (z : ℂ) (n : ℕ) : (∑ j ∈ range n, z ^ j) * (z-1)=z^n-1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,add_mul,ih]; ring
theorem orth (z : ℂ) {N i k : ℕ} (hz : IsPrimitiveRoot z N) (hi : i<N) (hk : k<N) :
   (∑ j ∈ range N, (z^k*(z^i)⁻¹)^j) = if k=i then (N:ℂ) else 0 := by
  have hn : N≠0 := Nat.ne_zero_of_lt hi
  have hzi := pow_ne_zero i (hz.ne_zero hn)
  by_cases h : k=i
  · subst k; simp [hzi]
  · rw [if_neg h]
    let a := z^k*(z^i)⁻¹
    have h1 : a ≠ 1 := by
      intro hh
      have : z^k=z^i := by
        calc
         _ = a*z^i := by dsimp [a]; rw [mul_assoc,inv_mul_cancel₀ hzi,mul_one]
         _ = _ := by rw [hh,one_mul]
      exact h (hz.pow_inj hk hi this)
    have hpow : a^N=1 := by
      dsimp [a]
      rw [mul_pow, ← pow_mul, mul_comm k N, pow_mul, hz.pow_eq_one, one_pow, one_mul,
        inv_pow, ← pow_mul, mul_comm i N, pow_mul, hz.pow_eq_one, one_pow, inv_one]
    have H := geom a N
    rw [hpow,sub_self] at H
    exact (mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr h1)

theorem coeff_extract (p : Polynomial ℂ) (z : ℂ) {N i : ℕ} (hz : IsPrimitiveRoot z N)
    (hdeg : p.natDegree < N) (hi : i < N) :
  (∑ j ∈ range N, p.eval (z^j) * ((z^i)⁻¹)^j) / (N : ℂ) = p.coeff i := by
  have nz : (N:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hi)
  apply (div_eq_iff nz).2
  calc
    _ = ∑ j ∈ range N, ∑ k ∈ range N, p.coeff k * (z^k * (z^i)⁻¹)^j := by
      apply sum_congr rfl; intro j hj
      rw [Polynomial.eval_eq_sum_range' hdeg,Finset.sum_mul]
      apply sum_congr rfl; intro k hk
      rw [mul_pow,←pow_mul, show j*k=k*j from Nat.mul_comm .., pow_mul]; ring
    _ = ∑ k ∈ range N, p.coeff k * (∑ j ∈ range N, (z^k * (z^i)⁻¹)^j) := by
      rw [sum_comm]; apply sum_congr rfl; intro k hk; rw [mul_sum]
    _ = _ := by
      calc
        _ = ∑ k ∈ range N, if k=i then p.coeff k*(N:ℂ) else 0 := by
          apply sum_congr rfl; intro k hk
          rw [orth z hz hi (mem_range.mp hk)]; split_ifs <;> simp
        _ = _ := by simp [hi]
theorem truncated_prime_bound (z z' : ℂ) (hz : ‖z‖=1) (hz' : ‖z'‖=1)
    (d K : ℕ) :
   ‖(1-z'^d)*(∑ u ∈ range (K+1),z^(u*d))‖ ≤ 2*(K+1:ℕ) := by
  rw [norm_mul]
  have h1 : ‖1-z'^d‖ ≤ 2 := by
    calc
      _ ≤ ‖(1:ℂ)‖+‖z'^d‖ := norm_sub_le _ _
      _ = _ := by norm_num [hz']
  have h2 : ‖∑ u ∈ range (K+1),z^(u*d)‖ ≤ (K+1:ℕ) := by
    calc
      _ ≤ ∑ u ∈ range (K+1), ‖z^(u*d)‖ := norm_sum_le _ _
      _ = _ := by simp [hz]
  exact_mod_cast mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
theorem bi_extract (p q : Polynomial ℂ) (z : ℂ) {N i h : ℕ} (hz : IsPrimitiveRoot z N)
    (hp : p.natDegree < N) (hq : q.natDegree < N) (hi : i<N) (hh : h<N) :
    (∑ s ∈ range N, ∑ t ∈ range N,
        (p.eval (z^s)*((z^i)⁻¹)^s)*(q.eval (z^t)*((z^h)⁻¹)^t)) / (N:ℂ)^2 =
      p.coeff i * q.coeff h := by
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, pow_two, mul_div_mul_comm, coeff_extract p z hz hp hi,
    coeff_extract q z hz hq hh]
end Score5Filter

end
section
-- FourRowMarker
open Finset
namespace Score5Markers
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def multiplicity (S : Fin 4 → Finset ι) (p : ι) : ℕ :=
  ∑ r : Fin 4, if p ∈ S r then 1 else 0

theorem defactor (S : Fin 4 → Finset ι) (x : ι → ℂ) :
    ∏ r : Fin 4, ∏ p ∈ S r, x p = ∏ p, x p ^ multiplicity S p := by
  classical
  calc
    _ = ∏ r : Fin 4, ∏ p, x p ^ (if p ∈ S r then 1 else 0 : ℕ) := by
      apply prod_congr rfl; intro r _
      calc
        _ = ∏ p ∈ S r, x p ^ (if p∈S r then 1 else 0 : ℕ) :=
          prod_congr rfl (fun p hp => by simp [hp])
        _ = _ := prod_subset (subset_univ _) (fun p _ hp => by simp [hp])
    _ = _ := by rw [prod_comm]; apply prod_congr rfl; intro p _; rw [prod_pow_eq_pow_sum];rfl



theorem four_row_tensor {T : Type} [Fintype T] (S : Fin 4 → Finset ι)
    (mu : ι → T → ℂ) (z : ι → T → ℂ) (weight : ι → ℂ)
    (hm : ∀ p k, k≤4 → (∑ t, mu p t * z p t ^ k) = if k=0 then 1 else if k=1 then weight p else 0) :
    (∑ pick : ι → T, (∏ p, mu p (pick p)) *
      (∏ r : Fin 4, ∏ p ∈ S r, z p (pick p))) =
    ∏ p, if multiplicity S p = 0 then 1 else if multiplicity S p=1 then weight p else 0 := by
  classical
  simp_rw [defactor S, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : ι => T) (fun p t => mu p t * z p t ^ multiplicity S p)]
  apply prod_congr rfl;intro p _
  apply hm
  unfold multiplicity
  rw [Fin.sum_univ_four]
  split_ifs <;> decide
end
end Score5Markers
end
section
-- WeakOffdiag
open Finset Polynomial
open scoped Classical
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]



theorem full (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y) (hn : ∀ x, ‖ψ x‖=1)
    (hne : ∃ x, ψ x ≠ 1) (D X : Polynomial K) (n : ℕ) :
    (∑ c ∈ (Mi.M K n).filter (fun c => IsCoprime c D),
      ∑ w ∈ Mi.V K n, Mi.E ψ c (w*X)) =
    (Fintype.card K : ℂ)^n *
      ((((Mi.M K n).filter (fun c => IsCoprime c D)).filter (fun c => c ∣ X)).card : ℂ) := by
  have h0 : ψ 0 = 1 := by
    have hne0 : ψ 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
    exact mul_left_cancel₀ hne0 (by rw [mul_one, ← ha, add_zero])
  let U := (Mi.M K n).filter (fun c => IsCoprime c D)
  calc
    _ = ∑ c ∈ U.filter (fun c => c ∣ X), ∑ w ∈ Mi.V K n, Mi.E ψ c (w*X) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro c hc hc'
      have hnd : ¬c ∣ X := fun hd => hc' (mem_filter.mpr ⟨hc,hd⟩)
      obtain ⟨hcm,hcn⟩ := Mi.miff.mp (mem_filter.mp hc).1
      have hz := Mi.cancel ψ ha hne c X hcm hnd
      rw [hcn] at hz
      simpa only [mul_comm X] using hz
    _ = ∑ _c ∈ U.filter (fun c => c ∣ X), (Fintype.card K : ℂ)^n := by
      refine sum_congr rfl ?_
      intro c hc
      have hd := (mem_filter.mp hc).2
      have hw (w : Polynomial K) : Mi.E ψ c (w*X) = 1 := by
        unfold Mi.E
        rw [EuclideanDomain.mod_eq_zero.mpr (dvd_mul_of_dvd_right hd w),coeff_zero,h0]
      simp [hw,Mi.cardV]
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

set_option maxHeartbeats 800000 in
theorem restricted_ramanujan (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x ≠ 1) (D X : Polynomial K) (r : ℕ) :
    let q : ℂ := Fintype.card K
    let U := fun i => (Mi.M K i).filter (fun c => IsCoprime c D)
    let d := fun i => (((U i).filter (fun c => c ∣ X)).card : ℂ)
    let B := fun i => (((Mi.M K i).filter (fun F => ∀ P : Polynomial K,
        Irreducible P → P ∣ F → P ∣ D)).card : ℂ)
    (∑ c ∈ U r, ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), Mi.E ψ c (w*X)) =
     ∑ i ∈ range (r+1), q^(r-i) * B i * (d (r-i) - if i=r then 0 else d (r-i-1)) := by
  let U (i : ℕ) := (Mi.M K i).filter (fun c => IsCoprime c D)
  let d (i : ℕ) : ℂ := ((U i).filter (fun c => c ∣ X)).card
  let B (i : ℕ) : ℂ := ((Mi.M K i).filter (fun F => ∀ P : Polynomial K, Irreducible P → P ∣ F → P ∣ D)).card
  let S (i : ℕ) := ∑ c ∈ U i, ∑ w ∈ (Mi.V K i).filter (fun w => IsCoprime w c), Mi.E ψ c (w*X)
  exact Mi.conv (Fintype.card K : ℂ) (fun i => (U i).card) B S d (Mi.cardConv D)
    (fun n => (Mi.reidx ψ D X n).trans (full ψ ha hn hne D X n)) r


theorem short_cancel (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hne : ∃ x, ψ x ≠ 1) {A θ : Polynomial K} (hA : A.Monic) {a H : ℕ}
    (hd : A.natDegree=a) (hle : H≤a) (hH : 0 < H)
    (hlarge : ¬ (θ % A).degree < (↑(a-H:ℕ) : WithBot ℕ)) :
    (∑ t ∈ Mi.V K H, Mi.E ψ A (θ*t)) = 0 := by
  have hdg : (θ% A).degree < (a : WithBot ℕ) := by
    simpa [degree_eq_natDegree hA.ne_zero,hd] using degree_mod_lt θ hA.ne_zero
  have hk : a-H<a := by omega
  have hy : (θ% A + X^(a-H)).degree < (a : WithBot ℕ) :=
    (degree_add_le _ _).trans_lt (max_lt hdg (by rw [degree_X_pow];exact WithBot.coe_lt_coe.mpr hk))
  obtain ⟨v,hv⟩ := hne
  obtain ⟨l,hl,he⟩ := Mi.pick A (θ% A+X^(a-H)) (a-H) a hA hd hk hy
    (by simpa only [add_sub_cancel_right] using hlarge) v
  rw [add_sub_cancel_right] at he
  have hh : a-(a-H)=H := by omega
  rw [hh] at hl
  have heq : θ*l % A = l*(θ % A) % A := by
    rw [mul_comm θ, Polynomial.mul_mod l θ A, Polynomial.mul_mod l (θ % A) A,
      (Polynomial.mod_eq_self_iff hA.ne_zero).mpr (degree_mod_lt θ hA.ne_zero)]
  refine Mi.orth _ (fun t => Mi.E ψ A (θ*t)) l ?_ ?_ ?_
  · unfold Mi.E
    rwa [heq,hd,he]
  · intro t
    rw [mul_add,Mi.eadd ψ ha]
  · intro t ht
    exact Mi.memV.mpr ((degree_add_le _ _).trans_lt (max_lt (Mi.memV.mp ht) hl))

end DSWWeak

namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem smallres_count (den : Finset (Polynomial K)) (θ : Polynomial K) (k T : ℕ)
    (h : ∀ b ∈ Mi.V K k, (den.filter (fun A => A ∣ θ-b)).card ≤ T) :
    (den.filter (fun A => (θ% A).degree < k)).card ≤ (Fintype.card K)^k * T := by
  classical
  let S (b : Polynomial K) := den.filter (fun A => A ∣ θ-b)
  refine (card_le_card (show den.filter (fun A => (θ% A).degree < k) ⊆
      (Mi.V K k).biUnion S from ?_)).trans ?_
  · intro A hA
    obtain ⟨hm,hs⟩ := mem_filter.mp hA
    refine mem_biUnion.mpr ⟨θ% A,Mi.memV.mpr hs,mem_filter.mpr ⟨hm,?_⟩⟩
    refine ⟨θ/A,?_⟩
    rw [EuclideanDomain.mod_eq_sub_mul_div,sub_sub_cancel]
  · simpa [Mi.cardV] using card_biUnion_le_card_mul (Mi.V K k) S T h



theorem short_total (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x ≠1)
    (den : Finset (Polynomial K)) {a H : ℕ} (hle : H≤a) (hH : 0<H)
    (hden : ∀ A ∈ den, A.Monic ∧ A.natDegree=a) (θ : Polynomial K) (T : ℕ)
    (hfib : ∀ b ∈ Mi.V K (a-H), (den.filter (fun A => A ∣ θ-b)).card ≤ T) :
    ‖∑ A ∈ den, ∑ t ∈ Mi.V K H, Mi.E ψ A (θ*t)‖ ≤ (Fintype.card K : ℝ)^a*T := by
  classical
  let S := den.filter (fun A => (θ% A).degree < (a-H:ℕ))
  have heq : ∑ A ∈ den, ∑ t ∈ Mi.V K H, Mi.E ψ A (θ*t) =
      ∑ A ∈ S, ∑ t ∈ Mi.V K H, Mi.E ψ A (θ*t) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro A hA hnot
    exact short_cancel ψ ha hne (hden A hA).1 (hden A hA).2 hle hH
      (fun h => hnot (mem_filter.mpr ⟨hA,h⟩))
  rw [heq]
  calc
    _ ≤ ∑ A ∈ S, ∑ t ∈ Mi.V K H, ‖Mi.E ψ A (θ*t)‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ = (S.card : ℝ) * (Fintype.card K : ℝ)^H := by simp [Mi.E,hn,Mi.cardV]
    _ ≤ ((Fintype.card K : ℝ)^(a-H)*T) * (Fintype.card K : ℝ)^H := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast smallres_count den θ (a-H) T hfib
    _ = _ := by rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hle]

end DSWWeak

namespace DSWWeak


lemma abs_inversion (q T : ℝ) (hq : 0<q) {r : ℕ} (B d : ℕ → ℕ)
    (h : ∀ i ≤ r, (d i : ℝ) ≤ T) :
    ‖∑ i ∈ range (r+1), (q:ℂ)^(r-i) * (B i : ℂ) *
       ((d (r-i) : ℂ) - if i=r then 0 else (d (r-i-1) : ℂ))‖ ≤
    q^r * (2*T) * ∑ i ∈ range (r+1), ((B i:ℝ) / q^i) := by
  have hT : 0≤T := (Nat.cast_nonneg _).trans (h 0 (Nat.zero_le _))
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  have hir : i≤r := by simpa using mem_range.mp hi
  have hx : ‖(d (r-i):ℂ) - (if i=r then 0 else (d (r-i-1):ℂ))‖ ≤ 2*T := by
    refine (norm_sub_le _ _).trans ?_
    have hleft : ‖(d (r-i):ℂ)‖ ≤ T := by simpa using h (r-i) (by omega)
    have hright : ‖(if i=r then 0 else (d (r-i-1):ℂ))‖ ≤ T := by
      split_ifs <;> simp_all [h (r-i-1) (by omega)]
    linarith
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq,
    Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq ?_
  have hpp : q^r=q^(r-i)*q^i := by rw [←pow_add,Nat.sub_add_cancel hir]
  rw [hpp]
  field_simp
end DSWWeak
end
end
section
-- WeakPolyDivisor
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

lemma fac_card_le (X : Polynomial K) : (normalizedFactors X).card ≤ X.natDegree := by
  have p : ∀ t ∈ (normalizedFactors X).map natDegree, 1 ≤ t := by
    intro t ht
    obtain ⟨P,hP,rfl⟩ := Multiset.mem_map.mp ht
    exact (irreducible_of_normalized_factor P hP).natDegree_pos
  have h := Multiset.card_nsmul_le_sum p
  simpa [sum_natDegree_normalizedFactors] using h

theorem divisor_split (X : Polynomial K) (hX : X ≠ 0) (s k : ℕ) :
    ((Mi.M K s).filter (fun A => A ∣ X)).card ≤
      (X.natDegree+1)^((Mi.V K k).card) *
      2^(((normalizedFactors X).filter (fun P => P ∉ Mi.V K k)).card) := by
  classical
  let V := Mi.V K k
  let S := (Mi.M K s).filter (fun A => A ∣ X)
  let hi (A : Polynomial K) := (normalizedFactors A).filter (fun P => P ∉ V)
  let F (A : Polynomial K) (P : V) : Fin (X.natDegree+1) :=
    Fin.ofNat _ ((normalizedFactors A).count P.val)
  have hcount (A : Polynomial K) (hA : A ∈ S) (P : Polynomial K) :
      (normalizedFactors A).count P < X.natDegree+1 := by
    have ha := (Mi.miff.mp (mem_filter.mp hA).1).1
    have hfac := (dvd_iff_normalizedFactors_le_normalizedFactors ha.ne_zero hX).mp (mem_filter.mp hA).2
    exact Nat.lt_succ_of_le (((Multiset.count_le_card P _).trans (Multiset.card_le_card hfac)).trans (fac_card_le X))
  let T := (univ : Finset (V → Fin (X.natDegree+1))) ×ˢ (hi X).powerset.toFinset
  have hiT : S.card ≤ T.card := by
    apply card_le_card_of_injOn (fun A => (F A,hi A))
    · intro A hA
      have ha := (Mi.miff.mp (mem_filter.mp hA).1).1
      have he := (dvd_iff_normalizedFactors_le_normalizedFactors ha.ne_zero hX).mp (mem_filter.mp hA).2
      apply mem_product.mpr
      refine ⟨mem_univ _,Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr ?_)⟩
      exact Multiset.filter_le_filter (fun P => P ∉ V) he
    · intro A hA B hB eq
      have e1 := congrArg Prod.fst eq
      have e2 := congrArg Prod.snd eq
      have e : normalizedFactors A = normalizedFactors B := by
        apply Multiset.ext.mpr
        intro P
        by_cases hP : P ∈ V
        · have hx := congrArg Fin.val (congrFun e1 ⟨P,hP⟩)
          simpa [F,Fin.ofNat,Nat.mod_eq_of_lt (hcount _ hA P),Nat.mod_eq_of_lt (hcount _ hB P)] using hx
        · have hx := congrArg (Multiset.count P) e2
          simpa [hi,Multiset.count_filter,hP] using hx
      obtain ⟨ha,_⟩ := Mi.miff.mp (mem_filter.mp hA).1
      obtain ⟨hb,_⟩ := Mi.miff.mp (mem_filter.mp hB).1
      have eqp := congrArg Multiset.prod e
      simpa [prod_normalizedFactors_eq ha.ne_zero,prod_normalizedFactors_eq hb.ne_zero,
        ha.normalize_eq_self,hb.normalize_eq_self] using eqp
  refine hiT.trans ?_
  unfold T
  rw [card_product,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  refine Nat.mul_le_mul_left _ ?_
  have h := Multiset.card_le_card (Multiset.dedup_le ((hi X).powerset))
  simpa [Multiset.card_toFinset,Multiset.card_powerset, hi,V] using h

end DSWWeak

namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
theorem high_card_mul (X : Polynomial K) (k : ℕ) :
    ((normalizedFactors X).filter (fun P => P ∉ Mi.V K k)).card * k ≤ X.natDegree := by
  classical
  let S := (normalizedFactors X).filter (fun P => P ∉ Mi.V K k)
  have hp : ∀ t ∈ S.map natDegree, k≤t := by
    intro t ht
    obtain ⟨P,hP,rfl⟩ := Multiset.mem_map.mp ht
    obtain ⟨_,hle⟩ := Multiset.mem_filter.mp hP
    by_contra! lt
    exact hle (Mi.memV.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr lt)))
  have hc := Multiset.card_nsmul_le_sum hp
  have hsum : (S.map natDegree).sum ≤ ((normalizedFactors X).map natDegree).sum := by
    obtain ⟨t,ht⟩ := exists_add_of_le (Multiset.filter_le (fun P => P ∉ Mi.V K k) (normalizedFactors X))
    change (S.map natDegree).sum ≤ _
    conv_rhs => rw [ht,Multiset.map_add,Multiset.sum_add]
    exact Nat.le_add_right _ _
  exact (show S.card*k ≤ (S.map natDegree).sum by simpa using hc).trans
    (hsum.trans_eq (sum_natDegree_normalizedFactors X))




theorem monic_divisor_count (X : Polynomial K) (hX : X ≠ 0) (s k : ℕ) (hk : 0<k) :
    ((Mi.M K s).filter (fun A => A ∣ X)).card ≤
      (X.natDegree+1)^((Fintype.card K)^k) * 2^(X.natDegree/k) := by
  have h := divisor_split X hX s k
  rw [Mi.cardV] at h
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  exact Nat.pow_le_pow_right (by decide) ((Nat.le_div_iff_mul_le hk).mpr (high_card_mul X k))
end DSWWeak

namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]


theorem smooth_count (D : Polynomial K) (hD : D≠0) (i : ℕ) :
    ((Mi.M K i).filter (fun F => ∀ P : Polynomial K, Irreducible P → P ∣ F → P ∣ D)).card ≤
       (i+1)^(normalizedFactors D).toFinset.card := by
  classical
  let primes := (normalizedFactors D).toFinset
  let S := (Mi.M K i).filter (fun F => ∀ P : Polynomial K, Irreducible P → P ∣ F → P ∣ D)
  let f (A : Polynomial K) (P : primes) : Fin (i+1) :=
    Fin.ofNat _ ((normalizedFactors A).count P.val)
  have hshort (A : Polynomial K) (ha : A∈S) (P : Polynomial K) :
      (normalizedFactors A).count P < i+1 := by
    obtain ⟨_,hi⟩ := Mi.miff.mp (mem_filter.mp ha).1
    exact Nat.lt_succ_of_le (((Multiset.count_le_card _ _).trans (fac_card_le A)).trans_eq hi)
  have hzero (A : Polynomial K) (ha : A∈S) (P : Polynomial K) (hp : P∉primes) :
      (normalizedFactors A).count P = 0 := by
    apply Multiset.count_eq_zero.mpr
    intro hm
    obtain ⟨hir,hmon,hdvd⟩ := (Polynomial.mem_normalizedFactors_iff (Mi.miff.mp (mem_filter.mp ha).1).1.ne_zero).mp hm
    exact hp (Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff hD).mpr
      ⟨hir,hmon,(mem_filter.mp ha).2 _ hir hdvd⟩))
  have he : S.card ≤ (univ : Finset (primes → Fin (i+1))).card := by
    apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
    intro A hA B hB e
    have ed : normalizedFactors A = normalizedFactors B := by
      apply Multiset.ext.mpr
      intro p
      by_cases hp : p ∈ primes
      · have h := congrArg Fin.val (congrFun e ⟨p,hp⟩)
        simpa [f,Fin.ofNat,Nat.mod_eq_of_lt (hshort _ hA _),Nat.mod_eq_of_lt (hshort _ hB _)] using h
      · rw [hzero _ hA _ hp,hzero _ hB _ hp]
    have a := (Mi.miff.mp (mem_filter.mp hA).1).1
    have b := (Mi.miff.mp (mem_filter.mp hB).1).1
    simpa [prod_normalizedFactors_eq a.ne_zero,prod_normalizedFactors_eq b.ne_zero,a.normalize_eq_self,b.normalize_eq_self] using congrArg Multiset.prod ed
  simpa only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using he
end DSWWeak
end
end
