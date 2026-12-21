import Mathlib

namespace FloorDiff
open Finset ArithmeticFunction
open scoped Pointwise
noncomputable section

private def F (l : List ℝ) : ℝ → ℝ :=
  l.foldr (fun x (f : ℝ → ℝ) (t : ℝ) => f (t+x) - f (t-x)) (fun t => (max t 0)^2)
private theorem step (x : ℝ) (l : List ℝ) (t : ℝ) :
    F (x::l) t = F l (t+x) - F l (t-x) := rfl

private theorem reflD (l : List ℝ) (t : ℝ) :
    F l t + (-1:ℝ)^l.length * F l (-t) =
      (l.foldr (fun x (f : ℝ → ℝ) (u : ℝ) => f (u+x)-f (u-x)) (fun u => u^2)) t := by
  induction l generalizing t with
  | nil =>
    simp only [F,List.foldr_nil,List.length_nil,pow_zero,one_mul]
    rcases le_total 0 t with h|h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  | cons x l ih =>
    rw [step,step,List.length_cons,pow_succ,List.foldr_cons,← ih,← ih,neg_add,neg_sub,
      show x-t = -t+x by ring, show -t + -x = -t-x by ring]
    ring

private theorem evenD (l : List ℝ) (hl : 4 ≤ l.length) (he : Even l.length) : F l 0 = 0 := by
  have aux (w : List ℝ) (h : 3 ≤ w.length) (t : ℝ) :
      (w.foldr (fun x (f : ℝ → ℝ) (u : ℝ) => f (u+x)-f (u-x)) (fun u => u^2)) t = 0 := by
    induction w using List.reverseRecOn generalizing t with
    | nil => simp at h
    | append_singleton ys z ih =>
      rw [List.length_append,List.length_singleton] at h
      clear ih
      rcases ys with _|⟨x, _|⟨y,ys⟩⟩
      · simp at h
      · simp at h
      have hh : (fun u : ℝ => (u+z)^2-(u-z)^2) = fun u => 4*z*u := by funext u; ring
      rw [List.foldr_append]
      simp only [List.foldr_cons, List.foldr_nil, hh]
      -- A second difference is constant and a third kills it.
      have lin (ws : List ℝ) (c : ℝ) :
          ∃ a b : ℝ, (ws.foldr (fun x (f : ℝ → ℝ) (u : ℝ) => f (u+x)-f (u-x))
            (fun u => c*u)) = fun u => a*u+b := by
        induction ws with
        | nil => exact ⟨c,0,by simp⟩
        | cons v w hi =>
          obtain ⟨a,b,hb⟩ := hi
          refine ⟨0,2*a*v,?_⟩
          rw [List.foldr_cons,hb]
          funext; ring
      obtain ⟨a,b,hb⟩ := lin ys (4*z)
      rw [hb]
      ring
  have h := reflD l 0
  rw [he.neg_one_pow,neg_zero,one_mul,aux l (by omega)] at h
  linarith

private theorem divis (p m : ℕ) (hp : p.Prime) (hc : p.Coprime m) (f : ℕ → ℝ) :
    ∑ d ∈ (p*m).divisors, f d = ∑ d ∈ m.divisors, (f d + f (p*d)) := by
  have hd : (p*m).divisors = m.divisors ∪ m.divisors.image (p * ·) := by
    rw [Nat.divisors_mul,hp.divisors]
    ext d
    simp only [mem_mul,mem_insert,mem_singleton,mem_union,mem_image]
    constructor
    · rintro ⟨u, hu, v,hv,rfl⟩
      rcases hu with rfl|rfl
      · left; simpa only [one_mul] using hv
      · exact Or.inr ⟨v,hv,rfl⟩
    · rintro (hd|⟨v,hv,rfl⟩)
      · exact ⟨1,Or.inl rfl,d,hd,one_mul _⟩
      · exact ⟨p,Or.inr rfl,v,hv,rfl⟩
  have hs : Disjoint m.divisors (m.divisors.image (p * ·)) := by
    refine disjoint_left.mpr fun d hd' h => ?_
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact hp.coprime_iff_not_dvd.mp hc (dvd_trans (dvd_mul_right p u) (Nat.dvd_of_mem_divisors hd'))
  rw [hd,sum_union hs,sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he),sum_add_distrib]

private theorem expansion (l : List ℕ) (hl : ∀ p ∈ l, Nat.Prime p)
    (hs : Squarefree l.prod) (t L : ℝ) :
    F (l.map (fun p : ℕ => Real.log (p:ℝ)/L)) t =
      ∑ d ∈ l.prod.divisors, (moebius d : ℝ) *
      (max (t + Real.log (l.prod:ℝ)/L - 2 * Real.log (d:ℝ)/L) 0)^2 := by
  induction l generalizing t with
  | nil => simp [F]
  | cons p l ih =>
    have hp := hl p (by simp)
    rw [List.prod_cons] at hs
    obtain ⟨hc,_,hs⟩ := Nat.squarefree_mul_iff.mp hs
    specialize ih (fun q hq => hl q (by simp [hq])) hs
    rw [List.map_cons,step,ih,ih,List.prod_cons,divis p l.prod hp hc,← sum_sub_distrib]
    refine sum_congr rfl fun d hd => ?_
    have hd' := Nat.pos_of_mem_divisors hd
    have hm := hs.ne_zero
    have hp' := hp.pos
    rw [isMultiplicative_moebius.map_mul_of_coprime
      (hc.of_dvd_right (Nat.dvd_of_mem_divisors hd)), moebius_apply_prime hp,
      Nat.cast_mul,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    rw [Int.cast_mul, Int.cast_neg, Int.cast_one]
    rw [show t + (Real.log p+Real.log l.prod)/L-2*Real.log d/L =
          t + Real.log p/L + Real.log l.prod/L - 2*Real.log d/L by ring,
        show t + (Real.log p+Real.log l.prod)/L-2*(Real.log p+Real.log d)/L =
          t - Real.log p/L + Real.log l.prod/L - 2*Real.log d/L by ring]
    ring

end
end FloorDiff
open FloorDiff Finset

theorem Conjectures.Goldbach.RoughOddDivisorFloor : (by
  classical
  exact
    let V := fun n : ℕ =>
      ((n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))).foldr
        (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0
    let r := fun n : ℕ => n.primeFactorsList.length
    let K := fun n d : ℕ => (max (1 - 2 * Real.log (d:ℝ) / Real.log (n:ℝ)) 0)^2
    let D := fun n : ℕ => ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * K n d
    (∀ n : ℕ, 2 ≤ n → Squarefree n →
      V n = D n ∧ (4 ≤ r n → Even (r n) → D n = 0)) ∧
    (∀ N : ℕ, ∀ T : Finset ℕ, (∀ n ∈ T, 2 ≤ n ∧ n < N ∧ Squarefree n) →
      (∑ d ∈ Finset.Ico 1 N, (ArithmeticFunction.moebius d : ℝ) *
        ∑ n ∈ T.filter (fun n => d ∣ n ∧ d^2 < n), K n d) -
        (∑ n ∈ T.filter (fun n => 9 ≤ r n ∧ Odd (r n)), max (D n) 0) ≤
      ∑ n ∈ T, if r n ≤ 7 then max (V n) 0 else 0)) := by
  classical
  let V := fun n : ℕ => F (n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))) 0
  let r := fun n : ℕ => n.primeFactorsList.length
  let K := fun n d : ℕ => (max (1 - 2 * Real.log (d:ℝ) / Real.log (n:ℝ)) 0)^2
  let D := fun n : ℕ => ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * K n d
  have loc (n : ℕ) (hn : 2 ≤ n) (hs : Squarefree n) :
      V n = D n ∧ (4 ≤ r n → Even (r n) → D n = 0) := by
    have he := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
    have hl : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n from hn))
    have h := expansion n.primeFactorsList (fun _ h => Nat.prime_of_mem_primeFactorsList h)
      (he.symm ▸ hs : Squarefree n.primeFactorsList.prod) 0 (Real.log n)
    rw [he,zero_add,div_self hl.ne'] at h
    have mapEq (l : List ℕ) : l.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ)) =
        l.map (fun p : ℕ => Real.log (p:ℝ) / Real.log (n:ℝ)) := by
      induction l with
      | nil => rfl
      | cons p l ih => exact congrArg (List.cons _) ih
    have hv : V n = D n := by unfold V; rw [mapEq]; exact h
    refine ⟨hv,fun hr hev => ?_⟩
    rw [← hv]
    unfold V
    apply evenD
    · simpa [r] using hr
    · simpa [r] using hev
  refine ⟨loc,?_⟩
  intro N T ht
  have law (n : ℕ) (hn : n ∈ T) :
      (∑ d ∈ Ico 1 N, if d ∣ n ∧ d^2 < n then (ArithmeticFunction.moebius d : ℝ)*K n d else 0) = D n := by
    obtain ⟨hn2,hnN,_⟩ := ht n hn
    have hs : n.divisors ⊆ Ico 1 N := by
      intro d hd
      exact mem_Ico.mpr ⟨Nat.pos_of_mem_divisors hd,(Nat.le_of_dvd (by omega)
        (Nat.dvd_of_mem_divisors hd)).trans_lt hnN⟩
    unfold D
    rw [← sum_subset (f := fun d => if d ∣ n ∧ d^2 < n then (ArithmeticFunction.moebius d : ℝ)*K n d else 0)
      hs (by
        intro d _ hd
        simp [Nat.mem_divisors,show n ≠ 0 by omega] at hd
        simp [hd])]
    apply sum_congr rfl
    intro d hd
    have h := Nat.dvd_of_mem_divisors hd
    · by_cases h2 : d^2 < n
      · simp [h,h2]
      have hd1 := Nat.pos_of_mem_divisors hd
      have hl : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n from hn2))
      have hln := Real.log_le_log (by positivity : 0 < (n:ℝ))
        (show (n:ℝ) ≤ (d:ℝ)^2 by exact_mod_cast le_of_not_gt h2)
      rw [Real.log_pow, Nat.cast_ofNat] at hln
      have hz : 1 - 2*Real.log d / Real.log n ≤ 0 :=
        sub_nonpos.mpr ((le_div_iff₀ hl).mpr (by simpa using hln))
      simp [K,max_eq_right hz,h2]
  change (∑ d ∈ Ico 1 N, (ArithmeticFunction.moebius d : ℝ) *
    ∑ n ∈ T.filter (fun n => d ∣ n ∧ d^2 < n), K n d) -
    (∑ n ∈ T.filter (fun n => 9 ≤ r n ∧ Odd (r n)), max (D n) 0) ≤
    ∑ n ∈ T, if r n ≤ 7 then max (V n) 0 else 0
  simp_rw [sum_filter,mul_sum,mul_ite_zero]
  rw [sum_comm,← sum_sub_distrib]
  refine sum_le_sum fun n hn => ?_
  rw [law n hn]
  obtain ⟨he,h0⟩ := loc n (ht n hn).1 (ht n hn).2.2
  rw [he]
  by_cases hl : r n ≤ 7
  · simp [hl,show ¬9 ≤ r n by omega]
  rw [ite_eq_right hl]
  rcases Nat.even_or_odd (r n) with he|ho
  · simp [h0 (by omega) he]
  · have hn9 : 9 ≤ r n := by obtain ⟨k,hk⟩ := ho; omega
    rw [ite_eq_left ⟨hn9,ho⟩]
    exact sub_nonpos.mpr (le_max_left _ _)
